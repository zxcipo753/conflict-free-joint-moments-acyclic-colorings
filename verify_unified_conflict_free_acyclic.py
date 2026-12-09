#!/usr/bin/env python3
"""Finite checks for Joint estimates for conflict-free matchings and asymptotic acyclic colorings.

Python 3.8 or later. Standard library, one thread. Use --output - for JSON.
"""
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Qian Peng and Peiwei Wu
#
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.

import argparse
import json
import math
import os
import random
import sys
from collections import Counter, defaultdict, deque
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"


def incidences(count, members):
    incident = [[] for _ in range(count)]
    for factor, group in enumerate(members):
        for x in group:
            incident[x].append(factor)
    return incident


def forward_probabilities(members, conflicts, incident, rounds, mu, target):
    """Tree recursions, with exact or floating arithmetic according to inputs."""
    willing, keep = {}, {}
    for time in range(1, rounds + 1):
        passed = {}
        for factor, group in enumerate(members):
            signals = {x: mu + sum(willing[x, factor, t] for t in range(1, time))
                       for x in group}
            for x in group:
                others = [signals[y] for y in group if y != x]
                if factor in conflicts:
                    passed[x, factor] = 1 - math.prod(others)
                else:
                    passed[x, factor] = math.prod(1 - z for z in others)
        for x, factors in enumerate(incident):
            mass = mu * math.prod(passed[x, h] for h in factors)
            keep[x, time] = min(1, target / mass) if mass else 1
            for factor in factors:
                other_pass = math.prod(passed[x, h] for h in factors if h != factor)
                willing[x, factor, time] = mu * keep[x, time] * other_pass
    return keep, willing


def play_rounds(members, conflicts, incident, raw, kept, rounds):
    """Run the tape-driven rule itself. Zero represents an infinite raw time."""
    selected, messages, failed_tests = {}, {}, {}
    for time in range(1, rounds + 1):
        signals = [sum((y, h) in messages or raw[y] == time for y in group)
                   for h, group in enumerate(members)]
        for x, factors in enumerate(incident):
            if raw[x] != time or not kept[x]:
                continue
            failed = {h for h in factors if signals[h] >= (len(members[h]) if h in conflicts else 2)}
            failed_tests[x] = failed
            if not failed:
                selected[x] = time
            for h in factors:
                if not (failed - {h}):
                    messages[x, h] = time
    return selected, messages, failed_tests


def exact_tape_choices(keep, count, rounds, mu, strict=False):
    choices = []
    denominator = 1
    for x in range(count):
        options = [(0, False, 1 - rounds * mu)]
        for time in range(1, rounds + 1):
            coin = keep[x, time]
            assert 0 < coin <= 1
            if strict:
                assert coin < 1
            options.extend(((time, True, mu * coin), (time, False, mu * (1 - coin))))
        scale = math.prod(weight.denominator for _, _, weight in options)
        choices.append([(t, kept, int(weight * scale)) for t, kept, weight in options])
        denominator *= scale
    return choices, denominator


def exact_tree_checks():
    # 0--4 and 5--6 share their respective jobs. 1--5 share an endpoint color.
    members = ((0, 4), (1, 5), (0, 1, 2, 3), (5, 6))
    cycles = {2}
    incident = incidences(7, members)
    mu, target = Fraction(1, 4), Fraction(3, 32)
    keep, expected = forward_probabilities(members, cycles, incident, 2, mu, target)
    endpoint_sizes = check_seven_assignment_host(members)
    choices, denominator = exact_tape_choices(keep, 7, 2, mu)

    selection, willingness = Counter(), Counter()
    actual_joint = Counter()
    pattern_weights = {3: Counter(), 4: Counter()}
    total = outcomes = 0
    for states in product(*choices):
        raw, kept, weights = zip(*states)
        weight = math.prod(weights)
        total += weight
        outcomes += 1
        selected, messages, failed = play_rounds(members, cycles, incident, raw, kept, 2)
        for x, time in selected.items():
            selection[x, time] += weight
        for (x, h), time in messages.items():
            willingness[x, h, time] += weight
        for h, group in enumerate(members):
            count = sum(x in selected for x in group)
            assert count <= (len(group) - 1 if h in cycles else 1)
        blank_left = all(x not in selected for x in members[0])
        blank_right = all(x not in selected for x in members[3])
        triple = 1 in selected and 3 in selected and blank_left
        # Removing the square leaves the endpoint-color factor at assignment 1.
        upper_left = raw[0] != 0 or blank_left
        three = (kept[1] and 1 not in failed[1], kept[3], upper_left)
        # In the four-center event assignment 1 also ignores child 5.
        four = (kept[1], kept[3], upper_left, raw[5] != 0 or blank_right)
        for upper, actual in ((three, triple), (four, triple and blank_right)):
            size = len(upper)
            assert not actual or all(upper)
            actual_joint[size] += weight * actual
            pattern_weights[size][upper] += weight

    assert outcomes == 5 ** 7 and total == denominator
    assert all(Fraction(selection[x, t], total) == target for x in range(7) for t in (1, 2))
    assert all(Fraction(willingness[key], total) == val for key, val in expected.items())
    for x in range(7):
        mass = 0
        for i in (1, 2):
            mass += selection[x, i]
            assert Fraction(mass, total) == i*target
    probabilities = {}
    for size, law in pattern_weights.items():
        assert sum(law.values()) == total
        marginals = [sum(weight for pattern, weight in law.items() if pattern[i])
                     for i in range(size)]
        assert all(0 < mass < total for mass in marginals)
        # Multiply the product-law identity by total ** size to use integers.
        scale = total ** (size - 1)
        for pattern in product((False, True), repeat=size):
            product_mass = math.prod(mass if present else total - mass
                                     for present, mass in zip(pattern, marginals))
            assert law[pattern] * scale == product_mass

        all_success = law[(True,) * size]
        assert 0 < actual_joint[size] <= all_success
        probabilities[str(size)] = {"actual": str(Fraction(actual_joint[size], total)),
                                    "relaxed": str(Fraction(all_success, total))}
    return {"outcomes": outcomes, "variable_endpoint_sizes": endpoint_sizes,
            "indicator_patterns": sum(2 ** size for size in pattern_weights),
            "selection_marginals": len(selection), "directed_message_probabilities": len(expected),
            "selection_mass_per_round": str(target), "joint_probabilities": probabilities}


def bipartite_factors(assignments):
    """All resources and distinct alternating squares, using opposite equal arms."""
    resources, by_color, by_edge = defaultdict(list), defaultdict(list), defaultdict(dict)
    for index, (u, v, color) in enumerate(assignments):
        resources[("job", u, v)].append(index)
        resources[("endpoint", u, color)].append(index)
        resources[("endpoint", v, color)].append(index)
        by_color[color].append((u, v, index))
        by_edge[u, v][color] = index
    members = [tuple(group) for group in resources.values()]
    first_cycle = len(members)
    for color, edges in sorted(by_color.items()):
        for (u, v, a), (x, y, b) in combinations(edges, 2):
            if u == x or v == y:
                continue
            first = by_edge.get((u, y))
            second = by_edge.get((x, v))
            if first and second:
                for other in sorted(first.keys() & second.keys()):
                    if other > color:
                        members.append((a, b, first[other], second[other]))
    return members, set(range(first_cycle, len(members)))


def assignments_on_short_cycles(count, members, cutoff):
    """Find cycles through the root by meeting two distinct first branches."""
    adjacency = [[] for _ in range(count + len(members))]
    for h, group in enumerate(members, count):
        adjacency[h] = group
        for x in group:
            adjacency[x].append(h)
    degrees = list(map(len, adjacency))
    queue = deque(u for u, degree in enumerate(degrees) if degree < 2)
    while queue:
        u = queue.popleft()
        for v in adjacency[u]:
            if degrees[v] >= 2:
                degrees[v] -= 1
                if degrees[v] == 1:
                    queue.append(v)
    core = {u: [v for v in adjacency[u] if degrees[v] >= 2]
            for u, degree in enumerate(degrees) if degree >= 2}

    def on_cycle(root):
        # In the graph minus root, find a short path between two of its neighbors.
        origins = {v: v for v in core[root]}
        distance = dict.fromkeys(origins, 1)
        queue = deque(origins)
        while queue:
            u = queue.popleft()
            depth = distance[u]
            for v in core[u]:
                if v == root:
                    continue
                if v in origins:
                    if origins[v] != origins[u] and depth + distance[v] + 1 <= cutoff:
                        return True
                elif depth < cutoff // 2:
                    origins[v] = origins[u]
                    distance[v] = depth + 1
                    queue.append(v)
        return False

    return {x for x in range(count) if x in core and on_cycle(x)}


def prune_bipartite_sample(sample, cutoff):
    members, _ = bipartite_factors(sample)
    removed = assignments_on_short_cycles(len(sample), members, cutoff)
    first = [assignment for i, assignment in enumerate(sample) if i not in removed]
    members, cycles = bipartite_factors(first)
    incident = incidences(len(first), members)
    cycle_cap = math.floor(4 * Fraction(6, 5) ** 3)  # mean job size 120/100
    marked = {x for x, factors in enumerate(incident)
              if sum(h in cycles for h in factors) > cycle_cap}
    for h, group in enumerate(members):
        if h not in cycles and len(group) > 5:
            marked.update(group)
    remaining = [assignment for i, assignment in enumerate(first) if i not in marked]
    members, cycles = bipartite_factors(remaining)
    incident = incidences(len(remaining), members)
    assert not assignments_on_short_cycles(len(remaining), members, cutoff)
    assert all(len(group) <= 5 for h, group in enumerate(members) if h not in cycles)
    assert all(sum(h in cycles for h in factors) <= cycle_cap for factors in incident)
    return remaining, members, cycles, incident


def audit_bipartite_output(chosen):
    """Check the colored graph independently of its assignment factors."""
    jobs, resources = set(), set()
    rows = defaultdict(dict)
    for u, v, color in chosen:
        assert (u, v) not in jobs
        assert (u, color) not in resources and (v, color) not in resources
        jobs.add((u, v))
        resources.update(((u, color), (v, color)))
        rows[u][v] = color
    for u, x in combinations(rows, 2):
        pairs = set()
        for v in rows[u].keys() & rows[x].keys():
            pair = (rows[u][v], rows[x][v])
            assert pair[::-1] not in pairs
            pairs.add(pair)



def incidence_rank(assignments):
    """Cycle rank of the induced resource and alternating-cycle incidence graph."""
    graph = defaultdict(set)
    at_vertex = defaultdict(list)

    def link(u, v):
        graph[u].add(v)
        graph[v].add(u)

    for u, v, color in sorted(assignments):
        node = ("assignment", u, v, color)
        link(node, ("job", u, v))
        for end in (u, v):
            link(node, ("resource", end, color))
        at_vertex[u].append((v, color, node))
        at_vertex[v].append((u, color, node))

    def walk(start, vertex, visited, colors, edges):
        for neighbor, color, node in at_vertex[vertex]:
            if len(colors) == 1 and color == colors[0]:
                continue
            if len(colors) >= 2 and color != colors[len(colors) % 2]:
                continue
            if neighbor == start and len(edges) + 1 in (4, 6):
                cycle = frozenset(edges + [node])
                for member in cycle:
                    link(member, ("cycle", cycle))
            elif neighbor not in visited and len(edges) < 5:
                walk(start, neighbor, visited | {neighbor}, colors + [color], edges + [node])

    for start in at_vertex:
        walk(start, start, {start}, [], [])
    components = 0
    seen = set()
    for node in graph:
        if node in seen:
            continue
        components += 1
        stack = [node]
        seen.add(node)
        while stack:
            new = graph[stack.pop()] - seen
            seen.update(new)
            stack.extend(new)
    return sum(map(len, graph.values())) // 2 - len(graph) + components


def minimal_conflict_extensions():
    """In an abstract factor exposure compare a fresh petal with a nested factor."""
    cases = 0
    for size in range(3, 9):
        factor = frozenset(range(size))
        fresh = factor - {0}
        # Each assignment brings two private resources to the conflict star.
        def cycle_rank(factors):
            members = [(x,) for x in range(size) for _ in range(2)] + list(factors)
            vertices = size + len(members)
            incidences_count = sum(map(len, members))
            return incidences_count - vertices + 1  # connected via the full factor
        assert cycle_rank([factor]) == 0
        for rank in range(2, len(fresh) + 1):
            for subset in combinations(sorted(fresh), rank):
                nested = frozenset(subset)
                minimal = {h for h in (factor, nested)
                           if not any(other < h for other in (factor, nested))}
                assert nested in minimal and factor not in minimal
                assert cycle_rank([factor, nested]) == len(nested) - 1
                cases += 1
    return cases


def fresh_extension_checks():
    edges = {(0, 1), (1, 2), (2, 3), (0, 3)}
    grown = {(u, v, color) for u, v in edges for color in (0, 1)}
    base = incidence_rank(grown)
    assert base > 0
    ranks = []
    for extension in (
        {(0, 1, 2)}, {(0, 4, 0)},
        {(0, 5, 3), (5, 6, 0), (1, 6, 3)},
        {(0, 7, 4), (7, 8, 0), (8, 9, 4), (9, 10, 0), (1, 10, 4)},
    ):
        grown.update(extension)
        ranks.append(incidence_rank(grown))
        assert ranks[-1] == base
    reused = {(0, 11, 3), (11, 12, 0), (1, 12, 3)}
    reused_rank = incidence_rank(grown | reused)
    assert reused_rank > base
    return {"initial_rank": base, "fresh_extension_ranks": ranks, "reused_color_rank": reused_rank,
            "abstract_nested_petals": minimal_conflict_extensions()}


def check_seven_assignment_host(expected_groups):
    """Realize the exact law on a square and one pendant edge, with four-entry lists."""
    pins = [(0, 1, 0), (1, 2, 1), (2, 3, 0), (0, 3, 1),
            (0, 1, 2), (1, 4, 1), (1, 4, 3)]
    lists = defaultdict(set)
    for u, v, label in pins:
        lists[u, v].add(label)
    for i, labels in enumerate(lists.values()):
        labels.update(range(10 + 4 * i, 10 + 4 * i + 4 - len(labels)))
    assert all(len(labels) == 4 for labels in lists.values())
    sizes = {sum(vertex in job and c in labels for job, labels in lists.items())
             for vertex in range(5) for c in set.union(*lists.values())}
    assert sizes == {0, 1, 2}
    host = small_incidence(pins)
    groups = {frozenset(pins.index(x[1]) for x in neighbors)
              for factor, neighbors in host.items()
              if factor[0] != "assignment" and len(neighbors) > 1}
    assert groups == set(map(frozenset, expected_groups))
    assert all(shortest_cycle(host, x) is None for x in host)
    return sorted(sizes)


def sample_incidence_tree(rng):
    """Generate a finite tree with one job and two endpoint resources per assignment."""
    kinds = ["assignment"]
    adjacency = [[]]

    def attach(parent, kind):
        node = len(kinds)
        kinds.append(kind)
        adjacency.append([parent])
        adjacency[parent].append(node)
        return node

    active = deque([0])
    while active and len(kinds) < 245:
        x = active.popleft()
        for _ in range(rng.randint(2, 4)):
            neighbors = [kinds[h] for h in adjacency[x]]
            value = rng.random()
            if value < 0.35 and "job" not in neighbors:
                kind = "job"
            elif value < 0.70 and neighbors.count("endpoint") < 2:
                kind = "endpoint"
            else:
                kind = "cycle"
            h = attach(x, kind)
            children = rng.choice((3, 5)) if kind == "cycle" else rng.randint(1, 3)
            for _ in range(children):
                active.append(attach(h, "assignment"))
    for x in range(len(kinds)):
        if kinds[x] == "assignment":
            neighbors = [kinds[h] for h in adjacency[x]]
            if "job" not in neighbors:
                attach(x, "job")
            for _ in range(2 - neighbors.count("endpoint")):
                attach(x, "endpoint")
    return kinds, adjacency


def center_support(root, centers, kinds, adj, radius, shared=frozenset()):
    """Assignment tapes left after cutting all marked paths, including shared children."""
    parent = {root: None}
    dist = {root: 0}
    q = deque([root])
    while q:
        u = q.popleft()
        if dist[u] < 2 * radius:
            for v in adj[u]:
                if v not in parent:
                    parent[v] = u
                    dist[v] = dist[u] + 1
                    q.append(v)

    cuts = set()
    raw_only = set()
    for tgt in centers:
        if tgt == root or tgt not in parent:
            continue
        first, second = tgt, None
        while parent[first] != root:
            first, second = parent[first], first
        if kinds[root] in ("resource", "job"):
            assert kinds[first] == "assignment"
            cuts.add((root, first))
            if first not in shared:
                raw_only.add(first)
        elif kinds[first] in ("conflict", "cycle"):
            cuts.add((root, first))
        else:
            assert second is not None and kinds[second] == "assignment"
            cuts.add((first, second))

    tapes = set(raw_only)
    q = deque([root])
    while q:
        u = q.popleft()
        if kinds[u] == "assignment":
            tapes.add(u)
        if dist[u] < radius:
            for v in adj[u]:
                if parent.get(v) == u and (u, v) not in cuts:
                    q.append(v)
    return tapes, dist


def tree_support_checks():
    rng = random.Random(12345)
    radius = 4
    cases = Counter()
    for _ in range(300):
        kinds, adj = sample_incidence_tree(rng)
        assignments = [x for x, kind in enumerate(kinds) if kind == "assignment"]
        jobs = [x for x, kind in enumerate(kinds) if kind == "job"]
        rng.shuffle(assignments)
        rng.shuffle(jobs)
        centers, resources = [], set()
        for x in assignments:
            incident_resources = {h for h in adj[x] if kinds[h] != "cycle"}
            if incident_resources.isdisjoint(resources) and rng.random() < 0.30:
                centers.append(x)
                resources.update(incident_resources)
                if len(centers) == 8:
                    break
        blanks = [e for e in jobs if e not in resources and rng.random() < 0.35][:6]
        centers.extend(blanks)
        assert len(centers) >= 2
        supports = {c: center_support(c, centers, kinds, adj, radius) for c in centers}
        for x, y in combinations(centers, 2):
            tapes, distances = supports[x]
            assert tapes.isdisjoint(supports[y][0])
            name = "-".join(sorted((kinds[x], kinds[y])))
            distance = distances.get(y)
            group = "far" if distance is None else str(distance)
            cases[name + "/" + group] += 1
    for name, closest in (("assignment-assignment", 2), ("assignment-job", 3), ("job-job", 4)):
        assert cases[name + "/" + str(closest)] > 0
        assert cases[name + "/" + str(closest + 2)] > 0 and cases[name + "/far"] > 0
    return {"seed": 12345, "trees": 300, "radius": radius, "center_pairs": sum(cases.values()),
            "pairs_by_type_and_distance": dict(cases)}


def small_incidence(assignments):
    """Construct the induced resource and rank-four incidence graph directly."""
    graph = defaultdict(set)
    assignments = sorted(assignments)

    def link(x, factor):
        node = ("assignment", x)
        graph[node].add(factor)
        graph[factor].add(node)

    for x in assignments:
        u, v, color = x
        link(x, ("job", u, v))
        link(x, ("endpoint", u, color))
        link(x, ("endpoint", v, color))
    # Opposite edges of a square carry distinct jobs with the same label.
    by_color = defaultdict(list)
    at_job = defaultdict(set)
    for u, v, color in assignments:
        at_job[u, v].add(color)
        by_color[color].append((u, v))
    for color, jobs in by_color.items():
        for (u, v), (w, z) in combinations(jobs, 2):
            if len({u, v, w, z}) != 4:
                continue
            for end1, end2 in ((w, z), (z, w)):
                left = tuple(sorted((u, end1)))
                right = tuple(sorted((v, end2)))
                for other in at_job[left] & at_job[right]:
                    if other <= color:
                        continue
                    members = tuple(sorted(((u, v, color), (w, z, color),
                                            left + (other,), right + (other,))))
                    for x in members:
                        link(x, ("cycle", members))
    return graph


def distances(graph, start, omit=None, radius=None):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if radius is not None and dist[u] >= radius:
            continue
        for v in graph.get(u, ()):
            if v != omit and v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def shortest_cycle(graph, root):
    neighbors = list(graph.get(root, ()))
    lengths = []
    for i, v in enumerate(neighbors):
        dist = distances(graph, v, omit=root)
        lengths.extend(2 + dist[w] for w in neighbors[i+1:] if w in dist)
    return min(lengths, default=None)


def virtual_inspection():
    root = (0, 1, 0)
    real = {(0, 2, 1), (2, 3, 0), (1, 3, 1), (2, 4, 1), (3, 4, 1)}
    aux = small_incidence(real | {root})
    factor, = [f for f in aux["assignment", root] if f[0] == "cycle"]
    assert shortest_cycle(aux, ("assignment", root)) is None
    length = shortest_cycle(aux, factor)
    assert length == 8
    children = [v for v in aux[factor] if v != ("assignment", root)]
    live = small_incidence(real)
    connected = sum(y in distances(live, x) for x, y in combinations(children, 2))
    assert connected == 1

    # Two virtual roots share one job. Give each two endpoints and two square
    # factors. Supply private second entries at real jobs to make nontrivial tapes.
    tests = [(0, 1, c) for c in (100, 101)]
    real = set()
    for i, (_, _, c) in enumerate(tests):
        v = 10 + 10 * i
        real.update(((0, v, c), (1, v + 1, c)))
        for j in range(2):
            x, y, b = v + 2 + 2 * j, v + 3 + 2 * j, 200 + 2 * i + j
            real.update(((0, x, b), (x, y, c), (1, y, b)))
    for i, (u, v, _) in enumerate(sorted(real)):
        real.add((u, v, 300 + i))
    live = small_incidence(real)
    aux = small_incidence(real | set(tests))
    groups = []
    radius = 8
    for test in tests:
        node = ("assignment", test)
        assert shortest_cycle(aux, node) is None
        for f in aux[node]:
            if f[0] == "job":
                continue
            if f[0] == "endpoint":
                tapes = {z for z in distances(live, f, radius=radius+1)
                         if z[0] == "assignment"}
                groups.append((test, f, tapes))
            else:
                assert shortest_cycle(aux, f) is None
                for child in aux[f] - {node}:
                    tapes = {z for z in distances(live, child, radius=radius)
                             if z[0] == "assignment"}
                    groups.append((test, f, tapes))
    cases = Counter()
    for (x, f, left), (y, h, right) in combinations(groups, 2):
        assert left and right and left.isdisjoint(right)
        if x != y:
            name = "distinct_roots"
        elif f == h:
            name = "same_cycle_children"
        elif f[0] == h[0]:
            name = "two_endpoints" if f[0] == "endpoint" else "distinct_cycle_children"
        else:
            name = "endpoint_and_cycle"
        cases[name] += 1
    assert len(cases) == 5
    # Returning to the common job before reaching another virtual root.
    bridged = small_incidence(real | set(tests) | {(0, 10, 77), (0, 1, 77)})
    first_visit_length = shortest_cycle(bridged, ("assignment", tests[0]))
    assert first_visit_length == 8
    return {"defect_vertices": 5, "cycle_through_factor": length,
            "cycle_through_virtual_root": None, "connected_real_child_pairs": connected,
            "first_return_to_job_cycle": first_visit_length, "disjoint_pairs": dict(cases)}


def alternative_routes():
    splits = {}
    for size in (4, 6, 8, 12):
        universe = 3 * size
        count = 0
        for first in range(universe + 1):
            for second in range(universe - first + 1):
                third = universe - first - second
                assert max(first, second, third) >= size
                count += 1
        assert count == math.comb(universe + 2, 2)
        splits[str(size)] = count
    exact_cycles = {}
    for degree in (128, 256, 512):
        size = 5 * degree // 4
        alphabet = 12 * size**2
        avoid = Fraction(math.comb(2*alphabet//3, size), math.comb(alphabet, size))
        lower = Fraction(7, 8) * Fraction(2, 3)**size
        assert avoid >= lower
        # log(3) < 2, so the union bound over 3**alphabet partitions is < 1.
        assert (1 << degree) * lower > 2 * alphabet
        exact_cycles[str(degree)] = {"cycle_length_log2": degree,
                                     "list_size": size, "alphabet_size": alphabet}
    fans = {}
    for degree in (4, 8, 16):
        menu = set(range(3 * degree // 2))
        arms = set(range(degree - 1))
        available = sorted(menu - arms)
        paths = [(i, available[i % len(available)], i) for i in sorted(arms)]
        for left, right in combinations(paths, 2):
            assert len(set(left + right)) >= 3
        safe = [c for c in available if all(len(set(path + (c,))) >= 3 for path in paths)]
        assert not safe
        fans[str(degree)] = {"available": len(available), "safe": len(safe)}
    incident_checks = additive_checks = flag_checks = 0
    for degree in (8, 64, 1024):
        for surplus in (Fraction(1, 10), Fraction(1, 4)):
            q = (1 + surplus) * degree
            for u in (Fraction(1, 1000), Fraction(1, 8), Fraction(1)):
                upper = 1 / (1 - u * (1 - degree / q))
                omega = (1 + upper) / 2
                assert omega * (1 - u + u * degree / q) < 1
                risk = 2 * (degree - 1) * omega**2 * (2*u-u*u) / q
                assert risk > omega - 1
                incident_checks += 1
                for ratio in (1, 2, 10):
                    assert omega * (1 - u + ratio * u) >= omega > 1
                    additive_checks += 1
            t = surplus / (8 * (1 + surplus))
            c = t*t/2
            u = c/64
            omega = 1+u/2
            assert q*(1-t)**2 >= (1+3*surplus/4)*degree
            assert max(omega*(1-u), omega*u/c) <= 1-u/2
            assert 2*omega**2*u*u/c < u/8
            flag_checks += 1
    return {"partition_size_triples": splits, "square_fans": fans,
            "exact_power_of_two_cycles": exact_cycles,
            "incident_budget_cases": incident_checks, "additive_cases": additive_checks,
            "vertex_flag_cases": flag_checks}


def graph_cycles(left_size, right_size):
    jobs = [(u, v) for u in range(left_size)
            for v in range(left_size, left_size + right_size)]
    ids = {job: i for i, job in enumerate(jobs)}
    cycles = set()
    for n in range(2, min(left_size, right_size) + 1):
        for left in permutations(range(left_size), n):
            for right in permutations(range(left_size, left_size + right_size), n):
                path = []
                for i in range(n):
                    path.extend([ids[left[i], right[i]], ids[left[(i+1) % n], right[i]]])
                cycles.add(min(tuple(p[j:] + p[:j]) for p in (path, path[::-1])
                               for j in range(len(p))))
    return jobs, sorted(cycles)


def available(jobs, kept, colors, universe):
    used = defaultdict(set)
    for i in kept:
        for u in jobs[i]:
            used[u].add(colors[i])
    return [sorted(set(universe) - used[u] - used[v]) for u, v in jobs]


def rooted_counts(root, cycles, kept, old, menus, labels):
    counts = Counter()
    for cycle in cycles:
        if root not in cycle:
            continue
        holes = sum(i not in kept for i in cycle)
        if holes < 2:
            continue
        start = cycle.index(root)
        for a, b in product(menus[root], labels):
            if a == b:
                continue
            for pos, i in enumerate(cycle):
                required = (a, b)[(pos-start) % 2]
                allowed = old[i] == required if i in kept else required in menus[i]
                if not allowed:
                    break
            else:
                counts[holes, a, b] += 1
    return counts


def two_hole_checks():
    jobs, cycles = graph_cycles(2, 3)
    old = [0, 1, 2, 1, 2, 0]
    labels = range(5)
    cases = distinct_roots = 0
    for keep in product((False, True), repeat=len(jobs)):
        kept = {i for i, keep_it in enumerate(keep) if keep_it}
        menus = available(jobs, kept, old, labels)
        for root in set(range(6)) - kept:
            multiplicity = sum(root in cycle and len(set(cycle)-kept) == 2 for cycle in cycles)
            if not multiplicity:
                continue
            counts = rooted_counts(root, cycles, kept, old, menus, labels)
            assert all(n == 1 for (m, a, b), n in counts.items() if m == 2)
            cases += multiplicity
            distinct_roots += 1
    assert cases == 144
    return {"subcolorings": 2**len(jobs), "simple_cycles": len(cycles),
            "rooted_cycle_incidences": cases, "distinct_subcoloring_root_tests": distinct_roots}


def many_hole_checks():
    jobs, cycles = graph_cycles(3, 3)
    old = [(u+v) % 3 for u, v in jobs]
    labels = range(15)
    rng = random.Random(73)
    pairs = aggregate = 0
    for _ in range(150):
        kept = set(rng.sample(range(9), rng.randrange(9)))
        menus = [set(rng.sample(legal, 3)) for legal in available(jobs, kept, old, labels)]
        r = max(sum(i not in kept and v in e for i, e in enumerate(jobs)) for v in range(6))
        for root in set(range(9))-kept:
            counts = rooted_counts(root, cycles, kept, old, menus, labels)
            for (m, a, b), n in counts.items():
                assert n <= r**(m-2)
                pairs += 1
            for m in range(3, 7):
                total = sum(n for (holes, a, b), n in counts.items() if holes == m)
                assert total <= (3*3+3**2) * r**(m-2)
                aggregate += 1
    assert (len(cycles), pairs, aggregate) == (15, 573, 2992)
    return {"seed": 73, "partial_colorings": 150, "simple_cycles": len(cycles),
            "positive_fixed_pair_counts": pairs, "aggregate_bounds": aggregate}


def dyadic_exponent(value):
    """Smallest nonnegative m with 2**m >= value, using integers only."""
    assert value >= 1
    m = max(0, value.numerator.bit_length() - value.denominator.bit_length())
    return m + (value.denominator << m < value.numerator)


def even_cutoff(start, predicate):
    half = start // 2
    if predicate(start):
        return start
    lo, hi = half, 2 * half
    while not predicate(2 * hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if predicate(2 * mid):
            hi = mid
        else:
            lo = mid
    assert predicate(2 * hi) and not predicate(2 * (hi - 1))
    return 2 * hi


def parameter_table():
    """Rational inequality tests. Exponential-sized calendars stay in exponent form."""
    rows = {}
    for surplus in map(Fraction, ("1", "1/2", "1/4", "1/10", "1/100")):
        alpha = 1 + min(surplus / 2, Fraction(1, 4))
        a, rho = 1 - 1/alpha, (1 + 1/alpha)/2
        assert 0 < 1/alpha < rho < 1
        exponent = -10/(alpha-1)
        assert exponent.denominator == 1
        with localcontext() as ctx:
            ctx.prec = 44
            # Decimal.exp is correctly rounded. Enclose it by outward neighbors.
            val = Decimal(exponent.numerator).exp()
            lower = (a/2)**2 * Fraction(val.next_minus())
            upper = (a/2)**2 * Fraction(val.next_plus())

            def scientific(x):
                return format(Decimal(x.numerator) / Decimal(x.denominator), ".15E")

            assert lower < upper and scientific(lower) == scientific(upper)
            sigma = lower/64
            cx = 100/(1-rho)
            r0 = sigma*sigma/(100000*(1+cx))
            b0 = sigma*sigma/256

            def power_upper(n):
                # rho**n <= exp(-(1-rho)n) <= 2**(-floor((1-rho)n)).
                return Fraction(1, 1 << math.floor((1-rho)*n))

            def long_tail(j):
                return 4*power_upper(j-2)*(j/(1-rho) + rho/(1-rho)**2)

            h = even_cutoff(6, lambda j: long_tail(j) < b0/40)
            ch = 10 + 4*(h*(h+1)//2 - 6)
            gamma, z = r0/8, r0/32
            limit = min(sigma/(64*40), b0/40)
            eta = limit/(4*ch)

            def short_tail(j):
                tail = power_upper(j)/(1-rho)
                return (4*power_upper(j-1)/(1-rho) < sigma/20 and 4*tail < z/20
                        and ch*(eta + 8*tail) < limit/2)

            first_even = even_cutoff(h, short_tail)
            g = 6 * ((first_even + 5) // 6)
            assert g >= h and g % 6 == 0 and short_tail(g)
            xi = min(Fraction(1, 16), gamma/32, eta/32)
            zeta, tau = xi/8, 1-xi
            assert 0 < xi < min(Fraction(1, 8), gamma/16, eta/16)
            assert tau/alpha < rho and 1-(1-zeta)*tau < 2*xi < eta
            assert (1+zeta)*tau+xi/4 <= 1-xi/2

            # Sum the even-rank contributions in [4,g). Store the calendar size in exponent form.
            rank_sum, rem = divmod((1 << (g-1))-8, 3)
            assert rem == 0 and rank_sum > 0
            xi_exponent = dyadic_exponent(2/xi)
            all_ranks = (1 << g) - 2
            # Gamma=2 and Gamma'=3 cover the list host. Use e < 4 for the exponential bound.
            log_k = 3*xi_exponent + 32*3*all_ranks
            log_r = 2*log_k + xi_exponent + 4
            assert Fraction(1 << xi_exponent) >= 2/xi
            assert log_k - 3*xi_exponent >= 32*3*all_ranks >= 16*rank_sum  # e < 4
            # Both K/R and K**2/R <= 2**(-xi_exponent-4).
            assert log_r-log_k >= xi_exponent+4 and log_r-2*log_k >= xi_exponent+4
            ratio = Fraction(1, 1 << (xi_exponent+4))
            assert ratio <= Fraction(1, 4) and ratio*((1+zeta)+(1+zeta)**2/2) <= xi/4
            # T'+4=20R+74. Compare polynomials coefficientwise for R>0.
            # Also check the sharper list-specific polynomial inequality
            # 3[B(A+1)+A(B+1)] < 16(A+1)(B+1), i.e. B*nu+A*theta < 1/3.
            A = (740*(g+2), 200*(g+2))
            B = (74*(g+1), 20*(g+1))
            A1, B1 = (A[0]+1, A[1]), (B[0]+1, B[1])
            assert all(x >= 4*y for x, y in zip(A1, B1))

            def multiply(v, w):
                return (v[0]*w[0], v[0]*w[1]+v[1]*w[0], v[1]*w[1])

            products = zip(multiply(B, A1), multiply(A, B1), multiply(A1, B1))
            assert all(3*(x+y) < 16*z0 for x, y, z0 in products)
            # For the general witness costs the common beta/24 factors give
            # A*theta_0+B*nu < beta/12 and theta_0 <= nu/4.
            assert (B[0]*A1[0]+A[0]*B1[0]) < 2*A1[0]*B1[0]
            assert all(x+y <= 2*z0 for x,y,z0 in
                       zip(multiply(B, A1), multiply(A, B1), multiply(A1, B1)))
            # The real girth cutoff exceeds 2(3t+1)+1. Both virtual closures fit T'.
            for left, right in [((27, 12), (50, 20)), ((16, 4), (70, 20))]:
                assert all(x < y for x, y in zip(left, right))

            # Exhibit integer rounding and absorption of 402k**2 for this budget.
            # This D tests these inequalities alone, independently of nibble onset.
            m = max(256, 2*dyadic_exponent(1/r0), 2*math.isqrt(g)+4)
            degree = 1 << m
            q = math.ceil(sigma*degree)
            assert math.ceil(alpha*degree) <= math.floor((1+surplus)*degree)
            assert sigma*degree <= q <= 3*sigma*degree and m*m//4 >= g
            assert (gamma+2*z)*degree + 402*(100*m**3+1)**2 <= r0*degree
            ratio_rq = 2*r0/sigma
            terms = [8*r0/sigma, Fraction(1, 16), 8*r0*cx/(sigma*sigma)+Fraction(1, 32),
                     4*(1+1/sigma)*ratio_rq/(1-ratio_rq)]
            total = sum(terms)
            assert 0 < ratio_rq < 1 and total < Fraction(95, 1000) < Fraction(1, 10) < 1
            # At D=2^m the Decimal interval certifies the two ceilings.
            log_d = Decimal(m) * Decimal(2).ln()
            lo, hi = log_d.next_minus(), log_d.next_plus()
            n_blocks = math.ceil(lo**2 / 16)
            moment = math.ceil(100 * lo**3)
            assert n_blocks == math.ceil(hi**2 / 16) and moment == math.ceil(100 * hi**3)
            length = 16*n_blocks
            assert length >= g and length//2 % 2 == length//8 % 2 == 0
            assert math.comb(2*moment, 2) < 2*moment**2
            assert 2*moment*(2*length+4) < 100*moment*(length+4)
            # For log D >= max(10,C), 8L+C <= 10(log D)^2 and log(10)>2.
            assert 8*(10**2+16)+10 <= 10*10**2 and 100*2 > 10
            rows[str(surplus)] = {
                "alpha": str(alpha), "rho": str(rho), "h_alpha": scientific(lower),
                "sigma": scientific(sigma), "r0": scientific(r0), "b0": scientific(b0),
                "h": h, "C_h": ch, "eta": scientific(eta), "g": g,
                "log2_K_bit_length": log_k.bit_length(), "log2_R_bit_length": log_r.bit_length(),
                "rounding_example_log2_D": m, "L": length, "k": moment, "rounding_example_q_bits": q.bit_length(),
                "charge_terms": [scientific(x) for x in terms], "charge_sum": scientific(total),
            }
    return {"surplus_values": len(rows), "examples": rows,
            "lll_ball_coefficient": 4, "lll_dependency_coefficient": 8,
            "path_rounding_multiple": 16, "prescription_budget_factor": 100,
            "moment_coefficient": 100, "charge_upper_bound": "0.095"}


def correspondence_checks():
    components = {}
    for q in (4, 8, 16):
        graph = defaultdict(set)
        for i, c in product(range(4), range(q)):
            x, y = (i, c), ((i+1) % 4, (c + (i == 3)) % q)
            graph[x].add(y)
            graph[y].add(x)
        covered = distances(graph, (0, 0))
        assert len(covered) == 4*q and all(len(neighbors) == 2 for neighbors in graph.values())
        components[str(q)] = 1
        for repeated in (False, True):
            lists = [set(range((i % 2 if repeated else i)*q,
                               (1 + (i % 2 if repeated else i))*q)) for i in range(4)]
            assert all(lists[i].isdisjoint(lists[(i+1) % 4]) for i in range(4))
            assert bool(lists[0] & lists[2]) == bool(lists[1] & lists[3]) == repeated

    patterns = 0
    for degree in range(3, 9):
        for bits in product((False, True), repeat=degree):
            sampled = [i for i in range(degree) if bits[i]]
            binary = [pair for pair in combinations(range(len(sampled)), 2)]
            removed = assignments_on_short_cycles(len(sampled), binary, 6)
            expected = set(range(len(sampled))) if len(sampled) >= 3 else set()
            assert removed == expected
            patterns += 1

    rng = random.Random(113)
    star = {}
    for degree in (64, 256, 1024):
        q, d = 5*degree//4, math.isqrt(degree)
        p = Fraction(d, q)
        rate = (1-p)**(degree-1)+(degree-1)*p*(1-p)**(degree-2)
        union = q*p*rate
        sampled = surviving = 0
        for _ in range(q):
            if rng.random() < float(p):
                sampled += 1
                others = sum(rng.random() < float(p) for _ in range(degree-1))
                surviving += others < 2
        star[str(degree)] = {"sampled_at_root": sampled, "surviving_at_root": surviving,
                             "expected_survivors_upper_bound": format(float(union), ".9g")}
    assert union < Fraction(1, 1000000) and sampled > 0 and surviving == 0

    branches = {}
    for degree in (3, 4, 6):
        # One fixed two-edge seed, followed by three full levels of children.
        edges = [(0, 1, 1), (1, 2, 2)]
        paths = [(0, 1)]
        next_vertex = 3
        for level in range(3, 6):
            new_paths = []
            for path in paths:
                parent = edges[path[-1]][1]
                for _ in range(degree-1):
                    new_paths.append(path + (len(edges),))
                    edges.append((parent, next_vertex, level))
                    next_vertex += 1
            paths = new_paths

        def shift(i, j):
            u, v, di = edges[i]
            w, z, dj = edges[j]
            return int(not ({u, v}.isdisjoint({w, z}) and (di-dj) % 2 == 0))

        for path in paths:
            for i, j in combinations(path, 2):
                assert (shift(i, j) == 0) == ((edges[i][2]-edges[j][2]) % 2 == 0)
        for i, j in combinations(range(len(edges)), 2):
            if not set(edges[i][:2]).isdisjoint(edges[j][:2]):
                assert shift(i, j) != 0
        # Two distinct siblings match the same seed yet fail to match one another.
        assert shift(0, 2) == shift(0, 3) == 0 and shift(2, 3) != 0
        assert len(paths) == (degree-1)**3
        branches[str(degree)] = {"extensions_per_step": degree-1, "depth_five_paths": len(paths)}
    return {"twisted_square_components": components, "binary_star_subsets": patterns,
            "star_examples": star, "nonflat_trees": branches}


def geometry_checks():
    matching = fixed_end = starting = 0
    for n in range(2, 15):
        for parity in (0, 1):
            eligible = range(parity, n, 2)
            for b in range(1, len(eligible)+1):
                for pins in combinations(eligible, b):
                    named = {u for i in pins for u in (i, i+1)}
                    assert n+1-len(named) == n-2*b+1
                    starting += 1
                    gaps = [pins[0]] + [v-u-1 for u, v in zip(pins, pins[1:])] + [n-1-pins[-1]]
                    positive = sum(gap > 0 for gap in gaps)
                    assert positive >= max(1, b-1)
                    assert n+1-len(named | {0, n}) == n-b-positive
                    fixed_end += 1
                    if n >= 4 and n % 2 == 0:
                        circle_named = {u % n for u in named}
                        assert n-len(circle_named) == n-2*b
                        matching += 1
    return {"rooted_path_pin_patterns": starting, "fixed_end_patterns": fixed_end,
            "cyclic_matching_patterns": matching}


def alternating_components(chosen):
    """Enumerate two-color components containing both labels, starting at a turn."""
    at = defaultdict(dict)
    for u, v, c in chosen:
        at[u][c] = v
        at[v][c] = u
    seen = set()
    for v, incident in at.items():
        for a, b in combinations(sorted(incident), 2):
            if (v, a, b) in seen:
                continue
            vertices, jobs = {v}, set()
            queue = [v]
            while queue:
                u = queue.pop()
                for c in (a, b):
                    w = at[u].get(c)
                    if w is None:
                        continue
                    jobs.add((min(u, w), max(u, w), c))
                    if w not in vertices:
                        vertices.add(w)
                        queue.append(w)
            seen.update((u, a, b) for u in vertices)
            yield jobs, len(vertices) == len(jobs)


def full_deletion(chosen, g, cutoff):
    marked = set()
    for jobs, cycle in alternating_components(chosen):
        n = len(jobs)
        if (cycle and g <= n <= cutoff) or n >= cutoff + int(cycle):
            marked.update(jobs)
    surviving = set(chosen) - marked
    for jobs, cycle in alternating_components(surviving):
        assert not cycle and len(jobs) < cutoff
    return marked, surviving


def inspect_sample_menus(chosen, lists):
    """Compare direct three-edge paths with the two forced arms at sampled jobs."""
    colors = {(u, v): c for u, v, c in chosen}
    neighbors = defaultdict(dict)
    for u, v, c in chosen:
        neighbors[u][c] = v
        neighbors[v][c] = u
    sizes = []
    for u, v in list(lists)[::197]:
        usable = {c for c in lists[u, v]
                  if neighbors[u].get(c, v) == v and neighbors[v].get(c, u) == u}
        blocked = set()
        for b in neighbors[u].keys() & neighbors[v].keys():
            x, y = neighbors[u][b], neighbors[v][b]
            if x != v and y != u and (y, x) in colors:
                blocked.add(colors[y, x])
        direct = {middle for (y, x), middle in colors.items()
                  if y != u and x != v and (u, x) in colors and (y, v) in colors
                  and colors[u, x] == colors[y, v]}
        assert direct == blocked
        sizes.append((len(usable), len(usable - blocked)))
    return {"inspected_jobs": len(sizes), "minimum_available": min(x for x, _ in sizes),
            "minimum_square_safe": min(y for _, y in sizes)}


def bipartite_trials():
    side, size, universe, rounds = 80, 120, 360, 3
    rng = random.Random(2027)
    palette = tuple(range(universe))
    lists = {(u, v): rng.sample(palette, size) for u in range(side)
             for v in range(side, 2*side)}
    resource_size = Counter((v, c) for edge, colors in lists.items() for v in edge for c in colors)
    maximum_size = max(resource_size.values())
    assert maximum_size < side
    del resource_size
    rate, mu, target = .01, .12, .042
    samples = []
    for _ in range(3):
        sample = [(u, v, c) for (u, v), colors in lists.items() for c in colors
                  if rng.random() < rate]
        times, marks = {}, {}
        for x in sample:
            draw = rng.random()
            times[x] = int(draw/mu)+1 if draw < rounds*mu else 0
            marks[x] = rng.random()
        trial = {}
        for cutoff in (6, 130):
            remaining, factors, cycles, incident = prune_bipartite_sample(sample, cutoff)
            keep, _ = forward_probabilities(factors, cycles, incident, rounds, mu, target)
            raw = [times[x] for x in remaining]
            coins = [bool(t) and marks[x] < keep[i, t]
                     for i, (x, t) in enumerate(zip(remaining, raw))]
            selected, _, _ = play_rounds(factors, cycles, incident, raw, coins, rounds)
            chosen = [remaining[i] for i in selected]
            assert chosen and all(c in lists[u, v] for u, v, c in chosen)
            audit_bipartite_output(chosen)
            deleted, surviving = full_deletion(chosen, 6, 20)
            trial[str(cutoff)] = {"retained": len(remaining), "square_factors": len(cycles),
                                  "selected": len(chosen), "erased": len(deleted),
                                  "surviving": len(surviving),
                                  "inspection": inspect_sample_menus(chosen, lists)}
        samples.append(trial)
    return {"graph": "K_80,80", "rounds": rounds, "seed": 2027, "list_size": size,
            "universe_size": universe, "sampling_probability": rate, "raw_mass_per_round": mu,
            "target_mass_per_round": target, "maximum_input_endpoint_size": maximum_size,
            "resource_cap": 5, "square_cap": 6, "trials": samples}


def long_path_erasure_checks():
    """In a linear 3-graph, whole-path erasure and start-pair erasure can differ."""
    length = 16
    jobs = [frozenset((i, i + 1, 100 + i)) for i in range(length)]
    colors = [i % 2 for i in range(length)]
    # An edge of the other color is attached at the initial junction.
    jobs.append(frozenset((0, 200, 201)))
    colors.append(1)
    at = defaultdict(list)
    for i, edge in enumerate(jobs):
        for vertex in edge:
            at[vertex].append(i)
    paths_at = {}
    for start in sorted(at):
        paths = []
        def walk(vertex, vertices, edges):
            if len(edges) == length:
                paths.append(tuple(edges))
                return
            for job in at[vertex]:
                if job in edges or (edges and colors[job] == colors[edges[-1]]):
                    continue
                for leave in sorted(jobs[job] - vertices):
                    walk(leave, vertices | {leave}, edges + [job])
        walk(start, {start}, [])
        if paths:
            paths_at[start] = paths
    by_start = {i for v in paths_at for i in at[v]}
    by_path = {i for paths in paths_at.values() for path in paths for i in path}
    assert (length // 2) in by_path - by_start
    assert by_path | by_start == set(range(len(jobs)))
    # Every vertex incident with any erased job can start a half-length path.
    def reaches(vertex, vertices, edges):
        if len(edges) == length // 2:
            return True
        return any(reaches(leave, vertices | {leave}, edges + [job])
                   for job in at[vertex]
                   if job not in edges and (not edges or colors[job] != colors[edges[-1]])
                   for leave in jobs[job] - vertices)
    assert all(reaches(v, {v}, []) for edge in jobs for v in edge)
    return {"path_length": length, "whole_path_jobs": len(by_path),
            "start_rule_jobs": len(by_start), "union_jobs": len(by_path | by_start),
            "vertices_with_half_path": len(at)}


def deletion_example():
    # Two erased six-cycles share a colored pin, away from the second square's
    # opposite blank. A third square has an initially vacant opposite job.
    cycle1 = {(0, 1, 10), (1, 2, 11), (2, 3, 10), (3, 4, 11), (4, 5, 10), (0, 5, 11)}
    walk = [(9, 10, 12), (10, 11, 10), (2, 11, 12), (2, 3, 10), (3, 8, 12), (8, 9, 10)]
    cycle2 = set(walk)
    old = [{(0, 20, 1), (1, 21, 1)}, {(9, 20, 2), (10, 21, 2)},
           {(12, 20, 3), (13, 21, 3)}]
    arms = set.union(*old)
    vacancies = {(12, 13)}
    path = {(30+i, 31+i, 6+i % 2) for i in range(11)}
    colored = cycle1 | cycle2 | arms | path
    deleted, alive = full_deletion(colored, 6, 8)
    assert deleted == cycle1 | cycle2 | path and alive == arms
    prior_vertices = {v for edge in (cycle1 | old[0]) for v in edge[:2]}
    assert prior_vertices.isdisjoint(walk[0][:2])
    stop = next(i for i, assignment in enumerate(walk) if assignment in cycle1)
    prefix = set(walk[:stop])
    assert stop == 3 and walk[stop] == (2, 3, 10) and prefix.isdisjoint(cycle1)
    assert all(a.isdisjoint(b) for a, b in combinations(old, 2))
    assert all(part.isdisjoint(witness) for part in old for witness in (cycle1, cycle2))
    assert all(edge[:2] not in vacancies for edge in colored)
    return {"distinct_cycle_edges_erased": len(cycle1 | cycle2),
            "long_path_edges_erased": len(path), "surviving_arms": len(alive),
            "hypergraph_long_rules": long_path_erasure_checks(),
            "new_assignments_before_shared_pin": stop, "initially_vacant_opposite_jobs": len(vacancies)}


def meta_parameter_checks():
    """Verify Joint-moment parameter hierarchy, binary factors and vacancy partition."""
    cases = []
    for s, ell, beta, Gamma in [
        (3, 6, Fraction(1, 2), 2),
        (4, 8, Fraction(1, 3), 3),
        (3, 6, Fraction(1, 10), 4),
    ]:
        for xi in (Fraction(1, 16), Fraction(1, 128)):
            zeta = xi / 8
            tau = 1 - xi
            eps_p = beta / 3
            Gamma_p = Gamma + 1
            rank_sum = sum(2 ** (j - 1) for j in range(2, ell + 1))
            K = math.ceil((2 / xi) ** s) * (2 ** (32 * Gamma_p * rank_sum))
            R = math.ceil(4 * ((1 + zeta) ** 2 * K ** 2 / 2 + (1 + zeta) * K) / xi) + 4 * K
            assert Fraction(K, R) <= Fraction(1, 4)
            assert (1 + zeta) * Fraction(K, R) + (1 + zeta) ** 2 * Fraction(K ** 2, 2 * R) <= xi / 4
            assert (1 + zeta) * tau + xi / 4 <= 1 - xi / 2
            t = 2 * R + 4
            T = 10 * t + 10
            assert 2 * (3 * t + 1) + 1 < T
            T_virtual = 10 * t + 30
            assert 2 * t + 8 <= T_virtual
            B = (ell + 1) * (T_virtual + 4)
            A = 10 * (ell + 2) * (T_virtual + 4)
            nu = beta / (24 * (B + 1))
            theta0 = min(nu / 4, beta / (24 * (A + 1)))
            assert A * theta0 + B * nu < beta / 12
            assert 2 * theta0 < nu
            # Verify rank-2 product lower bound (1 - 2/d)^(4*Gamma'*d) >= exp(-16*Gamma') for d >= 4
            for d in (4, 8, 64, 512):
                val = Fraction(1) - Fraction(2, d)
                prod_j2 = val ** (4 * Gamma_p * d)
                # The stronger dyadic lower bound implies the exponential bound.
                assert prod_j2 >= Fraction(1, 2 ** (16 * Gamma_p))
            signal_degree = 8 * K ** 2
            for j in range(2, ell + 1):
                assert (tau + Fraction(K, R)
                        + signal_degree * Fraction(K, signal_degree) ** j <= 2)
            cases.append({"s": s, "ell": ell, "beta": str(beta), "xi": str(xi),
                          "slack_eps": float(eps_p - (A * theta0 + B * nu))})

    # Exact binomial comparison in the proof of the shared-child partition.
    # sum_{a'=0}^N C(N, a') (K/d)^{a'} b0^{-min(h, s*a')} <= (1 + K/(d*b0^s))^N
    partition_checks = 0
    for s, h, N, b0, kd in [
        (3, 2, 1, Fraction(1, 5), Fraction(1, 100)),
        (3, 4, 6, Fraction(1, 4), Fraction(1, 200)),
        (4, 3, 3, Fraction(1, 3), Fraction(1, 150)),
    ]:
        lhs = sum(
            math.comb(N, a) * (kd ** a) * (b0 ** (-min(h, s * a)))
            for a in range(N + 1)
        )
        rhs = (1 + kd / (b0 ** s)) ** N
        assert lhs <= rhs
        partition_checks += 1
    return {"parameter_regimes_checked": len(cases), "partition_binomial_checks": partition_checks, "samples": cases}


def exact_distance2_blank_tree_checks():
    """Exact 5^7 = 78,125 rational outcome audit of two blank centers sharing an assignment beside a binary conflict."""
    members = (
        (0, 1, 6),  # r0: u
        (1, 2),     # r1: v (shares assignment 1 with u -> Y={1})
        (0, 4),     # r2: a1 (connects u to F={4,5})
        (2, 5),     # r3: c1 (connects v to F={4,5})
        (0, 3),     # h4: rank-2 conflict {0, 3}
    )
    conflicts = {4}
    incident = incidences(7, members)
    mu = Fraction(1, 5)
    target = Fraction(1, 30)
    rounds = 2
    keep, expected_msg = forward_probabilities(members, conflicts, incident, rounds, mu, target)

    choices, total_denom = exact_tape_choices(keep, 7, rounds, mu, strict=True)

    sel_mass, msg_mass = Counter(), Counter()
    actual_FH = 0
    naive_u_only = naive_v_only = naive_uv = 0
    part_A1 = part_A0_joint = 0
    patterns = [Counter(), Counter()]
    part_A0_F4 = part_A0_F5 = part_A0_u = part_A0_v = total_A0 = 0

    for states in product(*choices):
        raw, kept, weights = zip(*states)
        w = math.prod(weights)
        sel, msg, _ = play_rounds(members, conflicts, incident, raw, kept, rounds)
        for x, t in sel.items():
            sel_mass[x, t] += w
        for key, t in msg.items():
            msg_mass[key[0], key[1], t] += w
        assert not (0 in sel and 3 in sel)

        u_blank = (0 not in sel and 1 not in sel and 6 not in sel)
        v_blank = (1 not in sel and 2 not in sel)
        f4_sel, f5_sel = (4 in sel), (5 in sel)
        if f4_sel and f5_sel and u_blank and v_blank:
            actual_FH += w

        raw_mod1 = list(raw)
        raw_mod1[1] = 0
        sel_no1, _, _ = play_rounds(members, conflicts, incident, raw_mod1, kept, rounds)
        naive_u = (raw[1] != 0) or (0 not in sel_no1 and 6 not in sel_no1)
        naive_v = (raw[1] != 0) or (2 not in sel_no1)
        if naive_u:
            naive_u_only += w
        if naive_v:
            naive_v_only += w
        if naive_u and naive_v:
            naive_uv += w

        r4_rel = (raw[4] != 0 and kept[4])
        r5_rel = (raw[5] != 0 and kept[5])
        if raw[1] != 0:
            patterns[1][r4_rel, r5_rel] += w
            if r4_rel and r5_rel:
                part_A1 += w
            assert not (f4_sel and f5_sel) or (r4_rel and r5_rel)
        else:
            total_A0 += w
            raw_mod0 = list(raw)
            raw_mod0[0] = 0
            sel_u0, _, _ = play_rounds(members, conflicts, incident, raw_mod0, kept, rounds)
            u_rel = (raw[0] != 0) or (6 not in sel_u0)
            raw_mod2 = list(raw)
            raw_mod2[2] = 0
            sel_v0, _, _ = play_rounds(members, conflicts, incident, raw_mod2, kept, rounds)
            v_rel = (raw[2] != 0) or (1 not in sel_v0 and 2 not in sel_v0)
            patterns[0][r4_rel, r5_rel, u_rel, v_rel] += w
            assert not (f4_sel and f5_sel and u_blank and v_blank) or (r4_rel and r5_rel and u_rel and v_rel)
            if r4_rel:
                part_A0_F4 += w
            if r5_rel:
                part_A0_F5 += w
            if u_rel:
                part_A0_u += w
            if v_rel:
                part_A0_v += w
            if r4_rel and r5_rel and u_rel and v_rel:
                part_A0_joint += w

    assert all(Fraction(sel_mass[x, t], total_denom) == target for x in range(7) for t in (1, 2))
    assert all(Fraction(msg_mass[key], total_denom) == val for key, val in expected_msg.items())
    p_nu = Fraction(naive_u_only, total_denom)
    p_nv = Fraction(naive_v_only, total_denom)
    p_nuv = Fraction(naive_uv, total_denom)
    assert p_nuv > p_nu * p_nv
    assert part_A0_joint * (total_A0 ** 3) == part_A0_F4 * part_A0_F5 * part_A0_u * part_A0_v
    assert actual_FH <= part_A1 + part_A0_joint
    for table, size in zip(patterns, (4, 2)):
        mass = sum(table.values())
        marg = [sum(w for bits, w in table.items() if bits[i]) for i in range(size)]
        for bits in product((False, True), repeat=size):
            assert table[bits] * mass ** (size - 1) == math.prod(
                yes if bit else mass - yes for bit, yes in zip(bits, marg))
    assert sum(sum(tab.values()) for tab in patterns) == total_denom
    return {
        "outcomes": 5 ** 7,
        "exact_marginals": 14,
        "exact_messages": len(expected_msg),
        "naive_excess": str(p_nuv - p_nu * p_nv),
        "actual_joint": str(Fraction(actual_FH, total_denom)),
        "partition_bound": str(Fraction(part_A1 + part_A0_joint, total_denom)),
        "partition_patterns": [16, 4],
    }


def sample_general_tree(rng):
    """Generate a finite incidence tree with bounded-size assignments (size at most four) and rank 2..4 conflicts."""
    kinds = ["assignment"]
    adj = [[]]

    def attach(parent, kind):
        u = len(kinds)
        kinds.append(kind)
        adj.append([parent])
        adj[parent].append(u)
        return u

    q = deque([0])
    while q and len(kinds) < 260:
        x = q.popleft()
        res_cnt = sum(1 for h in adj[x] if kinds[h] == "resource")
        for _ in range(rng.randint(2, 4)):
            if res_cnt < 4 and rng.random() < 0.65:
                kind = "resource"
                res_cnt += 1
            else:
                kind = "conflict"
            h = attach(x, kind)
            deg = rng.choice((1, 2, 3)) if kind == "conflict" else rng.randint(1, 3)
            for _ in range(deg):
                q.append(attach(h, "assignment"))
    return kinds, adj


def tree_support_with_YH_checks():
    """Verify the shared-child partition tape disjointness across 300 general hypergraph incidence trees with Y_H."""
    rng = random.Random(20261209)
    radius = 4
    counts = Counter()
    for _ in range(300):
        kinds, adj = sample_general_tree(rng)
        assigns = [x for x, k in enumerate(kinds) if k == "assignment"]
        resources = [x for x, k in enumerate(kinds) if k == "resource"]
        rng.shuffle(assigns)
        rng.shuffle(resources)
        F, used_res = [], set()
        for x in assigns:
            inc_res = {h for h in adj[x] if kinds[h] == "resource"}
            if inc_res.isdisjoint(used_res) and rng.random() < 0.28:
                F.append(x)
                used_res.update(inc_res)
                if len(F) == 6:
                    break
        H = [r for r in resources if r not in used_res and rng.random() < 0.35][:6]
        if len(F) + len(H) < 2:
            continue
        H_set = set(H)
        Y_set = {x for x in assigns if len([h for h in adj[x] if h in H_set]) >= 2}
        # Pick subset A subset of Y_set with probability 0.4 per edge
        A_set = {y for y in Y_set if rng.random() < 0.4}
        H_prime = [v for v in H if all(v not in adj[y] for y in A_set)]
        centers = F + H_prime
        if len(centers) < 2:
            continue
        centers_plus_Y = set(centers) | Y_set
        supports = {c: center_support(c, centers_plus_Y, kinds, adj, radius, Y_set) for c in centers}
        for c, (tapes, _) in supports.items():
            assert tapes.isdisjoint(Y_set), "Relaxed test leaked into Y_H!"
        for u, v in combinations(centers, 2):
            t1, d1 = supports[u]
            t2, _ = supports[v]
            assert t1.isdisjoint(t2), f"Shared tape between {u} and {v}!"
            d = d1.get(v)
            lbl = "-".join(sorted((kinds[u], kinds[v]))) + "/" + ("far" if d is None else str(d))
            counts[lbl] += 1
    assert counts["resource-resource/4"] > 0
    assert counts["resource-resource/2"] > 0
    assert counts["assignment-resource/3"] > 0
    assert counts["assignment-assignment/2"] > 0
    return {"trees": 300, "center_pairs_verified": sum(counts.values()), "distance_buckets": dict(counts)}


def legality_checks():
    """Exact finite instances of the witness-load and convex-distance estimates."""
    regimes = []
    for ell, beta in ((2, Fraction(1)), (3, Fraction(1, 2)), (4, Fraction(1))):
        s, K, gamma = 3, 2, 2
        # Dyadic D makes all powers in the load argument integral.
        exponent = (10*ell+10) * beta.denominator * 160
        D = 2 ** exponent
        def power(t):
            e = t * exponent
            assert e.denominator == 1
            return 2 ** int(e)
        B = power(1-beta/2)
        depth = power(beta/(10*ell+10))
        assert 2*depth <= B
        named = 1 + ell*depth
        constant = s + 2 + ell**2 * (1+K)**ell
        extension = constant * (named+1)**ell * power(1-beta)
        assert 4*extension <= B
        # exp(-2a) >= 2^(-4a). Use a conservative legal fraction.
        a = s*K + gamma*sum(K**(j-1) for j in range(2,ell+1))
        legal = Fraction(1, 2**(4*a))
        n = D//2
        cap_norm_sq = B*ell*n
        exponent_tail = (legal*n/4)**2 / (4*cap_norm_sq)
        assert exponent_tail == legal**2*n/(64*B*ell)
        assert exponent_tail >= power(beta/4)
        assert legal/(2-legal) >= legal/2
        regimes.append({"rank": ell, "beta": str(beta), "degree_log2": exponent})
    # Changing a bit destroys at most its certified multiplicity.
    certificates = [(0, 1), (1, 2), (2,), (3, 4), (0, 4), (3,)]
    loads = Counter(y for petal in certificates for y in petal)
    assert max(loads.values()) == 2
    assert sum(a*a for a in loads.values()) <= 2*2*len(certificates)
    for flags in product((0, 1), repeat=5):
        destroyed = sum(any(flags[y] for y in petal) for petal in certificates)
        assert destroyed <= sum(flags[y]*a for y, a in loads.items())
    return {"finite_regimes": regimes, "certificate_masks": 32}


def total_coloring_checks():
    """Rigid cycle words and the fresh-color and recoloring budgets."""
    rigidity = {}
    for k in range(3, 10):
        cnt = 0
        for subset in combinations(range(4), 3):
            def dfs(idx, vc, ec):
                nonlocal cnt
                if idx == k:
                    if vc[-1] != vc[0] and ec[-1] != ec[0] and ec[-1] != vc[0]:
                        assert len(set(vc) | set(ec)) == 3
                        assert k % 3 == 0
                        assert all(vc[i] == vc[i % 3] and ec[i] == ec[i % 3] for i in range(k))
                        assert set(ec) == set(vc)
                        cnt += 1
                    return
                for vcol in subset:
                    if idx > 0 and (vcol == vc[-1] or vcol == ec[-1]):
                        continue
                    for ecol in subset:
                        if ecol == vcol or (idx > 0 and ecol == ec[-1]):
                            continue
                        dfs(idx + 1, vc + [vcol], ec + [ecol])
            dfs(0, [], [])
        assert cnt == (24 if k % 3 == 0 else 0)
        rigidity[f"C_{k}"] = cnt

    budgets = {}
    cs = 128 * 2 * 3 ** 4
    D = 1_000_003
    for E in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)):
        delta_root = E / (16 * cs)
        coeff = 1 + E / 4 + 64 * delta_root + min(E / 16, Fraction(1, 64))
        assert coeff < 1 + E
        x = Fraction(1, 64)
        completion = (8 * x, 4 * (2 * x) ** 2 / (1 - (2 * x) ** 2),
                      4 * x, 8 * x ** 2 / (1 - 2 * x))
        assert sum(completion) < Fraction(1, 2)
        c = Fraction(math.ceil(D * min(E / 16, Fraction(1, 64))), D)
        assert c <= Fraction(1, 32) and (c * D).denominator == 1
        omega = 1 + c ** 2 / 2
        u = c ** 2 / omega
        y, z = u * omega / c, (1 - u) * omega
        assert y == c and z == 1 - c ** 2 / 2
        proper = 2 * D * omega ** 2 * u ** 2 / (c * D)
        assert proper == 2 * c * y ** 2
        for h in range(2, 10):
            fresh = D ** (2*h-2) * (omega*u) ** (2*h) / (c*D) ** (2*h-2)
            mixed = 2 * D ** (h-1) * omega ** (2*h) * (u*(1-u)) ** h / (c*D) ** (h-1)
            assert fresh == c ** 2 * y ** (2*h)
            assert mixed == 2 * c * (y*z) ** h
        all_fresh = c ** 2 * y ** 4 / (1 - y ** 2)
        both_parities = 2 * c * (y*z) ** 2 / (1-y*z)
        mixed_cap = 2 * c * y ** 2 / (1-y)
        assert both_parities <= mixed_cap
        assert proper + all_fresh + mixed_cap <= c ** 2 / 4
        # (1-c^2/2)^ceil(2/c^2) <= exp(-1) < 1/2.
        blocks = (math.ceil(4 * (D+1) / c**2) - 1).bit_length()
        cutoff = blocks * math.ceil(2 / c**2)
        retained_alternating = Fraction(D, 2 ** blocks)
        retained_rigid = Fraction(1, 2 ** blocks)
        assert retained_alternating + retained_rigid <= c**2 / 4
        assert 1 + proper + retained_alternating + retained_rigid + all_fresh + mixed_cap <= omega
        with localcontext() as ctx:
            ctx.prec = 55
            cd = Decimal(c.numerator) / c.denominator
            cutoff_log = math.ceil(2 * (4*(D+1)/cd**2).ln() / cd**2)
            actual = ((1-cd**2/2).ln() * cutoff_log).exp()
            assert (D+1)*actual < cd**2/4
        budgets[str(E)] = {"D": D, "completion_charge": str(sum(completion)),
                           "palette_coefficient": str(coeff), "rounded_c": str(c),
                           "log_cutoff": cutoff_log, "certified_dyadic_cutoff": cutoff}
    return {"rigidity": rigidity, "budgets": budgets}


def berge_hypergraph_checks():
    """Verify the regular forest lower bound, the Berge completion charges/P_v exponents, and a transversal-design forest identity."""
    # 1. Exact P_v exponent check: (r-1)^(n-2b+1) * rho^(n-b) <= lambda^(n/2) for 1 <= b <= n/2
    pv_checks = 0
    for r in (2, 3, 4, 6):
        rho = Fraction(1, r)  # < 1/(r-1)
        lam = (r - 1) * rho
        assert lam < 1 and rho <= lam
        for n in (16, 32, 48):
            for b in range(1, n // 2 + 1):
                lhs = ((r - 1) ** (n - 2 * b + 1)) * (rho ** (n - b))
                rhs = lam ** (n // 2)
                assert lhs <= rhs
                pv_checks += 1

    extraction = 0
    for length in (16, 32, 48, 64):
        segment = length//2 - 1
        for i in range(1, length+1):
            longer = max(i-1, length-i)
            assert 1+longer >= 1+length//2
            assert longer >= segment
            extraction += 1
        for i in range(length+1):
            assert max(i, length-i) >= length//2
            extraction += 1
        for i in range(1, segment+1):
            assert 1+max(i-1, segment-i) >= (segment-1)//2 >= length//8
            extraction += 1

    completion_budgets = {}
    cases = [(2, 1), (2, 5), (3, 1), (4, 1), (5, 2), (8, 3), (17, 7)]
    for r, m0 in cases:
        E = Fraction(1, 10)
        cs = 128 * (1 + m0) * (r+1) ** 4
        delta = (E / (16 * cs)) ** 2
        square_opportunities = r ** 2 * (r-1) ** 2 * m0
        power = r * (r-1) ** 3
        assert 32 * max(r, square_opportunities) * delta < E / 64
        assert 32 ** 2 * power ** 2 * m0 * delta < (E / 64) ** 2
        D = 36 * delta.denominator
        bound = int(delta * D)
        charges = []
        for blank_degree in (1, bound // 2, bound, D):
            radicand = 32 ** 2 * power ** 2 * m0 * D * blank_degree
            root = math.isqrt(radicand)
            q = max(32*r*blank_degree, math.ceil(32*square_opportunities*delta*D), root + (root*root < radicand))
            fresh_ratio = Fraction(2 * (r-1) * blank_degree, q)
            mixed_ratio = Fraction(2 * (r-1) ** 2 * blank_degree, q)
            fresh_first = Fraction(16 * math.comb(r, 2) * m0 * ((r-1)*blank_degree)**2, q**2)
            mixed_first = Fraction(8 * math.comb(r, 2) * m0 * (r-1)**4 * D*blank_degree, q**2)
            assert mixed_first == Fraction(4*r*(r-1)**5*m0*D*blank_degree, q**2)
            assert fresh_first <= Fraction(8, 32**2) and mixed_first <= Fraction(4, 32**2)
            assert fresh_ratio < Fraction(1, 16) and mixed_ratio <= Fraction(1, 32)
            for h in range(2, 9):
                count = math.comb(r, 2) * m0 * ((r-1)*blank_degree) ** (2*h-2)
                assert Fraction(2 ** (2*h) * count, q**(2*h-2)) == fresh_first * fresh_ratio**(2*h-4)
                if h >= 3:
                    count = math.comb(r, 2) * m0 * (r-1)**(2*h-2) * D * blank_degree**(h-2)
                    assert Fraction(2**h * count, q**(h-1)) == mixed_first * mixed_ratio**(h-3)
            fresh_sum = fresh_first / (1-fresh_ratio**2)
            mixed_sum = mixed_first / (1-mixed_ratio)
            assert fresh_sum < Fraction(1, 64) and mixed_sum < Fraction(1, 200)
            charge = Fraction(4*r*blank_degree, q) + fresh_sum + Fraction(4*square_opportunities*delta*D, q) + mixed_sum
            assert charge < Fraction(1, 3)
            if blank_degree <= bound:
                assert math.ceil((r-1+E/4)*D) + q < (r-1+E)*D
            charges.append(charge)
        completion_budgets[f"r={r},m0={m0}"] = {"degrees_checked": 4, "max_charge_upper_in_millionths": math.ceil(10**6 * max(charges))}

    # 3. Linear 3-graph forest identity on TD(3, 7) matchings
    q_deg = 7
    verts = [(i, x) for i in range(3) for x in range(q_deg)]
    edges = [((0, x), (1, y), (2, (x + y) % q_deg)) for x in range(q_deg) for y in range(q_deg)]
    rng = random.Random(101)
    forest_tests = 0
    for _ in range(50):
        pool = list(edges)
        rng.shuffle(pool)
        M1, u1 = [], set()
        for e in pool:
            if u1.isdisjoint(e) and len(M1) < 3:
                M1.append(e)
                u1.update(e)
        M2, u2 = [], set()
        for e in pool:
            if e not in M1 and u2.isdisjoint(e) and len(M2) < 3:
                M2.append(e)
                u2.update(e)
        adj = defaultdict(list)
        for idx, e in enumerate(M1 + M2):
            for v in e:
                adj[("e", idx)].append(("v", v))
                adj[("v", v)].append(("e", idx))
        seen, comps, cyc = set(), 0, False
        for nd in adj:
            if nd in seen:
                continue
            comps += 1
            dq = deque([(nd, None)])
            seen.add(nd)
            while dq:
                u, p = dq.popleft()
                for w in adj[u]:
                    if w == p:
                        continue
                    if w in seen:
                        cyc = True
                    else:
                        seen.add(w)
                        dq.append((w, u))
        n2 = sum(1 for v in verts if len(adj[("v", v)]) == 2)
        if not cyc:
            assert n2 == len(M1) + len(M2) - comps
            forest_tests += 1
    assert forest_tests > 0
    # Three regular colorings also cover D=1, r=2 and unused color pairs.
    regular_instances = [
        ([(0, 1, 2), (3, 4, 5)], [0, 0], 1),
        ([(0, 1), (1, 2), (2, 3), (3, 0)], [0, 1, 0, 2], 5),
        ([tuple(e for e in combinations(range(4), 2) if v in e) for v in range(4)],
         list(range(4)), 4)]
    for graph, colors, Q in regular_instances:
        vertices = set().union(*graph)
        r = len(graph[0])
        degrees = [sum(v in edge for edge in graph) for v in vertices]
        D = degrees[0]
        assert all(value == D for value in degrees)
        components = 0
        for i, j in combinations(range(Q), 2):
            union = [edge for edge, c in zip(graph, colors) if c in (i,j)]
            neighbors = {a: {b for b in range(len(union)) if b != a
                             and not set(union[a]).isdisjoint(union[b])}
                         for a in range(len(union))}
            left = set(neighbors)
            cc = 0
            while left:
                stack = [left.pop()]
                cc += 1
                while stack:
                    add = neighbors[stack.pop()] & left
                    left.difference_update(add)
                    stack.extend(add)
            n2 = sum(sum(v in edge for edge in union) == 2 for v in vertices)
            assert n2 == len(union) - cc
            components += cc
        assert len(vertices)*math.comb(D, 2) == (Q-1)*len(graph) - components
        if D == 1:
            assert Q == 1
        else:
            assert Q > Fraction(r*(D-1), 2) + 1
    return {"regular_examples": len(regular_instances), "pv_exponent_checks": pv_checks,
            "path_extraction_positions": extraction, "completion_budgets": completion_budgets,
            "forest_identity_passes": forest_tests}


def partial_list_checks():
    """Partial-list contraction, minimal configurations and a finite bipartite coloring."""
    # Contraction at the exact partial-list threshold.
    for r in (2, 3, 5):
        for xi in (Fraction(1, 32), Fraction(1, 64)):
            rho = (1 - xi / 2) / (r - 1)
            assert (r - 1) * rho == 1 - xi / 2 < 1

    pasch = [{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]
    mitre = [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {2, 4, 6}]
    pin_tests = {}
    for name, config in (("Pasch", pasch), ("mitre", mitre)):
        assert len(set().union(*config)) == len(config) + 2
        count = 0
        for b in range(2, len(config)):
            for pins in combinations(config, b):
                span = len(set().union(*pins))
                assert span >= b + 3
                assert len(config) + 2 - span <= len(config) - b - 1
                count += 1
        pin_tests[name] = count

    # A 40-by-40 instance with 40 choices from 60 labels at each cell.
    side, deg, uni = 40, 40, 60
    rng = random.Random(31415)
    lists = {(u, v): rng.sample(range(uni), deg) for u in range(side) for v in range(side, 2 * side)}
    # Sample at p = 1.2 / 40 = 0.03
    sample = [(u, v, c) for (u, v), lst in lists.items() for c in lst if rng.random() < 0.03]
    members, _ = bipartite_factors(sample)
    rem = assignments_on_short_cycles(len(sample), members, 6)
    kept_s = [a for i, a in enumerate(sample) if i not in rem]
    assert len(kept_s) > 0
    # Run three illustrative rounds on the rebuilt factors.
    m2, c2_set = bipartite_factors(kept_s)
    inc2 = incidences(len(kept_s), m2)
    mu, target = 0.10, 0.10 * 0.65 / 3
    keep_p = forward_probabilities(m2, c2_set, inc2, 3, mu, target)[0]
    raw = [int(draw / mu) + 1 if (draw := rng.random()) < 3 * mu else 0 for _ in kept_s]
    kept_f = [bool(t) and rng.random() < keep_p[x, t] for x, t in enumerate(raw)]
    sel, _, _ = play_rounds(m2, c2_set, inc2, raw, kept_f, 3)
    chosen = [kept_s[x] for x in sel]
    assert len(chosen) > 0
    assert all(c in lists[u, v] for u, v, c in chosen)
    audit_bipartite_output(chosen)
    # A two-color graph of maximum degree two is acyclic iff every
    # nonempty component has a vertex of degree one.
    by_color = defaultdict(list)
    for u, v, c in chosen:
        by_color[c].append((u, v))
    color_pairs = 0
    for a, b in combinations(sorted(by_color), 2):
        adjacency = defaultdict(list)
        for u, v in by_color[a] + by_color[b]:
            adjacency[u].append(v)
            adjacency[v].append(u)
        remaining = set(adjacency)
        while remaining:
            stack = [remaining.pop()]
            has_end = False
            while stack:
                v = stack.pop()
                assert len(adjacency[v]) <= 2
                has_end |= len(adjacency[v]) == 1
                for u in adjacency[v]:
                    if u in remaining:
                        remaining.remove(u)
                        stack.append(u)
            assert has_end
        color_pairs += 1
    return {"lambda_regimes": 6, "minimal_configuration_pin_sets": pin_tests,
            "K40_list_trial": {"sampled": len(sample), "retained": len(kept_s),
                               "selected": len(chosen), "acyclic_color_pairs": color_pairs}}


def packing_law(partite):
    """Uniform law on four-block Pasch-free packings; mixed events of order two."""
    blocks = list(product(range(3), range(3, 6), range(6, 9))) if partite else list(combinations(range(7), 3))
    resources = sorted({pair for block in blocks for pair in combinations(block, 2)})
    index = {pair: i for i, pair in enumerate(resources)}
    used = [sum(1 << index[pair] for pair in combinations(block, 2)) for block in blocks]
    points = [sum(1 << v for v in block) for block in blocks]
    members = [0] * len(blocks)
    covered = [0] * len(resources)
    accepted = rejected = 0
    for chosen in combinations(range(len(blocks)), 4):
        joint = ground = 0
        for i in chosen:
            if joint & used[i]:
                break
            joint |= used[i]
            ground |= points[i]
        else:
            # Two or three compatible triples span at least five or
            # six points respectively. Four must span at least seven.
            if bin(ground).count("1") < 7:
                rejected += 1
                continue
            bit = 1 << accepted
            accepted += 1
            for i in chosen:
                members[i] |= bit
                for pair in combinations(blocks[i], 2):
                    covered[index[pair]] |= bit
    assert accepted and rejected
    universe = (1 << accepted) - 1
    eta = Fraction(7, 8)
    D = 3 if partite else 5
    pin = Fraction(31, 32 * D)
    literals = [(m, pin) for m in members] + [(universe ^ m, eta) for m in covered]
    tests = 0
    for order in range(3):
        for terms in combinations(literals, order):
            event, budget = universe, Fraction(1)
            for mask, base in terms:
                event &= mask
                budget *= base
            assert bin(event).count("1") * budget.denominator <= accepted * budget.numerator
            tests += 1
    return {"packings": accepted, "pasches_excluded": rejected, "joint_events": tests,
            "covered_resources": 12, "resources": len(resources), "degree": D}


def design_scale_checks():
    cases = []
    for n, q, r in ((12, 3, 2), (14, 5, 2), (20, 8, 2), (15, 6, 3)):
        for partite in (False, True):
            N = math.comb(q, r)*n**r if partite else math.comb(n, r)
            D = n**(q-r) if partite else math.comb(n-r, q-r)
            count = (N+D-1)//D
            small, extra = divmod(N, count)
            assert small*count + extra == N
            assert small + bool(extra) <= D
            if N >= D//2:
                assert small >= D//2
            else:
                assert count == 1
            cases.append({"n": n, "q": q, "r": r, "partite": partite,
                          "blocks": count, "below_half_degree": N < D//2})
    assert any(case["below_half_degree"] for case in cases)
    return cases


def partial_lists_and_designs():
    results = partial_list_checks()
    results["block_partitions"] = design_scale_checks()
    results["finite_packing_laws"] = {"complete": packing_law(False), "partite": packing_law(True)}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default=str(Path(__file__).with_name("verification_summary.json")),
                        help="JSON destination; '-' writes to standard output")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Assertions must be enabled. Run without -O and PYTHONOPTIMIZE.")
    checks = {
        "meta_parameters": meta_parameter_checks,
        "individual_legality": legality_checks,
        "exact_distance2_blank_tree": exact_distance2_blank_tree_checks,
        "exact_list_selection_tree": exact_tree_checks,
        "tree_supports_with_YH": tree_support_with_YH_checks,
        "branch_supports_list": tree_support_checks,
        "virtual_inspection": virtual_inspection,
        "fresh_attachments": fresh_extension_checks,
        "list_parameters": parameter_table,
        "pin_geometry": geometry_checks,
        "alternative_routes": alternative_routes,
        "two_blank_uniqueness": two_hole_checks,
        "cycle_charges": many_hole_checks,
        "full_deletion": deletion_example,
        "total_coloring": total_coloring_checks,
        "berge_hypergraphs": berge_hypergraph_checks,
        "partial_lists_and_designs": partial_lists_and_designs,
        "correspondence_barriers": correspondence_checks,
        "variable_list_samples": bipartite_trials,
    }
    results = {name: check() for name, check in checks.items()}
    report = {"status": "passed", "check_groups": len(results), "checks": results}
    payload = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.output == "-":
        sys.stdout.write(payload)
    else:
        Path(args.output).write_bytes(payload.encode("utf-8"))
        print("All {} check groups passed. Wrote {}.".format(len(results), Path(args.output).name))


if __name__ == "__main__":
    main()
