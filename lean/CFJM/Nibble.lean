import CFJM.Nibble.Basic
import CFJM.Nibble.DistAndLocality
import CFJM.Nibble.TreeSupports
import CFJM.Nibble.Marginal
import CFJM.Nibble.Split
import CFJM.Nibble.IntegrateAndTraj

/-!
# CFJM Synchronous Local Tree Nibble (`CFJM.Nibble`)

Exports `CFJM.Nibble.pkg : CFJM.Contracts.PruningPkg → CFJM.Contracts.NibblePkg`, establishing:
- Lemma 3.1 (`lem:law`): exact fixed-host selection marginal `τ / d` and radius-`t` incidence
  locality (`fixed_host_law`).
- Theorem 1(a) (`partA`): finite-tape local `NibbleProcess` with exact Bernoulli `K / Q` raw-mark
  marginal and Fubini disintegration, radius-`rLoc` locality in the original incidence graph,
  Lemma 3.2 (`lem:joint`) joint inclusion/vacancy estimates `(1.1)` via `Y_H` shared-resource
  splitting (conditional on `D_H` for all rounds and unconditional at the final round), and
  simultaneous coverage/vacancy trajectories `(1.2)`.
-/

namespace CFJM.Nibble

open CFJM.Contracts

/-- Complete export bundle for the Part I synchronous local nibble (Sections 3.1–3.2). -/
theorem pkg (prun : PruningPkg) : NibblePkg where
  fixed_host_law := fixed_host_law_theorem
  partA := partA_theorem prun

end CFJM.Nibble
