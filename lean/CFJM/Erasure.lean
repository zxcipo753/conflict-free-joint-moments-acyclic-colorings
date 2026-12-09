import CFJM.Erasure.HyperRegimes
import CFJM.Erasure.GraphMoments

namespace CFJM.Erasure

/-- Simultaneous erasure in the graph and uniform hypergraph regimes. -/
theorem pkg (m3 : CFJM.Contracts.MetaTheoremPkg) : CFJM.Contracts.ErasurePkg where
  graphList := erasure_graphList m3
  totalColoring := erasure_totalColoring m3
  bergeCommon := erasure_bergeCommon m3
  partialList := erasure_partialList m3

end CFJM.Erasure
