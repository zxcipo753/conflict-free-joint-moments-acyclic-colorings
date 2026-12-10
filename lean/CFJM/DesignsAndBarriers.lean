import CFJM.Contracts
import CFJM.DesignsAndBarriers.Designs
import CFJM.DesignsAndBarriers.LogConf
import CFJM.DesignsAndBarriers.PropCover
import CFJM.DesignsAndBarriers.PropStar
import CFJM.DesignsAndBarriers.PropTree

/-!
# CFJM High-Girth Designs, Logarithmic Configurations, and DP Barriers (`CFJM.DesignsAndBarriers`)

Exports `CFJM.DesignsAndBarriers.pkg : CFJM.Contracts.MetaTheoremPkg → CFJM.Contracts.DesignsAndBarriersPkg.{u, v}`
covering Sections 8 and 10 of `conflict_free_joint_moments_acyclic_colorings.tex`:
- **Theorem 5(a) (`thm:partial`(a))**: Complete & Partite high-girth partial design laws (`theorem5a_designs`).
- **Corollary 9.1 (`cor:ext`)**: Rooted logarithmic configurations under the mixed law `(1.4)` (`corollary8_log_conf`).
- **Proposition 6 (`prop:cover`)**: Incident-pair correspondence barriers on `C₄` (`prop6_cover`).
- **Proposition 7 (`prop:star`)**: Binary-factor `D`-star collapse under short-cycle pruning (`prop7_star`).
- **Proposition 8 (`prop:tree`)**: Full-branching tree ball inside a finite high-girth `D`-regular Cayley graph (`prop8_tree`).
-/

namespace CFJM.DesignsAndBarriers

universe u v

/-- Top-level export package (`CFJM.Contracts.DesignsAndBarriersPkg.{u, v}`). -/
theorem pkg (metaPkg : CFJM.Contracts.MetaTheoremPkg) :
    CFJM.Contracts.DesignsAndBarriersPkg.{u, v} where
  theorem5a_designs := theorem5a_designs metaPkg
  corollary8_log_conf := corollary8_log_conf.{u, v}
  prop6_cover := prop6_cover
  prop7_star := prop7_star
  prop8_tree := prop8_tree

end CFJM.DesignsAndBarriers
