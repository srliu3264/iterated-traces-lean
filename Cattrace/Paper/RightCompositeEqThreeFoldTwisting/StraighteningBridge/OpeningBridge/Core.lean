import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.GlueFront

/-!
# `lem_right_composite_opening_core`, part `OpeningBridge.Core`: the core (G1, stage 3)

The core of the proof of `rightComposite_opening_bridge` (`…StraighteningBridge.OpeningBridge`): the statement `openingCoreR_eq`
(`coreL = coreR`, proved in the parts `OpeningBridge.GlueGeneric`, `GlueSteps`, `GlueFront`) on the words of the part `OpeningBridge.CoreDefs`; the bookkeeping deriving the bridge from it is the part
`OpeningBridge.BridgeOfCore`.
`connRCore` is `conn'` without its two triangle insertions (its cells s1-s14), ending at the word
`E*_y ⊙ b' ⊙ X_N ⊙ E*_8-events ⊙ (1 ⊗ (1 ⊗ X_P)) ⊙ a•`; `connR_eq` recovers `conn'` as `connRCore` followed by the insertions
(`ins15R`, `ins16R`: `T*_A` after `b'` as `(E*_b, C*_a)`, `T_A` after `N` as `(C_c, E_d)`), by the coherence of the associators of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)
/-- **The core of the right opening bridge**: the hand-built opening (`κ'`, `u'`, `conn'` s1-s14) equals the generator's (the
splitting, `T'` opened as `T*`, the two sink slides, the un-nesting). Proof (the node's step 2, on this word): the twenty cells of
`kappaMirror` and the fourteen of `connRCore` are matched region by region against the right side: (i) k1°-k3°, k8°-k13° and
s2-s6 (the sources and the blocks `N`, `P` merged and unmerged, the naturality of `R•`, the interchange of `N` with `E*_8`) cancel
to the splitting `ι'₁` and the interchange `sinkBottomPast⁻¹` of `P` with `C*_7` (k10°); (ii) the braid cells k14° (`braidNat` at the
composite `a• ⊙ (C*_7 ⊗ U) ⊙ L`), s1 (the hexagon splitting `b_{A*,A⊗(A*⊗A)}`), s7-s10 and s14's inner cells (`braidNat` at `E*_8`, at
`P`, `braidUnitInvZeta`) cancel against the single `b'` of `W'_+`, which no block passes on the right side (the hexagon modification
and the pseudonaturality of `b` at a composite); (iii) k4°-k7°, k15°-k20° (Stay's `ρ` for `R•`, the pentagonator, `k16°`, Stay's `λ`,
the naturality of `L`, the tensorator `k19°`, `υ_I`) against s11-s13 and `u'` cancel to `sinkTopEmptyPast⁻¹` and `topSinkUnnest`
(Stay's `ρ` for `R`, the naturality of `a•`, the unit constraint); (iv) the opening of `T'` by k1°'s `tensorLeftComp` splits and the
cells moving `E*_8` to the front and `C*_7` to the end is `openTp` (`T' ≅ T*` by `pentRTStar`, `upperTriangleOpen`) after the
cancellations. In Lean: both sides to one `⊗≫` normal form in parts under the heartbeat budget, `congrArg` rewrites by the
naturality squares named above. -/
theorem openingCoreR_eq : coreL d N P = coreR d N P :=
  openingCoreR_eq_glue d N P

end TwoDualizableData

end Cattrace
