import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR.Stage2
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries

/-!
# `lem_right_composite_closed_core`, part: the two boundaries of the right closed core

The junction ends of the right closed core (the mirror of `…LeftComposite….StraighteningCore.Closed.Boundaries`): at the start, the
generated side's opening of the hand frame at the unit slot (`rcrStartGen`: `conn'`, the frame conversion, `pentRFrameAOpen 𝟙`)
followed by the removal of the unit slot `Zs = 𝟙 X` is `conn'` followed by the re-nesting of `C*_2`'s top pair `topSinkUnnest⁻¹`
(`rcr_start_boundary`, P-CS'), landing on the slot-free start word `S₀' = rcrS0` (`pentRnAWord0 (𝟙 X)` without the unit slot:
`Ey, bp, Eb, Ca, N, Cc, Ed, E8, P, C2, M, b, E6`); on the right the slot is bare in the frame `𝔚'_A`, so no unit law of an assembly
is needed (the mirror of `lcr_slotAssemble_id` is absent). At the end, the hand side's reading `Y5' ≅ A6'` (`pentREshT`) followed by
the generated side's last cell read backwards (`gamma2SlotROpen d.TStar`) is the box splits with the carried `T'` read as `T*_A`
(`rcrEshSplit`) followed by the two open-pair insertions: `T*_A` AFTER the slot `Y_{T*}` (`rcrInsertOpenTStar`, the `ρ_`-form of
`pentREshT`) and `T_A` after `Y_N` (`rcrInsertOpenT`), ending on `gamma2SlotRS2Word0 d.TStar` (`rcr_end_boundary`, P-CE'). The
designer's mirrored emitter reads these two statements as the junction ends of the two normalizations (RIGHT_HAND.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Plain
variable {B : Type u} [Bicategory.{w, v} B]

/-- The interchange law three whiskers deep (`lcr_exchange_deep` under one more prefix `g`): a cell `θ` on the segment after `n`
and a cell `η` on the factor before `n` pass each other (used for the `T`-insertion past the `T*`-opening at the right end boundary,
where the opened `T*` sits one factor deeper than on the left, after the slot). -/
@[reassoc]
theorem rcr_exchange_deep3 {a b c c' e e' z : B} (g : a ⟶ b) (p : b ⟶ c) (q : c ⟶ c') {f f' : c' ⟶ e} (η : f ⟶ f') (n : e ⟶ e')
    {h h' : e' ⟶ z} (θ : h ⟶ h') :
    g ◁ (p ◁ (q ◁ (f ◁ (n ◁ θ)))) ≫ g ◁ (p ◁ (q ◁ (η ▷ (n ≫ h')))) =
      g ◁ (p ◁ (q ◁ (η ▷ (n ≫ h)))) ≫ g ◁ (p ◁ (q ◁ (f' ◁ (n ◁ θ)))) := by
  rw [← whiskerLeft_comp, lcr_exchange_deep, whiskerLeft_comp]

end Plain

end Cattrace.MonoidalBicategory

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-! ### Start -/

/-- `W'_+` before its last factor `a•`: the prefix of the generated frame `𝔚'_A` before the sink block `(U_X ⊗ C*_2) ⊙ R_X` (the
events `Ey, bp, Eb, Ca, N, Cc, Ed, E8, P`). -/
abbrev rcrWplusPre : unitObj B ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  d.evDual ≫ (braid d.dual A) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))

/-- The slot-free start word `S₀'` of the right generated side (`pentRnAWord0 (𝟙 X)` without the unit slot): events
`Ey, bp, Eb, Ca, N, Cc, Ed, E8, P, C2, M, b, E6`. -/
abbrev rcrS0 : unitObj B ⟶ unitObj B :=
  d.evDual ≫ (braid d.dual A) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev

/-- The generated side's opening of the hand frame at the unit slot: `conn'`, the frame conversion, `pentRFrameAOpen 𝟙`. -/
noncomputable def rcrStartGen : openFrameR d M N P (𝟙 (A ⊗ d.dual)) ⟶ pentRnAWord0 d M N P (𝟙 (A ⊗ d.dual)) :=
  ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
      (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
    (eqToIso (pentRFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫ (pentRFrameAOpen d M N P (𝟙 (A ⊗ d.dual))).hom

/-- (P-CS') **start boundary**: the generated opening followed by the removal of the unit slot `Zs = 𝟙 X` (`λ_`) is `conn'` followed by
the re-nesting of `C*_2`'s top pair (`topSinkUnnest⁻¹`: `U_A ⊗ ((U_{A*} ⊗ C*_2) ⊙ R_{A*}) ≅ a• ⊙ (U_X ⊗ C*_2) ⊙ R_X`); the slot is bare on
the right, so the unit removal passes the frame conversion by the interchange law alone. -/
theorem rcr_start_boundary :
    rcrStartGen d M N P ≫
        (d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁
          ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁
          ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁
          ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁
          ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁
          ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ◁
          (λ_ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)).hom)))))))))) =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) := by
  simp only [rcrStartGen, pentRFrameAOpen, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Iso.refl_hom, bicategoricalComp, Category.assoc, Iso.inv_hom_id_assoc]
  generalize (connR d M N P).hom = c
  generalize (topSinkUnnest A d.dual d.coevDual).inv = t
  bicategory

/-! ### End -/

/-- The esh word split into its boxes with the carried `T'` read as `T*_A`: `eqToIso esh_obj`, the three `tensorLeftComp⁻¹` and
`pentRTStar` of `pentREshT`. -/
noncomputable def rcrEshSplit :
    d.esh.obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M) ≅
      d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev :=
  eqToIso (d.esh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerRightIso
      ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm ≪≫
        whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (tensorLeftComp d.dual d.upperShadowDatum.T N).symm) (𝟙 d.dual ⊗ₘ M))
      d.ev) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerRightIso
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d)))
      ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ≪⊗≫
    Iso.refl _

/-- The insertion of `T*_A` AFTER the slot `Y_{T*}` as the OPEN pair `(E*_b, C*_a)` in the `U ⊗ −` frame: `pentREshT`'s
`ρ_⁻¹ ; Y_{T*} ◁ twistTStarRemove⁻¹` followed by `gamma2SlotROpen`'s splitting of the inserted `Y_{T*}` (`tlComp₁₂`). -/
noncomputable def rcrInsertOpenTStar :
    d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev ⟶
      d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫
        (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
        (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev :=
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ (((ρ_ (𝟙 d.dual ⊗ₘ d.TStar)).inv ≫ (𝟙 d.dual ⊗ₘ d.TStar) ◁ (twistTStarRemove d).inv) ▷
    ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ :
      d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).hom ▷
    ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)))) ⊗≫
  𝟙 _

/-- The insertion of `T_A` after `Y_N` as the OPEN pair `(C_c, E_d)`: `pentREshT`'s `twistTRemove⁻¹` followed by `gamma2SlotROpen`'s
splitting of `Y_T`. -/
noncomputable def rcrInsertOpenT :
    d.evDual ≫ (𝟙 d.dual ⊗ₘ P) ≫ (𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ≫
        (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
        (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev ⟶
      gamma2SlotRS2Word0 d M N P d.TStar :=
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁
    ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
      (((λ_ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)).inv ≫ (twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))))))) ⊗≫
  d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual))) ◁
    ((𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
      ((tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm :
          d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))).hom ▷
        ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))))))) ⊗≫
  𝟙 _

/-- (P-CE') **end boundary**: the hand side's reading `Y5' ≅ A6'` followed by `gamma2SlotROpen` (the generated side's last cell, read
backwards) is the box splits (with `T'` read as `T*_A`) followed by the two open-pair insertions, `T*_A` after the slot `Y_{T*}` then
`T_A` after `Y_N` — the `T`-insertion and the `T*`-opening are on disjoint segments (the interchange law three whiskers deep). -/
theorem rcr_end_boundary :
    (pentREshT d M N P).hom ≫ (gamma2SlotROpen d M N P d.TStar).hom =
      (rcrEshSplit d M N P).hom ≫ rcrInsertOpenTStar d M N P ≫ rcrInsertOpenT d M N P := by
  simp only [pentREshT, gamma2SlotROpen, rcrEshSplit, rcrInsertOpenTStar, rcrInsertOpenT, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, bicategoricalComp, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    whiskerLeft_id, id_whiskerRight, Category.id_comp]
  generalize (eqToIso (d.esh_obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M))).hom = e0
  generalize (tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv = s1
  generalize (tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv = s2
  generalize (tensorLeftComp d.dual d.upperShadowDatum.T N).inv = s3
  generalize (twistTStarRemove d).inv = r1
  generalize (twistTRemove d).inv = r2
  generalize (tlComp₁₂ d.dual (α_ _ _ _ ≪≫ α_ _ _ _ :
    d.TStar ≅ (runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)) ≫ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).hom = o1
  generalize (tlComp₁₂ d.dual (whiskerLeftIso (lunitInv A) (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm :
    d.T ≅ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ ((𝟙 A ⊗ₘ d.ev) ≫ runit A))).hom = o2
  rw [rcr_exchange_deep3_assoc]
  bicategory

end TwoDualizableData
end Cattrace
