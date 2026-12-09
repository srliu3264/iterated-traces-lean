import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen

/-! # The zsopen core for a general second strand, I: the unnest cells and the unnesting identity

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (imports the part `ZsOpen`). The zsopen development
(`ZsOpen` §UnnestT, `ZsOpenRenest`, `ZsOpenCore`) for the pair `(A, Y)` with an arbitrary second strand `Y` in place of
`A* = d.dual`: the slot `Zs_Y = T*_A ⊗ U_Y` on the pair `(A, Y)`, opened by `upperTriangleOpen d Y` into the canonical
events `E*_8` (the source `d.evDual` after `A`, rest `Y ⊗ R`) and `C*_7` (the sink `d.coevDual` on `(A, A*)` in front),
passing the crossing `⟦(A Y) ▷ z⟧`, rest `T`. The letter strand `A*` of the events stays `d.dual`; every statement and
proof is the one of the pair `(A, A*)` with the pair strand renamed (`/tmp/g3/yify.py`). Needed for the side-B enclosed
slide (G4's step 28), where the opened letters are carried before the sink `E_6` and act on the pair `(A, A* ⊗ (A ⊗ A*))`.
This part: the cells `slotSrcEventUnnestY`, `slotSinkEventUnnestY`, `slotEventsUnnestY` (the pair-`(A, Y)` forms of
`slotSrcEventUnnestL`, `slotSinkEventUnnestL`, `slotEventsUnnest`), and `zsOpen_unnest_baseY`, `zsOpen_unnest_underY`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

noncomputable section

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

section Cells

/-! The left twin: `E*_8` source on the upper strand, `C*_7` sink at the top (`slotEventsUnnestY`). -/

/-- The source half of the left unnesting: `E*_8` opened at the pair level (under `A`, with the rest `A*`), tensored with
`U_R` after `a•`, followed by the chain `Φ`, is the canonical source event `E*_8` at depth 1 with the rest `A* ⊗ R` (the
naturality of `a•` at `(U, E*, U)`, the counit of `a`, `tensorLeftComp₃`, `srcRegroup d.evDual A* R`). -/
def slotSrcEventUnnestY (d : TwoDualizableData A) (Y R : B) :
    assocInv A Y R ≫
        ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 R) ≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R))) ≅
      𝟙 A ⊗ₘ (lunitInv (Y ⊗ R) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ R)) ≫ assoc d.dual A (Y ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 R)).symm
      (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R))) ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocCounit A (d.dual ⊗ (A ⊗ Y)) R)
        ((𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R)))) ≪⊗≫
    (tensorLeftComp₃ A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 R)
      (assoc d.dual (A ⊗ Y) R) (𝟙 d.dual ⊗ₘ assoc A Y R) ≪≫
      tlWhisk A (srcRegroup d.evDual Y R).symm)

/-- The sink half of the left unnesting: `C*_7` opened at the pair level (on `(A, A*)` at the top, with the rest `A ⊗ A*`),
tensored with `U_R` and followed by `a`, is the chain `Φ` followed by the canonical sink event `C*_7` at the top with the
rest `A ⊗ (A* ⊗ R)` (the units of `a`, `sinkRegroup d.coevDual (A ⊗ A*) R` backwards, `sinkBottomPast` at `a`). -/
def slotSinkEventUnnestY (d : TwoDualizableData A) (Y R : B) :
    ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 R) ≫
        assoc A Y R ≅
      (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R) ≫
          (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y R))) ≫
        (assocInv A d.dual (A ⊗ (Y ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ R))) ≫ lunit (A ⊗ (Y ⊗ R))) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (assocUnit A (d.dual ⊗ (A ⊗ Y)) R)
      (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 R) ≫
        assoc A Y R) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ Y)) R)
      (whiskerRightIso (whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) R))
        (assocInv A (d.dual ⊗ (A ⊗ Y)) R ≫
          ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 R) ≫
          assoc A Y R)) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R))
      (whiskerRightIso (sinkRegroup d.coevDual (A ⊗ Y) R).symm (assoc A Y R)) ≪⊗≫
    whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ Y)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) R))
      (sinkBottomPast d.coevDual (assoc A Y R)).symm ≪⊗≫ Iso.refl _

/-- **The unnesting of the opened closed slot at depth** (the left twin of `slotEventsUnnestR`): the slot `E*_8 ⊙ C*_7`
(the target of `upperTriangleOpen d d.dual`) in canonical slot form with the rest `R` is the canonical source event `E*_8`
at depth 1 (under `A`, with the rest `A* ⊗ R`) followed by the canonical sink event `C*_7` on `(A, A*)` at the top with the
rest `A ⊗ (A* ⊗ R)` (the tensorator splitting the slot, the two halves `slotSinkEventUnnestY`, `slotSrcEventUnnestY`). So
`slotIso (d.upperTriangleOpen Y) R ≪≫ slotEventsUnnestY d Y R` is the left's `tailOpen` of a bare slot `Zs` at `Z₁`. -/
def slotEventsUnnestY (d : TwoDualizableData A) (Y R : B) :
    assocInv A Y R ≫
        (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫
          (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 R) ≫
        assoc A Y R ≅
      (𝟙 A ⊗ₘ (lunitInv (Y ⊗ R) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ R)) ≫ assoc d.dual A (Y ⊗ R))) ≫
        (assocInv A d.dual (A ⊗ (Y ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ R))) ≫ lunit (A ⊗ (Y ⊗ R))) :=
  whiskerLeftIso (assocInv A Y R) (whiskerRightIso (tensorRightComp _ _ R).symm (assoc A Y R)) ≪⊗≫
    whiskerLeftIso (assocInv A Y R ≫
        ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 R))
      (slotSinkEventUnnestY d Y R) ≪⊗≫
    whiskerRightIso (slotSrcEventUnnestY d Y R)
      (assocInv A d.dual (A ⊗ (Y ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ R))) ≫ lunit (A ⊗ (Y ⊗ R))) ≪⊗≫
    Iso.refl _

end Cells

section UnnestT


set_option maxHeartbeats 1000000 in
/-- **The unnesting identity at the rest `T`** (the content of `zsOpen_unnest_underY` before `U_z ⊗ −`): the last letters of
the two bricks are the fuse of the two contents, the insertion `a ⊙ a•` and the unnesting `slotEventsUnnestY` at `T`. The
sink letter is the sink half of the unnesting with the re-nesting merged (`sinkNestCounitF_inv_eq`, the tensorator), the
source letter is the source half conjugated by the unit of `a` (`assocNat_hom_eq`); the fuse cancels after an
interchange with the unit, the tensorator passes the two `a•`-letters by one more. -/
theorem zsOpen_unnest_baseY (d : TwoDualizableData A) (Y T : B) :
    𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ Y) T (assoc A Y T)).hom ⊗≫
        (srcAcrossZ7Core d.evDual A Y T).hom ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) =
      𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ⊗≫
        ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom) ⊗≫
        assoc A Y T ◁ (d.slotEventsUnnestY Y T).hom ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
  have hR : 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ⊗≫
        ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom) ⊗≫
        assoc A Y T ◁ (d.slotEventsUnnestY Y T).hom ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) =
      𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        (assocUnit A Y T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        ((assoc A Y T) ◁ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ ((𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
    simp only [slotEventsUnnestY, slotSinkEventUnnestY, slotSrcEventUnnestY, tensorLeftComp₃, tlWhisk,
      bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    calc _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ⊗≫ ((assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (assoc A Y T ≫ assocInv A Y T) ◁ ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).inv ▷ assoc A Y T))) ⊗≫
        (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        (assoc A Y T) ◁ ((((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom) ▷ ((𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y T))) ≫ ((𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ≫ 𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ Y)) ⊗ T))) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
          bicategory
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ⊗≫ ((assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (assoc A Y T ≫ assocInv A Y T) ◁ ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).inv ▷ assoc A Y T))) ⊗≫
        (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        (assoc A Y T) ◁ ((((assocInv A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ Y)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
          rw [← whisker_exchange ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom) (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom]
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ⊗≫ (𝟙 ((A ⊗ Y) ⊗ T) ◁ ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).inv ▷ assoc A Y T) ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T))) ⊗≫
        (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        (assoc A Y T) ◁ ((((assocInv A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ Y)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
          rw [← whisker_exchange (assocUnit A Y T).hom ((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).inv ▷ assoc A Y T)]
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((((tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).inv ▷ assoc A Y T) ≫ (λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T)).inv) ⊗≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T)) ⊗≫
        (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        (assoc A Y T) ◁ ((((assocInv A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ Y)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
          bicategory
      _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        (assocUnit A Y T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A Y T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        (assoc A Y T) ◁ ((((assocInv A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ assoc A (d.dual ⊗ (A ⊗ Y)) T) ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom ≫ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (α_ _ _ _).hom ≫ (𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ (assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom) ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
          rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
          bicategory
      _ = _ := by
          bicategory
  rw [hR]
  simp only [sinkAcrossZ7Core, srcAcrossZ7Core, tlComp₂₁, tlWhisk, srcAt, srcNest, sinkNestF, sinkNestInvF, sinkAtF,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [sinkNestCounitF_inv_eq, assocNat_hom_eq]
  calc _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        (𝟙 ((A ⊗ Y) ⊗ T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ≫ (assocUnit A Y T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) ⊗≫
        ((assoc A Y T) ◁ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ ((𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        bicategory
    _ = 𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((assocUnit A Y T).hom ▷ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ≫ (assoc A Y T ≫ assocInv A Y T) ◁ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))))) ⊗≫
        ((assoc A Y T) ◁ ((assocInvNat (𝟙 A) (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) (𝟙 T)).inv ▷ (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ ((𝟙 A ⊗ₘ ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T)) ◁ ((assocCounit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorLeftComp A ((lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y) ⊗ₘ 𝟙 T) (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        ((assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (srcRegroup d.evDual Y T).inv)) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        rw [whisker_exchange (assocUnit A Y T).hom (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (𝟙 (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        (assocUnit A (d.dual ⊗ (A ⊗ Y)) T).hom ▷ (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ⊗≫
        assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ ((whiskerLeftEquivUnit A (assocUnit d.dual (A ⊗ Y) T)).hom ▷ (assocInv A (d.dual ⊗ (A ⊗ Y)) T ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T)) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ ((sinkRegroup d.coevDual (A ⊗ Y) T).inv ▷ assoc A Y T) ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ Y) T)) ◁ (sinkBottomPast d.coevDual (assoc A Y T)).inv ⊗≫
        (assoc A (d.dual ⊗ (A ⊗ Y)) T ◁ (tensorLeftComp A (assoc d.dual (A ⊗ Y) T) (𝟙 d.dual ⊗ₘ assoc A Y T)).hom) ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))))]
    _ = _ := by
        bicategory

set_option maxHeartbeats 1000000 in
/-- **The unnesting identity at the rest `T` under `U_z ⊗ −`**: the last letters of the two bricks (`sinkAcrossZ7F`,
`srcAcrossZ7F`) are the fuse of the two contents under `U_z ⊗ −`, the insertion `a ⊙ a•` of the slot block
(`slotOverT`'s unit cell), the regrouping and the unnesting `slotEventsUnnestY` at `T`. -/
theorem zsOpen_unnest_underY (d : TwoDualizableData A) (Y z T : B) :
    𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫ (𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ◁ (sinkAcrossZ7F d.coevDual (A ⊗ Y) z T (assoc A Y T)).hom ⊗≫
        (srcAcrossZ7F d.evDual A Y z T).hom ▷ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ⊗≫ 𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) =
      𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)).hom ▷ (𝟙 z ⊗ₘ assoc A Y T) ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom) ▷ (𝟙 z ⊗ₘ assoc A Y T) ⊗≫
        (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) (assoc A Y T)).hom ⊗≫
        (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫
          (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫
          (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom)) ⊗≫
        (tensorLeftComp z (assoc A Y T) (assocInv A Y T ≫ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ⊗≫
        (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (d.slotEventsUnnestY Y T).hom) ⊗≫
        (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorLeftComp z (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))).inv ⊗≫ 𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
  rw [sinkAcrossZ7F_eq_tlComp₂₂, srcAcrossZ7F_eq_tlComp₂₂]
  have hX : (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ Y) T (assoc A Y T)).hom ≫ (α_ _ _ _).inv ≫ (srcAcrossZ7Core d.evDual A Y T).hom ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ≫ (α_ _ _ _).hom) = ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ≫ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom) ≫ assoc A Y T ◁ (d.slotEventsUnnestY Y T).hom) := by
    have h := zsOpen_unnest_baseY d Y T
    calc _ = (α_ _ _ _).inv ≫ (𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ Y) T (assoc A Y T)).hom ⊗≫
        (srcAcrossZ7Core d.evDual A Y T).hom ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) := by
          bicategory
      _ = (α_ _ _ _).inv ≫ (𝟙 ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ≫ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ assoc A Y T) ⊗≫
        (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ⊗≫
        ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom) ⊗≫
        assoc A Y T ◁ (d.slotEventsUnnestY Y T).hom ⊗≫
        𝟙 (assoc A Y T ≫ ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))) := by
          rw [h]
      _ = _ := by
          bicategory
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    sinkAtF, srcAt, srcNest]
  calc _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫
        ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ◁ ((tensorLeftComp z (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) (assoc A Y T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (sinkAcrossZ7Core d.coevDual (A ⊗ Y) T (assoc A Y T)).hom) ≫ (tensorLeftComp z ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T))))) ((assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))).inv) ≫ (α_ _ _ _).inv ≫ ((tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ((assoc A (d.dual ⊗ (A ⊗ Y)) T ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ Y) T ≫ (𝟙 d.dual ⊗ₘ assoc A Y T)))))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (srcAcrossZ7Core d.evDual A Y T).hom) ≫ (tensorLeftComp z (assoc A Y T) ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))))).inv) ▷ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))) ≫ (α_ _ _ _).hom) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        bicategory
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫
        ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) (assoc A Y T)).hom ≫ (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ((((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T) ◁ (sinkAcrossZ7Core d.coevDual (A ⊗ Y) T (assoc A Y T)).hom ≫ (α_ _ _ _).inv ≫ (srcAcrossZ7Core d.evDual A Y T).hom ▷ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))) ≫ (α_ _ _ _).hom)) ≫ (tensorLeftComp z (assoc A Y T) (((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))).inv ≫ (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ((assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        rw [tensorLeft_paste₂₂]
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫
        ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) (assoc A Y T)).hom ≫ (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ((((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ≫ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom) ≫ assoc A Y T ◁ (d.slotEventsUnnestY Y T).hom)) ≫ (tensorLeftComp z (assoc A Y T) (((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))).inv ≫ (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ((assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        rw [hX]
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫
        ((α_ _ _ _).hom ≫ (𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ◁ (tensorLeftComp z (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) (assoc A Y T)).hom ≫ (tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ((((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T) ≫ assoc A Y T))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((α_ _ _ _).inv ≫ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom ▷ assoc A Y T ≫ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom) ≫ assoc A Y T ◁ (d.slotEventsUnnestY Y T).hom)) ≫ (tensorLeftComp z (assoc A Y T) (((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T))) ≫ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T)))))).inv ≫ (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ((assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        bicategory
    _ = 𝟙 ((𝟙 z ⊗ₘ ((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ ((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T)) ≫ (𝟙 z ⊗ₘ assoc A Y T)) ⊗≫
        ((tensorLeftComp z (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ⊗ₘ 𝟙 T)) (((assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) ⊗ₘ 𝟙 T))).hom ▷ (𝟙 z ⊗ₘ assoc A Y T) ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (tensorRightComp (𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y)) T).hom) ▷ (𝟙 z ⊗ₘ assoc A Y T) ≫ (tensorLeftComp z ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T)) (assoc A Y T)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ ((λ_ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).inv ≫ (assocUnit A Y T).hom ▷ ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T) ≫ (α_ (assoc A Y T) (assocInv A Y T) ((((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T)).hom)) ≫ (tensorLeftComp z (assoc A Y T) ((assocInv A Y T ≫ (((𝟙 A ⊗ₘ (lunitInv Y ≫ (d.evDual ⊗ₘ 𝟙 Y) ≫ assoc d.dual A Y)) ≫ (assocInv A d.dual (A ⊗ Y) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ Y)) ≫ lunit (A ⊗ Y))) ⊗ₘ 𝟙 T) ≫ assoc A Y T))).inv ≫ (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ (d.slotEventsUnnestY Y T).hom) ≫ (𝟙 z ⊗ₘ assoc A Y T) ◁ (tensorLeftComp z ((𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ((assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))).inv) ⊗≫
        𝟙 ((𝟙 z ⊗ₘ assoc A Y T) ≫ (𝟙 z ⊗ₘ (𝟙 A ⊗ₘ (lunitInv (Y ⊗ T) ≫ (d.evDual ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc d.dual A (Y ⊗ T)))) ≫ (𝟙 z ⊗ₘ (assocInv A d.dual (A ⊗ (Y ⊗ T)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (Y ⊗ T))) ≫ lunit (A ⊗ (Y ⊗ T))))) := by
        rw [← tensorLeft_fuse_pass_split]
    _ = _ := by
        bicategory

end UnnestT
end TwoDualizableData

end

end Cattrace
