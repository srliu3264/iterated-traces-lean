import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.OpenF

/-! # `CompareThreeShadowsRearrangementCompatRight.FrameOpen`: the right pentagon frames' start words opened, against `pentRFComp` and `pentRPre`

STATEMENT MODULE (G3, right residue worker, 2026-10-30; two `sorry`s, `rcR_FComp_opened` and `rcR_pre_frame_opened`; prefix `rcR_`). Piece (2)
of RESIDUE_R.md (WIDENING_REQUEST.md §5.4(b), §5.5): the two `_of_bridges` squares `sideA`, `sideB` pass through the normalizations
`pentRNormA = pentRFrameAOpen ≪≫ pentRnA`, `pentRNormB = pentRFrameBOpen ≪≫ pentRnB` at `Z₀ = C*_7 ⊙ C_1 = d.coevDual ≫ d.coev`; the routes
`pentRnA`, `pentRnB` are conjugated into the opened encoding from their START words `pentRnAWord0 Z₀`, `pentRnBWord0 Z₀`, whose slots this
module opens — and the opened start words are words the library already has: `pentRnBWord0 Z₀` with its F-form slot (depth 0, third factor)
opened by `slotSinkSrc` IS `pentRB3` (`B3'_left ⊙ sink C*_7 ⊙ src C_1 ⊙ B3'_right`), and `pentRnAWord0 Z₀` with its bare slot (depth 0,
eleventh factor) re-associated IS `pentRPreWord2` (the word after `pentRPre`'s two sink moves). The two theorems are the non-route halves of
`sideB` and `sideA`: `F-comp` is the frame opening followed by the slot opening (the same cells: `tensorRightComp⁻¹` and the unit of `L`), and
`pentRPre`'s `topSinkUnnest` tail cancels against `pentRFrameAOpen`'s re-nesting, leaving `pentRA4Open` and the two sink moves.

## Proofs (natural language)
* `rcR_FComp_opened`. `pentRFComp = B3'_left ◁ (pentRSlotOpen ▷ B3'_right) ≪⊗≫ refl` with `pentRSlotOpen = a• ◁ (tensorRightComp⁻¹ ▷ a) ≪⊗≫
  a• ◁ ((C*_7 ⊗ U) ◁ (lunitUnitIso ▷ …)) ≪⊗≫ refl`; `pentRFrameBOpen Z₀ = eqToIso rfl ≪⊗≫ refl` (associators of `⊙` only) and
  `rcR_openPentB0 = C_c ◁ E*_8 ◁ (slotSinkSrc d.coevDual d.coev R ▷ B3'_right ≪≫ α_)` with `slotSinkSrc = a• ◁ (tensorRightComp⁻¹ ▷ a) ≪⊗≫ (the
  unit `lunitUnitIso' R` of `L_R` inserted between `C*_7 ⊗ U` and `C_1 ⊗ U`)`. Both sides are the same two structural cells (`tensorRightComp
  d.coevDual d.coev R` inverted, the unit `𝟙 ≅ lunit R ≫ lunitInv R` of the adjoint equivalence `L_R`; `lunitUnitIso` and `lunitUnitIso'` are
  the same 2-cell or inverse mates, `UnitorsAgree`) whiskered into the same word, between re-associations of `⊙`: `ext`, unfold `≪⊗≫`
  (`bicategoricalIsoComp`, `BicategoricalCoherence`), `whisker_exchange` once if the two cells are composed in the other order, then `bicategory`.
* `rcR_pre_frame_opened`. `pentRPre = (pentRA4Open ≪≫ pentRPreStep1 ≪≫ pentRPreStep2 ≪≫ pre₉ ◁ (topSinkUnnest A A* C*_2 ▷ tail) ≪⊗≫ refl).hom`
  and `pentRFrameAOpen Z₀ = eqToIso rfl ≪⊗≫ pre₉' ◁ ((topSinkUnnest A A* C*_2)⁻¹ ▷ (Z₀ ≫ tail')) ≪⊗≫ refl`: the two `topSinkUnnest` cells sit on the
  same factor (`C*_2`'s top pair) with the same prefix `pre₉ = Ey ⊙ b' ⊙ E*_b ⊙ C*_a ⊙ N ⊙ C_c ⊙ E_d ⊙ E*_8 ⊙ P` (nine events) and cancel
  (`Iso.hom_inv_id` after the associators are moved past them by `associator_naturality`); what remains is the coherence of `⊙` between
  `pentRPreWord2` and the re-associated `pentRnAWord0 Z₀` (`rcR_openPentA0` is one `α_`): `ext`, unfold `≪⊗≫`, `bicategory`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- `openF` at the start word of `pentRnB`: the F-form slot `Z₀ = C*_7 ⊙ C_1` at depth 0 (the third factor of `pentRnBWord0`) opened by
`slotSinkSrc`, then the associator to the right-nested word — which is `pentRB3` (`B3'_left ⊙ sink C*_7 ⊙ src C_1 ⊙ B3'_right`). -/
def rcR_openPentB0 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnBWord0 d M N P (d.coevDual ≫ d.coev) ≅ pentRB3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (slotSinkSrc d.coevDual d.coev _) _ ≪≫ α_ _ _ _))

/-- **`F-comp` is the frame opening followed by the slot opening**: `pentRFComp : 𝔚'_B(Z₀) ≅ B3'` equals `pentRFrameBOpen Z₀` (the frame as
the start word of `pentRnB`) followed by `rcR_openPentB0` (its slot opened into `C*_7`, `C_1`) — the same cells `tensorRightComp⁻¹`,
`lunitUnitIso` in the same place (the module docstring). -/
theorem rcR_FComp_opened (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentRFComp d M N P).hom =
      (pentRFrameBOpen d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openPentB0 d M N P).hom := by
  -- the slot cells of `pentRSlotOpen` are `slotSinkSrc`'s (`lunitUnitIso` is `lunitUnitIso'` by definition)
  have hs : pentRSlotOpen d M N P = slotSinkSrc d.coevDual d.coev (A ⊗ d.dual) := rfl
  -- the frame opening is the re-association of `⊙` alone (`pentRFrameB_obj` is `rfl`, so its `eqToIso` is the identity)
  have hB : (pentRFrameBOpen d M N P (d.coevDual ≫ d.coev)).hom =
      (⊗𝟙 : pentRB3left d M N P ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        assoc A d.dual (A ⊗ d.dual)) ≫ pentRB3right d M N P ≅ pentRnBWord0 d M N P (d.coevDual ≫ d.coev)).hom := by
    show 𝟙 _ ≫ ((⊗𝟙 : pentRB3left d M N P ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        assoc A d.dual (A ⊗ d.dual)) ≫ pentRB3right d M N P ≅ pentRnBWord0 d M N P (d.coevDual ≫ d.coev)).hom ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  -- the same cell whiskered into the same word, between re-associations: coherence
  have key : (whiskerLeftIso (pentRB3left d M N P) (whiskerRightIso (slotSinkSrc d.coevDual d.coev (A ⊗ d.dual)) (pentRB3right d M N P)) ≪⊗≫
        Iso.refl (pentRB3 d M N P)).hom =
      (⊗𝟙 : pentRB3left d M N P ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        assoc A d.dual (A ⊗ d.dual)) ≫ pentRB3right d M N P ≅ pentRnBWord0 d M N P (d.coevDual ≫ d.coev)).hom ≫
        (rcR_openPentB0 d M N P).hom := by
    simp only [rcR_openPentB0, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.comp_id]
    bicategory
  rw [hB]
  exact (congrArg (fun e => (whiskerLeftIso (pentRB3left d M N P) (whiskerRightIso e (pentRB3right d M N P)) ≪⊗≫
    Iso.refl (pentRB3 d M N P)).hom) hs).trans key

/-- `openF` at the start word of `pentRnA`: the bare slot `Z₀ = C*_7 ⊙ C_1` at depth 0 (the eleventh factor of `pentRnAWord0`) re-associated into
the two events `sink0 C*_7`, `src0 C_1` of the right-nested word — which is `pentRPreWord2` (WIDENING_REQUEST.md §10: an associator, not an equality). -/
def rcR_openPentA0 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentRnAWord0 d M N P (d.coevDual ≫ d.coev) ≅ pentRPreWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ (α_ d.coevDual d.coev _))))))))))

/-- **`pre'` into the opened start word of `pentRnA` is `A4'` opened and the two sink moves**: `pentRPre`'s tail `topSinkUnnest` (the node's
`u'`) cancels against `pentRFrameAOpen`'s re-nesting of `C*_2`'s top pair; what remains of `pentRPre ≫ pentRFrameAOpen Z₀ ≫ rcR_openPentA0`
is `pentRA4Open` (`Q₊` opened) followed by `pentRPreStep1` (`P` past `C*_7`) and `pentRPreStep2` (`C*_2` past `C*_7`) — the two necklace
moves `sinkBottomPast`, `sinkTopEmptyPast` (the module docstring; WIDENING_REQUEST.md §5.4(b)). -/
theorem rcR_pre_frame_opened (d : TwoDualizableData A) (M N P : A ⟶ A) :
    pentRPre d M N P ≫ (pentRFrameAOpen d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openPentA0 d M N P).hom =
      (pentRA4Open d M N P ≪≫ pentRPreStep1 d M N P ≪≫ pentRPreStep2 d M N P).hom := by
  -- `pentRPre` and `pentRFrameAOpen Z₀` with the frame's object written as its word (`pentRFrameA_obj` is `rfl`, so this is `rfl`):
  -- `pentRPre`'s tail is `topSinkUnnest` on `C*_2`'s factor and the frame's opening is its inverse on the same factor, between
  -- re-associations of `⊙`
  have hAll : pentRPre d M N P ≫ (pentRFrameAOpen d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcR_openPentA0 d M N P).hom =
      (pentRA4Open d M N P ≪≫ pentRPreStep1 d M N P ≪≫ pentRPreStep2 d M N P ≪≫
        (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
          (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (topSinkUnnest A d.dual d.coevDual) _))))))))) ≪⊗≫
          Iso.refl (pentRWplus d M N P ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫
            (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))).hom ≫
      (Iso.refl (pentRWplus d M N P ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫
            (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≪⊗≫
        whiskerLeftIso (d.evDual ≫ (braid d.dual A) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual)))) (whiskerRightIso (topSinkUnnest A d.dual d.coevDual).symm
          ((d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≪⊗≫ Iso.refl _).hom ≫
      (rcR_openPentA0 d M N P).hom := rfl
  refine hAll.trans ?_
  -- `topSinkUnnest` and its inverse on the same factor cancel
  have key : (pentRA4Open d M N P).hom ≫ (pentRPreStep1 d M N P).hom ≫ (pentRPreStep2 d M N P).hom ≫
      (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (_ ◁ (((topSinkUnnest A d.dual d.coevDual).hom ≫
        (topSinkUnnest A d.dual d.coevDual).inv) ▷ _)))))))))) =
      (pentRA4Open d M N P).hom ≫ (pentRPreStep1 d M N P).hom ≫ (pentRPreStep2 d M N P).hom := by
    simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  refine Eq.trans ?_ key
  -- what remains is the coherence of `⊙` between the two positions of the pair
  simp only [rcR_openPentA0, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

end

end TwoDualizableData

end Cattrace
