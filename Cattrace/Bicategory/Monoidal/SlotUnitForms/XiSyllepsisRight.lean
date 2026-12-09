import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# The syllepsis of a strand against a bundle, split by the hexagons (L1b), and the critical pair `nuBlock12`

The mirror of `SlotUnitForms.Syllepsis` (L1a): the sylleptic axiom (2) of `Cattrace.SyllepticMonoidalBicategory`
(`syllepsis_hexR`, Stay's "interaction of the syllepsis with the (1,2) braiding") de-mated. `syllepsis_tensor_right X Y Z`:
in the hexagon frame, `ν_{X,Y⊗Z}` (`bundleSyllepsisFrameR`) equals the hexagon `R_{X,Y,Z}` splitting `b_{X,Y⊗Z}`, the hexagon
`S_{Y,Z,X}` splitting `b_{Y⊗Z,X}`, and the syllepses `ν_{X,Z}`, `ν_{X,Y}` of the single strands (`strandsSyllepsisFrameR`).
The helpers are those of `Syllepsis` (`fullMate_whiskerRight_demate`, `compCounit₂_conj`, the whiskered triangle
identities), with the target composite of `S` (`hexSTgtUnit`, `hexSTgtCounit`, `hexSTgt_left_triangle`, from the triangle
identity `assocInv_left_triangle` of `a•`).

Then the same in the `rebrConj` calculus and the pair form for `hsCP_nuBlock12` (G4's hand move 14, the block syllepsis
`ν_{X,Y⊗Z}`), as `XiNormalForm` v4 does for `ν_{U⊗T,Z}` (`syllepsis_tensor_rebrConj`, the pair `hsCP_nuBlock21`).

**Sorries.** None here; through `rebr`, the `rebrConj` statements inherit the two Words coherence nodes `Cell.eval_unique`
and `threeFoldBraid_quasistrictBookkeeping`, as everything built on `rebrConj` does.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section L1b

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- The left triangle identity of `a•` as an adjoint equivalence with unit `ε⁻¹` and counit `η⁻¹` (the right triangle of
`a`, `assoc_right_triangle`, inverted). -/
theorem assocInv_left_triangle (X Y Z : B) :
    (assocCounit X Y Z).symm.hom ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).symm.hom =
      (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv := by
  have h : assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
    (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj.right_triangle_explicit
  simp only [Iso.symm_hom]
  rw [← cancel_mono ((ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv)]
  conv_rhs => simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  rw [← h]
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, Bicategory.id_whiskerRight]

/-- The unit of the target composite `hexSTgt X Y Z = (X ⊗ b_{Y,Z}) ⊙ a• ⊙ (b_{X,Z} ⊗ Y)` of the hexagon `S`, as `hexSRev`
uses it (`compUnit₂` of the whiskered units and the inverse counit of `a`). -/
abbrev hexSTgtUnit (X Y Z : B) :=
  compUnit₂ (whiskerLeftEquivUnit X (braidUnit Y Z))
    (compUnit₂ (assocCounit X Z Y).symm (whiskerRightEquivUnit (braidUnit X Z) Y))

/-- The matching counit of `hexSTgt X Y Z`. -/
abbrev hexSTgtCounit (X Y Z : B) :=
  compCounit₂ (whiskerLeftEquivCounit X (braidCounit Y Z))
    (compCounit₂ (assocUnit X Z Y).symm (whiskerRightEquivCounit (braidCounit X Z) Y))

/-- `hexSTgt X Y Z` with `hexSTgtUnit`, `hexSTgtCounit` satisfies the left triangle identity. -/
theorem hexSTgt_left_triangle (X Y Z : B) :
    (hexSTgtUnit X Y Z).hom ▷ hexSTgt X Y Z ≫ (α_ _ _ _).hom ≫ hexSTgt X Y Z ◁ (hexSTgtCounit X Y Z).hom =
      (λ_ (hexSTgt X Y Z)).hom ≫ (ρ_ (hexSTgt X Y Z)).inv :=
  compUnit₂_left_triangle _ _ _ _
    (whiskerLeftEquiv_left_triangle X (braidUnit Y Z) (braidCounit Y Z) (braid_left_triangle Y Z))
    (compUnit₂_left_triangle _ _ _ _ (assocInv_left_triangle X Z Y)
      (whiskerRightEquiv_left_triangle (braidUnit X Z) (braidCounit X Z) (braid_left_triangle X Z) Y))

/-- The syllepsis of the strand `X` against the bundle `Y ⊗ Z` in the hexagon frame: `hexRSrc X Y Z ⊙ hexSSrc Y Z X ≅ 𝟙`,
the inverse units of the two associators and `ν_{X,Y⊗Z}` in the middle. -/
def bundleSyllepsisFrameR (X Y Z : B) : hexRSrc X Y Z ≫ hexSSrc Y Z X ≅ 𝟙 ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (syllepsis X (Y ⊗ Z)) (assocUnit X Y Z).symm)

/-- The syllepses of the strand `X` against the single strands `Z`, `Y` in the hexagon frame:
`hexRTgt X Y Z ⊙ hexSTgt Y Z X ≅ 𝟙`, `U_Y ⊗ ν_{X,Z}`, the inverse unit of `a` and `ν_{X,Y} ⊗ U_Z`. -/
def strandsSyllepsisFrameR (X Y Z : B) : hexRTgt X Y Z ≫ hexSTgt Y Z X ≅ 𝟙 ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerLeftEquivCounit Y (syllepsis X Z))
      (compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (syllepsis X Y) Z))

end L1b

section L1bMain

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- **(L1b) The syllepsis of a strand against a bundle, split by the hexagons** (the sylleptic axiom (2) `syllepsis_hexR`
de-mated; the mirror of `syllepsis_tensor_left`): `ν_{X,Y⊗Z}` in the hexagon frame equals the hexagon `R_{X,Y,Z}` (splitting
`b_{X,Y⊗Z}`), the hexagon `S_{Y,Z,X}` (splitting `b_{Y⊗Z,X}`) and the syllepses `ν_{X,Z}`, `ν_{X,Y}` of the single strands. -/
theorem syllepsis_tensor_right (X Y Z : B) :
    (hexR X Y Z).hom ▷ hexSSrc Y Z X ≫ hexRTgt X Y Z ◁ (hexS Y Z X).hom ≫ (strandsSyllepsisFrameR X Y Z).hom =
      (bundleSyllepsisFrameR X Y Z).hom := by
  -- the pieces of the axiom
  set A := assoc X Y Z ◁ ((syllepsisMate X (Y ⊗ Z)).hom ▷ assoc Y Z X) with hA_def
  set V₁ := (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) with hV₁
  set V₂ := (braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom with hV₂
  set M := fullMate (compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (braidCounit (Y ⊗ Z) X) (assocUnit X Y Z).symm))
    (hexSTgtUnit Y Z X) (hexS Y Z X) with hM
  have ax : (hexR X Y Z).hom = A ≫ ((α_ _ _ _).inv ≫ M.hom ≫ (α_ _ _ _).hom) ≫ V₁ ≫ V₂ :=
    SyllepticMonoidalBicategory.syllepsis_hexR X Y Z
  -- (i) the conversions `V₁ V₂` of the single crossings pass `hexS` by the interchange law
  have hx : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSSrc Y Z X ≫ hexRTgt X Y Z ◁ (hexS Y Z X).hom =
      (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ◁ (hexS Y Z X).hom ≫
        ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSTgt Y Z X := (whisker_exchange _ _).symm
  -- (ii) the single syllepses in the frame are the counits of `hexSTgt` after the conversions
  have hV : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSTgt Y Z X ≫ (strandsSyllepsisFrameR X Y Z).hom =
      (hexSTgtCounit Y Z X).hom := by
    have inner : compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (syllepsis X Y) Z) =
        whiskerRightIso (whiskerRightIso (tensorRightIso₁₁ (syllepsisMate X Y) Z) (assoc Y X Z)) _ ≪≫
          compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (braidCounit Y X) Z) := by
      ext
      rw [whiskerRightEquivCounit_syllepsis_eq, compCounit₂_conj_right]
      simp
    simp only [strandsSyllepsisFrameR, inner, whiskerLeftEquivCounit_syllepsis_eq, Iso.trans_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    rw [compCounit₂_conj]
    simp only [hV₁, hV₂, hexSTgtCounit, whiskerRightIso_hom, Category.assoc, Bicategory.comp_whiskerRight]
    -- the conversions `V₁ V₂` (to `b`) and their inverses in the frame (back to `b^•`) cancel
    have e₁ : (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom = (tensorRightIso₁₁ (syllepsisMate X Y) Z).inv := by
      simp [tensorRightIso₁₁]
    have e₂ : (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom = (tensorLeftIso₁₁ Y (syllepsisMate X Z)).inv := by
      simp [tensorLeftIso₁₁]
    have cancel : (α_ (braidInv Y X ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braidInv Z X)).hom ≫
        (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫
        ((braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom) ≫
        (α_ (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z)).inv ≫
        (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braid X Z) ≫
        (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom) = 𝟙 _ := by
      rw [e₁, e₂]
      calc _ = (α_ _ _ _).hom ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).inv ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫ (α_ _ _ _).inv ≫
            (((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).inv ≫
              (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braid X Z)) ≫
            (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom) := by
            bicategory
        _ = (α_ _ _ _).hom ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).inv ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫ (α_ _ _ _).inv ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braidInv Z X) ≫
            (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).inv ≫
              ((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom) := by
            rw [whisker_exchange]; simp only [Category.assoc]
        _ = 𝟙 _ := by
            rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id,
              Bicategory.whiskerRight_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Bicategory.id_whiskerRight]
    calc _ = ((α_ (braidInv Y X ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braidInv Z X)).hom ≫
            (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫
            ((braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom) ≫
            (α_ (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z)).inv ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braid X Z) ≫
            (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom)) ▷
              hexSTgt Y Z X ≫
          (compCounit₂ (whiskerLeftEquivCounit Y (braidCounit Z X))
            (compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (braidCounit Y X) Z))).hom := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]
      _ = _ := by rw [cancel, Bicategory.id_whiskerRight, Category.id_comp]
  -- (iii) the bundle syllepsis in the frame is the counit of `hexSSrc` after the conversion `A`
  have hA : A ▷ hexSSrc Y Z X ≫ (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫
      (compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (braidCounit (Y ⊗ Z) X) (assocUnit X Y Z).symm)).hom =
      (bundleSyllepsisFrameR X Y Z).hom := by
    simp only [bundleSyllepsisFrameR, compCounit₂, hA_def, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [← syllepsisMate_demate X (Y ⊗ Z)]
    calc _ = (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫ (α_ _ _ _).hom ≫
          ((assoc X Y Z ◁ (syllepsisMate X (Y ⊗ Z)).hom) ▷ (assoc Y Z X ≫ hexSSrc Y Z X) ≫
            (assoc X Y Z ≫ braidInv (Y ⊗ Z) X) ◁ ((α_ _ _ _).inv ≫ (assocUnit Y Z X).inv ▷ _ ≫ (λ_ _).hom)) ≫
          (α_ _ _ _).hom ≫ assoc X Y Z ◁ ((α_ _ _ _).inv ≫ (braidCounit (Y ⊗ Z) X).hom ▷ assocInv X Y Z ≫ (λ_ _).hom) ≫
          (assocUnit X Y Z).inv := by
          bicategory
      _ = _ := by
          rw [← whisker_exchange]
          bicategory
  -- assembly
  have hP2 := fullMate_whiskerRight_demate
    (compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (braidCounit (Y ⊗ Z) X) (assocUnit X Y Z).symm))
    (hexSTgtUnit Y Z X) (hexSTgtCounit Y Z X) (hexSTgt_left_triangle Y Z X) (hexS Y Z X)
  rw [ax]
  calc _ = A ▷ hexSSrc Y Z X ≫ (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫ M.hom ▷ hexSSrc Y Z X ≫
        (((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSSrc Y Z X ≫ hexRTgt X Y Z ◁ (hexS Y Z X).hom) ≫
          (strandsSyllepsisFrameR X Y Z).hom := by
        simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = A ▷ hexSSrc Y Z X ≫ (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫ M.hom ▷ hexSSrc Y Z X ≫
        (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ◁ (hexS Y Z X).hom ≫
          (hexSTgtCounit Y Z X).hom := by
        rw [hx, Category.assoc, hV]
    _ = _ := by rw [hP2, hA]

end L1bMain

section NuRWords

variable {B : Type u} {a b : Obj B} (X Y Z : Obj B)

/-- The frame words of `R3`, `R4` of the right-slot syllepsis: the strand syllepses sit under `(b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z}`. -/
abbrev nrPre₃ : Word ((X.tensor Y).tensor Z) (Y.tensor (X.tensor Z)) := ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z))
abbrev nrPost₃ : Word (Y.tensor (X.tensor Z)) ((X.tensor Y).tensor Z) := ((Word.assocInv Y X Z).comp (Word.whiskerR (Word.braid Y X) Z))

variable (pre : Word a ((X.tensor Y).tensor Z)) (post : Word ((X.tensor Y).tensor Z) b)

/-- Stations of `syllepsis_tensor_right` read on words, in a free outer context `pre`/`post`. -/
abbrev nrW0 : Word a b := pre.comp (((wHexRSrc X Y Z).comp (wHexSSrc Y Z X)).comp post)
abbrev nrLsrc : Word a b := ((pre.comp (Word.assoc X Y Z)).comp (((Word.braid X (Y.tensor Z)).comp (Word.braid (Y.tensor Z) X)).comp ((Word.assocInv X Y Z).comp post)))
abbrev nrLtgt : Word a b := ((pre.comp (Word.assoc X Y Z)).comp ((Word.id (X.tensor (Y.tensor Z))).comp ((Word.assocInv X Y Z).comp post)))
abbrev nrR1s : Word a b := pre.comp ((wHexRSrc X Y Z).comp ((wHexSSrc Y Z X).comp post))
abbrev nrM₁ : Word a b := pre.comp ((wHexRTgt X Y Z).comp ((wHexSSrc Y Z X).comp post))
abbrev nrR2s : Word a b := (pre.comp (wHexRTgt X Y Z)).comp ((wHexSSrc Y Z X).comp post)
abbrev nrM₂ : Word a b := (pre.comp (wHexRTgt X Y Z)).comp ((wHexSTgt Y Z X).comp post)
abbrev nrR3s : Word a b := (pre.comp (nrPre₃ X Y Z)).comp ((Word.whiskerL Y ((Word.braid X Z).comp (Word.braid Z X))).comp ((nrPost₃ X Y Z).comp post))
abbrev nrM₃ : Word a b := (pre.comp (nrPre₃ X Y Z)).comp ((Word.whiskerL Y (Word.id (X.tensor Z))).comp ((nrPost₃ X Y Z).comp post))
abbrev nrR4s : Word a b := pre.comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp post)
abbrev nrR4t : Word a b := pre.comp ((Word.whiskerR (Word.id (X.tensor Y)) Z).comp post)
abbrev nrWn : Word a b := pre.comp ((Word.id ((X.tensor Y).tensor Z)).comp post)

theorem braids_nrW0L : (nrW0 X Y Z pre post).braids = (nrLsrc X Y Z pre post).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_nrW0R : (nrW0 X Y Z pre post).braids = (nrR1s X Y Z pre post).braids := by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_nrLtgt : (nrLtgt X Y Z pre post).braids = (nrWn X Y Z pre post).braids := by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]
theorem braids_nrR4t : (nrR4t X Y Z pre post).braids = (nrWn X Y Z pre post).braids := by simp only [Word.braids, Word.braidsAux, List.nil_append]

/-! The bookkeeping stretches as formal cells (generated by gen_nuR.py from the flattened words). -/

/-- Left, before `ν_{X,Y⊗Z}`: the inverse unit of `a_{Y,Z,X}`. -/
def nrCellL0 : Cell (nrW0 X Y Z pre post) (nrLsrc X Y Z pre post) := (Cell.trans (Cell.trans (Cell.compL pre (Cell.trans (Cell.compAssoc ((Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z))) post) (Cell.trans (Cell.compL ((Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))) (Cell.trans (Cell.compAssoc (Word.assocInv Y Z X) ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z)) post) (Cell.compL (Word.assocInv Y Z X) (Cell.compAssoc (Word.braid (Y.tensor Z) X) (Word.assocInv X Y Z) post)))) (Cell.trans (Cell.compAssoc (Word.assoc X Y Z) ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.compL (Word.assoc X Y Z) (Cell.compAssoc (Word.braid X (Y.tensor Z)) (Word.assoc Y Z X) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post))))))))) (Cell.compL pre (Cell.compL (Word.assoc X Y Z) (Cell.compL (Word.braid X (Y.tensor Z)) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc Y Z X) (Word.assocInv Y Z X) ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit Y Z X)) ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post))) (Cell.idComp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post))))))))) (Cell.symm (Cell.trans (Cell.compL (pre.comp (Word.assoc X Y Z)) (Cell.compAssoc (Word.braid X (Y.tensor Z)) (Word.braid (Y.tensor Z) X) ((Word.assocInv X Y Z).comp post))) (Cell.compAssoc pre (Word.assoc X Y Z) ((Word.braid X (Y.tensor Z)).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))))))
/-- Left, after `ν_{X,Y⊗Z}`: the inverse unit of `a_{X,Y,Z}`. -/
def nrCellL1 : Cell (nrLtgt X Y Z pre post) (nrWn X Y Z pre post) := (Cell.trans (Cell.trans (Cell.trans (Cell.compL (pre.comp (Word.assoc X Y Z)) (Cell.idComp ((Word.assocInv X Y Z).comp post))) (Cell.compAssoc pre (Word.assoc X Y Z) ((Word.assocInv X Y Z).comp post))) (Cell.compL pre (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc X Y Z) (Word.assocInv X Y Z) post)) (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit X Y Z)) post) (Cell.idComp post))))) (Cell.symm (Cell.compL pre (Cell.idComp post))))
/-- Right, before `R`: associators only. -/
def nrCellR0 : Cell (nrW0 X Y Z pre post) (nrR1s X Y Z pre post) := (Cell.trans (Cell.compL pre (Cell.trans (Cell.compAssoc ((Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z))) post) (Cell.trans (Cell.compL ((Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))) (Cell.trans (Cell.compAssoc (Word.assocInv Y Z X) ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z)) post) (Cell.compL (Word.assocInv Y Z X) (Cell.compAssoc (Word.braid (Y.tensor Z) X) (Word.assocInv X Y Z) post)))) (Cell.trans (Cell.compAssoc (Word.assoc X Y Z) ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.compL (Word.assoc X Y Z) (Cell.compAssoc (Word.braid X (Y.tensor Z)) (Word.assoc Y Z X) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post))))))))) (Cell.symm (Cell.compL pre (Cell.trans (Cell.compL ((Word.assoc X Y Z).comp ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X))) (Cell.trans (Cell.compAssoc (Word.assocInv Y Z X) ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z)) post) (Cell.compL (Word.assocInv Y Z X) (Cell.compAssoc (Word.braid (Y.tensor Z) X) (Word.assocInv X Y Z) post)))) (Cell.trans (Cell.compAssoc (Word.assoc X Y Z) ((Word.braid X (Y.tensor Z)).comp (Word.assoc Y Z X)) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.compL (Word.assoc X Y Z) (Cell.compAssoc (Word.braid X (Y.tensor Z)) (Word.assoc Y Z X) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post))))))))))
/-- Right, between `R` and `S`: associators only. -/
def nrCellR1 : Cell (nrM₁ X Y Z pre post) (nrR2s X Y Z pre post) := (Cell.trans (Cell.compL pre (Cell.trans (Cell.compL ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z)))) (Cell.trans (Cell.compAssoc (Word.assocInv Y Z X) ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z)) post) (Cell.compL (Word.assocInv Y Z X) (Cell.compAssoc (Word.braid (Y.tensor Z) X) (Word.assocInv X Y Z) post)))) (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z))) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.compAssoc (Word.assoc Y X Z) (Word.whiskerL Y (Word.braid X Z)) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))))))) (Cell.symm (Cell.trans (Cell.compL (pre.comp ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z))))) (Cell.trans (Cell.compAssoc (Word.assocInv Y Z X) ((Word.braid (Y.tensor Z) X).comp (Word.assocInv X Y Z)) post) (Cell.compL (Word.assocInv Y Z X) (Cell.compAssoc (Word.braid (Y.tensor Z) X) (Word.assocInv X Y Z) post)))) (Cell.trans (Cell.compAssoc pre ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z)))) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z))) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))) (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.compAssoc (Word.assoc Y X Z) (Word.whiskerL Y (Word.braid X Z)) ((Word.assocInv Y Z X).comp ((Word.braid (Y.tensor Z) X).comp ((Word.assocInv X Y Z).comp post)))))))))))
/-- Right, between `S` and `U_Y ⊗ ν_{X,Z}`: the tensorator of `U_Y ⊗ −`. -/
def nrCellR2 : Cell (nrM₂ X Y Z pre post) (nrR3s X Y Z pre post) := (Cell.trans (Cell.trans (Cell.trans (Cell.compL (pre.comp ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z))))) (Cell.trans (Cell.compAssoc (Word.whiskerL Y (Word.braid Z X)) ((Word.assocInv Y X Z).comp (Word.whiskerR (Word.braid Y X) Z)) post) (Cell.compL (Word.whiskerL Y (Word.braid Z X)) (Cell.compAssoc (Word.assocInv Y X Z) (Word.whiskerR (Word.braid Y X) Z) post)))) (Cell.trans (Cell.compAssoc pre ((Word.whiskerR (Word.braid X Y) Z).comp ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z)))) ((Word.whiskerL Y (Word.braid Z X)).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))) (Cell.compL pre (Cell.trans (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) ((Word.assoc Y X Z).comp (Word.whiskerL Y (Word.braid X Z))) ((Word.whiskerL Y (Word.braid Z X)).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))) (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.compAssoc (Word.assoc Y X Z) (Word.whiskerL Y (Word.braid X Z)) ((Word.whiskerL Y (Word.braid Z X)).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post))))))))) (Cell.compL pre (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.compL (Word.assoc Y X Z) (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL Y (Word.braid X Z)) (Word.whiskerL Y (Word.braid Z X)) ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))) (Cell.compR (Cell.whiskerLComp Y (Word.braid X Z) (Word.braid Z X)) ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))))))) (Cell.symm (Cell.trans (Cell.compL (pre.comp ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z))) (Cell.compL (Word.whiskerL Y ((Word.braid X Z).comp (Word.braid Z X))) (Cell.compAssoc (Word.assocInv Y X Z) (Word.whiskerR (Word.braid Y X) Z) post))) (Cell.trans (Cell.compAssoc pre ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z)) ((Word.whiskerL Y ((Word.braid X Z).comp (Word.braid Z X))).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))) (Cell.compL pre (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) (Word.assoc Y X Z) ((Word.whiskerL Y ((Word.braid X Z).comp (Word.braid Z X))).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))))))))
/-- Right, between `U_Y ⊗ ν_{X,Z}` and `ν_{X,Y} ⊗ U_Z`: the unit constraint of `U_Y ⊗ −`, the inverse unit of `a_{Y,X,Z}`,
the tensorator of `− ⊗ U_Z`. -/
def nrCellR3 : Cell (nrM₃ X Y Z pre post) (nrR4s X Y Z pre post) := (Cell.trans (Cell.trans (Cell.trans (Cell.trans (Cell.compL (pre.comp ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z))) (Cell.compL (Word.whiskerL Y (Word.id (X.tensor Z))) (Cell.compAssoc (Word.assocInv Y X Z) (Word.whiskerR (Word.braid Y X) Z) post))) (Cell.trans (Cell.compAssoc pre ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z)) ((Word.whiskerL Y (Word.id (X.tensor Z))).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))) (Cell.compL pre (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) (Word.assoc Y X Z) ((Word.whiskerL Y (Word.id (X.tensor Z))).comp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post))))))) (Cell.compL pre (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.compL (Word.assoc Y X Z) (Cell.trans (Cell.compR (Cell.whiskerLId Y (X.tensor Z)) ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post))) (Cell.idComp ((Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp post)))))))) (Cell.compL pre (Cell.compL (Word.whiskerR (Word.braid X Y) Z) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc Y X Z) (Word.assocInv Y X Z) ((Word.whiskerR (Word.braid Y X) Z).comp post))) (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit Y X Z)) ((Word.whiskerR (Word.braid Y X) Z).comp post)) (Cell.idComp ((Word.whiskerR (Word.braid Y X) Z).comp post))))))) (Cell.compL pre (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (Word.braid X Y) Z) (Word.whiskerR (Word.braid Y X) Z) post)) (Cell.compR (Cell.whiskerRComp (Word.braid X Y) (Word.braid Y X) Z) post))))
/-- Right, after `ν_{X,Y} ⊗ U_Z`: the unit constraint of `− ⊗ U_Z`. -/
def nrCellR4 : Cell (nrR4t X Y Z pre post) (nrWn X Y Z pre post) := (Cell.trans (Cell.compL pre (Cell.trans (Cell.compR (Cell.whiskerRId (X.tensor Y) Z) post) (Cell.idComp post))) (Cell.symm (Cell.compL pre (Cell.idComp post))))

end NuRWords

section NuR

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] {a b : Obj B} (X Y Z : Obj B)
  (pre : Word a ((X.tensor Y).tensor Z)) (post : Word ((X.tensor Y).tensor Z) b)

/-- **(L1b) in the transport vocabulary**, stations free: `ν_{X,Y⊗Z}` in the frame `a_{X,Y,Z} ⊙ _ ⊙ a•_{X,Y,Z}` (in a context
`pre`/`post`) is the hexagon `R_{X,Y,Z}`, the hexagon `S_{Y,Z,X}`, `U_Y ⊗ ν_{X,Z}` and `ν_{X,Y} ⊗ U_Z`, each in its context;
the bookkeeping of `syllepsis_tensor_right` (the inverse units of the associators, the tensorators and unit constraints) is
`rebr`. -/
theorem nuR_rebrConj {A M₁ M₂ M₃ C : Word a b}
    (l₁ : A.braids = (nrLsrc X Y Z pre post).braids) (l₂ : (nrLtgt X Y Z pre post).braids = C.braids)
    (h₁ : A.braids = (nrR1s X Y Z pre post).braids) (k₁ : (nrM₁ X Y Z pre post).braids = M₁.braids)
    (k₁' : M₁.braids = (nrR2s X Y Z pre post).braids) (k₂ : (nrM₂ X Y Z pre post).braids = M₂.braids)
    (k₂' : M₂.braids = (nrR3s X Y Z pre post).braids) (k₃ : (nrM₃ X Y Z pre post).braids = M₃.braids)
    (k₃' : M₃.braids = (nrR4s X Y Z pre post).braids) (h₂ : (nrR4t X Y Z pre post).braids = C.braids) :
    rebrConj A C (ctxIso (pre.comp (Word.assoc X Y Z)) (nuW X (Y.tensor Z)) ((Word.assocInv X Y Z).comp post)) l₁ l₂ =
      rebrConj A M₁ (ctxIso pre (hexW X Y Z) ((wHexSSrc Y Z X).comp post)) h₁ k₁ ≪≫
      rebrConj M₁ M₂ (ctxIso (pre.comp (wHexRTgt X Y Z)) (hexSW Y Z X) post) k₁' k₂ ≪≫
      rebrConj M₂ M₃ (ctxIso (pre.comp (nrPre₃ X Y Z)) (tlW Y (nuW X Z)) ((nrPost₃ X Y Z).comp post)) k₂' k₃ ≪≫
      rebrConj M₃ C (ctxIso pre (trW (nuW X Y) Z) post) k₃' h₂ := by
  ext
  simp only [Iso.trans_hom, rebrConj_hom, Category.assoc, rebr_hom_trans_assoc]
  rw [← rebr_hom_trans_assoc A (nrW0 X Y Z pre post) (nrLsrc X Y Z pre post) (h₁.trans (braids_nrW0R X Y Z pre post).symm) (braids_nrW0L X Y Z pre post),
    ← rebr_hom_trans_assoc A (nrW0 X Y Z pre post) (nrR1s X Y Z pre post) (h₁.trans (braids_nrW0R X Y Z pre post).symm) (braids_nrW0R X Y Z pre post)]
  rw [cancel_epi]
  rw [← rebr_hom_trans (nrLtgt X Y Z pre post) (nrWn X Y Z pre post) C (braids_nrLtgt X Y Z pre post) ((braids_nrR4t X Y Z pre post).symm.trans h₂),
    ← rebr_hom_trans (nrR4t X Y Z pre post) (nrWn X Y Z pre post) C (braids_nrR4t X Y Z pre post) ((braids_nrR4t X Y Z pre post).symm.trans h₂)]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (nrCellL0 X Y Z pre post) _, rebr_eq_cell (nrCellL1 X Y Z pre post) _, rebr_eq_cell (nrCellR0 X Y Z pre post) _,
    rebr_eq_cell (nrCellR1 X Y Z pre post) _, rebr_eq_cell (nrCellR2 X Y Z pre post) _, rebr_eq_cell (nrCellR3 X Y Z pre post) _, rebr_eq_cell (nrCellR4 X Y Z pre post) _]
  have hB := congrArg (fun t => pre.eval ◁ (t ▷ post.eval)) (syllepsis_tensor_right X.eval Y.eval Z.eval)
  refine Eq.trans ?_ (Eq.trans hB.symm ?_)
  · simp only [nrCellL0, nrCellL1, Cell.eval, ctxIso, nuW, bundleSyllepsisFrameR, compCounit₂, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval, hexRSrc, hexSSrc]
    bicategory
  · simp only [nrCellR0, nrCellR1, nrCellR2, nrCellR3, nrCellR4, Cell.eval, ctxIso, hexW, hexSW, tlW, trW, tlIso, trIso, nuW,
      strandsSyllepsisFrameR, compCounit₂, whiskerLeftEquivCounit, whiskerRightEquivCounit, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
    dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval, hexRSrc, hexRTgt, hexSSrc,
      hexSTgt, PrelaxFunctor.map₂Iso, Iso.prod]
    bicategory

end NuR

section NuBlock12Pair

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] (X Y Z : Obj B)

/-- Bookkeeping words of the nuBlock12 critical pair (the generated contexts of `hsCP_nuBlock12L/R`, read off
`Ctx.pre`/`Ctx.post`). -/
abbrev n12P1 : Word ((Y.tensor Z).tensor X) (X.tensor (Y.tensor Z)) :=
  (Word.assoc Y Z X).comp ((Word.assocInv Y Z X).comp (Word.braid (Y.tensor Z) X))
abbrev n12Q2 : Word (X.tensor (Y.tensor Z)) ((Y.tensor Z).tensor X) :=
  ((Word.assocInv X Y Z).comp ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z))).comp
    ((Word.whiskerL Y (Word.braid X Z)).comp (Word.assocInv Y Z X))
abbrev n12Q3 : Word (X.tensor (Y.tensor Z)) (Y.tensor (X.tensor Z)) :=
  (Word.assocInv X Y Z).comp ((Word.whiskerR (Word.braid X Y) Z).comp (Word.assoc Y X Z))
abbrev n12P3 : Word (Y.tensor (X.tensor Z)) (X.tensor (Y.tensor Z)) :=
  (Word.assocInv Y X Z).comp ((Word.whiskerR (Word.braid Y X) Z).comp (Word.assoc X Y Z))

variable {a b : Obj B} (pre : Word a (X.tensor (Y.tensor Z))) (post : Word (X.tensor (Y.tensor Z)) b)

/-- Stations of the nuBlock12 pair: sources and targets of its five cells, in a free outer context `pre`/`post`. -/
abbrev n12SL : Word a b := pre.comp (((Word.braid X (Y.tensor Z)).comp (Word.braid (Y.tensor Z) X)).comp post)
abbrev n12TL : Word a b := pre.comp ((Word.id (X.tensor (Y.tensor Z))).comp post)
abbrev n12S1 : Word a b := pre.comp ((Word.braid X (Y.tensor Z)).comp ((n12P1 X Y Z).comp post))
abbrev n12T1 : Word a b := pre.comp ((wR₁Tgt X Y Z).comp ((n12P1 X Y Z).comp post))
abbrev n12S2 : Word a b := (pre.comp (n12Q2 X Y Z)).comp ((Word.braid (Y.tensor Z) X).comp post)
abbrev n12T2 : Word a b := (pre.comp (n12Q2 X Y Z)).comp ((wS₁Tgt Y Z X).comp post)
abbrev n12S3 : Word a b :=
  (pre.comp (n12Q3 X Y Z)).comp ((Word.whiskerL Y ((Word.braid X Z).comp (Word.braid Z X))).comp ((n12P3 X Y Z).comp post))
abbrev n12T3 : Word a b := (pre.comp (n12Q3 X Y Z)).comp ((Word.whiskerL Y (Word.id (X.tensor Z))).comp ((n12P3 X Y Z).comp post))
abbrev n12S4 : Word a b :=
  (pre.comp (Word.assocInv X Y Z)).comp ((Word.whiskerR ((Word.braid X Y).comp (Word.braid Y X)) Z).comp ((Word.assoc X Y Z).comp post))
abbrev n12T4 : Word a b :=
  (pre.comp (Word.assocInv X Y Z)).comp ((Word.whiskerR (Word.id (X.tensor Y)) Z).comp ((Word.assoc X Y Z).comp post))

/-- The nuBlock12 critical pair in `rebrConj` form, with free stations and plain proof binders (applied by `exact`): the block
syllepsis `ν_{X,Y⊗Z}` equals `R₁(X,Y,Z) · S₁(Y,Z,X) · (Y ⊗ ν_{X,Z}) · (ν_{X,Y} ⊗ Z)` in the generated contexts (G4's hand move 14, the
mirror of `syllepsis_tensor_rebrConj`). Proof: the framed hexagons unframed by `hexRVar₁W_rebrConj`, `hexSVar₁W_rebrConj`, the
contexts aligned by `rebrConj_ctx` to those of `nuR_rebrConj` (conjugated by `a•_{X,Y,Z}`/`a_{X,Y,Z}`), then `exact`. -/
theorem nuBlock12_pair {A M₁ M₂ M₃ C : Word a b}
    (l₁ : A.braids = (n12SL X Y Z pre post).braids) (l₂ : (n12TL X Y Z pre post).braids = C.braids)
    (h₁ : A.braids = (n12S1 X Y Z pre post).braids) (k₁ : (n12T1 X Y Z pre post).braids = M₁.braids)
    (k₁' : M₁.braids = (n12S2 X Y Z pre post).braids) (k₂ : (n12T2 X Y Z pre post).braids = M₂.braids)
    (k₂' : M₂.braids = (n12S3 X Y Z pre post).braids) (k₃ : (n12T3 X Y Z pre post).braids = M₃.braids)
    (k₃' : M₃.braids = (n12S4 X Y Z pre post).braids) (h₂ : (n12T4 X Y Z pre post).braids = C.braids) :
    rebrConj A C (ctxIso pre (nuW X (Y.tensor Z)) post) l₁ l₂ =
      rebrConj A M₁ (ctxIso pre (hexRVar₁W X Y Z) ((n12P1 X Y Z).comp post)) h₁ k₁ ≪≫
      rebrConj M₁ M₂ (ctxIso (pre.comp (n12Q2 X Y Z)) (hexSVar₁W Y Z X) post) k₁' k₂ ≪≫
      rebrConj M₂ M₃ (ctxIso (pre.comp (n12Q3 X Y Z)) (tlW Y (nuW X Z)) ((n12P3 X Y Z).comp post)) k₂' k₃ ≪≫
      rebrConj M₃ C (ctxIso (pre.comp (Word.assocInv X Y Z)) (trW (nuW X Y) Z) ((Word.assoc X Y Z).comp post)) k₃' h₂ := by
  rw [hexRVar₁W_rebrConj X Y Z, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [hexSVar₁W_rebrConj Y Z X, ctxIso_rebrConj, rebrConj_conj, rebrConj_ctx_nest]
  rw [rebrConj_ctx (nuW X (Y.tensor Z)) pre ((pre.comp (Word.assocInv X Y Z)).comp (Word.assoc X Y Z)) post
      ((Word.assocInv X Y Z).comp ((Word.assoc X Y Z).comp post)) (by simp only [Word.braids, Word.braidsAux, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append]),
    rebrConj_ctx (hexW X Y Z) (pre.comp (Word.assocInv X Y Z)) (pre.comp (Word.assocInv X Y Z))
      ((Word.assocInv Y Z X).comp ((n12P1 X Y Z).comp post)) ((wHexSSrc Y Z X).comp ((Word.assoc X Y Z).comp post)) (by simp only [Word.braids, Word.braidsAux, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]),
    rebrConj_ctx (hexSW Y Z X) ((pre.comp (n12Q2 X Y Z)).comp (Word.assoc Y Z X)) ((pre.comp (Word.assocInv X Y Z)).comp (wHexRTgt X Y Z))
      ((Word.assoc X Y Z).comp post) ((Word.assoc X Y Z).comp post) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append]),
    rebrConj_ctx (tlW Y (nuW X Z)) (pre.comp (n12Q3 X Y Z)) ((pre.comp (Word.assocInv X Y Z)).comp (nrPre₃ X Y Z))
      ((n12P3 X Y Z).comp post) ((nrPost₃ X Y Z).comp ((Word.assoc X Y Z).comp post)) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]) (by simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil])]
  exact nuR_rebrConj X Y Z (pre.comp (Word.assocInv X Y Z)) ((Word.assoc X Y Z).comp post) _ _ _ _ _ _ _ _ _ _

end NuBlock12Pair

end BraidedMonoidalBicategory
end Cattrace
