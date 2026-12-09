import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideHelpers

/-!
# Naturality of the jumps and the nested top jump (G2's generic core for L1''₁ / L1''₁(T) and hsGen (3))

The generic part of the Ξ-stretch core L1''₁ (`jumpsUnderSource_eq_srcAcross₁`, G3's statement file
`SlotUnitForms/JumpXiCore`), shared with G4's `hsGen_jumpTopSource` (its three steps are `nestedJumpTop`, its hand side
`mergedJumpTop`).

* `jumpOf_isModif`: the jump shape `jumpOf ν n z` is a modification when its three cells are (generic in the bicategory).
* `jumpUnderCell_isModif`: the jump under a strand is natural in the strand (the syllepsis axiom, `braidNat_interchange`,
  `braidUnitInvZeta_isModif`).
* `tlComp₁₂_jumpUnderTop`, `jumpUnderTop_eq`, `assocUnitBraid`: `U_u ⊗ −` on the top jump (`map₂ (𝟙 ×ₘ λ⁻¹)` through
  the tensorator is the library's `map₂_id_prod_leftUnitor_inv`, `SlotUnitForms.SinkSlideHelpers`).
* `mergeTop₂Cell`, `mergeTop₂_rebr_eq`, `mergeTop₂_eq_cells`: the merge `mergeTop₂` through its formal bookkeeping cell:
  the inserted unit of `a_{z₁,z₂,t}` under `U_u ⊗ −` removed, the counit of `a_{u,t,Z}` inserted, then `R̂(Z,u,t)⁻¹`.
* `varSrcFirst_varTgtLast_eq_fullMate`, `runitInvTensor_eq_runitInvOfTensor`: the two forms of the inverse right
  2-unitor agree (`runitInvTensor u t` is StageUnit's `runitInvTensorAssoc u t`).
* `jumpUnderStrandCore`, `jumpUnderStrand_eq_core`, `jumpUnderCellSplit_eq_core`: the strand jump and the split bundle
  jump through one core.
* `nestedJumpTop`, `mergedJumpTop`, `counitCarry_eq`, `nestedJumpTop_hom_eq`, `mergedJumpTop_hom_eq`, `nestedJumpTop_eq`:
  **the nested jump of a top strand under another is the jump under the bundle** (the top-strand instance of L1).

**Sorries.** None here. Inherited `sorryAx`: `mergeTop₂_rebr_eq`, `mergeTop₂_eq_cells`, `nestedJumpTop_hom_eq` through
`rebr_eq_cell` (`Cell.eval_unique`) and `mergeTop₂`'s `rebr` (`threeFoldBraid_quasistrictBookkeeping`, both
`ThreeFoldBraidCompat.Words`); `mergedJumpTop_hom_eq`, `nestedJumpTop_eq` in addition through `jumpUnderCell_tensor`
(`braidUnitInvZeta_tensor`, node `lem_braiding_unit_inv_zeta_tensor`). Every other declaration: `propext`,
`Classical.choice`, `Quot.sound`.
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-! ### The jump shape is a modification when its three cells are (generic in the bicategory)

A jump `jumpOf ν n z : f ≫ g ≅ f' ≫ g' ≫ r` (`SlotUnitForms.JumpBundle`) built at two levels, with naturality squares
`sf, sg, sl, sr, sk, sg', sf'` of the seven 1-cells along `x, y, y', p, q`: if the counit `ν`, the square `n` and the
absorbing cell `z` satisfy the modification axiom between the pasted squares, so does the jump, between
`compNat sf sg` and `compNat sf' (compNat sg' sr)`. The proof is the `IsModif` calculus on the four factors of
`jumpOf_hom` with the structural cells between (`IsModif.rightUnitor_inv`, `whiskerLeft`, `whiskerRight`, `associator`). -/

section JumpModif

variable {C : Type u} [Bicategory.{w, v} C]

theorem jumpOf_isModif {X Y Y' P Q X₁ Y₁ Y₁' P₁ Q₁ : C}
    {f : X ⟶ Y} {g : Y ⟶ P} {l : P ⟶ Q} {r : Q ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q} {f' : X ⟶ Y'}
    {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ P₁} {l₁ : P₁ ⟶ Q₁} {r₁ : Q₁ ⟶ P₁} {k₁ : Y₁ ⟶ Y₁'} {g₁' : Y₁' ⟶ Q₁} {f₁' : X₁ ⟶ Y₁'}
    {x : X ⟶ X₁} {y : Y ⟶ Y₁} {y' : Y' ⟶ Y₁'} {p : P ⟶ P₁} {q : Q ⟶ Q₁}
    {sf : x ≫ f₁ ≅ f ≫ y} {sg : y ≫ g₁ ≅ g ≫ p} {sl : p ≫ l₁ ≅ l ≫ q} {sr : q ≫ r₁ ≅ r ≫ p}
    {sk : y ≫ k₁ ≅ k ≫ y'} {sg' : y' ≫ g₁' ≅ g' ≫ q} {sf' : x ≫ f₁' ≅ f' ≫ y'}
    {ν : l ≫ r ≅ 𝟙 P} {n : g ≫ l ≅ k ≫ g'} {z : f ≫ k ≅ f'}
    {ν₁ : l₁ ≫ r₁ ≅ 𝟙 P₁} {n₁ : g₁ ≫ l₁ ≅ k₁ ≫ g₁'} {z₁ : f₁ ≫ k₁ ≅ f₁'}
    (hν : IsModif (compNat sl sr) (idNat p) ν₁.hom ν.hom)
    (hn : IsModif (compNat sg sl) (compNat sk sg') n₁.hom n.hom)
    (hz : IsModif (compNat sf sk) sf' z₁.hom z.hom) :
    IsModif (compNat sf sg) (compNat sf' (compNat sg' sr)) (jumpOf ν₁ n₁ z₁).hom (jumpOf ν n z).hom := by
  have H := (IsModif.rightUnitor_inv (compNat sf sg)).comp
    ((hν.symm.whiskerLeft (compNat sf sg)).comp
      ((IsModif.associator sf sg (compNat sl sr)).comp
        (((IsModif.associator_inv sg sl sr).whiskerLeft sf).comp
          (((hn.whiskerRight sr).whiskerLeft sf).comp
            (((IsModif.associator sk sg' sr).whiskerLeft sf).comp
              ((IsModif.associator_inv sf sk (compNat sg' sr)).comp
                (hz.whiskerRight (compNat sg' sr))))))))
  have e : ∀ {X Y Y' P Q : C} {f : X ⟶ Y} {g : Y ⟶ P} {l : P ⟶ Q} {r : Q ⟶ P} {k : Y ⟶ Y'} {g' : Y' ⟶ Q}
      {f' : X ⟶ Y'} (ν : l ≫ r ≅ 𝟙 P) (n : g ≫ l ≅ k ≫ g') (z : f ≫ k ≅ f'),
      (jumpOf ν n z).hom =
        (ρ_ (f ≫ g)).inv ≫ (f ≫ g) ◁ ν.inv ≫ (α_ f g (l ≫ r)).hom ≫ f ◁ (α_ g l r).inv ≫
          f ◁ (n.hom ▷ r) ≫ f ◁ (α_ k g' r).hom ≫ (α_ f k (g' ≫ r)).inv ≫ z.hom ▷ (g' ≫ r) := by
    intros
    rw [jumpOf_hom]
    bicategory
  rw [e, e]
  exact H

end JumpModif

/-! ### The jump `jumpUnderCell W S` is a modification in the strand `W`

Along `G : W ⟶ W'` the seven 1-cells of the jump have the naturality squares `runitInvNaturality G`,
`(blockInterchange G S).symm`, `braidNat G (𝟙 Z)`, `braidNat (𝟙 Z) G`, `braidNat G (𝟙 I)`, `blockInterchange S G`,
`lunitInvNaturality G`; the three cells satisfy the axiom: the syllepsis by `syllepsis_isModif`, `b_{(U_W,S)}` by the
interchange of two naturality squares of `b` (`braidNat_interchange` at `(idNat G, (idNat S).symm)`), `ζ•_W` by
`braidUnitZeta_naturality` transported through its two variations (`IsModif.varSrcLast`, `IsModif.varTgtFirst`). -/

section JumpNatural

variable {B : Type u} [Bicategory.{w, v} B]

/-- `blockInterchange g f` as `⊗` applied to the product square `((idNat g).symm, idNat f)`. -/
theorem blockInterchange_eq_postNat_idNat [MonoidalBicategory B] {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y') :
    blockInterchange g f = postNat (tensorFun B) (Iso.prod (idNat g).symm (idNat f)) := by
  rw [blockInterchange_eq_postNat]; rfl

/-- `(blockInterchange g f).symm` as `⊗` applied to the product square `(idNat g, (idNat f).symm)`. -/
theorem blockInterchange_symm_eq_postNat [MonoidalBicategory B] {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y') :
    (blockInterchange g f).symm = postNat (tensorFun B) (Iso.prod (idNat g) (idNat f).symm) := by
  rw [blockInterchange_eq_postNat, postNat_symm']; rfl

variable [SyllepticMonoidalBicategory B]

/-- The modification axiom of `ζ•_W = braidUnitInvZeta W : R•_W ⊙ b_{W,I} ≅ L•_W` along `G : W ⟶ W'`: from
`compNat (runitInvNaturality G) (braidNat G (𝟙 I))` to `lunitInvNaturality G`. From `braidUnitZeta_naturality G`
(`lem_braiding_unit_modifications` (D1)) through the variations (V3) along `L_W` (unit `lunitUnit_isModif`) and (V2)
along `R_W` (counit `runitCounit_isModif`). -/
theorem braidUnitInvZeta_isModif {W W' : B} (G : W ⟶ W') :
    IsModif (compNat (runitInvNaturality G) (braidNat G (𝟙 (unitObj B)))) (lunitInvNaturality G)
      (braidUnitInvZeta W').hom (braidUnitInvZeta W).hom := by
  have h₀ : IsModif (compNat (braidNat G (𝟙 (unitObj B))) (lunitNat G)) (runitNat G)
      (braidUnitZetaIso W').hom (braidUnitZetaIso W).hom := braidUnitZeta_naturality G
  unfold braidUnitInvZeta
  exact IsModif.varTgtFirst (runitCounit_isModif G) (IsModif.varSrcLast (lunitUnit_isModif G) h₀)

/-- **The jump under a strand is natural in the strand**: along `G : W ⟶ W'`, `jumpUnderCell W S` and
`jumpUnderCell W' S` satisfy the modification axiom between the naturality square of the source
`R•_W ⊙ (U_W ⊗ S)` (`compNat (runitInvNaturality G) (blockInterchange G S).symm`) and that of the target
`L•_W ⊙ (S ⊗ U_W) ⊙ b_{Z,W}` (`compNat (lunitInvNaturality G) (compNat (blockInterchange S G) (braidNat (𝟙 Z) G))`). -/
theorem jumpUnderCell_isModif {W W' : B} (G : W ⟶ W') {Z : B} (S : unitObj B ⟶ Z) :
    IsModif (compNat (runitInvNaturality G) (blockInterchange G S).symm)
      (compNat (lunitInvNaturality G) (compNat (blockInterchange S G) (braidNat (𝟙 Z) G)))
      (jumpUnderCell W' S).hom (jumpUnderCell W S).hom := by
  rw [jumpUnderCell_eq_jumpOf, jumpUnderCell_eq_jumpOf]
  refine jumpOf_isModif (SyllepticMonoidalBicategoryStruct.syllepsis_naturality G (𝟙 Z)) ?_
    (braidUnitInvZeta_isModif G)
  rw [blockInterchange_symm_eq_postNat, blockInterchange_eq_postNat_idNat]
  exact braidNat_interchange (idNat G) (idNat S).symm

end JumpNatural

/-! ### `U_u ⊗ −` on the top jump: the whiskered jump `jumpUnderCellL` and the inserted `a ⊙ a•` -/

section TopJumpWhiskered

variable {B : Type u} [Bicategory.{w, v} B]

section Unitors

variable [MonoidalBicategory B] (W : B)

/-- `map₂ (𝟙 ×ₘ λ)` through the tensorator (the pseudofunctor law `map₂_left_unitor` of `W ⊗ −`), with the unit
constraint written as `tensorIdIso`. -/
theorem map₂_id_prod_leftUnitor_hom {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (λ_ f).hom) =
      (tensorLeftComp W (𝟙 Y) f).inv ≫ (tensorIdIso W Y).hom ▷ (𝟙 W ⊗ₘ f) ≫ (λ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := (tensorLeft W).map₂_left_unitor f
  rw [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom] at h
  exact h

/-- `map₂ (𝟙 ×ₘ ρ)` through the tensorator. -/
theorem map₂_id_prod_rightUnitor_hom {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) =
      (tensorLeftComp W f (𝟙 Z)).inv ≫ (𝟙 W ⊗ₘ f) ◁ (tensorIdIso W Z).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom := by
  have h := (tensorLeft W).map₂_right_unitor f
  rw [tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom] at h
  exact h

/-- `map₂ (𝟙 ×ₘ η)` for a unit `η : 𝟙 ≅ s ≫ s'`, through `whiskerLeftEquivUnit`. -/
theorem map₂_id_prod_unit_hom {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η.hom) =
      (tensorIdIso W Y).hom ≫ (whiskerLeftEquivUnit W η).hom ≫ (tensorLeftComp W s s').hom := by
  simp [whiskerLeftEquivUnit, tensorIdIso]

end Unitors

variable [SyllepticMonoidalBicategoryStruct B]

/-- The unit of `a_{z₁,z₂,t}` inserted before the crossing: `b_{Z,t} ≅ a ⊙ (a• ⊙ b_{Z,t})`. -/
def assocUnitBraid (z₁ z₂ t : B) :
    braid (z₁ ⊗ z₂) t ≅ assoc z₁ z₂ t ≫ crossTop z₁ z₂ t :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocUnit z₁ z₂ t) (braid (z₁ ⊗ z₂) t) ≪≫ α_ _ _ _

/-- `jumpUnderTop t S` is `jumpUnderCell t S` followed by the inserted unit of `a`, rebracketed. -/
theorem jumpUnderTop_eq (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderTop t S =
      jumpUnderCell t S ≪≫ whiskerLeftIso (lunitInv t) (whiskerLeftIso (S ⊗ₘ 𝟙 t) (assocUnitBraid z₁ z₂ t)) ≪⊗≫
        Iso.refl (srcIns t S ≫ crossTop z₁ z₂ t) := by
  ext
  simp only [jumpUnderTop, assocUnitBraid, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp]
  bicategory


/-- **`U_u ⊗ −` on the top jump**: `tlComp₁₂ u (jumpUnderTop t S)` is the tensorator, the whiskered jump
`jumpUnderCellL u t S`, the inserted unit of `a` under `U_u ⊗ −` (`tlComp₁₂ u (assocUnitBraid z₁ z₂ t)`) and the
regrouping tensorator `tensorLeftComp₃`. -/
theorem tlComp₁₂_jumpUnderTop (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    tlComp₁₂ u (jumpUnderTop t S) =
      (tensorLeftComp u (runitInv t) (𝟙 t ⊗ₘ S)).symm ≪≫ jumpUnderCellL u t S ≪≫
        whiskerLeftIso (𝟙 u ⊗ₘ lunitInv t) (whiskerLeftIso (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t))
          (tlComp₁₂ u (assocUnitBraid z₁ z₂ t))) ≪⊗≫
        whiskerRightIso (tensorLeftComp₃ u (lunitInv t) (S ⊗ₘ 𝟙 t) (assoc z₁ z₂ t)) (𝟙 u ⊗ₘ crossTop z₁ z₂ t) := by
  rw [← tlComp₂₃_jumpUnderCell, jumpUnderTop_eq]
  ext
  simp only [tlComp₁₂, tlComp₂₃, tlWhisk, assocUnitBraid, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight]
  repeat rw [map₂_id_prod_comp]
  repeat (first | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight])
  rw [map₂_id_prod_leftUnitor_inv, map₂_id_prod_unit_hom]
  repeat (first | rw [map₂_id_prod_associator_hom] | rw [map₂_id_prod_associator_inv])
  simp only [tensorLeftComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc]
  rw [show (𝟙 (𝟙 u) ×ₘ 𝟙 (S ⊗ₘ 𝟙 t)) = 𝟙 (𝟙 u ×ₘ (S ⊗ₘ 𝟙 t)) from rfl, PrelaxFunctor.map₂_id]
  simp only [crossTop, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id, Iso.inv_hom_id, hom_inv_whiskerRight,
    inv_hom_whiskerRight]
  bicategory

end TopJumpWhiskered

/-! ### The merges' bookkeeping cells as explicit formal cells -/

section MergeCells

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

/-- The formal bookkeeping cell of `mergeTop₂`'s `rebr`: `(U_u ⊗ a) ⊙ (U_u ⊗ (a• ⊙ b))` merges to `U_u ⊗ b` (the
tensorator, the unit of `a_{z₁,z₂,t}` cancelled), then `a•_{u,t,Z} ⊙ a_{u,t,Z}` is inserted at the end (the counit of `a`),
with the reassociations of `⊙`. -/
def mergeTop₂Cell (z₁ z₂ u t : Obj B) :
    Cell (.comp (wCrossUnder z₁ z₂ u t) (.whiskerL u (wCrossTop z₁ z₂ t)))
      (wBlock₂ z₁ z₂ u t (wHexR (z₁.tensor z₂) u t)) :=
  let Z := z₁.tensor z₂
  let A := Word.assocInv z₁ z₂ (u.tensor t)
  let B' := Word.assocInv Z u t
  let C := Word.whiskerR (Word.braid Z u) t
  let D := Word.assoc u Z t
  let E := Word.whiskerL u (Word.assoc z₁ z₂ t)
  let F := Word.whiskerL u (Word.comp (Word.assocInv z₁ z₂ t) (Word.braid Z t))
  let Gb := Word.whiskerL u (Word.braid Z t)
  let H := Word.assocInv u t Z
  let K := Word.assoc u t Z
  let cEF : Cell (E.comp F) ((Gb.comp H).comp K) :=
    .trans (.whiskerLComp u (Word.assoc z₁ z₂ t) (Word.comp (Word.assocInv z₁ z₂ t) (Word.braid Z t)))
    (.trans (.whiskerL u (.symm (.compAssoc (Word.assoc z₁ z₂ t) (Word.assocInv z₁ z₂ t) (Word.braid Z t))))
    (.trans (.whiskerL u (.compR (.symm (.assocUnit z₁ z₂ t)) (Word.braid Z t)))
    (.trans (.whiskerL u (.idComp (Word.braid Z t)))
    (.trans (.symm (.compId Gb))
    (.trans (.compL Gb (.symm (.assocCounit u t Z)))
    (.symm (.compAssoc Gb H K)))))))
  .trans (.compAssoc A (B'.comp (C.comp (D.comp E))) F)
  (.compL A (.trans (.compAssoc B' (C.comp (D.comp E)) F)
    (.trans (.compL B' (.compAssoc C (D.comp E) F))
    (.trans (.compL B' (.compL C (.compAssoc D E F)))
    (.trans (.compL B' (.compL C (.compL D cEF)))
    (.trans (.compL B' (.compL C (.symm (.compAssoc D (Gb.comp H) K))))
    (.trans (.compL B' (.symm (.compAssoc C (D.comp (Gb.comp H)) K)))
    (.symm (.compAssoc B' (C.comp (D.comp (Gb.comp H))) K)))))))))

/-- `mergeTop₂`'s `rebr` is the 2-cell of `mergeTop₂Cell` (`rebr_eq_cell`). -/
theorem mergeTop₂_rebr_eq (z₁ z₂ u t : B) :
    rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) (.atom t))
        (.whiskerL (.atom u) (wCrossTop (.atom z₁) (.atom z₂) (.atom t))))
      (wBlock₂ (.atom z₁) (.atom z₂) (.atom u) (.atom t)
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) (.atom t))) =
    (mergeTop₂Cell (.atom z₁) (.atom z₂) (.atom u) (.atom t)).eval :=
  rebr_eq_cell _ _

end MergeCells

/-! ### The two inverse right-unitor cells `ρ•` agree -/

section RunitInvMates

variable {C : Type u} [Bicategory.{w, v} C]

/-- Two mates of `Γ : e ≅ a ⊙ g` along the adjoint equivalences `e` (counit `εe`), `a` (unit `ηa`, counit `εa`, with the
left triangle identity `hT` in its inverted form) and `g` (unit `ηg`): the (V4)+(V1) mate `g' ≅ e' ⊙ a` is the full mate
`e' ≅ g' ⊙ a'` inverted and whiskered by `a`, with the counit of `a` in front. -/
theorem varSrcFirst_varTgtLast_eq_fullMate {X Y P : C} {e : X ⟶ Y} {e' : Y ⟶ X} {a : X ⟶ P} {a' : P ⟶ X}
    {g : P ⟶ Y} {g' : Y ⟶ P} (εe : e' ≫ e ≅ 𝟙 Y) (ηa : 𝟙 X ≅ a ≫ a') (εa : a' ≫ a ≅ 𝟙 P)
    (hT : a ◁ εa.inv ≫ (α_ a a' a).inv ≫ ηa.inv ▷ a = (ρ_ a).hom ≫ (λ_ a).inv)
    (ηg : 𝟙 P ≅ g ≫ g') (Γ : e ≅ a ≫ g) :
    varSrcFirst εe (varTgtLast ηg Γ) =
      (ρ_ g').symm ≪≫ whiskerLeftIso g' εa.symm ≪≫ (α_ g' a' a).symm ≪≫
        whiskerRightIso (fullMate εe (compUnit₂ ηa ηg) Γ).symm a := by
  ext
  simp only [varSrcFirst, varTgtLast, fullMate, compUnit₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  symm
  calc _ = 𝟙 _ ⊗≫ (𝟙 Y ◁ (g' ◁ εa.inv) ≫ εe.inv ▷ (g' ≫ a' ≫ a)) ⊗≫
          (e' ◁ Γ.hom) ▷ (g' ≫ a' ≫ a) ⊗≫ (e' ◁ a ◁ ηg.inv) ▷ (a' ≫ a) ⊗≫ e' ◁ (ηa.inv ▷ a) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ εe.inv ▷ g' ⊗≫ ((e' ≫ e) ◁ (g' ◁ εa.inv) ≫ (e' ◁ Γ.hom) ▷ (g' ≫ a' ≫ a)) ⊗≫
          (e' ◁ a ◁ ηg.inv) ▷ (a' ≫ a) ⊗≫ e' ◁ (ηa.inv ▷ a) ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ εe.inv ▷ g' ⊗≫ (e' ◁ Γ.hom) ▷ g' ⊗≫
          ((e' ≫ a ≫ g ≫ g') ◁ εa.inv ≫ (e' ◁ a ◁ ηg.inv) ▷ (a' ≫ a)) ⊗≫ e' ◁ (ηa.inv ▷ a) ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ εe.inv ▷ g' ⊗≫ (e' ◁ Γ.hom) ▷ g' ⊗≫ (e' ◁ a ◁ ηg.inv) ▷ 𝟙 P ⊗≫
          e' ◁ (a ◁ εa.inv ≫ (α_ a a' a).inv ≫ ηa.inv ▷ a) ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        bicategory
    _ = _ := by
        rw [hT]
        bicategory

end RunitInvMates

/-! ### The two forms of the inverse right 2-unitor agree -/

section RunitInvTensorEq

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- The whiskered unit `runitUnitW u t` of `U_u ⊗ R_t ⊣ U_u ⊗ R•_t` is `whiskerLeftEquivUnit u` of the (clean-typed) unit
`runitUnitC t` of `R_t`. -/
theorem runitUnitW_eq_whiskerLeftEquivUnit (u t : B) :
    runitUnitW u t = whiskerLeftEquivUnit u (runitUnitC t) := by
  ext
  simp only [runitUnitW, whiskerLeftEquivUnit, tensorIdIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc]

/-- `runitInvTensor u t : U_u ⊗ R•_t ≅ R•_{u⊗t} ⊙ a` is `runitInvOfTensor u t : R•_{u⊗t} ≅ (U_u ⊗ R•_t) ⊙ a•` inverted and
whiskered by `a`, with the counit of `a` in front (the two mates of `ρ_{u,t}` agree: `varSrcFirst_varTgtLast_eq_fullMate`
with the left triangle identity of `a`, `runitInvTensor_eq_mate`). -/
theorem runitInvTensor_eq_runitInvOfTensor (u t : B) :
    runitInvTensor u t =
      (ρ_ _).symm ≪≫ whiskerLeftIso (𝟙 u ⊗ₘ runitInv t) (assocCounit u t (unitObj B)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvOfTensor u t).symm (assoc u t (unitObj B)) := by
  rw [runitInvTensor_eq_mate, runitUnitW_eq_whiskerLeftEquivUnit,
    varSrcFirst_varTgtLast_eq_fullMate _ _ _ (assoc_left_triangle' u t (unitObj B))]
  rfl

end RunitInvTensorEq

/-! ### The core of the strand jump: its cells without the idle last letter and the inserted unit -/

section JumpStrandCore

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- `trComp₂₁` of the identity followed by `trComp₁₃ h` is `trComp₂₃ h` (the tensorator of the first two events merges and
splits again). -/
theorem trComp₂₁_refl_trComp₁₃ {Y Z Z₁' Z₂' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'}
    {c' : Z₂' ⟶ V} (h : a ≫ b ≅ a' ≫ b' ≫ c') (W : B) :
    trComp₂₁ (Iso.refl (a ≫ b)) W ≪≫ trComp₁₃ h W = trComp₂₃ h W := by
  ext
  simp only [trComp₂₁, trComp₁₃, trComp₂₃, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- **The core of the strand jump** `jumpUnderStrand u t S`: its cells on the two letters `U_u ⊗ L•_t`, `U_u ⊗ (S ⊗ U_t)`
only — `μ•'_{u,t}`, the naturality of `a` at `(U_u, S, U_t)`, the whiskered jump `jumpUnderCellR t u S`, `λ•_{u,t}`
(`lunitInvTensor`), the naturality of `a•` at `(S, U, U)` and the unit constraint — without the idle last letter
`U_u ⊗ a_{z₁,z₂,t}` and without the inserted unit of `a_{z₁,z₂,u⊗t}`. Its target is `L•_{u⊗t} ⊙ (S ⊗ U_{u⊗t})` followed by
the three letters `a•_{Z,u,t} ⊙ (b_{Z,u} ⊗ U_t) ⊙ a_{u,Z,t}` of the crossing. -/
def jumpUnderStrandCore (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (𝟙 u ⊗ₘ lunitInv t) ≫ (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t)) ≅
      (lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t))) ≫
        (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t) :=
  whiskerRightIso (middleTwoUnitorRev' u t) (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t)) ≪⊗≫
    whiskerLeftIso (runitInv u ⊗ₘ 𝟙 t) (assocNat (𝟙 u) S (𝟙 t)).symm ≪⊗≫
    whiskerRightIso (jumpUnderCellR t u S) (assoc u (z₁ ⊗ z₂) t) ≪⊗≫
    whiskerRightIso (lunitInvTensor u t)
      (((S ⊗ₘ 𝟙 u) ⊗ₘ 𝟙 t) ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t) ≪⊗≫
    whiskerLeftIso (lunitInv (u ⊗ t))
      (whiskerRightIso ((assocInvNat S (𝟙 u) (𝟙 t)).symm ≪≫
          whiskerRightIso (tensorIdRight S u t) (assocInv (z₁ ⊗ z₂) u t))
        ((braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t)) ≪⊗≫
    Iso.refl _

/-- `jumpUnderStrand u t S` is the tensorator, its core whiskered by the idle last letter `U_u ⊗ a_{z₁,z₂,t}`, and the
inserted unit of `a_{z₁,z₂,u⊗t}`. -/
theorem jumpUnderStrand_eq_core (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderStrand u t S =
      (tensorLeftComp₃ u (lunitInv t) (S ⊗ₘ 𝟙 t) (assoc z₁ z₂ t)).symm ≪⊗≫
        whiskerRightIso (jumpUnderStrandCore u t S) (𝟙 u ⊗ₘ assoc z₁ z₂ t) ≪⊗≫
        whiskerLeftIso (lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t)))
          (whiskerRightIso (assocUnit z₁ z₂ (u ⊗ t))
            ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t) ≫
              (𝟙 u ⊗ₘ assoc z₁ z₂ t))) ≪⊗≫
        Iso.refl _ := by
  rw [jumpUnderStrand, trComp₂₁_refl_trComp₁₃, trComp₂₃_jumpUnderCell]
  ext
  simp only [jumpUnderStrandCore, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

end JumpStrandCore

/-- **The split bundle jump through the core**: `jumpUnderCellSplit u t S` is the un-nesting letters (`tensorIdLeft`,
`runitInvOfTensor`, the naturality of `a•` at `(U, U, S)`), the whiskered top jump `jumpUnderCellL u t S`, the core
`jumpUnderStrandCore u t S` and the merge `R̂(Z,u,t)⁻¹`, all under `a•_{u,t,Z}` (the jump of the `a`-letter of
`jumpUnderCellSplit` is `λ•_{u,t}` and the naturality of `a•`: `jumpOf_pull_rho`, `jumpOf_whiskerLeft`,
`jumpOf_assoc_mate`). -/
theorem jumpUnderCellSplit_eq_core (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    jumpUnderCellSplit u t S =
      whiskerLeftIso (runitInv (u ⊗ t)) (tensorIdLeft u t S).symm ≪≫
        whiskerRightIso (runitInvOfTensor u t) ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ≪⊗≫
        whiskerLeftIso (𝟙 u ⊗ₘ runitInv t) (assocInvNat (𝟙 u) (𝟙 t) S).symm ≪⊗≫
        whiskerRightIso (jumpUnderCellL u t S) (assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
        whiskerRightIso (jumpUnderStrandCore u t S) ((𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t) ≫ assocInv u t (z₁ ⊗ z₂)) ≪⊗≫
        whiskerLeftIso (lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t))) (hexRVar₁ (z₁ ⊗ z₂) u t).symm ≪⊗≫
        Iso.refl _ := by
  have hz : (lunitInvTensor' u t).symm =
      whiskerRightIso (lunitInvTensor u t) (assoc (unitObj B) u t) ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso (lunitInv (u ⊗ t)) (assocCounit (unitObj B) u t) ≪≫ ρ_ _) := rfl
  rw [jumpUnderCellSplit, hz, jumpOf_pull_rho, jumpOf_whiskerLeft, jumpOf_assoc_mate]
  ext
  simp only [jumpUnderStrandCore, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  bicategory

set_option maxHeartbeats 1000000 in
/-- **The merge `mergeTop₂` through its formal cell**: the inserted unit of `a_{z₁,z₂,t}` under `U_u ⊗ −` removed
(`tlComp₁₂ u (assocUnitBraid z₁ z₂ t)` inverted), the counit of `a_{u,t,Z}` inserted, then `R̂(Z,u,t)⁻¹`. -/
theorem mergeTop₂_eq_cells (z₁ z₂ u t : B) :
    mergeTop₂ z₁ z₂ u t =
      Iso.refl (crossUnder z₁ z₂ u t ≫ (𝟙 u ⊗ₘ crossTop z₁ z₂ t)) ≪⊗≫
        whiskerLeftIso (assocInv z₁ z₂ (u ⊗ t) ≫ assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫
          assoc u (z₁ ⊗ z₂) t) (tlComp₁₂ u (assocUnitBraid z₁ z₂ t)).symm ≪⊗≫
        whiskerLeftIso (assocInv z₁ z₂ (u ⊗ t) ≫ assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫
          assoc u (z₁ ⊗ z₂) t ≫ (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t)) (assocCounit u t (z₁ ⊗ z₂)).symm ≪⊗≫
        whiskerLeftIso (assocInv z₁ z₂ (u ⊗ t))
          (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) u t).symm (assoc u t (z₁ ⊗ z₂))) := by
  rw [mergeTop₂, mergeTop₂_rebr_eq]
  ext
  dsimp only [mergeTop₂Cell, Cell.eval, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm, Iso.refl,
    tlIso, PrelaxFunctor.map₂Iso, Functor.mapIso, PrelaxFunctor.mapFunctor, Iso.prod, tlComp₁₂, assocUnitBraid, tlWhisk,
    crossTop, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  repeat rw [map₂_id_prod_comp]
  bicategory



/-! ### The nested jump of a top strand under another is the jump under the bundle -/

section NestedJump

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-- The nested jump of the top strand `t` under `u`: the top jump under `U_u ⊗ −`, the jump under `u`, the merge
`mergeTop₂` (the three steps of L1''₁'s left side and of its right side at `(v, w₄)`). -/
def nestedJumpTop (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    𝟙 u ⊗ₘ srcTop t S ≅ srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t :=
  tlComp₁₂ u (jumpUnderTop t S) ≪≫ whiskerRightIso (jumpUnderStrand u t S) (𝟙 u ⊗ₘ crossTop z₁ z₂ t) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (srcIns (u ⊗ t) S) (mergeTop₂ z₁ z₂ u t)

/-- The merged form of the nested jump: the un-nesting book `topInsertUnnest'`, the jump under the bundle `u ⊗ t`
whiskered by `a_{u,t,Z}`, the inserted unit of `a_{z₁,z₂,u⊗t}`. -/
def mergedJumpTop (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    𝟙 u ⊗ₘ srcTop t S ≅ srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t :=
  topInsertUnnest' u t S ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (jumpUnderCell (u ⊗ t) S) (assoc u t (z₁ ⊗ z₂)) ≪⊗≫
    whiskerLeftIso (lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t)))
      (whiskerRightIso (assocUnit z₁ z₂ (u ⊗ t)) (braid (z₁ ⊗ z₂) (u ⊗ t) ≫ assoc u t (z₁ ⊗ z₂))) ≪⊗≫
    Iso.refl _

section NestedJumpProof

variable (u t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "L₁" => (𝟙 u ⊗ₘ lunitInv t)
local notation "S₁" => (𝟙 u ⊗ₘ (S ⊗ₘ 𝟙 t))
local notation "A₁" => (𝟙 u ⊗ₘ assoc z₁ z₂ t)
local notation "B₁" => (𝟙 u ⊗ₘ braid (z₁ ⊗ z₂) t)
local notation "C₁" => (𝟙 u ⊗ₘ crossTop z₁ z₂ t)
local notation "R₁" => (𝟙 u ⊗ₘ runitInv t)
local notation "T₁" => (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ S))
local notation "Y₁" => ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S)
local notation "LS" => (lunitInv (u ⊗ t) ≫ (S ⊗ₘ 𝟙 (u ⊗ t)))
local notation "X₃" => (assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t)
local notation "A₂" => (assoc z₁ z₂ (u ⊗ t))
local notation "Ai₂" => (assocInv z₁ z₂ (u ⊗ t))
local notation "bZ" => (braid (z₁ ⊗ z₂) (u ⊗ t))
local notation "aZ" => (assoc u t (z₁ ⊗ z₂))
local notation "aiZ" => (assocInv u t (z₁ ⊗ z₂))
local notation "aI" => (assoc u t (unitObj B))
local notation "aiI" => (assocInv u t (unitObj B))
local notation "Rt" => (runitInv (u ⊗ t))
local notation "tlc" => (tensorLeftComp u (runitInv t) (𝟙 t ⊗ₘ S))
local notation "JL" => (jumpUnderCellL u t S)
local notation "θ₀" => (tlComp₁₂ u (assocUnitBraid z₁ z₂ t))
local notation "Core" => (jumpUnderStrandCore u t S)
local notation "ηa" => (assocUnit z₁ z₂ (u ⊗ t))
local notation "εZ" => (assocCounit u t (z₁ ⊗ z₂))
local notation "εI" => (assocCounit u t (unitObj B))
local notation "Hx" => (hexRVar₁ (z₁ ⊗ z₂) u t)
local notation "rOT" => (runitInvOfTensor u t)
local notation "tIL" => (tensorIdLeft u t S)
local notation "aN" => (assocNat (𝟙 u) (𝟙 t) S)
local notation "aIN" => (assocInvNat (𝟙 u) (𝟙 t) S)

/-- **The counit of `a_{u,t,−}` carried along `S`**: the inverse counit at `I` followed by the inverse naturality cells of
`a` and `a•` at `(U_u, U_t, S)` is the inverse counit at `Z` (`assocCounit_isModif` inverted). -/
theorem counitCarry_eq :
    (λ_ T₁).inv ≫ (εI).inv ▷ T₁ ≫ (α_ aiI aI T₁).hom ≫ aiI ◁ (aN).inv ≫ (α_ aiI Y₁ aZ).inv ≫ (aIN).inv ▷ aZ ≫
        (α_ T₁ aiZ aZ).hom =
      (ρ_ T₁).inv ≫ T₁ ◁ (εZ).inv := by
  have E : T₁ ◁ (εZ).hom ≫ (idNat T₁).hom = (compNat aIN aN).hom ≫ (εI).hom ▷ T₁ :=
    assocCounit_isModif (𝟙 u) (𝟙 t) S
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  rw [← Category.assoc, Iso.comp_inv_eq] at E
  rw [← cancel_mono (T₁ ◁ (εZ).hom ≫ (ρ_ T₁).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  rw [E]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

set_option maxHeartbeats 1000000 in
/-- The nested jump `nestedJumpTop` in normal form: the inserted unit of `a_{z₁,z₂,t}` under `U_u ⊗ −` cancels against
the merge after two exchanges, and the inserted unit of `a_{z₁,z₂,u⊗t}` moves to the end past the counit of `a_{u,t,Z}`
and `R̂(Z,u,t)⁻¹`. -/
theorem nestedJumpTop_hom_eq :
    (nestedJumpTop u t S).hom =
      (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫ (LS ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫ LS ◁ ((Hx).inv ▷ aZ) ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
  rw [nestedJumpTop, tlComp₁₂_jumpUnderTop, jumpUnderStrand_eq_core, mergeTop₂_eq_cells]
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc]
  calc _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ ((L₁ ≫ S₁) ◁ (θ₀).hom ≫ (Core).hom ▷ (A₁ ≫ C₁)) ⊗≫
        LS ◁ ((ηa).hom ▷ (X₃ ≫ A₁ ≫ C₁)) ⊗≫ (LS ≫ A₂ ≫ Ai₂ ≫ X₃) ◁ (θ₀).inv ⊗≫
        (LS ≫ A₂ ≫ Ai₂ ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫ (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ ((Core).hom ▷ B₁ ≫ (LS ≫ X₃) ◁ (θ₀).hom) ⊗≫
        LS ◁ ((ηa).hom ▷ (X₃ ≫ A₁ ≫ C₁)) ⊗≫ (LS ≫ A₂ ≫ Ai₂ ≫ X₃) ◁ (θ₀).inv ⊗≫
        (LS ≫ A₂ ≫ Ai₂ ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫ (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [whisker_exchange]
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫
        LS ◁ (𝟙 ((z₁ ⊗ z₂) ⊗ (u ⊗ t)) ◁ (X₃ ◁ (θ₀).hom) ≫ (ηa).hom ▷ (X₃ ≫ A₁ ≫ C₁)) ⊗≫
        (LS ≫ A₂ ≫ Ai₂ ≫ X₃) ◁ (θ₀).inv ⊗≫ (LS ≫ A₂ ≫ Ai₂ ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫
        (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫
        LS ◁ ((ηa).hom ▷ (X₃ ≫ B₁) ≫ (A₂ ≫ Ai₂) ◁ (X₃ ◁ (θ₀).hom)) ⊗≫
        (LS ≫ A₂ ≫ Ai₂ ≫ X₃) ◁ (θ₀).inv ⊗≫ (LS ≫ A₂ ≫ Ai₂ ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫
        (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [whisker_exchange]
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫ LS ◁ ((ηa).hom ▷ (X₃ ≫ B₁)) ⊗≫
        ((LS ≫ A₂ ≫ Ai₂ ≫ X₃) ◁ (θ₀).hom ≫ (LS ≫ A₂ ≫ Ai₂ ≫ X₃) ◁ (θ₀).inv) ⊗≫
        (LS ≫ A₂ ≫ Ai₂ ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫ (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫ LS ◁ ((ηa).hom ▷ (X₃ ≫ B₁)) ⊗≫
        𝟙 ((LS ≫ A₂ ≫ Ai₂ ≫ X₃) ≫ B₁) ⊗≫
        (LS ≫ A₂ ≫ Ai₂ ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫ (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [whiskerLeft_hom_inv]
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫
        LS ◁ ((ηa).hom ▷ ((X₃ ≫ B₁) ≫ 𝟙 (u ⊗ (t ⊗ (z₁ ⊗ z₂)))) ≫ (A₂ ≫ Ai₂) ◁ ((X₃ ≫ B₁) ◁ (εZ).inv)) ⊗≫
        (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫
        LS ◁ (𝟙 ((z₁ ⊗ z₂) ⊗ (u ⊗ t)) ◁ ((X₃ ≫ B₁) ◁ (εZ).inv) ≫ (ηa).hom ▷ ((X₃ ≫ B₁) ≫ (aiZ ≫ aZ))) ⊗≫
        (LS ≫ A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [← whisker_exchange]
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫ (LS ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫
        LS ◁ ((ηa).hom ▷ ((assocInv (z₁ ⊗ z₂) u t ≫ (braid (z₁ ⊗ z₂) u ⊗ₘ 𝟙 t) ≫ assoc u (z₁ ⊗ z₂) t ≫ B₁ ≫ aiZ) ≫ aZ) ≫
          (A₂ ≫ Ai₂) ◁ ((Hx).inv ▷ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫ (LS ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫
        LS ◁ (𝟙 ((z₁ ⊗ z₂) ⊗ (u ⊗ t)) ◁ ((Hx).inv ▷ aZ) ≫ (ηa).hom ▷ (bZ ≫ aZ)) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- The merged jump `mergedJumpTop` in normal form: the un-nesting letters of `topInsertUnnest'` and of
`jumpUnderCellSplit` compose to the counit of `a_{u,t,Z}` (`counitCarry_eq`), which then moves past the whiskered top jump
and the core. -/
theorem mergedJumpTop_hom_eq :
    (mergedJumpTop u t S).hom =
      (tlc).inv ⊗≫ (JL).hom ⊗≫ (Core).hom ▷ B₁ ⊗≫ (LS ≫ X₃ ≫ B₁) ◁ (εZ).inv ⊗≫ LS ◁ ((Hx).inv ▷ aZ) ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
  rw [mergedJumpTop, jumpUnderCell_tensor, jumpUnderCellSplit_eq_core, topInsertUnnest',
    runitInvTensor_eq_runitInvOfTensor]
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc]
  calc _ = (tlc).inv ⊗≫ (R₁ ◁ (εI).inv) ▷ T₁ ⊗≫ ((rOT).inv ▷ aI) ▷ T₁ ⊗≫ Rt ◁ (aN).inv ⊗≫
        (Rt ◁ (tIL).hom ≫ Rt ◁ (tIL).inv) ▷ aZ ⊗≫ ((rOT).hom ▷ Y₁) ▷ aZ ⊗≫ (R₁ ◁ (aIN).inv) ▷ aZ ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (R₁ ◁ (εI).inv) ▷ T₁ ⊗≫ ((rOT).inv ▷ aI) ▷ T₁ ⊗≫ Rt ◁ (aN).inv ⊗≫
        𝟙 (Rt ≫ Y₁) ▷ aZ ⊗≫ ((rOT).hom ▷ Y₁) ▷ aZ ⊗≫ (R₁ ◁ (aIN).inv) ▷ aZ ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [whiskerLeft_hom_inv]
    _ = (tlc).inv ⊗≫ (R₁ ◁ (εI).inv) ▷ T₁ ⊗≫ ((rOT).inv ▷ (aI ≫ T₁) ≫ Rt ◁ (aN).inv) ⊗≫
        ((rOT).hom ▷ Y₁) ▷ aZ ⊗≫ (R₁ ◁ (aIN).inv) ▷ aZ ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (R₁ ◁ (εI).inv) ▷ T₁ ⊗≫ ((R₁ ≫ aiI) ◁ (aN).inv ≫ (rOT).inv ▷ (Y₁ ≫ aZ)) ⊗≫
        ((rOT).hom ▷ Y₁) ▷ aZ ⊗≫ (R₁ ◁ (aIN).inv) ▷ aZ ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [← whisker_exchange]
    _ = (tlc).inv ⊗≫ (R₁ ◁ (εI).inv) ▷ T₁ ⊗≫ (R₁ ≫ aiI) ◁ (aN).inv ⊗≫
        ((rOT).inv ▷ (Y₁ ≫ aZ) ≫ (rOT).hom ▷ (Y₁ ≫ aZ)) ⊗≫ (R₁ ◁ (aIN).inv) ▷ aZ ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (R₁ ◁ (εI).inv) ▷ T₁ ⊗≫ (R₁ ≫ aiI) ◁ (aN).inv ⊗≫
        𝟙 ((R₁ ≫ aiI) ≫ (Y₁ ≫ aZ)) ⊗≫ (R₁ ◁ (aIN).inv) ▷ aZ ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [inv_hom_whiskerRight]
    _ = (tlc).inv ⊗≫
        R₁ ◁ ((λ_ T₁).inv ≫ (εI).inv ▷ T₁ ≫ (α_ aiI aI T₁).hom ≫ aiI ◁ (aN).inv ≫ (α_ aiI Y₁ aZ).inv ≫
          (aIN).inv ▷ aZ ≫ (α_ T₁ aiZ aZ).hom) ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ R₁ ◁ ((ρ_ T₁).inv ≫ T₁ ◁ (εZ).inv) ⊗≫
        (JL).hom ▷ aiZ ▷ aZ ⊗≫ (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [counitCarry_eq]
    _ = (tlc).inv ⊗≫ ((R₁ ≫ T₁) ◁ (εZ).inv ≫ (JL).hom ▷ (aiZ ≫ aZ)) ⊗≫
        (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ ((JL).hom ▷ 𝟙 (u ⊗ (t ⊗ (z₁ ⊗ z₂))) ≫ (L₁ ≫ S₁ ≫ B₁) ◁ (εZ).inv) ⊗≫
        (Core).hom ▷ (B₁ ≫ aiZ) ▷ aZ ⊗≫ (LS ◁ (Hx).inv) ▷ aZ ⊗≫
        LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫ 𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [whisker_exchange]
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ ((L₁ ≫ S₁) ◁ (B₁ ◁ (εZ).inv) ≫ (Core).hom ▷ (B₁ ≫ aiZ ≫ aZ)) ⊗≫
        (LS ◁ (Hx).inv) ▷ aZ ⊗≫ LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        bicategory
    _ = (tlc).inv ⊗≫ (JL).hom ⊗≫ ((Core).hom ▷ (B₁ ≫ 𝟙 (u ⊗ (t ⊗ (z₁ ⊗ z₂)))) ≫ (LS ≫ X₃) ◁ (B₁ ◁ (εZ).inv)) ⊗≫
        (LS ◁ (Hx).inv) ▷ aZ ⊗≫ LS ◁ ((ηa).hom ▷ (bZ ≫ aZ)) ⊗≫
        𝟙 (srcIns (u ⊗ t) S ≫ crossBlock₂ z₁ z₂ u t) := by
        rw [whisker_exchange]
    _ = _ := by bicategory


/-- **The nested jump is the jump under the bundle** (the top-strand instance of L1, from `jumpUnderCell_tensor`). -/
theorem nestedJumpTop_eq : nestedJumpTop u t S = mergedJumpTop u t S := by
  ext
  rw [nestedJumpTop_hom_eq, mergedJumpTop_hom_eq]

end NestedJumpProof

end NestedJump

end

end BraidedMonoidalBicategory
end Cattrace
