import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCasts
import Cattrace.Bicategory.Monoidal.Gray.InterchangerComp
import Cattrace.Bicategory.Monoidal.Gray.InterchangerNaturality
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-!
# The quasistrict cast calculus, part 3: the interchanger laws in cast form

DAG node `lem_quasistrict_cast_calculus` (a part, `lean.parts`; the tool module is `Cattrace.Bicategory.Monoidal.Quasistrict`).
G2's pair-swap proofs reduce to words in the interchanger `Σ_{f,k} = interchanger f k : (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k) ≅
(𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')` and need its laws with every coherence cell written as an `eqToHom` of a named 1-cell equation.
Under the quasistrict fields every monoidal bicategory of the library is a Gray monoid (`MonoidalBicategory.isGrayMonoid`), so
the Gray-monoid laws of the landed modules apply; this module restates them in that cast form and adds the 2-cell slides.

## Inventory: what the landed `Gray/*` modules already give (all under `[IsGrayMonoid B]`, hence available after
`open scoped Cattrace.Quasistrict` or `attribute [local instance] MonoidalBicategory.isGrayMonoid`; namespace
`Cattrace.MonoidalBicategory`)

* (GM1, `Gray.InterchangerNaturality`) `interchanger_naturality_left (α : f ⟶ f') k : ⊗.map₂ (α ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ k) ≫
  Σ_{f',k}.hom = Σ_{f,k}.hom ≫ (𝟙 X ⊗ₘ k) ◁ ⊗.map₂ (α ×ₘ 𝟙 (𝟙 Y'))` and `interchanger_naturality_right f (β : k ⟶ k')`: plain
  equations, no cast needed; used as they are.
* (GM2, `Gray.InterchangerComp`) `interchanger_comp_left f f' k`, `interchanger_comp_right f k k'`: the composition laws, written
  with Mathlib's `⊗≫` (coherence isomorphisms) and two `eqToHom`s. Restated below as (C) with `≫` and `eqToHom` only.
* (GM3, `Gray`) `interchanger_id_left_hom X k p`, `interchanger_id_right_hom f Y p` (`Σ` at an identity is `eqToHom p`), and the tool
  module's `isCast_interchanger_id_fst/snd`, `isCast_interchanger_eqToHom_fst/snd`, `isCast_interchanger_braid_fst/snd` (QS.3).
* (GM4, `Gray.InterchangerTensor`) `interchanger_tensorHom_id_heq f k Z`, `id_tensorHom_interchanger_heq Z f k`,
  `interchanger_tensorHom_id_id_tensorHom_heq f Z k`: the triple-tensor compatibilities as `HEq` (the two sides live in the
  hom-categories of `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)`, different 0-cells). Restated below as (D), conjugated by cast 1-cells.
* (`Gray.InterchangerHom`) `interchanger_hom_eq f g : Σ_{f,g}.hom = χ⁻¹ ≫ ⊗.map₂ (eqToHom _) ≫ χ`.

## What this module adds

* **Transport** (strict 2-category): `whiskerLeft_whiskerRight_of_heq` — a heterogeneous equality of 2-cells `θ : a ⟶ b` (over
  `P ⟶ Q`) and `θ' : a' ⟶ b'` (over `P' ⟶ Q'`) is the equation `(e ◁ θ) ▷ e' = eqToHom pa ≫ θ' ≫ eqToHom pb.symm` for cast
  1-cells `e : P' ⟶ P`, `e' : Q ⟶ Q'` and the 1-cell equations `pa : (e ≫ a) ≫ e' = a'`, `pb`; `whiskerLeft_whiskerRight_eqToHom_of_heq`
  is the instance `e = eqToHom`, `e' = eqToHom`.
* **(C)** `interchanger_comp_left_eqToHom`, `interchanger_comp_right_eqToHom`: `Σ_{f ⊙ f',k}.hom = eqToHom q₁ ≫ (f ⊗ₘ 𝟙 Y) ◁ Σ_{f',k}.hom ≫
  eqToHom q₂ ≫ Σ_{f,k}.hom ▷ (f' ⊗ₘ 𝟙 Y') ≫ eqToHom q₃` (`q₁ = comp_tensorHom_id_comp_eq`, `q₂ = Strict.assoc`,
  `q₃ = comp_id_tensorHom_comp_eq`), and the mirror (`id_tensorHom_comp_comp_eq`, `comp_comp_id_tensorHom_eq`).
* **(D)** the three GM4 compatibilities with the cast 1-cells `eqToHom (tensorObj_assoc ..)` whiskered on the two sides
  (`interchanger_tensorHom_id_eqToHom_conj`, `id_tensorHom_interchanger_eqToHom_conj`, `interchanger_tensorHom_id_id_tensorHom_eqToHom_conj`)
  and the same with `assocInv`/`assoc` as the conjugating 1-cells (`…_assoc_conj`; `assoc_eqToHom`, `assocInv_eqToHom`), each with its
  two named 1-cell equations (`…_src_eq`, `…_tgt_eq`).
* **(F)** 2-cell slides through the structure 1-cells, from `StrongTrans.naturality_naturality` and the cast naturality cells:
  through the braiding (QS.2, `braidNat_id_snd/fst_hom_eqToHom`): `tensor_map₂_id_whiskerRight_braid`, `id_tensor_map₂_whiskerRight_braid`;
  through `assoc`, `assocInv` (`assocNat_hom_eqToHom`, `assocInvNat_hom_eqToHom`, any 1-cells): `tensor_map₂_whiskerRight_assoc`,
  `tensor_map₂_whiskerRight_assocInv`; through `lunit`, `runit`: `id_tensor_map₂_whiskerRight_lunit`, `tensor_map₂_id_whiskerRight_runit`.
* **(G)** the interchanger as a tensorator cell, for G4's kit. `Σ_{f,g}` is a cast iff the tensorator `χ_{(𝟙 X,g),(f,𝟙 Y')}` is, and iff
  `blockInterchange f g` is: G3's `isCast_interchanger_of_tensor_mapComp`, `isCast_tensor_mapComp_of_interchanger`,
  `isCast_blockInterchange_of_interchanger`, `isCast_interchanger_of_blockInterchange` (`SlotUnitForms.XiRebrConjCastIc`, landed
  2026-10-30 21:12Z, imported here; stated under `[BraidedMonoidalBicategory B]`, so the `mapComp` forms below are too); the
  compatibility with the strict `⊗`-associativity is (D) read as cast transfer: a cast `Σ_{f,g}` gives casts `Σ_{𝟙 p ⊗ f, g}`
  (`isCast_interchanger_id_tensorHom_left_of`), `Σ_{f, g ⊗ 𝟙 q}` (`isCast_interchanger_tensorHom_id_right_of`), and `Σ_{f ⊗ 𝟙 q, g}` is a
  cast iff `Σ_{f, 𝟙 q ⊗ g}` is (`isCast_interchanger_tensorHom_id_middle_iff`; a strand between `f` and `g` is not removed by (D) —
  QS.3 gives the braid case, `isCast_tensor_mapComp_braid_tensorHom_id_middle`); the same in `mapComp` form
  (`isCast_tensor_mapComp_id_tensorHom_left_of`, `…_tensorHom_id_right_of`, `…_tensorHom_id_middle_iff`, `…_id_tensorHom_braid_left`).
  `blockInterchange f g = (interchanger f g).symm` holds by definition (`blockInterchange_eq_interchanger_symm`; G3's module has the
  cast transfers, not the equation), so the
  `blockInterchange` whisker laws are the inverses of (D): `id_tensorHom_blockInterchange_eqToHom_conj`,
  `blockInterchange_tensorHom_id_eqToHom_conj`, `blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj`
  (`whiskerLeft_whiskerRight_inv_of_hom` inverts a conjugation equation; `isCast_of_eqToHom_whiskerLeft_whiskerRight` reflects casts
  through cast whiskerings). Imports `QuasistrictCasts` for `IsCast.of_comp_left/right`, `IsCast.of_eq`.
  No σ-block field anywhere in this module.

Names avoid those of `Cattrace.Bicategory.Monoidal.QuasistrictInterchanger` (Schommer-Pries's Lemma 2.29), which is not imported.
No `sorry`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Quasistrict`: composition diagrammatic, `X ⊗ Y`, `f ⊗ₘ g`, `⊗.map₂ (α ×ₘ β)` for `⊗` on a pair of
2-cells, `b_{X,Y} = braid X Y`. The instances `Bicategory.Strict B`, `IsGrayMonoid B` are local to the proofs; nothing here is a
global simp lemma or an instance.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

/-! ### Transport of a 2-cell along equalities of its 0-cells -/

section Transport

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- A heterogeneous equality of 2-cells over equal 0-cells is the equation of the casts whiskered on both sides: for cast
1-cells `e : P' ⟶ P`, `e' : Q ⟶ Q'` and the 1-cell equations `pa`, `pb`, `(e ◁ θ) ▷ e' = eqToHom pa ≫ θ' ≫ eqToHom pb.symm`. -/
theorem whiskerLeft_whiskerRight_of_heq {P P' Q Q' : B} (hP : P = P') (hQ : Q = Q') {e : P' ⟶ P} {e' : Q ⟶ Q'}
    (he : e = eqToHom hP.symm) (he' : e' = eqToHom hQ) {a b : P ⟶ Q} {a' b' : P' ⟶ Q'} {θ : a ⟶ b} {θ' : a' ⟶ b'}
    (h : HEq θ θ') (pa : (e ≫ a) ≫ e' = a') (pb : (e ≫ b) ≫ e' = b') :
    (e ◁ θ) ▷ e' = eqToHom pa ≫ θ' ≫ eqToHom pb.symm := by
  subst he; subst he'; subst hP; subst hQ
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id] at pa pb
  subst pa; subst pb
  rw [eq_of_heq h]
  simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]

/-- The transport with the casts `eqToHom` themselves as the conjugating 1-cells. -/
theorem whiskerLeft_whiskerRight_eqToHom_of_heq {P P' Q Q' : B} (hP : P = P') (hQ : Q = Q') {a b : P ⟶ Q} {a' b' : P' ⟶ Q'}
    {θ : a ⟶ b} {θ' : a' ⟶ b'} (h : HEq θ θ') (pa : (eqToHom hP.symm ≫ a) ≫ eqToHom hQ = a')
    (pb : (eqToHom hP.symm ≫ b) ≫ eqToHom hQ = b') :
    (eqToHom hP.symm ◁ θ) ▷ eqToHom hQ = eqToHom pa ≫ θ' ≫ eqToHom pb.symm :=
  whiskerLeft_whiskerRight_of_heq hP hQ rfl rfl h pa pb

/-- Whiskering by casts on both sides reflects casts (strict 2-category). -/
theorem isCast_of_eqToHom_whiskerLeft_whiskerRight {P P' Q Q' : B} (hP : P' = P) (hQ : Q = Q') {a b : P ⟶ Q} {θ : a ⟶ b}
    (h : IsCast ((eqToHom hP ◁ θ) ▷ eqToHom hQ)) : IsCast θ := by
  subst hP; subst hQ
  simp only [eqToHom_refl, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h
  exact IsCast.of_comp_right (IsCast.eqToHom _) (IsCast.of_comp_left (IsCast.eqToHom _) h)

end Transport

section TransportInv

variable {B : Type u} [Bicategory.{w, v} B]

/-- The inverse of a conjugation equation of 2-isomorphisms: from `(e ◁ α.hom) ▷ e' = eqToHom pa ≫ β.hom ≫ eqToHom pb.symm` to
`(e ◁ α.inv) ▷ e' = eqToHom pb ≫ β.inv ≫ eqToHom pa.symm` (any bicategory). -/
theorem whiskerLeft_whiskerRight_inv_of_hom {P Q P' Q' : B} {e : P' ⟶ P} {e' : Q ⟶ Q'} {a b : P ⟶ Q} {a' b' : P' ⟶ Q'}
    {α : a ≅ b} {β : a' ≅ b'} {pa : (e ≫ a) ≫ e' = a'} {pb : (e ≫ b) ≫ e' = b'}
    (h : (e ◁ α.hom) ▷ e' = eqToHom pa ≫ β.hom ≫ eqToHom pb.symm) :
    (e ◁ α.inv) ▷ e' = eqToHom pb ≫ β.inv ≫ eqToHom pa.symm := by
  have h' : whiskerRightIso (whiskerLeftIso e α) e' = eqToIso pa ≪≫ β ≪≫ eqToIso pb.symm := Iso.ext h
  have := congrArg Iso.inv h'
  simpa using this

end TransportInv

/-! ### (C) The interchanger of a composite, with `≫` and casts only (GM2 restated) -/

section Comp

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `q₁` of `interchanger_comp_left_eqToHom`: `((f ⊙ f') ⊗ U_Y) ⊙ (U_{X''} ⊗ k) = (f ⊗ U_Y) ⊙ ((f' ⊗ U_Y) ⊙ (U_{X''} ⊗ k))`
(cubical `comp_tensorHom_id`, strict associativity). -/
theorem comp_tensorHom_id_comp_eq {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    ((f ≫ f') ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ k) = (f ⊗ₘ 𝟙 Y) ≫ ((f' ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ k)) := by
  rw [comp_tensorHom_id, Bicategory.Strict.assoc]

/-- `q₃` of `interchanger_comp_left_eqToHom`: `((U_X ⊗ k) ⊙ (f ⊗ U_{Y'})) ⊙ (f' ⊗ U_{Y'}) = (U_X ⊗ k) ⊙ ((f ⊙ f') ⊗ U_{Y'})`. -/
theorem comp_id_tensorHom_comp_eq {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (f' ⊗ₘ 𝟙 Y') = (𝟙 X ⊗ₘ k) ≫ ((f ≫ f') ⊗ₘ 𝟙 Y') := by
  rw [comp_tensorHom_id, Bicategory.Strict.assoc]

/-- `q₁` of `interchanger_comp_right_eqToHom`: `(f ⊗ U_Y) ⊙ (U_{X'} ⊗ (k ⊙ k')) = ((f ⊗ U_Y) ⊙ (U_{X'} ⊗ k)) ⊙ (U_{X'} ⊗ k')`. -/
theorem id_tensorHom_comp_comp_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ (k ≫ k')) = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ (𝟙 X' ⊗ₘ k') := by
  rw [id_tensorHom_comp, Bicategory.Strict.assoc]

/-- `q₃` of `interchanger_comp_right_eqToHom`: `(U_X ⊗ k) ⊙ ((U_X ⊗ k') ⊙ (f ⊗ U_{Y''})) = (U_X ⊗ (k ⊙ k')) ⊙ (f ⊗ U_{Y''})`. -/
theorem comp_comp_id_tensorHom_eq {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    (𝟙 X ⊗ₘ k) ≫ ((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y'')) = (𝟙 X ⊗ₘ (k ≫ k')) ≫ (f ⊗ₘ 𝟙 Y'') := by
  rw [id_tensorHom_comp, Bicategory.Strict.assoc]

/-- **(C, left)** `Σ_{f ⊙ f',k}` is the pasting of `Σ_{f',k}` (whiskered by `f ⊗ U_Y`) and `Σ_{f,k}` (whiskered by `f' ⊗ U_{Y'}`),
with the three casts written out (`Gray.InterchangerComp.interchanger_comp_left` with its `⊗≫` expanded, `B` strict). -/
theorem interchanger_comp_left_eqToHom {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    (interchanger (f ≫ f') k).hom =
      eqToHom (comp_tensorHom_id_comp_eq f f' k) ≫ (f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).hom ≫
        eqToHom (Bicategory.Strict.assoc (f ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ k) (f' ⊗ₘ 𝟙 Y')).symm ≫
        (interchanger f k).hom ▷ (f' ⊗ₘ 𝟙 Y') ≫ eqToHom (comp_id_tensorHom_comp_eq f f' k) := by
  rw [interchanger_comp_left]
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.id_whiskerRight, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, Category.id_comp, eqToHom_trans, eqToHom_trans_assoc]

/-- **(C, right)** `Σ_{f,k ⊙ k'}` is the pasting of `Σ_{f,k}` (whiskered by `U_{X'} ⊗ k'`) and `Σ_{f,k'}` (whiskered by `U_X ⊗ k`),
with the casts written out (`interchanger_comp_right` expanded). -/
theorem interchanger_comp_right_eqToHom {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    (interchanger f (k ≫ k')).hom =
      eqToHom (id_tensorHom_comp_comp_eq f k k') ≫ (interchanger f k).hom ▷ (𝟙 X' ⊗ₘ k') ≫
        eqToHom (Bicategory.Strict.assoc (𝟙 X ⊗ₘ k) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ k')) ≫
        (𝟙 X ⊗ₘ k) ◁ (interchanger f k').hom ≫ eqToHom (comp_comp_id_tensorHom_eq f k k') := by
  rw [interchanger_comp_right]
  simp only [bicategoricalComp, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso, whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.id_whiskerRight, Iso.trans_hom, Iso.symm_hom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, Category.id_comp, eqToHom_trans, eqToHom_trans_assoc]

end MonoidalBicategory

end Comp

/-! ### (D) The triple-tensor compatibilities (GM4 restated), conjugated by the cast 1-cells of `tensorObj_assoc` -/

section Tensor

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! #### (D-i) `Σ_{f,k} ⊗ U_Z` against `Σ_{f, k ⊗ U_Z}` -/

/-- The source 1-cells of (D-i): `a⁻¹ ⊙ (((f ⊗ U_Y) ⊙ (U_{X'} ⊗ k)) ⊗ U_Z) ⊙ a = (f ⊗ U_{Y⊗Z}) ⊙ (U_{X'} ⊗ (k ⊗ U_Z))`, the casts
written as `eqToHom (tensorObj_assoc ..)`. -/
theorem interchanger_tensorHom_id_src_eq {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (eqToHom (tensorObj_assoc X Y Z).symm ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⊗ₘ 𝟙 Z)) ≫ eqToHom (tensorObj_assoc X' Y' Z) =
      (f ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (k ⊗ₘ 𝟙 Z)) := by
  rw [comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom_id_assoc]; simp

/-- The target 1-cells of (D-i). -/
theorem interchanger_tensorHom_id_tgt_eq {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (eqToHom (tensorObj_assoc X Y Z).symm ≫ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ⊗ₘ 𝟙 Z)) ≫ eqToHom (tensorObj_assoc X' Y' Z) =
      (𝟙 X ⊗ₘ (k ⊗ₘ 𝟙 Z)) ≫ (f ⊗ₘ 𝟙 (Y' ⊗ Z)) := by
  rw [comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom_id_assoc]; simp

/-- The source 1-cells of (D-i), with `a^•`, `a` as the casts. -/
theorem interchanger_tensorHom_id_src_eq_assoc {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (assocInv X Y Z ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ⊗ₘ 𝟙 Z)) ≫ assoc X' Y' Z = (f ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (k ⊗ₘ 𝟙 Z)) := by
  rw [assocInv_eqToHom, assoc_eqToHom]; exact interchanger_tensorHom_id_src_eq f k Z

/-- The target 1-cells of (D-i), with `a^•`, `a` as the casts. -/
theorem interchanger_tensorHom_id_tgt_eq_assoc {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (assocInv X Y Z ≫ (((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ⊗ₘ 𝟙 Z)) ≫ assoc X' Y' Z = (𝟙 X ⊗ₘ (k ⊗ₘ 𝟙 Z)) ≫ (f ⊗ₘ 𝟙 (Y' ⊗ Z)) := by
  rw [assocInv_eqToHom, assoc_eqToHom]; exact interchanger_tensorHom_id_tgt_eq f k Z

/-- **(D-i)** `Σ_{f,k} ⊗ U_Z`, conjugated by the casts `(X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)`, is `Σ_{f, k ⊗ U_Z}`
(`Gray.InterchangerTensor.interchanger_tensorHom_id_heq`, transported). -/
theorem interchanger_tensorHom_id_eqToHom_conj {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (eqToHom (tensorObj_assoc X Y Z).symm ◁ (tensorFun B).map₂ ((interchanger f k).hom ×ₘ 𝟙 (𝟙 Z))) ▷
        eqToHom (tensorObj_assoc X' Y' Z) =
      eqToHom (interchanger_tensorHom_id_src_eq f k Z) ≫ (interchanger f (k ⊗ₘ 𝟙 Z)).hom ≫
        eqToHom (interchanger_tensorHom_id_tgt_eq f k Z).symm :=
  whiskerLeft_whiskerRight_eqToHom_of_heq (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y' Z)
    (interchanger_tensorHom_id_heq f k Z) (interchanger_tensorHom_id_src_eq f k Z) (interchanger_tensorHom_id_tgt_eq f k Z)

/-- (D-i) with `a^•`, `a` as the conjugating 1-cells. -/
theorem interchanger_tensorHom_id_assoc_conj {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (assocInv X Y Z ◁ (tensorFun B).map₂ ((interchanger f k).hom ×ₘ 𝟙 (𝟙 Z))) ▷ assoc X' Y' Z =
      eqToHom (interchanger_tensorHom_id_src_eq_assoc f k Z) ≫ (interchanger f (k ⊗ₘ 𝟙 Z)).hom ≫
        eqToHom (interchanger_tensorHom_id_tgt_eq_assoc f k Z).symm :=
  whiskerLeft_whiskerRight_of_heq (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y' Z) (assocInv_eqToHom X Y Z)
    (assoc_eqToHom X' Y' Z) (interchanger_tensorHom_id_heq f k Z) (interchanger_tensorHom_id_src_eq_assoc f k Z)
    (interchanger_tensorHom_id_tgt_eq_assoc f k Z)

/-! #### (D-ii) `U_Z ⊗ Σ_{f,k}` against `Σ_{U_Z ⊗ f, k}` -/

/-- The source 1-cells of (D-ii): `a ⊙ (U_Z ⊗ ((f ⊗ U_Y) ⊙ (U_{X'} ⊗ k))) ⊙ a⁻¹ = ((U_Z ⊗ f) ⊗ U_Y) ⊙ (U_{Z⊗X'} ⊗ k)`. -/
theorem id_tensorHom_interchanger_src_eq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc Z X Y) ≫ (𝟙 Z ⊗ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)))) ≫ eqToHom (tensorObj_assoc Z X' Y').symm =
      ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ (𝟙 (Z ⊗ X') ⊗ₘ k) := by
  rw [id_tensorHom_comp, id_tensorHom_id_assoc, ← id_tensorHom_id Z X', tensorHom_assoc]; simp

/-- The target 1-cells of (D-ii). -/
theorem id_tensorHom_interchanger_tgt_eq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc Z X Y) ≫ (𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))) ≫ eqToHom (tensorObj_assoc Z X' Y').symm =
      (𝟙 (Z ⊗ X) ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y') := by
  rw [id_tensorHom_comp, id_tensorHom_id_assoc, ← id_tensorHom_id Z X, tensorHom_assoc]; simp

theorem id_tensorHom_interchanger_src_eq_assoc (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (assoc Z X Y ≫ (𝟙 Z ⊗ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)))) ≫ assocInv Z X' Y' = ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ (𝟙 (Z ⊗ X') ⊗ₘ k) := by
  rw [assocInv_eqToHom, assoc_eqToHom]; exact id_tensorHom_interchanger_src_eq Z f k

theorem id_tensorHom_interchanger_tgt_eq_assoc (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (assoc Z X Y ≫ (𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))) ≫ assocInv Z X' Y' = (𝟙 (Z ⊗ X) ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y') := by
  rw [assocInv_eqToHom, assoc_eqToHom]; exact id_tensorHom_interchanger_tgt_eq Z f k

/-- **(D-ii)** `U_Z ⊗ Σ_{f,k}`, conjugated by the casts `Z ⊗ (X ⊗ Y) = (Z ⊗ X) ⊗ Y`, is `Σ_{U_Z ⊗ f, k}`
(`id_tensorHom_interchanger_heq`, transported). -/
theorem id_tensorHom_interchanger_eqToHom_conj (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc Z X Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).hom)) ▷
        eqToHom (tensorObj_assoc Z X' Y').symm =
      eqToHom (id_tensorHom_interchanger_src_eq Z f k) ≫ (interchanger (𝟙 Z ⊗ₘ f) k).hom ≫
        eqToHom (id_tensorHom_interchanger_tgt_eq Z f k).symm :=
  whiskerLeft_whiskerRight_eqToHom_of_heq (tensorObj_assoc Z X Y).symm (tensorObj_assoc Z X' Y').symm
    (id_tensorHom_interchanger_heq Z f k) (id_tensorHom_interchanger_src_eq Z f k) (id_tensorHom_interchanger_tgt_eq Z f k)

/-- (D-ii) with `a`, `a^•` as the conjugating 1-cells. -/
theorem id_tensorHom_interchanger_assoc_conj (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (assoc Z X Y ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).hom)) ▷ assocInv Z X' Y' =
      eqToHom (id_tensorHom_interchanger_src_eq_assoc Z f k) ≫ (interchanger (𝟙 Z ⊗ₘ f) k).hom ≫
        eqToHom (id_tensorHom_interchanger_tgt_eq_assoc Z f k).symm :=
  whiskerLeft_whiskerRight_of_heq (tensorObj_assoc Z X Y).symm (tensorObj_assoc Z X' Y').symm (assoc_eqToHom Z X Y)
    (assocInv_eqToHom Z X' Y') (id_tensorHom_interchanger_heq Z f k) (id_tensorHom_interchanger_src_eq_assoc Z f k)
    (id_tensorHom_interchanger_tgt_eq_assoc Z f k)

/-! #### (D-iii) `Σ_{f ⊗ U_Z, k}` against `Σ_{f, U_Z ⊗ k}` -/

/-- The source 1-cells of (D-iii): `a⁻¹ ⊙ (((f ⊗ U_Z) ⊗ U_Y) ⊙ (U_{X'⊗Z} ⊗ k)) ⊙ a = (f ⊗ U_{Z⊗Y}) ⊙ (U_{X'} ⊗ (U_Z ⊗ k))`. -/
theorem interchanger_tensorHom_id_id_tensorHom_src_eq {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc X Z Y).symm ≫ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ k))) ≫ eqToHom (tensorObj_assoc X' Z Y') =
      (f ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k)) := by
  rw [tensorHom_id_id_assoc, ← id_tensorHom_id X' Z, tensorHom_assoc]; simp

/-- The target 1-cells of (D-iii). -/
theorem interchanger_tensorHom_id_id_tensorHom_tgt_eq {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc X Z Y).symm ≫ ((𝟙 (X ⊗ Z) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y'))) ≫ eqToHom (tensorObj_assoc X' Z Y') =
      (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ (f ⊗ₘ 𝟙 (Z ⊗ Y')) := by
  rw [tensorHom_id_id_assoc, ← id_tensorHom_id X Z, tensorHom_assoc]; simp

theorem interchanger_tensorHom_id_id_tensorHom_src_eq_assoc {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (assocInv X Z Y ≫ (((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y) ≫ (𝟙 (X' ⊗ Z) ⊗ₘ k))) ≫ assoc X' Z Y' = (f ⊗ₘ 𝟙 (Z ⊗ Y)) ≫ (𝟙 X' ⊗ₘ (𝟙 Z ⊗ₘ k)) := by
  rw [assocInv_eqToHom, assoc_eqToHom]; exact interchanger_tensorHom_id_id_tensorHom_src_eq f Z k

theorem interchanger_tensorHom_id_id_tensorHom_tgt_eq_assoc {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (assocInv X Z Y ≫ ((𝟙 (X ⊗ Z) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 Y'))) ≫ assoc X' Z Y' = (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ k)) ≫ (f ⊗ₘ 𝟙 (Z ⊗ Y')) := by
  rw [assocInv_eqToHom, assoc_eqToHom]; exact interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k

/-- **(D-iii)** `Σ_{f ⊗ U_Z, k}`, conjugated by the casts `(X ⊗ Z) ⊗ Y = X ⊗ (Z ⊗ Y)`, is `Σ_{f, U_Z ⊗ k}`
(`interchanger_tensorHom_id_id_tensorHom_heq`, transported). -/
theorem interchanger_tensorHom_id_id_tensorHom_eqToHom_conj {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc X Z Y).symm ◁ (interchanger (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y') =
      eqToHom (interchanger_tensorHom_id_id_tensorHom_src_eq f Z k) ≫ (interchanger f (𝟙 Z ⊗ₘ k)).hom ≫
        eqToHom (interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k).symm :=
  whiskerLeft_whiskerRight_eqToHom_of_heq (tensorObj_assoc X Z Y) (tensorObj_assoc X' Z Y')
    (interchanger_tensorHom_id_id_tensorHom_heq f Z k) (interchanger_tensorHom_id_id_tensorHom_src_eq f Z k)
    (interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k)

/-- (D-iii) with `a^•`, `a` as the conjugating 1-cells. -/
theorem interchanger_tensorHom_id_id_tensorHom_assoc_conj {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (assocInv X Z Y ◁ (interchanger (f ⊗ₘ 𝟙 Z) k).hom) ▷ assoc X' Z Y' =
      eqToHom (interchanger_tensorHom_id_id_tensorHom_src_eq_assoc f Z k) ≫ (interchanger f (𝟙 Z ⊗ₘ k)).hom ≫
        eqToHom (interchanger_tensorHom_id_id_tensorHom_tgt_eq_assoc f Z k).symm :=
  whiskerLeft_whiskerRight_of_heq (tensorObj_assoc X Z Y) (tensorObj_assoc X' Z Y') (assocInv_eqToHom X Z Y)
    (assoc_eqToHom X' Z Y') (interchanger_tensorHom_id_id_tensorHom_heq f Z k)
    (interchanger_tensorHom_id_id_tensorHom_src_eq_assoc f Z k) (interchanger_tensorHom_id_id_tensorHom_tgt_eq_assoc f Z k)

end MonoidalBicategory

end Tensor

/-! ### (F) 2-cell slides through the structure 1-cells (`StrongTrans.naturality_naturality` with the cast naturality cells) -/

section Slides

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A triple of 2-cells slides through `a`: `((α ⊗ β) ⊗ γ) ▷ a_{X',Y',Z'} = cast ≫ a_{X,Y,Z} ◁ (α ⊗ (β ⊗ γ)) ≫ cast`
(`a_{(f,g,h)}` a cast at any 1-cells, GM2). -/
theorem tensor_map₂_whiskerRight_assoc {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'}
    (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) ▷ assoc X' Y' Z' =
      eqToHom (tensorHom_assoc_comp_assoc a b c) ≫ assoc X Y Z ◁ (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) ≫
        eqToHom (tensorHom_assoc_comp_assoc a' b' c').symm := by
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) ▷ assoc X' Y' Z' ≫ (assocNat a' b' c').hom =
      (assocNat a b c).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) :=
    (assocEquiv B).hom.naturality_naturality (α ×ₘ (β ×ₘ γ) : (a ×ₘ (b ×ₘ c)) ⟶ (a' ×ₘ (b' ×ₘ c')))
  rw [assocNat_hom_eqToHom, assocNat_hom_eqToHom, comp_eqToHom_iff] at h
  rw [h, Category.assoc]

/-- A triple of 2-cells slides through `a^•` (`(a^•)_{(f,g,h)}` a cast, GM2). -/
theorem tensor_map₂_whiskerRight_assocInv {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'}
    (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) ▷ assocInv X' Y' Z' =
      eqToHom (tensorHom_assoc_comp_assocInv a b c) ≫ assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) ≫
        eqToHom (tensorHom_assoc_comp_assocInv a' b' c').symm := by
  have h : (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) ▷ assocInv X' Y' Z' ≫ (assocInvNat a' b' c').hom =
      (assocInvNat a b c).hom ≫ assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) :=
    (assocEquiv B).inv.naturality_naturality (α ×ₘ (β ×ₘ γ) : (a ×ₘ (b ×ₘ c)) ⟶ (a' ×ₘ (b' ×ₘ c')))
  rw [assocInvNat_hom_eqToHom, assocInvNat_hom_eqToHom, comp_eqToHom_iff] at h
  rw [h, Category.assoc]

/-- A 2-cell slides through `L`: `(U_I ⊗ α) ▷ L_{X'} = cast ≫ L_X ◁ α ≫ cast` (`L_f` a cast, GM2). -/
theorem id_tensor_map₂_whiskerRight_lunit {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') :
    (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ▷ lunit X' =
      eqToHom (id_tensorHom_comp_lunit a) ≫ lunit X ◁ α ≫ eqToHom (id_tensorHom_comp_lunit a').symm := by
  have h : (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ▷ lunit X' ≫ (lunitNat a').hom = (lunitNat a).hom ≫ lunit X ◁ α :=
    (lunitEquiv B).hom.naturality_naturality α
  rw [lunitNat_hom_eqToHom, lunitNat_hom_eqToHom, comp_eqToHom_iff] at h
  rw [h, Category.assoc]

/-- A 2-cell slides through `R`: `(α ⊗ U_I) ▷ R_{X'} = cast ≫ R_X ◁ α ≫ cast` (`R_f` a cast, GM2). -/
theorem tensor_map₂_id_whiskerRight_runit {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') :
    (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit X' =
      eqToHom (tensorHom_id_comp_runit a) ≫ runit X ◁ α ≫ eqToHom (tensorHom_id_comp_runit a').symm := by
  have h : (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit X' ≫ (runitNat a').hom = (runitNat a).hom ≫ runit X ◁ α :=
    (runitEquiv B).hom.naturality_naturality α
  rw [runitNat_hom_eqToHom, runitNat_hom_eqToHom, comp_eqToHom_iff] at h
  rw [h, Category.assoc]

end MonoidalBicategory

end Slides

section BraidSlides

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

/-- `⊗ ∘ swap` on a pair of 2-cells, by definition. -/
theorem braidTarget_map₂ {X X' Y Y' : B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (α : f ⟶ f') (β : g ⟶ g') :
    (braidTarget B (tensorFun B)).map₂ (α ×ₘ β : (f ×ₘ g) ⟶ (f' ×ₘ g')) =
      (tensorFun B).map₂ (β ×ₘ α : (g ×ₘ f) ⟶ (g' ×ₘ f')) := rfl

/-- **(F, left strand)** (QS.2) A 2-cell on the left strand slides through the braiding:
`(θ ⊗ U_Y) ▷ b_{X',Y} = eqToHom ≫ b_{X,Y} ◁ (U_Y ⊗ θ) ≫ eqToHom`, the casts being `braid_natural_id_snd`. -/
theorem tensor_map₂_id_whiskerRight_braid {X X' Y : B} {f f' : X ⟶ X'} (θ : f ⟶ f') :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y)) ▷ braid X' Y =
      eqToHom (braid_natural_id_snd f) ≫ braid X Y ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ θ) ≫
        eqToHom (braid_natural_id_snd f').symm := by
  have h : (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 Y)) ▷ braid X' Y ≫ (braidNat f' (𝟙 Y)).hom =
      (braidNat f (𝟙 Y)).hom ≫ braid X Y ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ θ) :=
    (braidEquiv B).hom.naturality_naturality (θ ×ₘ 𝟙 (𝟙 Y) : (f ×ₘ 𝟙 Y) ⟶ (f' ×ₘ 𝟙 Y))
  rw [braidNat_id_snd_hom_eqToHom, braidNat_id_snd_hom_eqToHom, comp_eqToHom_iff] at h
  rw [h, Category.assoc]

/-- **(F, right strand)** (QS.2) `(U_X ⊗ θ) ▷ b_{X,Y'} = eqToHom ≫ b_{X,Y} ◁ (θ ⊗ U_X) ≫ eqToHom`, the casts `braid_natural_id_fst`. -/
theorem id_tensor_map₂_whiskerRight_braid {X Y Y' : B} {g g' : Y ⟶ Y'} (θ : g ⟶ g') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ braid X Y' =
      eqToHom (braid_natural_id_fst g) ≫ braid X Y ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X)) ≫
        eqToHom (braid_natural_id_fst g').symm := by
  have h : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ▷ braid X Y' ≫ (braidNat (𝟙 X) g').hom =
      (braidNat (𝟙 X) g).hom ≫ braid X Y ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 X)) :=
    (braidEquiv B).hom.naturality_naturality (𝟙 (𝟙 X) ×ₘ θ : (𝟙 X ×ₘ g) ⟶ (𝟙 X ×ₘ g'))
  rw [braidNat_id_fst_hom_eqToHom, braidNat_id_fst_hom_eqToHom, comp_eqToHom_iff] at h
  rw [h, Category.assoc]

end BraidedMonoidalBicategory

end BraidSlides

/-! ### (G) The interchanger as a tensorator cell: whisker laws for G4's cast kit -/

section Whisker

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `blockInterchange f g = Σ_{f,g}⁻¹` (any monoidal bicategory: both are `χ⁻¹_{(𝟙,g),(f,𝟙)} ; ⊗(λ_f ; ρ_f⁻¹, ρ_g ; λ_g⁻¹) ; χ_{(f,𝟙),(𝟙,g)}`). -/
theorem blockInterchange_eq_interchanger_symm {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    blockInterchange f g = (interchanger f g).symm := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, interchanger, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]; rfl

theorem blockInterchange_hom_eq_interchanger_inv {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).hom = (interchanger f g).inv := by rw [blockInterchange_eq_interchanger_symm]; rfl

/-! #### Cast transfer along (D) -/

/-- A cast `Σ_{f,k}` gives a cast `Σ_{𝟙 Z ⊗ f, k}` ((D-ii): `U_Z ⊗ Σ_{f,k}` is a cast, conjugated by casts). -/
theorem isCast_interchanger_id_tensorHom_left_of (Z : B) {X X' Y Y' : B} {f : X ⟶ X'} {k : Y ⟶ Y'}
    (h : IsCastIso (interchanger f k)) : IsCastIso (interchanger (𝟙 Z ⊗ₘ f) k) :=
  IsCast.of_comp_right (IsCast.eqToHom _) (IsCast.of_comp_left (IsCast.eqToHom _)
    (IsCast.of_eq (id_tensorHom_interchanger_eqToHom_conj Z f k).symm
      (((IsCastIso.tensor_map₂_prod (IsCastIso.refl (𝟙 Z)) h).whiskerLeftIso _).whiskerRightIso _)))

/-- A cast `Σ_{f,k}` gives a cast `Σ_{f, k ⊗ 𝟙 Z}` ((D-i)). -/
theorem isCast_interchanger_tensorHom_id_right_of {X X' Y Y' : B} {f : X ⟶ X'} {k : Y ⟶ Y'} (Z : B)
    (h : IsCastIso (interchanger f k)) : IsCastIso (interchanger f (k ⊗ₘ 𝟙 Z)) :=
  IsCast.of_comp_right (IsCast.eqToHom _) (IsCast.of_comp_left (IsCast.eqToHom _)
    (IsCast.of_eq (interchanger_tensorHom_id_eqToHom_conj f k Z).symm
      (((IsCastIso.tensor_map₂_prod h (IsCastIso.refl (𝟙 Z))).whiskerLeftIso _).whiskerRightIso _)))

/-- `Σ_{f ⊗ 𝟙 Z, k}` is a cast iff `Σ_{f, 𝟙 Z ⊗ k}` is ((D-iii)); the strand `Z` between `f` and `k` is not removed by (D) alone. -/
theorem isCast_interchanger_tensorHom_id_middle_iff {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    IsCastIso (interchanger (f ⊗ₘ 𝟙 Z) k) ↔ IsCastIso (interchanger f (𝟙 Z ⊗ₘ k)) := by
  constructor
  · intro h
    exact IsCast.of_comp_right (IsCast.eqToHom _) (IsCast.of_comp_left (IsCast.eqToHom _)
      (IsCast.of_eq (interchanger_tensorHom_id_id_tensorHom_eqToHom_conj f Z k).symm
        ((h.whiskerLeftIso _).whiskerRightIso _)))
  · intro h
    exact isCast_of_eqToHom_whiskerLeft_whiskerRight (tensorObj_assoc X Z Y).symm (tensorObj_assoc X' Z Y')
      (IsCast.of_eq (interchanger_tensorHom_id_id_tensorHom_eqToHom_conj f Z k)
        ((IsCast.eqToHom _).comp (h.comp (IsCast.eqToHom _))))

/-! #### `blockInterchange` whiskered: the inverses of (D) -/

/-- (D-ii) for `blockInterchange = Σ⁻¹`: `U_Z ⊗ blockInterchange f k`, conjugated by the casts, is `blockInterchange (𝟙 Z ⊗ f) k`. -/
theorem id_tensorHom_blockInterchange_eqToHom_conj (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc Z X Y) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (blockInterchange f k).hom)) ▷
        eqToHom (tensorObj_assoc Z X' Y').symm =
      eqToHom (id_tensorHom_interchanger_tgt_eq Z f k) ≫ (blockInterchange (𝟙 Z ⊗ₘ f) k).hom ≫
        eqToHom (id_tensorHom_interchanger_src_eq Z f k).symm := by
  rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
  exact whiskerLeft_whiskerRight_inv_of_hom
    (α := (tensorFun B).map₂Iso (a := (Z, X ⊗ Y)) (b := (Z, X' ⊗ Y')) (Iso.prod (Iso.refl (𝟙 Z)) (interchanger f k)))
    (β := interchanger (𝟙 Z ⊗ₘ f) k) (id_tensorHom_interchanger_eqToHom_conj Z f k)

/-- (D-i) for `blockInterchange`: `blockInterchange f k ⊗ U_Z`, conjugated, is `blockInterchange f (k ⊗ 𝟙 Z)`. -/
theorem blockInterchange_tensorHom_id_eqToHom_conj {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    (eqToHom (tensorObj_assoc X Y Z).symm ◁ (tensorFun B).map₂ ((blockInterchange f k).hom ×ₘ 𝟙 (𝟙 Z))) ▷
        eqToHom (tensorObj_assoc X' Y' Z) =
      eqToHom (interchanger_tensorHom_id_tgt_eq f k Z) ≫ (blockInterchange f (k ⊗ₘ 𝟙 Z)).hom ≫
        eqToHom (interchanger_tensorHom_id_src_eq f k Z).symm := by
  rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
  exact whiskerLeft_whiskerRight_inv_of_hom
    (α := (tensorFun B).map₂Iso (a := (X ⊗ Y, Z)) (b := (X' ⊗ Y', Z)) (Iso.prod (interchanger f k) (Iso.refl (𝟙 Z))))
    (β := interchanger f (k ⊗ₘ 𝟙 Z)) (interchanger_tensorHom_id_eqToHom_conj f k Z)

/-- (D-iii) for `blockInterchange`: `blockInterchange (f ⊗ 𝟙 Z) k`, conjugated, is `blockInterchange f (𝟙 Z ⊗ k)`. -/
theorem blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    (eqToHom (tensorObj_assoc X Z Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y') =
      eqToHom (interchanger_tensorHom_id_id_tensorHom_tgt_eq f Z k) ≫ (blockInterchange f (𝟙 Z ⊗ₘ k)).hom ≫
        eqToHom (interchanger_tensorHom_id_id_tensorHom_src_eq f Z k).symm := by
  rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
  exact whiskerLeft_whiskerRight_inv_of_hom (α := interchanger (f ⊗ₘ 𝟙 Z) k) (β := interchanger f (𝟙 Z ⊗ₘ k))
    (interchanger_tensorHom_id_id_tensorHom_eqToHom_conj f Z k)

end MonoidalBicategory

end Whisker

section WhiskerBraid

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

/-! #### The same for the tensorator cell `χ_{(𝟙 X,g),(f,𝟙 Y')}` (G4's form), through G3's `isCast_tensor_mapComp_of_interchanger` /
`isCast_interchanger_of_tensor_mapComp` (`XiRebrConjCastIc`, `[BraidedMonoidalBicategory B]`) -/

/-- A cast `χ_{(𝟙 X,g),(f,𝟙 Y')}` gives a cast `χ_{(𝟙 (p ⊗ X),g),(𝟙 p ⊗ f,𝟙 Y')}` (the left factor whiskered by `𝟙 p ⊗ −`). -/
theorem isCast_tensor_mapComp_id_tensorHom_left_of (p : B) {X X' Y Y' : B} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y'))) :
    IsCastIso ((tensorFun B).mapComp (𝟙 (p ⊗ X) ×ₘ g) ((𝟙 p ⊗ₘ f) ×ₘ 𝟙 Y')) :=
  isCast_tensor_mapComp_of_interchanger _ _
    (isCast_interchanger_id_tensorHom_left_of p (isCast_interchanger_of_tensor_mapComp f g h))

/-- A cast `χ_{(𝟙 X,g),(f,𝟙 Y')}` gives a cast `χ_{(𝟙 X, g ⊗ 𝟙 q),(f, 𝟙 (Y' ⊗ q))}` (the right factor whiskered by `− ⊗ 𝟙 q`). -/
theorem isCast_tensor_mapComp_tensorHom_id_right_of {X X' Y Y' : B} {f : X ⟶ X'} {g : Y ⟶ Y'} (q : B)
    (h : IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y'))) :
    IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ (g ⊗ₘ 𝟙 q)) (f ×ₘ 𝟙 (Y' ⊗ q))) :=
  isCast_tensor_mapComp_of_interchanger _ _
    (isCast_interchanger_tensorHom_id_right_of q (isCast_interchanger_of_tensor_mapComp f g h))

/-- `χ_{(𝟙 (X ⊗ q),g),(f ⊗ 𝟙 q,𝟙 Y')}` is a cast iff `χ_{(𝟙 X, 𝟙 q ⊗ g),(f, 𝟙 (q ⊗ Y'))}` is (the strand `q` in the middle). -/
theorem isCast_tensor_mapComp_tensorHom_id_middle_iff {X X' Y Y' : B} (f : X ⟶ X') (q : B) (g : Y ⟶ Y') :
    IsCastIso ((tensorFun B).mapComp (𝟙 (X ⊗ q) ×ₘ g) ((f ⊗ₘ 𝟙 q) ×ₘ 𝟙 Y')) ↔
      IsCastIso ((tensorFun B).mapComp (𝟙 X ×ₘ (𝟙 q ⊗ₘ g)) (f ×ₘ 𝟙 (q ⊗ Y'))) :=
  ⟨fun h => isCast_tensor_mapComp_of_interchanger _ _
      ((isCast_interchanger_tensorHom_id_middle_iff f q g).1 (isCast_interchanger_of_tensor_mapComp _ _ h)),
    fun h => isCast_tensor_mapComp_of_interchanger _ _
      ((isCast_interchanger_tensorHom_id_middle_iff f q g).2 (isCast_interchanger_of_tensor_mapComp _ _ h))⟩

/-- (QS.3, whiskered on the left) `χ_{(𝟙 (p ⊗ (a ⊗ b)), g),(𝟙 p ⊗ b_{a,b}, 𝟙 Y')}` is a cast. -/
theorem isCast_tensor_mapComp_id_tensorHom_braid_left (p : B) {Y Y' a b : B} (g : Y ⟶ Y') :
    IsCastIso ((tensorFun B).mapComp (𝟙 (p ⊗ (a ⊗ b)) ×ₘ g) ((𝟙 p ⊗ₘ braid a b) ×ₘ 𝟙 Y')) :=
  isCast_tensor_mapComp_id_tensorHom_left_of p (isCast_tensor_mapComp_braid_fst (𝟙 (a ⊗ b)) g (𝟙 Y'))

/-- (QS.3, a strand in the middle) `χ_{(𝟙 ((a ⊗ b) ⊗ q), g),(b_{a,b} ⊗ 𝟙 q, 𝟙 Y')}` is a cast: by (D-iii) it is `Σ_{b_{a,b}, 𝟙 q ⊗ g}`,
a cast by QS.3 at any second argument. -/
theorem isCast_tensor_mapComp_braid_tensorHom_id_middle (q : B) {Y Y' a b : B} (g : Y ⟶ Y') :
    IsCastIso ((tensorFun B).mapComp (𝟙 ((a ⊗ b) ⊗ q) ×ₘ g) ((braid a b ⊗ₘ 𝟙 q) ×ₘ 𝟙 Y')) :=
  (isCast_tensor_mapComp_tensorHom_id_middle_iff (braid a b) q g).2
    (isCast_tensor_mapComp_of_interchanger _ _ (isCast_interchanger_braid_fst (𝟙 q ⊗ₘ g)))

end BraidedMonoidalBicategory

end WhiskerBraid

end Cattrace
