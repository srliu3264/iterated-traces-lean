import Cattrace.Bicategory.Monoidal.TensorWith

/-!
# The unitor slot laws of `(−) ⊗ U_V` and `U_X ⊗ (−)`

Toolkit bricks for `lem_pentrev_associahedron` (UE's plan, pieces P1 of L2/L2': the transport of `compUnit₂` nests and of the ⊗≫ glue
through the slot pseudofunctors `tensorRight V`, `tensorLeft X`). The companions of the landed slot laws `tensorRight_map₂_whiskerLeft_weak`,
`tensorRight_map₂_whiskerRight_weak` (TensorSlotLift), `tensorRight_map₂_associator(_inv)` (TensorSlotPasting), `tensorRight_map₂_leftUnitor_inv`
(PentagonInvPairTensorRight; also `SlotUnitForms.JumpSquares.tensorRightComp_map₂_leftUnitor_inv`, the same statement), their `tensorLeft` twins
(TensorSlotLift, TensorSlotPastingLeft) and `tensorRight_map₂_leftUnitor_inv_mirror` (PentagonInvPairTensorRightMirror; it IS the `tensorLeft` λ⁻¹
law, in the mirror's name). NOT restated here (landed, cite them): `⊗.map₂ ((ρ_ f).hom ×ₘ 𝟙 U_V)` = `SlotUnitForms.JumpSquares.tensorRightComp_map₂_rightUnitor_hom`
(Struct binder of its own, citable under Weak) and the two λ⁻¹ laws above. Stated here, the five that are missing: `⊗.map₂ ((λ_ f).hom ×ₘ 𝟙)`,
`⊗.map₂ ((ρ_ f).inv ×ₘ 𝟙)` and the three `𝟙 ×ₘ (−)` twins `(λ_ f).hom`, `(ρ_ f).hom`, `(ρ_ f).inv`, each read in the letters `tensorFun.mapId`,
`tensorRightComp`/`tensorLeftComp`.
PROOF IDEA (one template, `tensorRight_map₂_leftUnitor_inv` in PentagonInvPairTensorRight l. 40): `have h := (tensorRight V).map₂_left_unitor f`
(resp. `map₂_right_unitor`, `(tensorLeft X)`), `rw [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom] at h` (resp. `tensorLeft_mapComp_eq`,
`tensorLeft_mapId`), then `exact h` — the `tensorRight_map₂`/`tensorLeft_map₂` seam is rfl but `rw` does not cross it (ClosingSlotNormal lesson);
for the `.inv` forms `rw [← cancel_mono ((tensorRight V).map₂ (ρ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id,
Pseudofunctor.map₂_right_unitor]` then `simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]` (NOT `simp`:
the `tensorRight_mapComp` simp lemmas unfold the constraint). Binder `MonoidalBicategoryStruct`; namespace `Cattrace.MonoidalBicategory`.
Statements frozen by G3 hand DS 2026-11-15 (text protocol for G2); proofs by a G4 hand.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `⊗.map₂ ((λ_ f).hom ×ₘ 𝟙 U_V)` in the slot `(−) ⊗ U_V`: the inverse tensorator `χ⁻¹_{U_A,f}`, the unit constraint `ι_{A,V}` whiskered, `λ`.
`Pseudofunctor.map₂_left_unitor` of `tensorRight V` with `tensorRight_mapComp_eq`, `tensorRight_mapId`, closed by `exact` (module docstring). -/
theorem tensorRight_map₂_leftUnitor {A A' : B} (f : A ⟶ A') (V : B) :
    (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 V)) =
      (tensorRightComp (𝟙 A) f V).inv ≫ ((tensorFun B).mapId (A, V)).hom ▷ (f ⊗ₘ 𝟙 V) ≫ (λ_ (f ⊗ₘ 𝟙 V)).hom := by
  have h := (tensorRight V).map₂_left_unitor f
  rw [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_hom] at h
  exact h

/-- `⊗.map₂ ((ρ_ f).inv ×ₘ 𝟙 U_V)`: the landed `SlotUnitForms.JumpSquares.tensorRightComp_map₂_rightUnitor_hom` inverted (`cancel_mono` of
`⊗.map₂ ((ρ_ f).hom ×ₘ 𝟙)`, module docstring); the companion of `tensorRight_map₂_leftUnitor_inv` (PentagonInvPairTensorRight). -/
theorem tensorRight_map₂_rightUnitor_inv {A A' : B} (f : A ⟶ A') (V : B) :
    (tensorFun B).map₂ ((ρ_ f).inv ×ₘ 𝟙 (𝟙 V)) =
      (ρ_ (f ⊗ₘ 𝟙 V)).inv ≫ (f ⊗ₘ 𝟙 V) ◁ ((tensorFun B).mapId (A', V)).inv ≫ (tensorRightComp f (𝟙 A') V).hom := by
  have h : (tensorRight V).map₂ (ρ_ f).inv =
      (ρ_ ((tensorRight V).map f)).inv ≫ (tensorRight V).map f ◁ ((tensorRight V).mapId A').inv ≫
        ((tensorRight V).mapComp f (𝟙 A')).inv := by
    rw [← cancel_mono ((tensorRight V).map₂ (ρ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_right_unitor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  rw [tensorRight_mapComp_eq, tensorRight_mapId, Iso.symm_inv] at h
  exact h

/-- `⊗.map₂ (𝟙 U_X ×ₘ (λ_ f).hom)` in the slot `U_X ⊗ (−)`: `tensorLeftComp X (𝟙 A) f` inverted, `ι_{X,A}` whiskered, `λ`.
`Pseudofunctor.map₂_left_unitor` of `tensorLeft X` with `tensorLeft_mapComp_eq`, `tensorLeft_mapId`, closed by `exact` (module docstring);
the `.inv` form is the landed `tensorRight_map₂_leftUnitor_inv_mirror` (PentagonInvPairTensorRightMirror). -/
theorem tensorLeft_map₂_leftUnitor (X : B) {A A' : B} (f : A ⟶ A') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (λ_ f).hom) =
      (tensorLeftComp X (𝟙 A) f).inv ≫ ((tensorFun B).mapId (X, A)).hom ▷ (𝟙 X ⊗ₘ f) ≫ (λ_ (𝟙 X ⊗ₘ f)).hom := by
  have h := (tensorLeft X).map₂_left_unitor f
  rw [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom] at h
  exact h

/-- `⊗.map₂ (𝟙 U_X ×ₘ (ρ_ f).hom)` in the slot `U_X ⊗ (−)`: `tensorLeftComp X f (𝟙 A')` inverted, `ι_{X,A'}` under `U_X ⊗ f`, `ρ`
(`Pseudofunctor.map₂_right_unitor` of `tensorLeft X`, module docstring). -/
theorem tensorLeft_map₂_rightUnitor (X : B) {A A' : B} (f : A ⟶ A') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (ρ_ f).hom) =
      (tensorLeftComp X f (𝟙 A')).inv ≫ (𝟙 X ⊗ₘ f) ◁ ((tensorFun B).mapId (X, A')).hom ≫ (ρ_ (𝟙 X ⊗ₘ f)).hom := by
  have h := (tensorLeft X).map₂_right_unitor f
  rw [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom] at h
  exact h

/-- `⊗.map₂ (𝟙 U_X ×ₘ (ρ_ f).inv)`: `tensorLeft_map₂_rightUnitor` inverted (`cancel_mono`, module docstring). -/
theorem tensorLeft_map₂_rightUnitor_inv (X : B) {A A' : B} (f : A ⟶ A') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (ρ_ f).inv) =
      (ρ_ (𝟙 X ⊗ₘ f)).inv ≫ (𝟙 X ⊗ₘ f) ◁ ((tensorFun B).mapId (X, A')).inv ≫ (tensorLeftComp X f (𝟙 A')).hom := by
  have h : (tensorLeft X).map₂ (ρ_ f).inv =
      (ρ_ ((tensorLeft X).map f)).inv ≫ (tensorLeft X).map f ◁ ((tensorLeft X).mapId A').inv ≫
        ((tensorLeft X).mapComp f (𝟙 A')).inv := by
    rw [← cancel_mono ((tensorLeft X).map₂ (ρ_ f).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_right_unitor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  rw [tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_inv] at h
  exact h

end Cattrace.MonoidalBicategory
