import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKitRight
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# Mates, second kit: the key identity of a counit conjugation and the (V2)/(V3) mate swap (G1 hand RB, 2026-11-17; for R4b's head)

* `whiskerLeft_conj_counit_eq`: every 2-cell `θ : F ⟶ G` is its own conjugate by the counit of `e' ≫ e ≅ 𝟙`: `θ = λ⁻¹ ≫ ε⁻¹ ▷ F ≫ (e' ≫ e) ◁ θ ≫ ε ▷ G ≫ λ`
  (the key identity behind `whiskerLeft_injective_of_counit`, VerticalMate) — it strips a conjugation by `a•_{X,Y,(Z⊗W)⊗V}` from a chain;
* `mate_swap'`: the (V2)/(V3) twin of `mate_swap` (SlotMateKit): a face `φ` creating the letter `e` at its FRONT followed by a face `ψ` consuming `e`
  at its END equals the (V3) mate of `ψ` (unit `η`) followed by the (V4)… no: by the (V2) mate of `φ` (counit `ε`); the order of the two faces flips.
No cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Key identity of a counit conjugation**: `θ = λ⁻¹ ≫ ε⁻¹ ▷ F ≫ (e' ≫ e) ◁ θ ≫ ε ▷ G ≫ λ` (one `whisker_exchange`). -/
theorem whiskerLeft_conj_counit_eq {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) {F G : b ⟶ c} (θ : F ⟶ G) :
    θ = (λ_ F).inv ≫ ε.inv ▷ F ≫ (e' ≫ e) ◁ θ ≫ ε.hom ▷ G ≫ (λ_ G).hom := by
  rw [← whisker_exchange_assoc, inv_hom_whiskerRight_assoc, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Mate swap, (V2)/(V3) form**: `φ : A ⟶ e ≫ B` creates `e` at its front, `ψ : C ≫ e ⟶ D` consumes `e` at its end; then
`C ◁ φ ≫ α⁻¹ ≫ ψ ▷ B = (V3 ψ) ▷ A ≫ α ≫ D ◁ (V2 φ)` with `V3 ψ = ρ⁻¹ ≫ C ◁ η ≫ α⁻¹ ≫ ψ ▷ e'` and `V2 φ = e' ◁ φ ≫ α⁻¹ ≫ ε ▷ B ≫ λ`
(the left zigzag `η ▷ e ≫ α ≫ e ◁ ε = λ ≫ ρ⁻¹` of `e ⊣ e'`). -/
theorem mate_swap' {a b c d : C} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {A : a ⟶ c} {Bw : b ⟶ c} {Cw : d ⟶ a} {D : d ⟶ b} (φ : A ⟶ e ≫ Bw) (ψ : Cw ≫ e ⟶ D) :
    Cw ◁ φ ≫ (α_ Cw e Bw).inv ≫ ψ ▷ Bw =
      ((ρ_ Cw).inv ≫ Cw ◁ η.hom ≫ (α_ Cw e e').inv ≫ ψ ▷ e') ▷ A ≫ (α_ D e' A).hom ≫
        D ◁ (e' ◁ φ ≫ (α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom) := by
  have h1 := whisker_exchange ψ (e' ◁ φ)
  have h2 := whisker_exchange η.hom φ
  have h3 := whisker_exchange ψ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom)
  symm
  calc ((ρ_ Cw).inv ≫ Cw ◁ η.hom ≫ (α_ Cw e e').inv ≫ ψ ▷ e') ▷ A ≫ (α_ D e' A).hom ≫
        D ◁ (e' ◁ φ ≫ (α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom)
      = (ρ_ Cw).inv ▷ A ≫ (Cw ◁ η.hom) ▷ A ≫ (α_ Cw e e').inv ▷ A ≫ (α_ (Cw ≫ e) e' A).hom ≫
          (ψ ▷ (e' ≫ A) ≫ D ◁ (e' ◁ φ)) ≫ D ◁ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom) := by
        bicategory
    _ = (ρ_ Cw).inv ▷ A ≫ (Cw ◁ η.hom) ▷ A ≫ (α_ Cw e e').inv ▷ A ≫ (α_ (Cw ≫ e) e' A).hom ≫
          ((Cw ≫ e) ◁ (e' ◁ φ) ≫ ψ ▷ (e' ≫ (e ≫ Bw))) ≫ D ◁ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom) := by
        rw [← h1]
    _ = (ρ_ Cw).inv ▷ A ≫ (Cw ◁ η.hom) ▷ A ≫ (α_ Cw e e').inv ▷ A ≫ (α_ (Cw ≫ e) e' A).hom ≫
          (Cw ≫ e) ◁ (e' ◁ φ) ≫
          (ψ ▷ (e' ≫ (e ≫ Bw)) ≫ D ◁ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom)) := by
        bicategory
    _ = (ρ_ Cw).inv ▷ A ≫ (Cw ◁ η.hom) ▷ A ≫ (α_ Cw e e').inv ▷ A ≫ (α_ (Cw ≫ e) e' A).hom ≫
          (Cw ≫ e) ◁ (e' ◁ φ) ≫
          ((Cw ≫ e) ◁ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom) ≫ ψ ▷ Bw) := by
        rw [← h3]
    _ = (ρ_ Cw).inv ▷ A ≫ (α_ Cw (𝟙 a) A).hom ≫ Cw ◁ (η.hom ▷ A ≫ (e ≫ e') ◁ φ) ≫
          Cw ◁ ((α_ e e' (e ≫ Bw)).hom ≫ e ◁ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom)) ≫
          (α_ Cw e Bw).inv ≫ ψ ▷ Bw := by
        bicategory
    _ = (ρ_ Cw).inv ▷ A ≫ (α_ Cw (𝟙 a) A).hom ≫ Cw ◁ (𝟙 a ◁ φ ≫ η.hom ▷ (e ≫ Bw)) ≫
          Cw ◁ ((α_ e e' (e ≫ Bw)).hom ≫ e ◁ ((α_ e' e Bw).inv ≫ ε.hom ▷ Bw ≫ (λ_ Bw).hom)) ≫
          (α_ Cw e Bw).inv ≫ ψ ▷ Bw := by
        rw [← h2]
    _ = Cw ◁ φ ≫ Cw ◁ ((λ_ e).inv ▷ Bw ≫ (η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) ▷ Bw ≫ (ρ_ e).hom ▷ Bw) ≫
          (α_ Cw e Bw).inv ≫ ψ ▷ Bw := by
        bicategory
    _ = Cw ◁ φ ≫ Cw ◁ ((λ_ e).inv ▷ Bw ≫ ((λ_ e).hom ≫ (ρ_ e).inv) ▷ Bw ≫ (ρ_ e).hom ▷ Bw) ≫
          (α_ Cw e Bw).inv ≫ ψ ▷ Bw := by
        rw [tri]
    _ = Cw ◁ φ ≫ (α_ Cw e Bw).inv ≫ ψ ▷ Bw := by
        bicategory

end Generic

section WhiskeredAdjunctions

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit of an adjunction carried by `U_W ⊗ (−)`, when the adjunction's unit is the iso `η`: `whiskerLeftEquivUnit W η`. -/
theorem tensorLeft_mapAdjunction_unit_eq (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {η : 𝟙 X ≅ f ≫ g}
    (h : adj.unit = η.hom) : ((tensorLeft W).mapAdjunction adj).unit = (whiskerLeftEquivUnit W η).hom := by
  rw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapId, tensorLeft_mapComp_eq, Iso.symm_hom, tensorLeft_map₂, h]
  simp only [whiskerLeftEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rfl

/-- The counit of an adjunction carried by `U_W ⊗ (−)`, when the adjunction's counit is the iso `ε`: `whiskerLeftEquivCounit W ε`. -/
theorem tensorLeft_mapAdjunction_counit_eq (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {ε : g ≫ f ≅ 𝟙 Y}
    (h : adj.counit = ε.hom) : ((tensorLeft W).mapAdjunction adj).counit = (whiskerLeftEquivCounit W ε).hom := by
  rw [tensorLeft_mapAdjunction_counit, h]
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rfl

/-- The unit of an adjunction carried by `(−) ⊗ U_W`, when the adjunction's unit is the iso `η`: `whiskerRightEquivUnit η W`. -/
theorem tensorRight_mapAdjunction_unit_eq (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {η : 𝟙 X ≅ f ≫ g}
    (h : adj.unit = η.hom) : ((tensorRight W).mapAdjunction adj).unit = (whiskerRightEquivUnit η W).hom := by
  rw [tensorRight_mapAdjunction_unit, h]
  simp only [whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rfl

/-- The counit of an adjunction carried by `(−) ⊗ U_W`, when the adjunction's counit is the iso `ε`: `whiskerRightEquivCounit ε W`. -/
theorem tensorRight_mapAdjunction_counit_eq (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {ε : g ≫ f ≅ 𝟙 Y}
    (h : adj.counit = ε.hom) : ((tensorRight W).mapAdjunction adj).counit = (whiskerRightEquivCounit ε W).hom := by
  rw [tensorRight_mapAdjunction_counit, h]
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rfl

/-- The left triangle identity of `U_W ⊗ f ⊣ U_W ⊗ g` in the letters `whiskerLeftEquivUnit`/`whiskerLeftEquivCounit`
(the hypothesis `hLT` of `whiskerLeft_leftCancel`, EquivalenceCancelSection). -/
theorem whiskerLeftEquiv_leftZigzag (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {η : 𝟙 X ≅ f ≫ g}
    {ε : g ≫ f ≅ 𝟙 Y} (hη : adj.unit = η.hom) (hε : adj.counit = ε.hom) :
    leftZigzag (whiskerLeftEquivUnit W η).hom (whiskerLeftEquivCounit W ε).hom =
      (λ_ (𝟙 W ⊗ₘ f)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).inv := by
  have h := ((tensorLeft W).mapAdjunction adj).left_triangle
  rwa [tensorLeft_mapAdjunction_unit_eq W adj hη, tensorLeft_mapAdjunction_counit_eq W adj hε] at h

/-- The left triangle identity of `f ⊗ U_W ⊣ g ⊗ U_W` in the letters `whiskerRightEquivUnit`/`whiskerRightEquivCounit`. -/
theorem whiskerRightEquiv_leftZigzag (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {η : 𝟙 X ≅ f ≫ g}
    {ε : g ≫ f ≅ 𝟙 Y} (hη : adj.unit = η.hom) (hε : adj.counit = ε.hom) :
    leftZigzag (whiskerRightEquivUnit η W).hom (whiskerRightEquivCounit ε W).hom =
      (λ_ (f ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 W)).inv := by
  have h := ((tensorRight W).mapAdjunction adj).left_triangle
  rwa [tensorRight_mapAdjunction_unit_eq W adj hη, tensorRight_mapAdjunction_counit_eq W adj hε] at h

/-- The right triangle identity of `U_W ⊗ f ⊣ U_W ⊗ g`. -/
theorem whiskerLeftEquiv_rightZigzag (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {η : 𝟙 X ≅ f ≫ g}
    {ε : g ≫ f ≅ 𝟙 Y} (hη : adj.unit = η.hom) (hε : adj.counit = ε.hom) :
    rightZigzag (whiskerLeftEquivUnit W η).hom (whiskerLeftEquivCounit W ε).hom =
      (ρ_ (𝟙 W ⊗ₘ g)).hom ≫ (λ_ (𝟙 W ⊗ₘ g)).inv := by
  have h := ((tensorLeft W).mapAdjunction adj).right_triangle
  rwa [tensorLeft_mapAdjunction_unit_eq W adj hη, tensorLeft_mapAdjunction_counit_eq W adj hε] at h

/-- The right triangle identity of `f ⊗ U_W ⊣ g ⊗ U_W`. -/
theorem whiskerRightEquiv_rightZigzag (W : B) {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) {η : 𝟙 X ≅ f ≫ g}
    {ε : g ≫ f ≅ 𝟙 Y} (hη : adj.unit = η.hom) (hε : adj.counit = ε.hom) :
    rightZigzag (whiskerRightEquivUnit η W).hom (whiskerRightEquivCounit ε W).hom =
      (ρ_ (g ⊗ₘ 𝟙 W)).hom ≫ (λ_ (g ⊗ₘ 𝟙 W)).inv := by
  have h := ((tensorRight W).mapAdjunction adj).right_triangle
  rwa [tensorRight_mapAdjunction_unit_eq W adj hη, tensorRight_mapAdjunction_counit_eq W adj hε] at h

end WhiskeredAdjunctions

section SlotMatesV2V3

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot `(−) ⊗ U_W` carries the (V2) mate `e' ◁ θ ≫ α⁻¹ ≫ ε ▷ G' ≫ λ` of `θ : F ⟶ e ≫ G'` to the (V2) mate of the slot lift along
`e ⊗ U_W ⊣ e' ⊗ U_W` (counit `whiskerRightEquivCounit ε W`), between the tensorators. -/
theorem tensorRight_map₂_varTgtFirst {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b)
    {F : a ⟶ c} {G' : b ⟶ c} (θ : F ⟶ e ≫ G') (W : B) :
    (tensorFun B).map₂ ((e' ◁ θ ≫ (α_ e' e G').inv ≫ ε.hom ▷ G' ≫ (λ_ G').hom) ×ₘ 𝟙 (𝟙 W)) =
      (tensorRightComp e' F W).inv ≫ (e' ⊗ₘ 𝟙 W) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W)) ≫ (tensorRightComp e G' W).inv) ≫
        (α_ (e' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W) (G' ⊗ₘ 𝟙 W)).inv ≫ (whiskerRightEquivCounit ε W).hom ▷ (G' ⊗ₘ 𝟙 W) ≫
        (λ_ (G' ⊗ₘ 𝟙 W)).hom := by
  rw [tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_whiskerLeft_weak,
    tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak, tensorRight_map₂_leftUnitor]
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- The slot `(−) ⊗ U_W` carries the (V3) mate `ρ⁻¹ ≫ F' ◁ η ≫ α⁻¹ ≫ θ ▷ e'` of `θ : F' ≫ e ⟶ G` to the (V3) mate of the slot lift along
`e ⊗ U_W ⊣ e' ⊗ U_W` (unit `whiskerRightEquivUnit η W`), between the tensorators. -/
theorem tensorRight_map₂_varSrcLast {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e')
    {F' : c ⟶ a} {G : c ⟶ b} (θ : F' ≫ e ⟶ G) (W : B) :
    (tensorFun B).map₂ (((ρ_ F').inv ≫ F' ◁ η.hom ≫ (α_ F' e e').inv ≫ θ ▷ e') ×ₘ 𝟙 (𝟙 W)) =
      (ρ_ (F' ⊗ₘ 𝟙 W)).inv ≫ (F' ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivUnit η W).hom ≫
        (α_ (F' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W) (e' ⊗ₘ 𝟙 W)).inv ≫
        ((tensorRightComp F' e W).hom ≫ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W))) ▷ (e' ⊗ₘ 𝟙 W) ≫ (tensorRightComp G e' W).hom := by
  rw [tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_comp_slot, tensorRight_map₂_rightUnitor_inv,
    tensorRight_map₂_whiskerLeft_weak, tensorRight_map₂_associator_inv, tensorRight_map₂_whiskerRight_weak]
  simp only [whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]

end SlotMatesV2V3

end Cattrace.MonoidalBicategory
