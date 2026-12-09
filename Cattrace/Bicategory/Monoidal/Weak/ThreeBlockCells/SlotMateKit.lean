import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorSlotPastingLeft
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TensorMapUnitorSlots
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairTensorRightMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevRHS

/-!
# Mates and the slot `U_X ⊗ (−)`: the kit of R4b `openingsResidue_tail_pentagon_pair_z` (G1 hand RB, 2026-11-17)

Generic 2-cell algebra for the face proofs that compare a mated pentagon (the K5 cells of the three-block canonical form: `closeRebracket`,
`pentVar₂`, `pentShiftRight`, …) with the faces of the associahedron axiom, in the letters of Struct's (V1)–(V4) constructors
(`varSrcFirst`, `varTgtLast`, Struct.lean l. 170 ff.):
* the nested `hom_inv` cancellations the pastings need (`wl1_*`, `wl2_*`) — the cancellation of a left whiskering by an adjoint
  equivalence is the landed `whiskerLeft_injective_of_counit` (Bicategory/VerticalMate);
* `counit_insert_conj_assoc` (I1): an iso of the letter in front of a (V1) counit insertion passes through it; `unit_cancel_conj` (I2): a 2-cell on
  the letters in front of a (V4) unit cancellation passes through it; `mate_swap`: two faces sharing a letter `e` (created by the first at its
  end, consumed by the second at its front) equal the (V1) mate of the second followed by the (V4) mate of the first — the order of two faces
  flips when the letter between them is mated;
* the slot `U_X ⊗ (−)` carries (V1)/(V4) mates to the mates along the whiskered equivalence `U_X ⊗ e ⊣ U_X ⊗ e'` (`whiskerLeftEquivCounit X ε`,
  `whiskerLeftEquivUnit X η`) between the tensorators (`tensorLeft_map₂_varSrcFirst`, `tensorLeft_map₂_varTgtLast`), from the landed slot
  lemmas (TensorSlotLift, TensorSlotPastingLeft, TensorMapUnitorSlots, `tensorRight_map₂_leftUnitor_inv_mirror`, `tensorLeft_map₂_id_comp`);
* `tensorLeftComp_tensorLeftComp₃_inv(_assoc)`: `tensorLeftComp` against `tensorLeftComp₃⁻¹` is the inner split;
(`pentagonInvPair` as the (V1) mate, twice, of `π` is the landed `Cattrace.ShadowDatum.pentagonInvPair_hom_wrec`, EvalLinkAssocK2bBotA.)
No cast, no `sorry`. Namespace `Cattrace.MonoidalBicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

section Cancel

variable {C : Type u} [Bicategory.{w, v} C]

/-- `f ◁ g ◁ η.hom ≫ f ◁ g ◁ η.inv ≫ k = k` (two whiskerings deep). -/
theorem wl2_hom_inv_assoc {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') {K : a ⟶ d} {k : f ≫ g ≫ h ⟶ K} :
    f ◁ g ◁ η.hom ≫ f ◁ g ◁ η.inv ≫ k = k := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

/-- `f ◁ g ◁ η.inv ≫ f ◁ g ◁ η.hom ≫ k = k`. -/
theorem wl2_inv_hom_assoc {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ≅ h') {K : a ⟶ d} {k : f ≫ g ≫ h' ⟶ K} :
    f ◁ g ◁ η.inv ≫ f ◁ g ◁ η.hom ≫ k = k := by
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id, Category.id_comp]

/-- `f ◁ η.hom ≫ f ◁ η.inv ≫ k = k`. -/
theorem wl1_hom_inv_assoc {a b c : C} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') {K : a ⟶ c} {k : f ≫ h ⟶ K} :
    f ◁ η.hom ≫ f ◁ η.inv ≫ k = k := by
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- `f ◁ η.inv ≫ f ◁ η.hom ≫ k = k`. -/
theorem wl1_inv_hom_assoc {a b c : C} (f : a ⟶ b) {h h' : b ⟶ c} (η : h ≅ h') {K : a ⟶ c} {k : f ≫ h' ⟶ K} :
    f ◁ η.inv ≫ f ◁ η.hom ≫ k = k := by
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- (I1) An iso `φ` of the letter in front of a counit insertion passes through it: `φ ≫ [ε⁻¹ inserted on F'] ≫ e' ◁ (e ◁ φ⁻¹ ≫ R) ≫ k =
[ε⁻¹ inserted on F] ≫ e' ◁ R ≫ k`. -/
theorem counit_insert_conj_assoc {a b c : C} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b) {F F' : b ⟶ c} (φ : F ≅ F')
    {G : a ⟶ c} (R : e ≫ F ⟶ G) {K : b ⟶ c} {k : e' ≫ G ⟶ K} :
    φ.hom ≫ (λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ (e ◁ φ.inv ≫ R) ≫ k =
      (λ_ F).inv ≫ ε.inv ▷ F ≫ (α_ e' e F).hom ≫ e' ◁ R ≫ k := by
  have h := whisker_exchange ε.inv φ.hom
  calc φ.hom ≫ (λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ (e ◁ φ.inv ≫ R) ≫ k
      = (λ_ F).inv ≫ (𝟙 b ◁ φ.hom ≫ ε.inv ▷ F') ≫ (α_ e' e F').hom ≫ e' ◁ (e ◁ φ.inv ≫ R) ≫ k := by
        bicategory
    _ = (λ_ F).inv ≫ (ε.inv ▷ F ≫ (e' ≫ e) ◁ φ.hom) ≫ (α_ e' e F').hom ≫ e' ◁ (e ◁ φ.inv ≫ R) ≫ k := by
        rw [h]
    _ = (λ_ F).inv ≫ ε.inv ▷ F ≫ (α_ e' e F).hom ≫ e' ◁ (e ◁ φ.hom ≫ e ◁ φ.inv ≫ R) ≫ k := by
        bicategory
    _ = (λ_ F).inv ≫ ε.inv ▷ F ≫ (α_ e' e F).hom ≫ e' ◁ R ≫ k := by
        rw [wl1_hom_inv_assoc]

/-- (I2) A 2-cell `M` on the letters in front of a unit cancellation passes through it. -/
theorem unit_cancel_conj {a b c : C} {e : b ⟶ a} {e' : a ⟶ b} (η : 𝟙 b ≅ e ≫ e') {F G' : c ⟶ b} (M : F ⟶ G') :
    (M ▷ e) ▷ e' ≫ (α_ G' e e').hom ≫ G' ◁ η.inv ≫ (ρ_ G').hom =
      (α_ F e e').hom ≫ F ◁ η.inv ≫ (ρ_ F).hom ≫ M := by
  have h := whisker_exchange M η.inv
  calc (M ▷ e) ▷ e' ≫ (α_ G' e e').hom ≫ G' ◁ η.inv ≫ (ρ_ G').hom
      = (α_ F e e').hom ≫ (M ▷ (e ≫ e') ≫ G' ◁ η.inv) ≫ (ρ_ G').hom := by bicategory
    _ = (α_ F e e').hom ≫ (F ◁ η.inv ≫ M ▷ 𝟙 b) ≫ (ρ_ G').hom := by rw [← h]
    _ = (α_ F e e').hom ≫ F ◁ η.inv ≫ (ρ_ F).hom ≫ M := by bicategory

end Cancel


section MateSwap

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Mate swap**: a face `φ` creating the letter `e` at its end followed by a face `ψ` consuming `e` at its front equals the mate of `ψ`
along `e ⊣ e'` (counit `ε`, `e` moved to the target as `e'`) followed by the mate of `φ` (unit `η`, `e` moved to the source as `e'`). -/
theorem mate_swap {a b c d : C} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 b)
    (tri : e ◁ ε.inv ≫ (α_ e e' e).inv ≫ η.inv ▷ e = (ρ_ e).hom ≫ (λ_ e).inv)
    {A : d ⟶ b} {Bw : d ⟶ a} {Cw : b ⟶ c} {D : a ⟶ c} (φ : A ⟶ Bw ≫ e) (ψ : e ≫ Cw ⟶ D) :
    φ ▷ Cw ≫ (α_ Bw e Cw).hom ≫ Bw ◁ ψ =
      A ◁ ((λ_ Cw).inv ≫ ε.inv ▷ Cw ≫ (α_ e' e Cw).hom ≫ e' ◁ ψ) ≫ (α_ A e' D).inv ≫
        (φ ▷ e' ≫ (α_ Bw e e').hom ≫ Bw ◁ η.inv ≫ (ρ_ Bw).hom) ▷ D := by
  have h1 := whisker_exchange φ ((λ_ Cw).inv ≫ ε.inv ▷ Cw ≫ (α_ e' e Cw).hom ≫ e' ◁ ψ)
  have h2 := whisker_exchange η.inv ψ
  symm
  calc A ◁ ((λ_ Cw).inv ≫ ε.inv ▷ Cw ≫ (α_ e' e Cw).hom ≫ e' ◁ ψ) ≫ (α_ A e' D).inv ≫
        (φ ▷ e' ≫ (α_ Bw e e').hom ≫ Bw ◁ η.inv ≫ (ρ_ Bw).hom) ▷ D
      = A ◁ ((λ_ Cw).inv ≫ ε.inv ▷ Cw ≫ (α_ e' e Cw).hom ≫ e' ◁ ψ) ≫ φ ▷ (e' ≫ D) ≫
          (α_ (Bw ≫ e) e' D).inv ≫ (α_ Bw e e').hom ▷ D ≫ (Bw ◁ η.inv) ▷ D ≫ (ρ_ Bw).hom ▷ D := by
        bicategory
    _ = φ ▷ Cw ≫ (Bw ≫ e) ◁ ((λ_ Cw).inv ≫ ε.inv ▷ Cw ≫ (α_ e' e Cw).hom ≫ e' ◁ ψ) ≫
          (α_ (Bw ≫ e) e' D).inv ≫ (α_ Bw e e').hom ▷ D ≫ (Bw ◁ η.inv) ▷ D ≫ (ρ_ Bw).hom ▷ D := by
        rw [reassoc_of% h1]
    _ = φ ▷ Cw ≫ (α_ Bw e Cw).hom ≫ Bw ◁ (e ◁ (λ_ Cw).inv ≫ e ◁ ε.inv ▷ Cw ≫ e ◁ (α_ e' e Cw).hom ≫
          (α_ e e' (e ≫ Cw)).inv ≫ (e ≫ e') ◁ ψ ≫ η.inv ▷ D ≫ (λ_ D).hom) := by
        bicategory
    _ = φ ▷ Cw ≫ (α_ Bw e Cw).hom ≫ Bw ◁ (e ◁ (λ_ Cw).inv ≫ e ◁ ε.inv ▷ Cw ≫ e ◁ (α_ e' e Cw).hom ≫
          (α_ e e' (e ≫ Cw)).inv ≫ η.inv ▷ (e ≫ Cw) ≫ 𝟙 a ◁ ψ ≫ (λ_ D).hom) := by
        rw [reassoc_of% h2]
    _ = φ ▷ Cw ≫ (α_ Bw e Cw).hom ≫ Bw ◁ ((ρ_ e).inv ▷ Cw ≫ (e ◁ ε.inv ≫ (α_ e e' e).inv ≫ η.inv ▷ e) ▷ Cw ≫
          (λ_ e).hom ▷ Cw ≫ ψ) := by
        bicategory
    _ = φ ▷ Cw ≫ (α_ Bw e Cw).hom ≫ Bw ◁ ((ρ_ e).inv ▷ Cw ≫ ((ρ_ e).hom ≫ (λ_ e).inv) ▷ Cw ≫
          (λ_ e).hom ▷ Cw ≫ ψ) := by
        rw [tri]
    _ = φ ▷ Cw ≫ (α_ Bw e Cw).hom ≫ Bw ◁ ψ := by
        bicategory

end MateSwap

section SlotMates

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The slot `U_X ⊗ (−)` carries the (V1) mate of `θ` along `e ⊣ e'` (counit `ε`) to the (V1) mate of the slot lift of `θ` along
`U_X ⊗ e ⊣ U_X ⊗ e'` (counit `whiskerLeftEquivCounit X ε`), between the tensorators. -/
theorem tensorLeft_map₂_varSrcFirst (X : B) {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (ε : e' ≫ e ≅ 𝟙 b)
    {F' : b ⟶ c} {G : a ⟶ c} (θ : e ≫ F' ⟶ G) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((λ_ F').inv ≫ ε.inv ▷ F' ≫ (α_ e' e F').hom ≫ e' ◁ θ)) =
      (λ_ (𝟙 X ⊗ₘ F')).inv ≫ (whiskerLeftEquivCounit X ε).inv ▷ (𝟙 X ⊗ₘ F') ≫
        (α_ (𝟙 X ⊗ₘ e') (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ F')).hom ≫
        (𝟙 X ⊗ₘ e') ◁ ((tensorLeftComp X e F').hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ)) ≫ (tensorLeftComp X e' G).hom := by
  rw [tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorRight_map₂_leftUnitor_inv_mirror,
    tensorLeft_map₂_whiskerRight_weak, tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak]
  simp only [whiskerLeftEquivCounit, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc,
    Iso.hom_inv_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- The slot `U_X ⊗ (−)` carries the (V4) mate of `θ` along `e ⊣ e'` (unit `η`) to the (V4) mate of the slot lift of `θ` along
`U_X ⊗ e ⊣ U_X ⊗ e'` (unit `whiskerLeftEquivUnit X η`), between the tensorators. -/
theorem tensorLeft_map₂_varTgtLast (X : B) {a b c : B} {e : a ⟶ b} {e' : b ⟶ a} (η : 𝟙 a ≅ e ≫ e')
    {F : c ⟶ b} {G' : c ⟶ a} (θ : F ⟶ G' ≫ e) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (θ ▷ e' ≫ (α_ G' e e').hom ≫ G' ◁ η.inv ≫ (ρ_ G').hom)) =
      (tensorLeftComp X F e').inv ≫ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ) ≫ (tensorLeftComp X G' e).inv) ▷ (𝟙 X ⊗ₘ e') ≫
        (α_ (𝟙 X ⊗ₘ G') (𝟙 X ⊗ₘ e) (𝟙 X ⊗ₘ e')).hom ≫ (𝟙 X ⊗ₘ G') ◁ (whiskerLeftEquivUnit X η).inv ≫ (ρ_ (𝟙 X ⊗ₘ G')).hom := by
  rw [tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp, tensorLeft_map₂_whiskerRight_weak,
    tensorLeft_map₂_associator, tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_rightUnitor]
  simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight]

/-- `tensorLeftComp X s₁ (s₂ ≫ s₃)` followed by `tensorLeftComp₃⁻¹` is the inner split under `U_X ⊗ s₁`. -/
theorem tensorLeftComp_tensorLeftComp₃_inv (X : B) {Y Z W V : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) (s₃ : W ⟶ V) :
    (tensorLeftComp X s₁ (s₂ ≫ s₃)).hom ≫ (tensorLeftComp₃ X s₁ s₂ s₃).inv =
      (𝟙 X ⊗ₘ s₁) ◁ (tensorLeftComp X s₂ s₃).inv := by
  simp only [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv, Iso.hom_inv_id_assoc]

theorem tensorLeftComp_tensorLeftComp₃_inv_assoc (X : B) {Y Z W V : B} (s₁ : Y ⟶ Z) (s₂ : Z ⟶ W) (s₃ : W ⟶ V)
    {K : X ⊗ Y ⟶ X ⊗ V} (k : (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ⟶ K) :
    (tensorLeftComp X s₁ (s₂ ≫ s₃)).hom ≫ (tensorLeftComp₃ X s₁ s₂ s₃).inv ≫ k =
      (𝟙 X ⊗ₘ s₁) ◁ (tensorLeftComp X s₂ s₃).inv ≫ k := by
  simp only [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv, Category.assoc, Iso.hom_inv_id_assoc]

end SlotMates

end Cattrace.MonoidalBicategory
