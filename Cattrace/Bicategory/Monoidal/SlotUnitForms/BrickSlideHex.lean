import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-! # The slide of a sink over a strand against the W-bundle bricks (part `SlotUnitForms.BrickSlideHex`, DRAFT) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- Right whiskering by a 1-cell with a left inverse up to isomorphism (`η : 𝟙 ≅ s ≫ t`) is injective on 2-cells. -/
theorem whiskerRight_cancel_of_unit {a b c : C} {s : b ⟶ c} {t : c ⟶ b} (η : 𝟙 b ≅ s ≫ t) {A A' : a ⟶ b}
    {f g : A ⟶ A'} (h : f ▷ s = g ▷ s) : f = g := by
  have h1 : f ▷ (s ≫ t) = g ▷ (s ≫ t) := by rw [whiskerRight_comp, whiskerRight_comp, h]
  have h2 : f ▷ 𝟙 b = g ▷ 𝟙 b := by
    rw [← cancel_mono (A' ◁ η.hom), ← whisker_exchange, ← whisker_exchange, h1]
  simpa using congrArg (fun z => (ρ_ A).inv ≫ z ≫ (ρ_ A').hom) h2

/-- **Solving `θ ▷ s = f` for `θ`** when `s` is an adjoint equivalence with unit `η : 𝟙 ≅ s ≫ t`, counit `ε : t ≫ s ≅ 𝟙`
and the left triangle identity: the 2-cell `r°⁻¹ ; (A ◁ η) ; a°⁻¹ ; (f ▷ t) ; a° ; (A' ◁ η⁻¹) ; r°` whiskered by `s` is `f`
(the triangle identity cancels `η` against `ε`). -/
theorem whiskerRight_solve {a b c : C} {s : b ⟶ c} {t : c ⟶ b} (η : 𝟙 b ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 c)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) {A A' : a ⟶ b}
    (f : A ≫ s ⟶ A' ≫ s) :
    ((ρ_ A).inv ≫ A ◁ η.hom ≫ (α_ A s t).inv ≫ f ▷ t ≫ (α_ A' s t).hom ≫ A' ◁ η.inv ≫ (ρ_ A').hom) ▷ s = f := by
  have tri' : s ◁ ε.inv ≫ (α_ s t s).inv ≫ η.inv ▷ s = (ρ_ s).hom ≫ (λ_ s).inv := by
    rw [← cancel_mono (η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom)]
    conv_rhs => rw [tri]
    simp
  have e1 : f ▷ (t ≫ s) = (A ≫ s) ◁ ε.hom ≫ f ▷ 𝟙 c ≫ (A' ≫ s) ◁ ε.inv := by
    rw [whisker_exchange_assoc]; simp
  calc ((ρ_ A).inv ≫ A ◁ η.hom ≫ (α_ A s t).inv ≫ f ▷ t ≫ (α_ A' s t).hom ≫ A' ◁ η.inv ≫ (ρ_ A').hom) ▷ s
      = 𝟙 _ ⊗≫ A ◁ (η.hom ▷ s) ⊗≫ f ▷ (t ≫ s) ⊗≫ A' ◁ (η.inv ▷ s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ A ◁ (η.hom ▷ s) ⊗≫ ((A ≫ s) ◁ ε.hom ≫ f ▷ 𝟙 c ≫ (A' ≫ s) ◁ ε.inv) ⊗≫ A' ◁ (η.inv ▷ s) ⊗≫ 𝟙 _ := by
        rw [e1]
    _ = 𝟙 _ ⊗≫ A ◁ (η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom) ⊗≫ f ▷ 𝟙 c ⊗≫
          A' ◁ (s ◁ ε.inv ≫ (α_ s t s).inv ≫ η.inv ▷ s) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ A ◁ ((λ_ s).hom ≫ (ρ_ s).inv) ⊗≫ f ▷ 𝟙 c ⊗≫ A' ◁ ((ρ_ s).hom ≫ (λ_ s).inv) ⊗≫ 𝟙 _ := by
        rw [tri, tri']
    _ = f := by
        bicategory

/-- **Vertical pasting of modification axioms**: squares at consecutive letters `e₁`, `e₂` (`squarePaste`) with 2-cells
`θ₀`, `θ₁`, `θ₂` on the three words paste to a modification axiom for the composite letter. -/
theorem IsModif.vpaste {A₀ A₁ A₂ B₀ B₁ B₂ : C} {x₁ : A₀ ⟶ A₁} {x₂ : A₁ ⟶ A₂} {s₀ w₀ : A₀ ⟶ B₀} {s₁ w₁ : A₁ ⟶ B₁}
    {s₂ w₂ : A₂ ⟶ B₂} {e₁ : B₀ ⟶ B₁} {e₂ : B₁ ⟶ B₂} {n₁ : x₁ ≫ s₁ ≅ s₀ ≫ e₁} {n₂ : x₂ ≫ s₂ ≅ s₁ ≫ e₂}
    {m₁ : x₁ ≫ w₁ ≅ w₀ ≫ e₁} {m₂ : x₂ ≫ w₂ ≅ w₁ ≫ e₂} {θ₀ : s₀ ⟶ w₀} {θ₁ : s₁ ⟶ w₁} {θ₂ : s₂ ⟶ w₂}
    (h₁ : IsModif n₁ m₁ θ₁ θ₀) (h₂ : IsModif n₂ m₂ θ₂ θ₁) :
    IsModif (MonoidalBicategory.squarePaste n₁ n₂) (MonoidalBicategory.squarePaste m₁ m₂) θ₂ θ₀ := by
  unfold IsModif at *
  simp only [MonoidalBicategory.squarePaste_hom]
  calc (x₁ ≫ x₂) ◁ θ₂ ≫ (α_ _ _ _).hom ≫ x₁ ◁ m₂.hom ≫ (α_ _ _ _).inv ≫ m₁.hom ▷ e₂ ≫ (α_ _ _ _).hom
      = (α_ _ _ _).hom ≫ x₁ ◁ (x₂ ◁ θ₂ ≫ m₂.hom) ≫ (α_ _ _ _).inv ≫ m₁.hom ▷ e₂ ≫ (α_ _ _ _).hom := by
        bicategory
    _ = (α_ _ _ _).hom ≫ x₁ ◁ (n₂.hom ≫ θ₁ ▷ e₂) ≫ (α_ _ _ _).inv ≫ m₁.hom ▷ e₂ ≫ (α_ _ _ _).hom := by
        rw [h₂]
    _ = (α_ _ _ _).hom ≫ x₁ ◁ n₂.hom ≫ (α_ _ _ _).inv ≫ (x₁ ◁ θ₁ ≫ m₁.hom) ▷ e₂ ≫ (α_ _ _ _).hom := by
        bicategory
    _ = (α_ _ _ _).hom ≫ x₁ ◁ n₂.hom ≫ (α_ _ _ _).inv ≫ (n₁.hom ≫ θ₀ ▷ e₁) ▷ e₂ ≫ (α_ _ _ _).hom := by
        rw [h₁]
    _ = _ := by
        bicategory

/-- **Cancelling the second letter of a vertical pasting**: if the pasting with the squares of a letter `v` is a
modification axiom and so are the squares of `v` themselves, then the squares of the first letter are, provided `v` has a
left inverse up to isomorphism (`η : 𝟙 ≅ v ≫ u`). -/
theorem IsModif.of_vpaste_right {A₀ A₁ A₂ B₀ B₁ B₂ : C} {x₁ : A₀ ⟶ A₁} {x₂ : A₁ ⟶ A₂} {s₀ w₀ : A₀ ⟶ B₀}
    {s₁ w₁ : A₁ ⟶ B₁} {s₂ w₂ : A₂ ⟶ B₂} {e₁ : B₀ ⟶ B₁} {v : B₁ ⟶ B₂} {n₁ : x₁ ≫ s₁ ≅ s₀ ≫ e₁}
    {n₂ : x₂ ≫ s₂ ≅ s₁ ≫ v} {m₁ : x₁ ≫ w₁ ≅ w₀ ≫ e₁} {m₂ : x₂ ≫ w₂ ≅ w₁ ≫ v} {θ₀ : s₀ ⟶ w₀} {θ₁ : s₁ ⟶ w₁}
    {θ₂ : s₂ ⟶ w₂} {u : B₂ ⟶ B₁} (η : 𝟙 B₁ ≅ v ≫ u)
    (h : IsModif (MonoidalBicategory.squarePaste n₁ n₂) (MonoidalBicategory.squarePaste m₁ m₂) θ₂ θ₀) (h₂ : IsModif n₂ m₂ θ₂ θ₁) :
    IsModif n₁ m₁ θ₁ θ₀ := by
  unfold IsModif at *
  simp only [MonoidalBicategory.squarePaste_hom] at h
  have h' : (α_ x₁ x₂ s₂).hom ≫ x₁ ◁ (x₂ ◁ θ₂ ≫ m₂.hom) ≫ (α_ x₁ w₁ v).inv ≫ m₁.hom ▷ v ≫ (α_ w₀ e₁ v).hom =
      (α_ x₁ x₂ s₂).hom ≫ x₁ ◁ n₂.hom ≫ (α_ x₁ s₁ v).inv ≫ (n₁.hom ≫ θ₀ ▷ e₁) ▷ v ≫ (α_ w₀ e₁ v).hom := by
    calc _ = (x₁ ≫ x₂) ◁ θ₂ ≫ (α_ x₁ x₂ w₂).hom ≫ x₁ ◁ m₂.hom ≫ (α_ x₁ w₁ v).inv ≫ m₁.hom ▷ v ≫
            (α_ w₀ e₁ v).hom := by bicategory
      _ = _ := h
      _ = _ := by bicategory
  rw [h₂] at h'
  have h'' : (x₁ ◁ θ₁ ≫ m₁.hom) ▷ v = (n₁.hom ≫ θ₀ ▷ e₁) ▷ v := by
    rw [← cancel_epi ((α_ x₁ x₂ s₂).hom ≫ x₁ ◁ n₂.hom ≫ (α_ x₁ s₁ v).inv), ← cancel_mono (α_ w₀ e₁ v).hom]
    calc _ = (α_ x₁ x₂ s₂).hom ≫ x₁ ◁ (n₂.hom ≫ θ₁ ▷ v) ≫ (α_ x₁ w₁ v).inv ≫ m₁.hom ▷ v ≫ (α_ w₀ e₁ v).hom := by
          bicategory
      _ = _ := h'
      _ = _ := by bicategory
  exact whiskerRight_cancel_of_unit η h''

/-- A modification axiom with its letters rewritten by isomorphisms (`x' ≅ x` on the entering letter, `y ≅ y'` on the
leaving one). -/
theorem IsModif.conj_letters {P Q R S : C} {x x' : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y y' : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') (φ : x' ≅ x)
    (ψ : y ≅ y') :
    IsModif (whiskerRightIso φ s ≪≫ n ≪≫ whiskerLeftIso t ψ) (whiskerRightIso φ s' ≪≫ n' ≪≫ whiskerLeftIso t' ψ)
      θ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% h, whisker_exchange]

/-- The converse of `IsModif.conj_letters`: a modification axiom between squares with their letters rewritten by the
same isomorphisms is one between the squares. -/
theorem IsModif.of_conj_letters {P Q R S : C} {x x' : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y y' : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (φ : x' ≅ x) (ψ : y ≅ y')
    (h : IsModif (whiskerRightIso φ s ≪≫ n ≪≫ whiskerLeftIso t ψ) (whiskerRightIso φ s' ≪≫ n' ≪≫ whiskerLeftIso t' ψ)
      θ θ') :
    IsModif n n' θ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at h
  rw [whisker_exchange_assoc, whisker_exchange] at h
  rw [← cancel_epi (φ.hom ▷ s), ← cancel_mono (t' ◁ ψ.hom)]
  simpa only [Category.assoc] using h

end Generic

namespace MonoidalBicategory

section Nest

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The unit `U ≅ Φ• ⊙ Φ` of the re-nesting `Φ = srcNest z₁ z₂ r Y` (the counits of the two associator equivalences,
composed: `compCounit₂`, inverted). -/
def srcNestUnit (z₁ z₂ r Y : B) : 𝟙 (z₁ ⊗ (z₂ ⊗ (r ⊗ Y))) ≅ srcNestInv z₁ z₂ r Y ≫ srcNest z₁ z₂ r Y :=
  (compCounit₂ (assocCounit z₁ (z₂ ⊗ r) Y) (whiskerLeftEquivCounit z₁ (assocCounit z₂ r Y))).symm

/-- `srcNestCounit` is the composite unit `compUnit₂` of the two associator units, inverted. -/
theorem srcNestCounit_eq (z₁ z₂ r Y : B) :
    srcNestCounit z₁ z₂ r Y =
      (compUnit₂ (assocUnit z₁ (z₂ ⊗ r) Y) (whiskerLeftEquivUnit z₁ (assocUnit z₂ r Y))).symm := by
  ext
  rw [srcNestCounit_hom_eq]
  simp only [compUnit₂, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]

/-- The adjoint equivalence `Φ ⊣ Φ•` of the re-nesting, with the unit `srcNestCounit⁻¹` and the counit `srcNestUnit⁻¹`. -/
noncomputable def srcNestAdj (z₁ z₂ r Y : B) : srcNest z₁ z₂ r Y ⊣ srcNestInv z₁ z₂ r Y :=
  adjOfTriangle (compUnit₂ (assocUnit z₁ (z₂ ⊗ r) Y) (whiskerLeftEquivUnit z₁ (assocUnit z₂ r Y)))
    (compCounit₂ (assocCounit z₁ (z₂ ⊗ r) Y) (whiskerLeftEquivCounit z₁ (assocCounit z₂ r Y)))
    (compUnit₂_left_triangle _ _ _ _
      (Pseudofunctor.AdjEquiv.app (assocEquiv B) (z₁, z₂ ⊗ r, Y)).adj.left_triangle_explicit
      (whiskerLeftEquiv_left_triangle z₁ (assocUnit z₂ r Y) (assocCounit z₂ r Y)
        (Pseudofunctor.AdjEquiv.app (assocEquiv B) (z₂, r, Y)).adj.left_triangle_explicit))

/-- **The triangle identity of the re-nesting** in the form `whiskerRight_solve` uses for `Φ•`: the unit `srcNestUnit` of
`Φ• ⊣ Φ` against its counit `srcNestCounit`. -/
theorem srcNestInv_left_triangle (z₁ z₂ r Y : B) :
    (srcNestUnit z₁ z₂ r Y).hom ▷ srcNestInv z₁ z₂ r Y ≫ (α_ _ _ _).hom ≫
        srcNestInv z₁ z₂ r Y ◁ (srcNestCounit z₁ z₂ r Y).hom =
      (λ_ (srcNestInv z₁ z₂ r Y)).hom ≫ (ρ_ (srcNestInv z₁ z₂ r Y)).inv := by
  have h := (srcNestAdj z₁ z₂ r Y).right_triangle_explicit
  simp only [srcNestAdj, adjOfTriangle] at h
  rw [srcNestCounit_eq]
  simp only [srcNestUnit, Iso.symm_hom]
  rw [← cancel_epi (srcNestInv z₁ z₂ r Y ◁ (compUnit₂ (assocUnit z₁ (z₂ ⊗ r) Y)
    (whiskerLeftEquivUnit z₁ (assocUnit z₂ r Y))).hom ≫ (α_ _ _ _).inv ≫ (compCounit₂ (assocCounit z₁ (z₂ ⊗ r) Y)
    (whiskerLeftEquivCounit z₁ (assocCounit z₂ r Y))).hom ▷ srcNestInv z₁ z₂ r Y)]
  conv_rhs => rw [h]
  simp

/-- The unit constraint `U_{y₁} ⊗ (U_{y₂} ⊗ U_T) ≅ U_{y₁ ⊗ (y₂ ⊗ T)}` (the idle rest of the open sink, letterwise). -/
abbrev restUnitMerge (y₁ y₂ T : B) : 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T) ≅ 𝟙 (y₁ ⊗ (y₂ ⊗ T)) :=
  tlWhisk y₁ ((tensorFun B).mapId (y₂, T)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ T)

/-- The unit constraint `U_{b₁} ⊗ (U_{b₂} ⊗ U_{b₃}) ≅ U_{b₁ ⊗ (b₂ ⊗ b₃)}` (the idle bundle, letterwise). -/
abbrev bundleUnitMerge (b₁ b₂ b₃ : B) : 𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ 𝟙 b₃) ≅ 𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) :=
  tlWhisk b₁ ((tensorFun B).mapId (b₂, b₃)) ≪≫ (tensorFun B).mapId (b₁, b₂ ⊗ b₃)

/-- The carry of the sink past `U_T` is the unit swap of the idle rest (`sinkBottomPast_id`). -/
theorem sinkBottomPast_id_eq_unitSwapIso {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (T : B) :
    sinkBottomPast F (𝟙 T) = unitSwapIso (restUnitMerge y₁ y₂ T) (Iso.refl (𝟙 T)) (sinkAtF F T) := by
  rw [sinkBottomPast_id]
  ext
  simp [unitSwapIso]

end Nest

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Bundle

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The crossing word of the slide `slideOverT F Z T`: the pair `(y₁, y₂)` over the strand `Z` with the rest `T`,
`a• ⊙ a• ⊙ (b ⊗ U_T) ⊙ a ⊙ (U_Z ⊗ a)`, bracketed as the generated words write it. -/
abbrev slideCrossW (y₁ y₂ Z T : B) : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) :=
  (((assocInv y₁ y₂ (Z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) Z T)) ≫ ((braid (y₁ ⊗ y₂) Z) ⊗ₘ 𝟙 T)) ≫
    ((assoc Z (y₁ ⊗ y₂) T) ≫ (𝟙 Z ⊗ₘ (assoc y₁ y₂ T)))

/-- The naturality of the re-nesting `Φ = srcNest b₁ b₂ b₃` in its rest, along `g` (the two squares `κ` of `a`, as
`srcRegroupR_isModif_rest` writes them). -/
abbrev srcNestNat (b₁ b₂ b₃ : B) {X X' : B} (g : X ⟶ X') :
    (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ g) ≫ srcNest b₁ b₂ b₃ X' ≅ srcNest b₁ b₂ b₃ X ≫ (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ g))) :=
  compNat (slotKappa b₁ (b₂ ⊗ b₃) g) (whiskerNatLeft (𝟙 b₁) (slotKappa b₂ b₃ g))

/-- The naturality of `Φ• = srcNestInv b₁ b₂ b₃` in its rest, along `g` (the naturality squares of `a•` at the
letterwise identities, as `srcRegroupRInv_isModif_rest` writes them). -/
abbrev srcNestInvNat (b₁ b₂ b₃ : B) {X X' : B} (g : X ⟶ X') :
    (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ g))) ≫ srcNestInv b₁ b₂ b₃ X' ≅
      srcNestInv b₁ b₂ b₃ X ≫ ((𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ 𝟙 b₃)) ⊗ₘ g) :=
  compNat (whiskerNatLeft (𝟙 b₁) (assocInvNat (𝟙 b₂) (𝟙 b₃) g)) (assocInvNat (𝟙 b₁) (𝟙 b₂ ⊗ₘ 𝟙 b₃) g)

/-- The naturality of `Φ•` in its rest with the idle bundle merged (`κ⁻` twice, as `sinkRegroup_isModif_rest` writes
it). -/
abbrev srcNestInvNatM (b₁ b₂ b₃ : B) {X X' : B} (g : X ⟶ X') :
    (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ g))) ≫ srcNestInv b₁ b₂ b₃ X' ≅
      srcNestInv b₁ b₂ b₃ X ≫ (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ g) :=
  compNat (whiskerNatLeft (𝟙 b₁) (slotKappaInv b₂ b₃ g)) (slotKappaInv b₁ (b₂ ⊗ b₃) g)

/-- The merged naturality of `Φ•` is the letterwise one with the idle bundle merged on the way out
(`slotKappaInvMid_eq`). -/
theorem srcNestInvNatM_eq (b₁ b₂ b₃ : B) {X X' : B} (g : X ⟶ X') :
    srcNestInvNatM b₁ b₂ b₃ g =
      srcNestInvNat b₁ b₂ b₃ g ≪≫
        whiskerLeftIso (srcNestInv b₁ b₂ b₃ X)
          ((tensorFun B).map₂Iso (Iso.prod (bundleUnitMerge b₁ b₂ b₃) (Iso.refl g))) := by
  unfold srcNestInvNatM srcNestInvNat bundleUnitMerge
  rw [← compNat_conj_last, slotKappaInvMid_eq, ← compNat_conj_middle]
  congr 1
  unfold slotKappaInv
  rw [whiskerNatLeft_whiskerLeftIso]

/-- `⊗` on a product isomorphism with a reversed first factor is the reversed isomorphism (by definition). -/
theorem map₂Iso_prod_symm_refl {X X' Y Y' : B} {f g : X ⟶ X'} (a : f ≅ g) (k : Y ⟶ Y') :
    ((tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod a (Iso.refl k))).symm =
      (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod a.symm (Iso.refl k)) :=
  Iso.ext rfl

/-- `⊗` on the identity product isomorphism is the identity isomorphism. -/
theorem map₂Iso_refl_refl {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod (Iso.refl f) (Iso.refl k)) = Iso.refl (f ⊗ₘ k) :=
  Iso.ext (map₂_mkHom_id_id f k)

/-- The unitor square `idNat` with its letters rewritten by an isomorphism. -/
theorem idNat_conj_letters {C : Type u} [Bicategory.{w, v} C] {P Q : C} {x x' : P ⟶ Q} (φ : x' ≅ x) :
    idNat x' = whiskerRightIso φ (𝟙 Q) ≪≫ idNat x ≪≫ whiskerLeftIso (𝟙 P) φ.symm := by
  ext
  simp [idNat]

/-- **The counit of the re-nesting is a modification in the rest, idle bundle merged**: `srcNestCounit_isModif` with the
letterwise squares replaced by `srcNestNat` and `srcNestInvNatM` (`nestNat_conj`, `srcNestInvNatM_eq`). -/
theorem srcNestCounit_isModif_merged (b₁ b₂ b₃ : B) {Y Y' : B} (t : Y ⟶ Y') :
    IsModif (compNat (srcNestNat b₁ b₂ b₃ t) (srcNestInvNatM b₁ b₂ b₃ t)) (idNat (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ t))
      (srcNestCounit b₁ b₂ b₃ Y').hom (srcNestCounit b₁ b₂ b₃ Y).hom := by
  have h := srcNestCounit_isModif b₁ b₂ b₃ t
  have e₁ : compNat (assocNat (𝟙 b₁) (𝟙 b₂ ⊗ₘ 𝟙 b₃) t) (whiskerNatLeft (𝟙 b₁) (assocNat (𝟙 b₂) (𝟙 b₃) t)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (bundleUnitMerge b₁ b₂ b₃) (Iso.refl t))) _ ≪≫
        srcNestNat b₁ b₂ b₃ t := by
    unfold srcNestNat
    rw [← nestNat_conj, ← Iso.trans_assoc, ← whiskerRightIso_trans', ← map₂Iso_prod_symm_refl, Iso.self_symm_id,
      whiskerRightIso_refl', Iso.refl_trans]
  have e₂ : compNat (whiskerNatLeft (𝟙 b₁) (assocInvNat (𝟙 b₂) (𝟙 b₃) t)) (assocInvNat (𝟙 b₁) (𝟙 b₂ ⊗ₘ 𝟙 b₃) t) =
      srcNestInvNatM b₁ b₂ b₃ t ≪≫
        whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (bundleUnitMerge b₁ b₂ b₃) (Iso.refl t))).symm := by
    rw [srcNestInvNatM_eq, Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.self_symm_id, whiskerLeftIso_refl',
      Iso.trans_refl]
  rw [e₁, e₂, compNat_conj_first, compNat_conj_last,
    idNat_conj_letters ((tensorFun B).map₂Iso (Iso.prod (bundleUnitMerge b₁ b₂ b₃) (Iso.refl t)))] at h
  exact IsModif.of_conj_letters _ _ h

/-- **The mate of the naturality of `Φ` is the naturality of `Φ•`**: the counit of the re-nesting after the event,
followed by `Φ`'s naturality square, is the counit before the event followed by `Φ•`'s (merged) naturality square read
backwards (`srcNestCounit_isModif_merged` solved). -/
theorem nestCounit_mate (b₁ b₂ b₃ : B) {Y Y' : B} (t : Y ⟶ Y') :
    (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ t) ◁ (srcNestCounit b₁ b₂ b₃ Y').inv ≫ (α_ _ _ _).inv ≫
        (srcNestNat b₁ b₂ b₃ t).hom ▷ srcNestInv b₁ b₂ b₃ Y' =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (srcNestCounit b₁ b₂ b₃ Y).inv ▷ (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ t) ≫ (α_ _ _ _).hom ≫
        srcNest b₁ b₂ b₃ Y ◁ (srcNestInvNatM b₁ b₂ b₃ t).inv ≫ (α_ _ _ _).inv := by
  have h := (srcNestCounit_isModif_merged b₁ b₂ b₃ t).eq
  generalize srcNestNat b₁ b₂ b₃ t = nN at h ⊢
  generalize srcNestInvNatM b₁ b₂ b₃ t = nI at h ⊢
  simp only [compNat_hom, idNat_hom, Category.assoc] at h
  rw [← cancel_mono ((α_ _ _ _).hom ≫ srcNest b₁ b₂ b₃ Y ◁ nI.hom ≫ (α_ _ _ _).inv ≫
    (srcNestCounit b₁ b₂ b₃ Y).hom ▷ (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ t))]
  simp only [Category.assoc]
  rw [← h]
  simp

/-- The re-nesting tail of `bundleCrossW` split into `Φ` at `(y₁ ⊗ y₂) ⊗ T` followed by `U ⊗ (U ⊗ (U ⊗ a_{y₁,y₂,T}))`
(the tensorator of `U_{b₁} ⊗ −`, the associator of `B`). -/
def renestSplit (y₁ y₂ b₁ b₂ b₃ T : B) :
    assoc b₁ (b₂ ⊗ b₃) ((y₁ ⊗ y₂) ⊗ T) ≫
        (𝟙 b₁ ⊗ₘ (assoc b₂ b₃ ((y₁ ⊗ y₂) ⊗ T) ≫ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ assoc y₁ y₂ T)))) ≅
      srcNest b₁ b₂ b₃ ((y₁ ⊗ y₂) ⊗ T) ≫ (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ assoc y₁ y₂ T))) :=
  whiskerLeftIso (assoc b₁ (b₂ ⊗ b₃) ((y₁ ⊗ y₂) ⊗ T))
      (tensorLeftComp b₁ (assoc b₂ b₃ ((y₁ ⊗ y₂) ⊗ T)) (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ assoc y₁ y₂ T))).symm ≪≫
    (α_ _ _ _).symm

variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (b₁ b₂ b₃ T : B)

/-- The square of the trivial letter at the last letter `U_{Bd} ⊗ a_{y₁,y₂,T}` of `slideCrossW y₁ y₂ Bd T`
(`Bd = b₁ ⊗ (b₂ ⊗ b₃)`) against the re-nesting tail of `bundleCrossW` followed by `Φ•`: the counit of the re-nesting at
`y₁ ⊗ (y₂ ⊗ T)`, the naturality of `Φ` along `a_{y₁,y₂,T}`, the split of the tail. -/
def bundleTailSq :
    𝟙 _ ≫ (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ assoc y₁ y₂ T) ≅
      (assoc b₁ (b₂ ⊗ b₃) ((y₁ ⊗ y₂) ⊗ T) ≫
          (𝟙 b₁ ⊗ₘ (assoc b₂ b₃ ((y₁ ⊗ y₂) ⊗ T) ≫ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ assoc y₁ y₂ T))))) ≫
        srcNestInv b₁ b₂ b₃ (y₁ ⊗ (y₂ ⊗ T)) :=
  λ_ _ ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (srcNestCounit b₁ b₂ b₃ (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcNestNat b₁ b₂ b₃ (assoc y₁ y₂ T)) _ ≪≫
    whiskerRightIso (renestSplit y₁ y₂ b₁ b₂ b₃ T).symm _

/-- **The re-nesting letter `Φ•` passes the slide's crossing word**: `U ⊗ (U ⊗ Φ•)` then the crossing over the bundle is
the bundle crossing `bundleCrossW` (with its re-nesting tail) then `Φ•` on the strands after the crossing; trivial on the
first four letters, `bundleTailSq` on the last. -/
def bundleCrossSq :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv b₁ b₂ b₃ T)) ≫ slideCrossW y₁ y₂ (b₁ ⊗ (b₂ ⊗ b₃)) T ≅
      bundleCrossW y₁ y₂ b₁ b₂ b₃ T ≫ srcNestInv b₁ b₂ b₃ (y₁ ⊗ (y₂ ⊗ T)) :=
  compNat (compNat (compNat (ρ_ _).symm (idNat _).symm) (idNat _).symm)
    (compNat (idNat _).symm (bundleTailSq b₁ b₂ b₃ T))

/-- The square of `Φ•` passing the open sink `U_{Bd} ⊗ sinkAtF F T` (the unit constraint of the idle bundle, the
naturality of `Φ•` along the sink). -/
def bundleSinkSq :
    srcNestInv b₁ b₂ b₃ (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ sinkAtF F T) ≅
      (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ sinkAtF F T))) ≫ srcNestInv b₁ b₂ b₃ T :=
  whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (bundleUnitMerge b₁ b₂ b₃).symm (Iso.refl (sinkAtF F T)))) ≪≫
    (srcNestInvNat b₁ b₂ b₃ (sinkAtF F T)).symm

/-- **`Φ•` passes the slid word**: the square of the letter `Φ•` against the opened sink word over the bundle
(`bundleCrossSq` pasted with `bundleSinkSq`). -/
def bundleOpenSq :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv b₁ b₂ b₃ T)) ≫
        (slideCrossW y₁ y₂ (b₁ ⊗ (b₂ ⊗ b₃)) T ≫ (𝟙 (b₁ ⊗ (b₂ ⊗ b₃)) ⊗ₘ sinkAtF F T)) ≅
      (bundleCrossW y₁ y₂ b₁ b₂ b₃ T ≫ (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ sinkAtF F T)))) ≫ srcNestInv b₁ b₂ b₃ T :=
  compNat (bundleCrossSq b₁ b₂ b₃ T) (bundleSinkSq F b₁ b₂ b₃ T)

/-- **The slide of the closed sink over a re-nested bundle** `b₁ ⊗ (b₂ ⊗ b₃)` with the rest `T` (the stacking
`b₁ ⊗ (b₂ ⊗ (b₃ ⊗ T))` below the sink): the slide `slideOverT F (b₁ ⊗ (b₂ ⊗ b₃)) T` conjugated by the re-nesting — the
unit `srcNestUnit`, the carry of the sink past `Φ•` read backwards, the slide, `Φ•` passing the slid word
(`bundleOpenSq`), `Φ• ⊙ Φ` removed by the unit again (`whiskerRight_solve`: the 2-cell whose whiskering by `Φ•` is
`sinkBottomPast F Φ•` reversed, then the slide, then `bundleOpenSq`). Its target is the bundle crossing `bundleCrossW`
shared by the two W-bundle bricks followed by the sink at the bottom of `T` under the three strands. -/
def slideBundle :
    sinkAtF F (b₁ ⊗ (b₂ ⊗ (b₃ ⊗ T))) ≅
      bundleCrossW y₁ y₂ b₁ b₂ b₃ T ≫ (𝟙 b₁ ⊗ₘ (𝟙 b₂ ⊗ₘ (𝟙 b₃ ⊗ₘ sinkAtF F T))) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (srcNestUnit b₁ b₂ b₃ T) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso
      ((sinkBottomPast F (srcNestInv b₁ b₂ b₃ T)).symm ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv b₁ b₂ b₃ T)) (slideOverT F (b₁ ⊗ (b₂ ⊗ b₃)) T) ≪≫
        bundleOpenSq F b₁ b₂ b₃ T)
      (srcNest b₁ b₂ b₃ T) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (srcNestUnit b₁ b₂ b₃ T).symm ≪≫ ρ_ _

/-- **`slideBundle` is the slide over the bundle, read through the letter `Φ•`**: the modification axiom of the slides
`slideOverT F Bd T` and `slideBundle F b₁ b₂ b₃ T` from the carry of the sink past `Φ•` to `Φ•` passing the slid word
(`whiskerRight_solve` with the triangle identity of the re-nesting). -/
theorem slideBundle_isModif_nest :
    IsModif (sinkBottomPast F (srcNestInv b₁ b₂ b₃ T)) (bundleOpenSq F b₁ b₂ b₃ T)
      (slideOverT F (b₁ ⊗ (b₂ ⊗ b₃)) T).hom (slideBundle F b₁ b₂ b₃ T).hom := by
  unfold IsModif
  have h := whiskerRight_solve (srcNestUnit b₁ b₂ b₃ T) (srcNestCounit b₁ b₂ b₃ T)
    (srcNestInv_left_triangle b₁ b₂ b₃ T)
    ((sinkBottomPast F (srcNestInv b₁ b₂ b₃ T)).inv ≫
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv b₁ b₂ b₃ T)) ◁ (slideOverT F (b₁ ⊗ (b₂ ⊗ b₃)) T).hom ≫
      (bundleOpenSq F b₁ b₂ b₃ T).hom)
  have e : (slideBundle F b₁ b₂ b₃ T).hom =
      (ρ_ _).inv ≫ _ ◁ (srcNestUnit b₁ b₂ b₃ T).hom ≫ (α_ _ _ _).inv ≫
        ((sinkBottomPast F (srcNestInv b₁ b₂ b₃ T)).inv ≫
          (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv b₁ b₂ b₃ T)) ◁ (slideOverT F (b₁ ⊗ (b₂ ⊗ b₃)) T).hom ≫
          (bundleOpenSq F b₁ b₂ b₃ T).hom) ▷ srcNest b₁ b₂ b₃ T ≫
        (α_ _ _ _).hom ≫ _ ◁ (srcNestUnit b₁ b₂ b₃ T).inv ≫ (ρ_ _).hom := by
    simp only [slideBundle, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [e, h]
  simp

end Bundle

section Paste

variable {C : Type u} [Bicategory.{w, v} C]

/-- A rewriting of the second word inside the second square of a vertical pasting moves out as a rewriting of the
pasted word. -/
theorem squarePaste_whiskerLeft_word_second {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' w₀'' : X'' ⟶ Y''} (κ : w₀'' ≅ w'') (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (whiskerLeftIso b κ ≪≫ τ) = whiskerLeftIso (a ≫ b) κ ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc,
    associator_naturality_right_assoc]

/-- A square against the trivial square of its own word (`(idNat w').symm : U ⊙ w' ≅ w' ⊙ U`) is the square with the
right unitors on its letters. -/
theorem squarePaste_idNat_symm {X X' Y Y' : C} {x : X ⟶ X'} {w' : X' ⟶ Y'} {w : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ w' ≅ w ≫ y) :
    squarePaste n (idNat w').symm = whiskerRightIso (ρ_ x) w' ≪≫ n ≪≫ whiskerLeftIso w (ρ_ y).symm := by
  ext
  simp only [squarePaste_hom, idNat_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc]
  bicategory

/-- The trivial square of the first word (`(idNat w).symm : U ⊙ w ≅ w ⊙ U`) against a square is the square with the left
unitors on its letters. -/
theorem squarePaste_idNat_symm' {X X' Y Y' : C} {x : X ⟶ X'} {w' : X' ⟶ Y'} {w : X ⟶ Y} {y : Y ⟶ Y'}
    (n : x ≫ w' ≅ w ≫ y) :
    squarePaste (idNat w).symm n = whiskerRightIso (λ_ x) w' ≪≫ n ≪≫ whiskerLeftIso w (λ_ y).symm := by
  ext
  simp only [squarePaste_hom, idNat_inv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Category.assoc]
  bicategory

/-- A rewriting of the shared middle word, done in the first square, moves to the second square. -/
theorem squarePaste_whiskerLeft_word_first {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' w₁' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (κ : w' ≅ w₁') (σ : a ≫ w₁' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a κ ≪≫ σ) τ = squarePaste σ (τ ≪≫ whiskerRightIso κ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, whisker_assoc, Iso.inv_hom_id_assoc]

/-- A rewriting of the leaving word of the first square moves out of a vertical pasting. -/
theorem squarePaste_whiskerRight_exit {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w w₁ : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (κ : w ≅ w₁) (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (σ ≪≫ whiskerRightIso κ a') τ = squarePaste σ τ ≪≫ whiskerRightIso κ (a' ≫ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc,
    associator_naturality_left]

/-- A rewriting of the leaving letter of the second square moves out of a vertical pasting. -/
theorem squarePaste_whiskerLeft_exit {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₁' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : b' ≅ b₁') (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' ε) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' ε) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- The square of a pair of inverse isomorphisms (`IsModif` of isomorphisms), as an equation of isomorphisms. -/
theorem IsModif.iso_eq {P Q R S : C} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    whiskerLeftIso x θ ≪≫ n' = n ≪≫ whiskerRightIso θ' y :=
  Iso.ext (by simpa only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom] using h.eq)

end Paste

section SrcHex

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W T : B)

/-- The leaving letter of the E8 brick followed by `Φ•` is the regrouped source on the letterwise idle rest
(`srcRegroupRInv` at `y₁ ⊗ (y₂ ⊗ T)` read backwards, the unit constraint of the rest). -/
def srcExitLetter :
    (𝟙 W ⊗ₘ srcAt S (y₁ ⊗ (y₂ ⊗ T))) ≫ srcNestInv W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)) ≅
      srcAtR S W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T)) :=
  (srcRegroupRInv S W (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (srcAtR S W)) (restUnitMerge y₁ y₂ T).symm)

/-- **The sink carried past the source letter and then past `Φ•`** is the sink carried past the regrouped source
`srcAtR S W ⊗ U_T`, the letters rewritten by `srcRegroupRInv` (`sinkBottomPast_comp`, `sinkBottomPast_natural_iso`). -/
theorem srcLetter_paste :
    squarePaste (sinkBottomPast F (𝟙 W ⊗ₘ srcAt S T)) (sinkBottomPast F (srcNestInv W z₁ z₂ T)) =
      whiskerRightIso (tlComp₂₁ y₁ (tlComp₂₁ y₂ (srcRegroupRInv S W T).symm)) (sinkAtF F ((W ⊗ (z₁ ⊗ z₂)) ⊗ T)) ≪≫
        sinkBottomPast F (srcAtR S W ⊗ₘ 𝟙 T) ≪≫ whiskerLeftIso (sinkAtF F (W ⊗ T)) (srcRegroupRInv S W T) := by
  have h1 : squarePaste (sinkBottomPast F (𝟙 W ⊗ₘ srcAt S T)) (sinkBottomPast F (srcNestInv W z₁ z₂ T)) =
      whiskerRightIso (tlComp₂₁ y₁ (tensorLeftComp y₂ (𝟙 W ⊗ₘ srcAt S T) (srcNestInv W z₁ z₂ T))) _ ≪≫
        sinkBottomPast F ((𝟙 W ⊗ₘ srcAt S T) ≫ srcNestInv W z₁ z₂ T) := by
    rw [sinkBottomPast_comp F (𝟙 W ⊗ₘ srcAt S T) (srcNestInv W z₁ z₂ T), ← Iso.trans_assoc, ← whiskerRightIso_trans',
      Iso.self_symm_id, whiskerRightIso_refl', Iso.refl_trans]
  have h2 : sinkBottomPast F ((𝟙 W ⊗ₘ srcAt S T) ≫ srcNestInv W z₁ z₂ T) =
      whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ (srcRegroupRInv S W T).symm)) _ ≪≫
        sinkBottomPast F (srcAtR S W ⊗ₘ 𝟙 T) ≪≫ whiskerLeftIso _ (srcRegroupRInv S W T) := by
    rw [← Iso.trans_assoc, sinkBottomPast_natural_iso F (srcRegroupRInv S W T).symm, Iso.trans_assoc,
      ← whiskerLeftIso_trans', Iso.symm_self_id, whiskerLeftIso_refl', Iso.trans_refl]
  rw [h1, h2]
  simp only [tlComp₂₁, tlWhisk_trans, whiskerRightIso_trans', Iso.trans_assoc]

/-- **The first end cell of the source brick against the trivial square of `Φ•`'s letter**: `srcAcrossW1g` is the
regrouping of the entering letter followed by the naturality of `a•` at `(U, U, srcAtR ⊗ U)` (by definition). -/
theorem srcFront_paste :
    squarePaste (srcAcrossW1g S y₁ y₂ W T)
        (ρ_ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv W z₁ z₂ T)) ≫ assocInv y₁ y₂ ((W ⊗ (z₁ ⊗ z₂)) ⊗ T))).symm =
      whiskerRightIso (tlComp₂₁ y₁ (tlComp₂₁ y₂ (srcRegroupRInv S W T).symm)) _ ≪≫
        assocInvNat (𝟙 y₁) (𝟙 y₂) (srcAtR S W ⊗ₘ 𝟙 T) ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
  ext
  simp only [squarePaste_hom, srcAcrossW1g, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- **The leaving source letter and `Φ•` pass the open sink**: the source carried past the sink (`srcBottomPast`, under
`U_W ⊗ −`) and `Φ•` carried past it is the regrouped source `srcAtR S W ⊗ U` passed by the sink
(`whiskerNatLeft (srcAtR S W) (sinkBottomPast F U_T)`), the letters rewritten by `srcExitLetter` and `srcRegroupRInv`
(`srcRegroupRInv_isModif_rest` at the sink, `srcRegroupR_hex_src_eq`, `whiskerNatLeft_unitSwapIso'`). -/
theorem srcSinkTail_paste :
    squarePaste (tlComp₂₂ W (srcBottomPast S (sinkAtF F T)).symm) (bundleSinkSq F W z₁ z₂ T) =
      whiskerRightIso (srcExitLetter S W T (y₁ := y₁) (y₂ := y₂)) (𝟙 (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ sinkAtF F T) ≪≫
        whiskerNatLeft (srcAtR S W) (sinkBottomPast F (𝟙 T)) ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ sinkAtF F T) (srcRegroupRInv S W T) := by
  have hI := IsModif.iso_eq (srcRegroupRInv_isModif_rest S W (sinkAtF F T))
  rw [srcRegroupR_hex_src_eq] at hI
  have hN₂ : compNat (whiskerNatLeft (𝟙 W) (srcBottomPast S (sinkAtF F T))) (srcNestInvNat W z₁ z₂ (sinkAtF F T)) =
      whiskerLeftIso (𝟙 W ⊗ₘ sinkAtF F T) (srcRegroupRInv S W T).symm ≪≫
        (blockInterchange (srcAtR S W) (sinkAtF F T) ≪≫
          whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T)))
            ((tensorFun B).map₂Iso (Iso.prod (bundleUnitMerge W z₁ z₂).symm (Iso.refl (sinkAtF F T))))) ≪≫
        whiskerRightIso (srcRegroupRInv S W (y₁ ⊗ (y₂ ⊗ T))) _ := by
    rw [← hI, ← Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.symm_self_id, whiskerLeftIso_refl', Iso.refl_trans]
  unfold bundleSinkSq
  rw [squarePaste_whiskerLeft_word_second, squarePaste_eq_compNat_symm, Iso.symm_symm_eq, tlComp₂₂_eq_whiskerNatLeft,
    whiskerNatLeft_id_symm, Iso.symm_symm_eq, hN₂, srcExitLetter, sinkBottomPast_id_eq_unitSwapIso,
    whiskerNatLeft_unitSwapIso']
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [whisker_exchange_assoc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp, ← comp_whiskerRight_assoc,
    ← PrelaxFunctor.map₂_comp, Category.assoc]
  have e1 : ((((tensorFun B).mapId (W, z₁ ⊗ z₂)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorFun B).mapId (z₁, z₂)).inv)) ×ₘ 𝟙 (sinkAtF F T)) ≫
        (((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ((tensorFun B).mapId (z₁, z₂)).hom) ≫
          ((tensorFun B).mapId (W, z₁ ⊗ z₂)).hom) ×ₘ 𝟙 (sinkAtF F T)) = 𝟙 _ :=
    Prod.ext (by
      simp only [prod_comp, Category.assoc]
      rw [← Category.assoc ((tensorFun B).map₂ _), ← PrelaxFunctor.map₂_comp, prod_comp, Category.id_comp,
        Iso.inv_hom_id, map₂_mkHom_id_id]
      simp) (by simp)
  have e2 : (𝟙 (srcAtR S W) ×ₘ (((tensorFun B).mapId (y₁, y₂ ⊗ T)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, T)).inv))) ≫
        (𝟙 (srcAtR S W) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, T)).hom) ≫
          ((tensorFun B).mapId (y₁, y₂ ⊗ T)).hom)) = 𝟙 _ :=
    Prod.ext (by simp) (by
      simp only [prod_comp, Category.assoc]
      rw [← Category.assoc ((tensorFun B).map₂ _), ← PrelaxFunctor.map₂_comp, prod_comp, Category.id_comp,
        Iso.inv_hom_id, map₂_mkHom_id_id]
      simp)
  rw [e1, e2, map₂_mkHom_id_id, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
  simp

/-- **The last end cell of the source brick, through the regrouping's naturality**: `srcAcrossW7g` is the unit constraint
of the idle rest, the split of the re-nesting tail, and the regrouped source `srcAtR S W ⊗ U` carried through
`U_{Bd} ⊗ a_{y₁,y₂,T}` by `blockInterchange` and through `Φ` by its naturality (`srcRegroupR_isModif_rest` at
`a_{y₁,y₂,T}`), then regrouped back by `srcRegroupR` at `y₁ ⊗ (y₂ ⊗ T)`. -/
theorem srcAcrossW7g_eq :
    srcAcrossW7g S y₁ y₂ W T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (srcAtR S W))
          (tensorIdLeft y₁ y₂ (𝟙 T) ≪≫ (tensorFun B).mapId (y₁ ⊗ y₂, T)))) _ ≪≫
        whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) (renestSplit y₁ y₂ W z₁ z₂ T) ≪≫
        (α_ _ _ _).symm ≪≫
        (compNat (blockInterchange (srcAtR S W) (assoc y₁ y₂ T)) (srcNestNat W z₁ z₂ (assoc y₁ y₂ T))).symm ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ assoc y₁ y₂ T) (srcRegroupR S W (y₁ ⊗ (y₂ ⊗ T))).symm := by
  have hI := congrArg Iso.symm (IsModif.iso_eq (srcRegroupR_isModif_rest S W (assoc y₁ y₂ T)))
  simp only [Iso.trans_symm, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq] at hI
  -- hI : N.symm ≪≫ whiskerLeftIso _ (rg X).symm = whiskerRightIso (rg X₀).symm _ ≪≫ (whiskerNatLeft (𝟙 W) (sbpS A₇)).symm
  unfold srcAcrossW7g renestSplit
  rw [hI, tlComp₂₂_symm, tlComp₂₂_eq_whiskerNatLeft]

/-- The core of `srcTail_paste`: the regrouped source `srcAtR S W ⊗ U_{X₀}` carried through `Φ ⊙ (U ⊗ (U ⊗ (U ⊗ a)))`
(`blockInterchange`, the naturality of `Φ`) and then through `Φ•` with the counit, against the trivial letter: the
naturality of `Φ` cancels against itself, the counit moves past `blockInterchange` by the interchange law. -/
theorem srcTail_core :
    squarePaste
        ((α_ (srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) (srcNest W z₁ z₂ ((y₁ ⊗ y₂) ⊗ T))
            (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assoc y₁ y₂ T)))).symm ≪≫
          (compNat (blockInterchange (srcAtR S W) (assoc y₁ y₂ T)) (srcNestNat W z₁ z₂ (assoc y₁ y₂ T))).symm)
        (λ_ _ ≪≫ (ρ_ _).symm ≪≫
          whiskerLeftIso (𝟙 (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ assoc y₁ y₂ T) (srcNestCounit W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (srcNestNat W z₁ z₂ (assoc y₁ y₂ T)) _) =
      whiskerRightIso (ρ_ (srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T))) _ ≪≫
        (blockInterchange (srcAtR S W) (assoc y₁ y₂ T)).symm ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ assoc y₁ y₂ T)
          ((ρ_ _).symm ≪≫ whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T))) (srcNestCounit W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫
            (α_ _ _ _).symm) := by
  generalize srcNestNat W z₁ z₂ (assoc y₁ y₂ T) = nN
  ext
  simp only [squarePaste_hom, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ ((srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) ≫ (𝟙 (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ assoc y₁ y₂ T)) ◁
            (srcNestCounit W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))).inv ⊗≫
          (srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) ◁ ((nN.hom ≫ nN.inv) ▷ srcNestInv W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))) ⊗≫
          (blockInterchange (srcAtR S W) (assoc y₁ y₂ T)).inv ▷
            (srcNest W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)) ≫ srcNestInv W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) ≫ (𝟙 (W ⊗ (z₁ ⊗ z₂)) ⊗ₘ assoc y₁ y₂ T)) ◁
            (srcNestCounit W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))).inv ≫
          (blockInterchange (srcAtR S W) (assoc y₁ y₂ T)).inv ▷
            (srcNest W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)) ≫ srcNestInv W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T)))) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ ((blockInterchange (srcAtR S W) (assoc y₁ y₂ T)).inv ▷ 𝟙 _ ≫
          ((𝟙 W ⊗ₘ assoc y₁ y₂ T) ≫ (srcAtR S W ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T)))) ◁
            (srcNestCounit W z₁ z₂ (y₁ ⊗ (y₂ ⊗ T))).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **The last end cell of the source brick against the re-nesting tail square**: it is the letter
`srcAtR S W ⊗ (U ⊗ U ⊗ U)` passing `U_{Bd} ⊗ a_{y₁,y₂,T}` (the last letter of the slide's crossing, by
`whiskerNatLeft (srcAtR S W) (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T))`), the letters rewritten by the unit constraint and
`srcExitLetter`. -/
theorem srcTail_paste :
    squarePaste (srcAcrossW7g S y₁ y₂ W T) (bundleTailSq W z₁ z₂ T (y₁ := y₁) (y₂ := y₂)) =
      whiskerRightIso (ρ_ (srcAtR S W ⊗ₘ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T))) _ ≪≫
        whiskerNatLeft (srcAtR S W) (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T)) ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ assoc y₁ y₂ T) (srcExitLetter S W T).symm := by
  rw [srcAcrossW7g_eq, assocNat_id_id_id, whiskerNatLeft_unitSwapIso']
  unfold bundleTailSq
  simp only [Iso.trans_assoc]
  rw [squarePaste_whiskerRight_first]
  simp only [← Iso.trans_assoc]
  rw [squarePaste_whiskerLeft_first,
    Iso.trans_assoc (whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) (renestSplit y₁ y₂ W z₁ z₂ T)),
    Iso.trans_assoc _ _ (whiskerRightIso (renestSplit y₁ y₂ W z₁ z₂ T).symm _), squarePaste_cancel_mid']
  simp only [Iso.trans_assoc]
  rw [srcTail_core]
  ext
  simp only [srcExitLetter, srcRegroupRInv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeft_comp, Category.assoc]
  have e2 : (𝟙 (srcAtR S W) ×ₘ (((tensorFun B).mapId (y₁, y₂ ⊗ T)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, T)).inv))) ≫
        (𝟙 (srcAtR S W) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, T)).hom) ≫
          ((tensorFun B).mapId (y₁, y₂ ⊗ T)).hom)) = 𝟙 _ :=
    Prod.ext (by simp) (by
      simp only [prod_comp, Category.assoc]
      rw [← Category.assoc ((tensorFun B).map₂ _), ← PrelaxFunctor.map₂_comp, prod_comp, Category.id_comp,
        Iso.inv_hom_id, map₂_mkHom_id_id]
      simp)
  rw [← comp_whiskerRight_assoc, rightUnitor_naturality, comp_whiskerRight, Category.assoc,
    ← Bicategory.whiskerLeft_comp_assoc (𝟙 W ⊗ₘ assoc y₁ y₂ T) ((tensorFun B).map₂ _) ((tensorFun B).map₂ _),
    ← PrelaxFunctor.map₂_comp, e2, PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.id_comp]

/-- **The E8 brick followed by the source passing the open sink, pasted with `Φ•` passing the slid word, is the generic
transport of the regrouped source `srcAtR S W ⊗ U_T` through the slide's crossing word and the open sink**
(`slideOverT_isModif_strand`'s square), the letters rewritten by the regrouping `srcRegroupRInv` (the 2×2 grid
`compNat_squarePaste`, the three end-cell pastings `srcFront_paste`, `srcTail_paste`, `srcSinkTail_paste`, the middle
letters' trivial squares `squarePaste_idNat_symm`). -/
theorem srcOpen_paste :
    squarePaste (compNat (srcAcrossWg S y₁ y₂ W T).symm (tlComp₂₂ W (srcBottomPast S (sinkAtF F T)).symm))
        (bundleOpenSq F W z₁ z₂ T) =
      whiskerRightIso (tlComp₂₁ y₁ (tlComp₂₁ y₂ (srcRegroupRInv S W T).symm)) _ ≪≫
        compNat
          (compNat
            (compNat (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (srcAtR S W ⊗ₘ 𝟙 T))
                (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (srcAtR S W) (𝟙 T)))
              (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (srcAtR S W)) (𝟙 T)))
            (compNat (assocNat (srcAtR S W) (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 T))
              (whiskerNatLeft (srcAtR S W) (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T)))))
          (whiskerNatLeft (srcAtR S W) (sinkBottomPast F (𝟙 T))) ≪≫
        whiskerLeftIso _ (srcRegroupRInv S W T) := by
  unfold bundleOpenSq bundleCrossSq
  rw [show (srcAcrossWg S y₁ y₂ W T).symm =
      compNat (compNat (compNat (srcAcrossW1g S y₁ y₂ W T) (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (srcAtR S W) (𝟙 T)))
          (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (srcAtR S W)) (𝟙 T)))
        (compNat (assocNat (srcAtR S W) (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 T)) (srcAcrossW7g S y₁ y₂ W T)) from rfl]
  rw [← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste,
    srcFront_paste,
    srcTail_paste, srcSinkTail_paste, squarePaste_idNat_symm, squarePaste_idNat_symm, squarePaste_idNat_symm]
  simp only [compNat_conj_first, compNat_conj_middle, compNat_conj_last, whiskerRightIso_symm_self_assoc]

/-- **The E8 hexagon**: the slide of the sink `F` over the strand `W` against the source `S` inserted after `W`
(G4's `E*_8`) and its carry back across the created crossing by the W-bundle brick. Along the letter
`U_W ⊗ srcAt S T`, the slides `slideBundle F W z₁ z₂ T` (over the bundle `(W, z₁, z₂)`, after the source) and
`slideOverT F W T` (before it) satisfy the modification axiom from the carry of the closed sink past the source to
the brick read backwards pasted with the source carried past the open sink under `U_W ⊗ −`. The 27Blk263 instance:
`F := d.ev`, `S := d.evDual`, `W := A`, `T := T₀`. -/
theorem srcAcrossWg_slide_isModif :
    IsModif (sinkBottomPast F (𝟙 W ⊗ₘ srcAt S T))
      (compNat (srcAcrossWg S y₁ y₂ W T).symm (tlComp₂₂ W (srcBottomPast S (sinkAtF F T)).symm))
      (slideBundle F W z₁ z₂ T).hom (slideOverT F W T).hom := by
  have h := (slideOverT_isModif_strand F (srcAtR S W) T).conj_letters
    (tlComp₂₁ y₁ (tlComp₂₁ y₂ (srcRegroupRInv S W T).symm)) (srcRegroupRInv S W T)
  rw [← srcLetter_paste F S W T, ← srcOpen_paste F S W T] at h
  exact IsModif.of_vpaste_right (srcNestUnit W z₁ z₂ T) h (slideBundle_isModif_nest F W z₁ z₂ T)

end SrcHex

section BoxHex

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The transport of a strand event `w : Z ⟶ Z'` and a tail event `t : T ⟶ T'` through the slide's crossing word
`slideCrossW y₁ y₂ Z T` (letterwise identities on the pair), bracketed as the generated bridges write their
`Word.transport`: at `t := U_T` the crossing square of `slideOverT_isModif_strand`, at `w := U_Z` that of
`slideOverT_isModif_tail`. -/
abbrev slideCrossNat (y₁ y₂ : B) {Z Z' : B} (w : Z ⟶ Z') {T T' : B} (t : T ⟶ T') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (w ⊗ₘ t))) ≫ slideCrossW y₁ y₂ Z' T' ≅
      slideCrossW y₁ y₂ Z T ≫ (w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ t))) :=
  compNat (compNat (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (w ⊗ₘ t)) (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) w t))
      (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) w) t))
    (compNat (assocNat w (𝟙 y₁ ⊗ₘ 𝟙 y₂) t) (whiskerNatLeft w (assocNat (𝟙 y₁) (𝟙 y₂) t)))

/-- **The tail merge of the slide's crossing square**: the transport at the tail event `t'` with the entering letter
rewritten by `μ : t ≅ t'` is the transport at `t` with the leaving letter rewritten (the letters' naturality in the
tail: `assocInvNat_conj₃`, `whiskerNatRight_conj_strand`, `assocNat_conj₃`; the shape of `transport_mergeT`). -/
theorem slideCrossNat_merge (y₁ y₂ : B) {Z Z' : B} (w : Z ⟶ Z') {T T' : B} {t t' : T ⟶ T'} (μ : t ≅ t') :
    whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl w) μ))))
          (slideCrossW y₁ y₂ Z' T') ≪≫ slideCrossNat y₁ y₂ w t' =
      slideCrossNat y₁ y₂ w t ≪≫
        whiskerLeftIso (slideCrossW y₁ y₂ Z T)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl w) (tlWhisk y₁ (tlWhisk y₂ μ)))) := by
  unfold slideCrossNat tlWhisk
  rw [← compNat_conj_first, ← compNat_conj_first, ← compNat_conj_first, assocInvNat_conj₃, compNat_conj_middle,
    assocInvNat_conj₃, compNat_conj_last, compNat_conj_middle, whiskerNatRight_conj_strand, compNat_conj_last,
    compNat_conj_middle, ← compNat_conj_first, assocNat_conj₃, compNat_conj_middle, ← whiskerNatLeft_whiskerRightIso,
    assocNat_conj₃, whiskerNatLeft_whiskerLeftIso, compNat_conj_last, compNat_conj_last]

/-- `slideCrossNat_merge` with a continuation. -/
theorem slideCrossNat_merge_assoc (y₁ y₂ : B) {Z Z' : B} (w : Z ⟶ Z') {T T' : B} {t t' : T ⟶ T'} (μ : t ≅ t')
    {k : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z' ⊗ (y₁ ⊗ (y₂ ⊗ T'))}
    (m : slideCrossW y₁ y₂ Z T ≫ (w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ t'))) ≅ k) :
    whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl w) μ))))
          (slideCrossW y₁ y₂ Z' T') ≪≫ (slideCrossNat y₁ y₂ w t' ≪≫ m) =
      slideCrossNat y₁ y₂ w t ≪≫
        (whiskerLeftIso (slideCrossW y₁ y₂ Z T)
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl w) (tlWhisk y₁ (tlWhisk y₂ μ)))) ≪≫ m) := by
  rw [← Iso.trans_assoc, slideCrossNat_merge, Iso.trans_assoc]

/-- The unit constraint `U_{y₁ ⊗ (y₂ ⊗ T)} ≅ U_{y₁} ⊗ (U_{y₂} ⊗ t)` of the idle strands after the box, from a
letterwise identity `ν : U_T ≅ t` of the tail (as the generated box cells write it). -/
abbrev boxLetterMerge (y₁ y₂ : B) {T : B} {t : T ⟶ T} (ν : 𝟙 T ≅ t) :
    𝟙 (y₁ ⊗ (y₂ ⊗ T)) ≅ 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ t) :=
  ((tensorFun B).mapId (y₁, y₂ ⊗ T)).symm ≪≫ tlWhisk y₁ (((tensorFun B).mapId (y₂, T)).symm ≪≫ tlWhisk y₂ ν)

/-- **The box across the slide's crossing, as the generated cells write it** (the core of G4's `g1eBSq27C254`,
`g1eBSq33C445`): the idle strands after the box split into letterwise identities, the `Word.transport` of the box through
the five letters of the crossing (`slideCrossNat` at the letterwise identity `t` of the tail), and the letterwise
identities of the tail before the box merged. -/
def boxCoreT (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T : B} {t : T ⟶ T} (ν : 𝟙 T ≅ t) :
    slideCrossW y₁ y₂ Z T ≫ (P ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T))) ≅ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (P ⊗ₘ 𝟙 T))) ≫ slideCrossW y₁ y₂ Z T :=
  whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (boxLetterMerge y₁ y₂ ν))) ≪≫
    (slideCrossNat y₁ y₂ P t).symm ≪≫
    whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) ν)))).symm _

/-- **The P hexagon**: the slide of the sink `F` over the strand `Z` against a box `P` on `Z`. Along the letter
`P ⊗ U_T`, the slide satisfies the modification axiom from the carry of the closed sink past the box to the box across
the crossing (`boxCoreT`, read backwards) pasted with the box passing the open sink (`blockInterchange`, read backwards):
`slideOverT_isModif_strand` at `P` with its tail merged (`slideCrossNat_merge`) and the open-sink carry of `U_T` as the
block interchange (`sinkBottomPast_id`, `whiskerNatLeft_unitSwapIso'`). The 27Blk263 instance: `F := d.ev`, `Z := A`,
`T := T₀`, `t` the letterwise identity of `T₀`. -/
theorem boxCoreT_slide_isModif {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {Z : B} (P : Z ⟶ Z) {T : B} {t : T ⟶ T}
    (ν : 𝟙 T ≅ t) :
    IsModif (sinkBottomPast F (P ⊗ₘ 𝟙 T))
      (compNat (boxCoreT y₁ y₂ P ν).symm (blockInterchange P (sinkAtF F T)).symm)
      (slideOverT F Z T).hom (slideOverT F Z T).hom := by
  have h := slideOverT_isModif_strand F P T
  refine IsModif.congr_sq h rfl ?_
  rw [sinkBottomPast_id_eq_unitSwapIso, whiskerNatLeft_unitSwapIso']
  unfold boxCoreT
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq, Iso.trans_assoc]
  rw [slideCrossNat_merge_assoc, ← whiskerLeftIso_trans', compNat_conj_middle]
  congr 1
  ext
  simp only [boxLetterMerge, restUnitMerge, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [map₂_mkHom_id_id, Bicategory.whiskerLeft_id, Category.comp_id, ← PrelaxFunctor.map₂_comp, prod_comp,
    Category.id_comp]
  congr 3
  rw [← PrelaxFunctor.map₂_comp_assoc, prod_comp, Category.id_comp, ← Category.assoc ((tensorFun B).map₂ _),
    ← PrelaxFunctor.map₂_comp, prod_comp, Category.id_comp, Iso.hom_inv_id, map₂_mkHom_id_id, Category.id_comp]

end BoxHex

section SinkHex

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {y₁' y₂' : B} (F' : y₁' ⊗ y₂' ⟶ unitObj B) (W T : B)

/-- The leaving letter of the C7 brick after `Φ•` is the regrouped sink `sinkAtF F' W ⊗ U` on the letterwise idle rest
(the unit constraint of the rest, `sinkRegroup` at `y₁ ⊗ (y₂ ⊗ T)` read backwards). -/
def sinkExitLetter :
    srcNestInv y₁' y₂' W (y₁ ⊗ (y₂ ⊗ T)) ≫ (sinkAtF F' W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))) ≅
      sinkAtF F' (W ⊗ (y₁ ⊗ (y₂ ⊗ T))) :=
  whiskerLeftIso _ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (sinkAtF F' W)) (restUnitMerge y₁ y₂ T))) ≪≫
    (sinkRegroup F' W (y₁ ⊗ (y₂ ⊗ T))).symm

/-- **The sink carried past `Φ•` and then past the regrouped sink letter** is the sink carried past the sink letter
`sinkAtF F' (W ⊗ T)`, the letters rewritten by `sinkRegroup` (`sinkBottomPast_comp`, `sinkBottomPast_natural_iso`). -/
theorem sinkLetter_paste :
    squarePaste (sinkBottomPast F (srcNestInv y₁' y₂' W T)) (sinkBottomPast F (sinkAtF F' W ⊗ₘ 𝟙 T)) =
      whiskerRightIso (tlComp₁₂ y₁ (tlComp₁₂ y₂ (sinkRegroup F' W T))).symm (sinkAtF F (W ⊗ T)) ≪≫
        sinkBottomPast F (sinkAtF F' (W ⊗ T)) ≪≫
        whiskerLeftIso (sinkAtF F (y₁' ⊗ (y₂' ⊗ (W ⊗ T)))) (sinkRegroup F' W T) := by
  have h1 : squarePaste (sinkBottomPast F (srcNestInv y₁' y₂' W T)) (sinkBottomPast F (sinkAtF F' W ⊗ₘ 𝟙 T)) =
      whiskerRightIso (tlComp₂₁ y₁ (tensorLeftComp y₂ (srcNestInv y₁' y₂' W T) (sinkAtF F' W ⊗ₘ 𝟙 T))) _ ≪≫
        sinkBottomPast F (srcNestInv y₁' y₂' W T ≫ (sinkAtF F' W ⊗ₘ 𝟙 T)) := by
    rw [sinkBottomPast_comp F (srcNestInv y₁' y₂' W T) (sinkAtF F' W ⊗ₘ 𝟙 T), ← Iso.trans_assoc,
      ← whiskerRightIso_trans', Iso.self_symm_id, whiskerRightIso_refl', Iso.refl_trans]
  have h2 : sinkBottomPast F (srcNestInv y₁' y₂' W T ≫ (sinkAtF F' W ⊗ₘ 𝟙 T)) =
      whiskerRightIso (tlWhisk y₁ (tlWhisk y₂ (sinkRegroup F' W T))).symm _ ≪≫
        sinkBottomPast F (sinkAtF F' (W ⊗ T)) ≪≫ whiskerLeftIso _ (sinkRegroup F' W T) := by
    rw [← sinkBottomPast_natural_iso F (sinkRegroup F' W T), ← Iso.trans_assoc, ← whiskerRightIso_trans',
      Iso.symm_self_id, whiskerRightIso_refl', Iso.refl_trans]
  rw [h1, h2]
  simp only [tlComp₁₂, tlComp₂₁, Iso.trans_symm, Iso.symm_symm_eq, ← tlWhisk_symm, tlWhisk_trans,
    whiskerRightIso_trans', Iso.trans_assoc]

/-- **The first end cell of the sink brick against the trivial square of `Φ•`'s letter**: `sinkAcrossB1g` is the
regrouping of the entering letter followed by the naturality of `a•` at `(U, U, sinkAtF ⊗ U)` (by definition). -/
theorem sinkFront_paste :
    squarePaste (ρ_ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ srcNestInv y₁' y₂' W T)) ≫ assocInv y₁ y₂ ((y₁' ⊗ (y₂' ⊗ W)) ⊗ T))).symm
        (assocInvNat (𝟙 y₁) (𝟙 y₂) (sinkAtF F' W ⊗ₘ 𝟙 T)) =
      whiskerRightIso (tlComp₁₂ y₁ (tlComp₁₂ y₂ (sinkRegroup F' W T))).symm _ ≪≫ sinkAcrossB1g F' y₁ y₂ W T ≪≫
        whiskerLeftIso _ (λ_ _).symm := by
  ext
  simp only [squarePaste_hom, sinkAcrossB1g, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, inv_hom_whiskerRight_assoc]
  bicategory

/-- **The regrouped sink letter and `Φ•` pass the open sink**: `Φ•` carried past the sink (`bundleSinkSq`) and the
regrouped sink `sinkAtF F' W ⊗ U` passed by the open sink (`whiskerNatLeft`) is the sink `F'` carried past
`U_W ⊗ sinkAtF F T` read backwards, the letters rewritten by `sinkExitLetter` and `sinkRegroup`
(`sinkRegroup_isModif_rest` at the open sink). -/
theorem sinkSinkTail_paste :
    squarePaste (bundleSinkSq F y₁' y₂' W T) (whiskerNatLeft (sinkAtF F' W) (sinkBottomPast F (𝟙 T))) =
      whiskerRightIso (sinkExitLetter F' W T (y₁ := y₁) (y₂ := y₂)) (𝟙 W ⊗ₘ sinkAtF F T) ≪≫
        (sinkBottomPast F' (𝟙 W ⊗ₘ sinkAtF F T)).symm ≪≫
        whiskerLeftIso (𝟙 y₁' ⊗ₘ (𝟙 y₂' ⊗ₘ (𝟙 W ⊗ₘ sinkAtF F T))) (sinkRegroup F' W T) := by
  have hI := congrArg Iso.symm (IsModif.iso_eq (sinkRegroup_isModif_rest F' W (sinkAtF F T)))
  simp only [Iso.trans_symm, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq] at hI
  -- hI : (compNat (srcNestInvNatM …) (blockInterchange …)).symm ≪≫ wL _ (sinkRegroup F' W T) =
  --        wR (sinkRegroup F' W X).symm _ ≪≫ (sinkBottomPast F' (𝟙 W ⊗ₘ sinkAtF F T)).symm
  have hA : (compNat (srcNestInvNatM y₁' y₂' W (sinkAtF F T)) (blockInterchange (sinkAtF F' W) (sinkAtF F T))).symm =
      whiskerRightIso (sinkRegroup F' W (y₁ ⊗ (y₂ ⊗ T))).symm _ ≪≫ (sinkBottomPast F' (𝟙 W ⊗ₘ sinkAtF F T)).symm ≪≫
        whiskerLeftIso _ (sinkRegroup F' W T) := by
    rw [← Iso.trans_assoc, ← hI, Iso.trans_assoc, ← whiskerLeftIso_trans', Iso.symm_self_id, whiskerLeftIso_refl',
      Iso.trans_refl]
  rw [sinkBottomPast_id_eq_unitSwapIso, whiskerNatLeft_unitSwapIso', Iso.refl_symm, map₂Iso_refl_refl,
    whiskerLeftIso_refl', Iso.trans_refl]
  unfold bundleSinkSq
  rw [squarePaste_whiskerRight_second, squarePaste_whiskerLeft_word_first, squarePaste_eq_compNat_symm,
    Iso.symm_symm_eq, Iso.trans_symm, Iso.symm_symm_eq, whiskerRightIso_symm_eq, ← compNat_conj_middle,
    ← map₂Iso_prod_symm_refl, Iso.symm_symm_eq, ← srcNestInvNatM_eq, hA, sinkExitLetter, whiskerRightIso_trans',
    Iso.trans_assoc]

/-- **The last end cell of the sink brick, through the regrouping's naturality**: `sinkAcrossB7g` is the unit constraint
of the idle rest, the counit of the re-nesting at `(y₁ ⊗ y₂) ⊗ T`, the regrouped sink `sinkAtF F' W ⊗ U` carried through
`U_{Bd} ⊗ a_{y₁,y₂,T}` by `blockInterchange` and through `Φ•` by its naturality (`sinkRegroup_isModif_rest` at
`a_{y₁,y₂,T}`), regrouped back by `sinkRegroup` at `y₁ ⊗ (y₂ ⊗ T)`, and the split of the re-nesting tail. -/
theorem sinkAcrossB7g_eq :
    sinkAcrossB7g F' y₁ y₂ W T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (sinkAtF F' W))
          (tensorIdLeft y₁ y₂ (𝟙 T) ≪≫ (tensorFun B).mapId (y₁ ⊗ y₂, T)))) (𝟙 W ⊗ₘ assoc y₁ y₂ T) ≪≫
        (λ_ _).symm ≪≫
        whiskerRightIso (srcNestCounit y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)).symm _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T))
          ((α_ _ _ _).symm ≪≫
            (compNat (srcNestInvNatM y₁' y₂' W (assoc y₁ y₂ T))
              (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T))).symm ≪≫
            whiskerLeftIso (𝟙 y₁' ⊗ₘ (𝟙 y₂' ⊗ₘ (𝟙 W ⊗ₘ assoc y₁ y₂ T)))
              (sinkRegroup F' W (y₁ ⊗ (y₂ ⊗ T))).symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (renestSplit y₁ y₂ y₁' y₂' W T).symm (sinkAtF F' (W ⊗ (y₁ ⊗ (y₂ ⊗ T)))) := by
  have hI := congrArg Iso.symm (IsModif.iso_eq (sinkRegroup_isModif_rest F' W (assoc y₁ y₂ T)))
  simp only [Iso.trans_symm, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq] at hI
  unfold sinkAcrossB7g renestSplit
  simp only [Iso.trans_symm, whiskerLeftIso_symm_eq, Iso.symm_symm_eq]
  rw [← hI]

/-- The core of `sinkTail_paste`, for any square `nI` of `Φ•` along `a_{y₁,y₂,T}` with the mate relation `hσ`: the
re-nesting tail square against the regrouped sink `sinkAtF F' W ⊗ U_{X₀}` carried through `U_{Bd} ⊗ a` by
`blockInterchange`; the counit moves past `blockInterchange` by the interchange law. -/
theorem sinkTail_core_of
    (nI : (𝟙 y₁' ⊗ₘ (𝟙 y₂' ⊗ₘ (𝟙 W ⊗ₘ assoc y₁ y₂ T))) ≫ srcNestInv y₁' y₂' W (y₁ ⊗ (y₂ ⊗ T)) ≅
      srcNestInv y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T) ≫ (𝟙 (y₁' ⊗ (y₂' ⊗ W)) ⊗ₘ assoc y₁ y₂ T))
    (hσ : (λ_ _ ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso (𝟙 (y₁' ⊗ (y₂' ⊗ W)) ⊗ₘ assoc y₁ y₂ T) (srcNestCounit y₁' y₂' W (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (srcNestNat y₁' y₂' W (assoc y₁ y₂ T)) _).hom =
      (srcNestCounit y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)).inv ▷ (𝟙 (y₁' ⊗ (y₂' ⊗ W)) ⊗ₘ assoc y₁ y₂ T) ≫ (α_ _ _ _).hom ≫
        srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T) ◁ nI.inv ≫ (α_ _ _ _).inv) :
    squarePaste
        (λ_ _ ≪≫ (ρ_ _).symm ≪≫
          whiskerLeftIso (𝟙 (y₁' ⊗ (y₂' ⊗ W)) ⊗ₘ assoc y₁ y₂ T) (srcNestCounit y₁' y₂' W (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (srcNestNat y₁' y₂' W (assoc y₁ y₂ T)) _)
        (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T)).symm =
      whiskerRightIso (λ_ (sinkAtF F' W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T))) _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (srcNestCounit y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T))
          ((α_ _ _ _).symm ≪≫ (compNat nI (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T))).symm) ≪≫
        (α_ _ _ _).symm := by
  ext
  simp only [squarePaste_hom]
  rw [hσ]
  simp only [compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T)).inv ≫
            (srcNestCounit y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)).inv ▷
              ((𝟙 (y₁' ⊗ (y₂' ⊗ W)) ⊗ₘ assoc y₁ y₂ T) ≫ (sinkAtF F' W ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T))))) ⊗≫
          srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T) ◁ (nI.inv ▷ (sinkAtF F' W ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((srcNestCounit y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)).inv ▷
              ((sinkAtF F' W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T)) ≫ (𝟙 W ⊗ₘ assoc y₁ y₂ T)) ≫
            (srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T) ≫ srcNestInv y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)) ◁
              (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T)).inv) ⊗≫
          srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T) ◁ (nI.inv ▷ (sinkAtF F' W ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ T)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- The mate relation of `sinkTail_core_of` holds for `Φ•`'s merged naturality square (`nestCounit_mate`). -/
theorem sinkTail_core :
    squarePaste
        (λ_ _ ≪≫ (ρ_ _).symm ≪≫
          whiskerLeftIso (𝟙 (y₁' ⊗ (y₂' ⊗ W)) ⊗ₘ assoc y₁ y₂ T) (srcNestCounit y₁' y₂' W (y₁ ⊗ (y₂ ⊗ T))).symm ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (srcNestNat y₁' y₂' W (assoc y₁ y₂ T)) _)
        (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T)).symm =
      whiskerRightIso (λ_ (sinkAtF F' W ⊗ₘ 𝟙 ((y₁ ⊗ y₂) ⊗ T))) _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (srcNestCounit y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (srcNest y₁' y₂' W ((y₁ ⊗ y₂) ⊗ T))
          ((α_ _ _ _).symm ≪≫
            (compNat (srcNestInvNatM y₁' y₂' W (assoc y₁ y₂ T))
              (blockInterchange (sinkAtF F' W) (assoc y₁ y₂ T))).symm) ≪≫
        (α_ _ _ _).symm := by
  refine sinkTail_core_of F' W T _ ?_
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [nestCounit_mate]
  simp

/-- **The last end cell of the sink brick against the re-nesting tail square**: it is the letter
`sinkAtF F' W ⊗ (U ⊗ U ⊗ U)` passing `U_{Bd} ⊗ a_{y₁,y₂,T}` (the last letter of the slide's crossing, by
`whiskerNatLeft (sinkAtF F' W) (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T))`), the letters rewritten by the unit constraint and
`sinkExitLetter`. -/
theorem sinkTail_paste :
    squarePaste (bundleTailSq y₁' y₂' W T (y₁ := y₁) (y₂ := y₂))
        (whiskerNatLeft (sinkAtF F' W) (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T))) =
      whiskerRightIso (λ_ (sinkAtF F' W ⊗ₘ ((𝟙 y₁ ⊗ₘ 𝟙 y₂) ⊗ₘ 𝟙 T))) _ ≪≫ sinkAcrossB7g F' y₁ y₂ W T ≪≫
        whiskerLeftIso _ (sinkExitLetter F' W T (y₁ := y₁) (y₂ := y₂)).symm := by
  rw [sinkAcrossB7g_eq, assocNat_id_id_id, whiskerNatLeft_unitSwapIso']
  unfold bundleTailSq
  rw [squarePaste_whiskerRight_second]
  simp only [← Iso.trans_assoc]
  rw [squarePaste_whiskerLeft_exit, squarePaste_whiskerRight_exit]
  simp only [Iso.trans_assoc]
  rw [sinkTail_core]
  ext
  simp only [sinkExitLetter, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc, leftUnitor_naturality, comp_whiskerRight_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]
  rfl

/-- **`Φ•` passing the slid word, pasted with the regrouped sink passing the slide's crossing word and the open sink, is
the C7 brick followed by the sink `F'` carried past `U_W ⊗ sinkAtF F T` read backwards**, the letters rewritten by the
regrouping `sinkRegroup` (the 2×2 grid `compNat_squarePaste`, the three end-cell pastings `sinkFront_paste`,
`sinkTail_paste`, `sinkSinkTail_paste`, the middle letters' trivial squares `squarePaste_idNat_symm'`). -/
theorem sinkOpen_paste :
    squarePaste (bundleOpenSq F y₁' y₂' W T)
        (compNat
          (compNat
            (compNat (compNat (assocInvNat (𝟙 y₁) (𝟙 y₂) (sinkAtF F' W ⊗ₘ 𝟙 T))
                (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (sinkAtF F' W) (𝟙 T)))
              (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (sinkAtF F' W)) (𝟙 T)))
            (compNat (assocNat (sinkAtF F' W) (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 T))
              (whiskerNatLeft (sinkAtF F' W) (assocNat (𝟙 y₁) (𝟙 y₂) (𝟙 T)))))
          (whiskerNatLeft (sinkAtF F' W) (sinkBottomPast F (𝟙 T)))) =
      whiskerRightIso (tlComp₁₂ y₁ (tlComp₁₂ y₂ (sinkRegroup F' W T))).symm _ ≪≫
        compNat (sinkAcrossWg F' y₁ y₂ W T).symm (sinkBottomPast F' (𝟙 W ⊗ₘ sinkAtF F T)).symm ≪≫
        whiskerLeftIso _ (sinkRegroup F' W T) := by
  unfold bundleOpenSq bundleCrossSq
  rw [show (sinkAcrossWg F' y₁ y₂ W T).symm =
      compNat (compNat (compNat (sinkAcrossB1g F' y₁ y₂ W T) (assocInvNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (sinkAtF F' W) (𝟙 T)))
          (whiskerNatRight (braidNat (𝟙 y₁ ⊗ₘ 𝟙 y₂) (sinkAtF F' W)) (𝟙 T)))
        (compNat (assocNat (sinkAtF F' W) (𝟙 y₁ ⊗ₘ 𝟙 y₂) (𝟙 T)) (sinkAcrossB7g F' y₁ y₂ W T)) from rfl]
  rw [← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste,
    sinkFront_paste, sinkTail_paste, sinkSinkTail_paste, squarePaste_idNat_symm', squarePaste_idNat_symm',
    squarePaste_idNat_symm']
  simp only [compNat_conj_first, compNat_conj_middle, compNat_conj_last, whiskerRightIso_symm_self_assoc]

/-- **The C7 hexagon**: the slide of the sink `F` over the strand `W` against the sink `F'` closing onto `W ⊗ T`
(G4's `C_7`) and its carry back across the created crossing by the W-bundle sink brick. Along the letter
`sinkAtF F' (W ⊗ T)`, the slides `slideOverT F W T` (after the sink `F'`) and `slideBundle F y₁' y₂' W T` (over the
bundle `(y₁', y₂', W)`, before it) satisfy the modification axiom from the carry of the closed sink past `sinkAtF F'`
to the brick read backwards pasted with the sink `F'` carried past the open sink under `U_W ⊗ −`, read backwards.
The 27Blk263 instance: `F := d.ev`, `F' := d.coevDual`, `W := A`, `T := T₀` (`c7SinkOn d (A ⊗ T₀) = sinkAtF d.coevDual
(A ⊗ T₀)`). -/
theorem sinkAcrossWg_slide_isModif :
    IsModif (sinkBottomPast F (sinkAtF F' (W ⊗ T)))
      (compNat (sinkAcrossWg F' y₁ y₂ W T).symm (sinkBottomPast F' (𝟙 W ⊗ₘ sinkAtF F T)).symm)
      (slideOverT F W T).hom (slideBundle F y₁' y₂' W T).hom := by
  have h := IsModif.vpaste (slideBundle_isModif_nest F y₁' y₂' W T)
    (slideOverT_isModif_strand F (sinkAtF F' W) T)
  rw [sinkLetter_paste F F' W T, sinkOpen_paste F F' W T] at h
  exact IsModif.of_conj_letters _ _ h

end SinkHex

end BraidedMonoidalBicategory

end Cattrace
