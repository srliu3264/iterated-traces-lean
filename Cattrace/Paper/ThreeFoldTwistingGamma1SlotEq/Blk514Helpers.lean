import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickSlideHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry

/-! # Helpers for the side-B walk block `g1eBSq33Blk514` (G2)

Generic lemmas on hom-level chains of whiskered 2-cells (far commutations, the tailed hexagon of a `compNat`
modification square, the swap identities with tails) and their instances for step 33: the three slide hexagons
of `BrickSlideHex` at `F := d.coevDual`, `W := A`, `T := d.dual`, the `(E6, s5)` swap passed by `E8`, `C7`, `P`,
and the Yang–Baxter triple `(s5, C7, P)`. Names `g1eB33_*`. -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

universe w v u

section GenericBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cell `γ` on two consecutive letters commutes with a 2-cell `θ` on the tail after them (with a continuation). -/
theorem g1eB33_far {P₀ Q R S U : B} {a : P₀ ⟶ Q} {b : Q ⟶ R} {a' : P₀ ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {t t' : R ⟶ U} (θ : t ⟶ t') {v : P₀ ⟶ U} (f : a' ≫ (b' ≫ t') ⟶ v) :
    a ◁ (b ◁ θ) ≫ (α_ _ _ _).inv ≫ γ ▷ t' ≫ (α_ _ _ _).hom ≫ f =
      (α_ _ _ _).inv ≫ γ ▷ t ≫ (α_ _ _ _).hom ≫ a' ◁ (b' ◁ θ) ≫ f := by
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- `g1eB33_far` without a continuation. -/
theorem g1eB33_far' {P₀ Q R S U : B} {a : P₀ ⟶ Q} {b : Q ⟶ R} {a' : P₀ ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {t t' : R ⟶ U} (θ : t ⟶ t') :
    a ◁ (b ◁ θ) ≫ (α_ _ _ _).inv ≫ γ ▷ t' ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ γ ▷ t ≫ (α_ _ _ _).hom ≫ a' ◁ (b' ◁ θ) := by
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- The leading deep part `b' ◁ θ` of a whiskered chain after a cell `γ` jumps before `γ` (deeper first). -/
theorem g1eB33_far_in {P₀ Q R S U : B} {a : P₀ ⟶ Q} {b : Q ⟶ R} {a' : P₀ ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {t t' : R ⟶ U} (θ : t ⟶ t') {u : S ⟶ U} (ρ : b' ≫ t' ⟶ u) {v : P₀ ⟶ U} (f : a' ≫ u ⟶ v) :
    (α_ _ _ _).inv ≫ γ ▷ t ≫ (α_ _ _ _).hom ≫ a' ◁ (b' ◁ θ ≫ ρ) ≫ f =
      a ◁ (b ◁ θ) ≫ (α_ _ _ _).inv ≫ γ ▷ t' ≫ (α_ _ _ _).hom ≫ a' ◁ ρ ≫ f := by
  rw [Bicategory.whiskerLeft_comp_assoc, ← g1eB33_far]

/-- `g1eB33_far_in` without a continuation. -/
theorem g1eB33_far_in' {P₀ Q R S U : B} {a : P₀ ⟶ Q} {b : Q ⟶ R} {a' : P₀ ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {t t' : R ⟶ U} (θ : t ⟶ t') {u : S ⟶ U} (ρ : b' ≫ t' ⟶ u) :
    (α_ _ _ _).inv ≫ γ ▷ t ≫ (α_ _ _ _).hom ≫ a' ◁ (b' ◁ θ ≫ ρ) =
      a ◁ (b ◁ θ) ≫ (α_ _ _ _).inv ≫ γ ▷ t' ≫ (α_ _ _ _).hom ≫ a' ◁ ρ := by
  rw [Bicategory.whiskerLeft_comp, ← g1eB33_far]

/-- The hom-level reading, with a tail `r` and a continuation `f`, of a modification square `IsModif n (compNat σ'.symm
τ'.symm) θ θ'`: the slide `θ'` with the letter `y` after it, then the two squares of `n'` read backwards (`τ'`, `σ'`), is
`n` read backwards then `θ` under the letter `x`. -/
theorem g1eB33_hex_tail {P Q R S T U : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} {s₁ : Q ⟶ T} {s₂ : T ⟶ R}
    {t₁ : P ⟶ U} {y₁ : U ⟶ T} {t₂ : U ⟶ S} {n : x ≫ s ≅ t ≫ y} (σ' : t₁ ≫ y₁ ≅ x ≫ s₁) (τ' : t₂ ≫ y ≅ y₁ ≫ s₂)
    {θ : s ⟶ s₁ ≫ s₂} {θ' : t ⟶ t₁ ≫ t₂} (h : IsModif n (compNat σ'.symm τ'.symm) θ θ')
    {W : B} (r : R ⟶ W) {v : P ⟶ W} (f : x ≫ (s₁ ≫ (s₂ ≫ r)) ⟶ v) :
    θ' ▷ (y ≫ r) ≫ (α_ t₁ t₂ (y ≫ r)).hom ≫ t₁ ◁ (α_ t₂ y r).inv ≫ t₁ ◁ (τ'.hom ▷ r) ≫ t₁ ◁ (α_ y₁ s₂ r).hom ≫
        (α_ t₁ y₁ (s₂ ≫ r)).inv ≫ σ'.hom ▷ (s₂ ≫ r) ≫ (α_ x s₁ (s₂ ≫ r)).hom ≫ f =
      (α_ t y r).inv ≫ n.inv ▷ r ≫ (α_ x s r).hom ≫ x ◁ (θ ▷ r ≫ (α_ s₁ s₂ r).hom) ≫ f := by
  have h' : θ' ▷ y ≫ (compNat σ'.symm τ'.symm).inv = n.inv ≫ x ◁ θ := by
    rw [Iso.comp_inv_eq, Category.assoc, h.eq, Iso.inv_hom_id_assoc]
  have e1 : θ' ▷ (y ≫ r) ≫ (α_ t₁ t₂ (y ≫ r)).hom ≫ t₁ ◁ (α_ t₂ y r).inv ≫ t₁ ◁ (τ'.hom ▷ r) ≫ t₁ ◁ (α_ y₁ s₂ r).hom ≫
        (α_ t₁ y₁ (s₂ ≫ r)).inv ≫ σ'.hom ▷ (s₂ ≫ r) ≫ (α_ x s₁ (s₂ ≫ r)).hom ≫ f =
      (α_ t y r).inv ≫ (θ' ▷ y ≫ (compNat σ'.symm τ'.symm).inv) ▷ r ≫ (α_ x (s₁ ≫ s₂) r).hom ≫ x ◁ (α_ s₁ s₂ r).hom ≫ f := by
    simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
      comp_whiskerRight, Category.assoc]
    bicategory
  rw [e1, h']
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

/-- `g1eB33_hex_tail` without a continuation. -/
theorem g1eB33_hex_tail' {P Q R S T U : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} {s₁ : Q ⟶ T} {s₂ : T ⟶ R}
    {t₁ : P ⟶ U} {y₁ : U ⟶ T} {t₂ : U ⟶ S} {n : x ≫ s ≅ t ≫ y} (σ' : t₁ ≫ y₁ ≅ x ≫ s₁) (τ' : t₂ ≫ y ≅ y₁ ≫ s₂)
    {θ : s ⟶ s₁ ≫ s₂} {θ' : t ⟶ t₁ ≫ t₂} (h : IsModif n (compNat σ'.symm τ'.symm) θ θ') {W : B} (r : R ⟶ W) :
    θ' ▷ (y ≫ r) ≫ (α_ t₁ t₂ (y ≫ r)).hom ≫ t₁ ◁ (α_ t₂ y r).inv ≫ t₁ ◁ (τ'.hom ▷ r) ≫ t₁ ◁ (α_ y₁ s₂ r).hom ≫
        (α_ t₁ y₁ (s₂ ≫ r)).inv ≫ σ'.hom ▷ (s₂ ≫ r) ≫ (α_ x s₁ (s₂ ≫ r)).hom =
      (α_ t y r).inv ≫ n.inv ▷ r ≫ (α_ x s r).hom ≫ x ◁ (θ ▷ r ≫ (α_ s₁ s₂ r).hom) := by
  simpa only [Category.comp_id] using g1eB33_hex_tail σ' τ' h r (𝟙 _)

end GenericBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

section Generic

/-- The swap identity `swap_rest_of` with a tail and a continuation under the carried letter `S`. -/
theorem g1eB33_swap_tail {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom)
    (T : B) (rest : Q ⟶ T) (u : P ⟶ T) (f : A₁' ≫ (A₂' ≫ rest) ⟶ u) :
    (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ f =
      F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom ≫ f) := by
  simpa only [Category.assoc, ← Bicategory.whiskerLeft_comp] using congrArg (· ≫ _ ◁ f) (swap_rest_of H rest)

/-- `g1eB33_swap_tail` with a further continuation after the carried letter. -/
theorem g1eB33_swap_tail₂ {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom)
    (T : B) (rest : Q ⟶ T) (u : P ⟶ T) (f : A₁' ≫ (A₂' ≫ rest) ⟶ u) (v' : X ⟶ T) (g : S ≫ u ⟶ v') :
    (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ f ≫ g =
      F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom ≫ f) ≫ g := by
  simpa only [Category.assoc] using congrArg (· ≫ g) (g1eB33_swap_tail H T rest u f)

/-- The swap identity read with the two passes of the first letter inverted: the triple of a carried letter `S`
passing the pair `(F₁, F₂)` whose swap is `G`, in the order `S` past `F₂` backwards, `G`, `S` past `F₂'`. -/
theorem g1eB33_yb {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (T : B) (rest : Q ⟶ T) :
    (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ C₁'.inv ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom =
      F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) := by
  have h' := congrArg (· ≫ ((α_ _ _ _).inv ≫ C₁'.inv ▷ (_ ≫ rest) ≫ (α_ _ _ _).hom)) (swap_rest_of H rest)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id] at h'
  have h'' := congrArg (F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) ≫ ·) h'
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp] at h''
  exact h''.symm

/-- `g1eB33_swap_tail` preceded by the far commutation of a deep block `θ` sitting under the swapped pair. -/
theorem g1eB33_swap_tail_in {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom)
    (T : B) (rest : Q ⟶ T) {t₀ : R'' ⟶ T} (θ : t₀ ⟶ S'' ≫ rest) (u : P ⟶ T) (f : A₁' ≫ (A₂' ≫ rest) ⟶ u) :
    (α_ _ _ _).inv ≫ G.hom ▷ t₀ ≫ (α_ _ _ _).hom ≫
        F₁' ◁ (F₂' ◁ θ ≫ (α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ f =
      F₁ ◁ (F₂ ◁ θ) ≫ F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom ≫ f) := by
  rw [g1eB33_far_in, g1eB33_swap_tail H T rest u f]

/-- `g1eB33_swap_tail₂` preceded by the far commutation of a deep block `θ` sitting under the swapped pair. -/
theorem g1eB33_swap_tail₂_in {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom)
    (T : B) (rest : Q ⟶ T) {t₀ : R'' ⟶ T} (θ : t₀ ⟶ S'' ≫ rest) (u : P ⟶ T) (f : A₁' ≫ (A₂' ≫ rest) ⟶ u)
    (v' : X ⟶ T) (g : S ≫ u ⟶ v') :
    (α_ _ _ _).inv ≫ G.hom ▷ t₀ ≫ (α_ _ _ _).hom ≫
        F₁' ◁ (F₂' ◁ θ ≫ (α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ f ≫ g =
      F₁ ◁ (F₂ ◁ θ) ≫ F₁ ◁ ((α_ _ _ _).inv ≫ C₂.hom ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫
        (α_ _ _ _).hom ≫ S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom ≫ f) ≫ g := by
  rw [g1eB33_far_in, g1eB33_swap_tail₂ H T rest u f v' g]

/-- `g1eB33_yb` preceded by the far commutation of a deep block `θ` sitting under the carried letter. -/
theorem g1eB33_yb_in {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom)
    (T : B) (rest : Q ⟶ T) {t₀ : Q' ⟶ T} (θ : t₀ ⟶ A₂ ≫ rest) :
    (α_ _ _ _).inv ≫ C₁.hom ▷ t₀ ≫ (α_ _ _ _).hom ≫ S ◁ (A₁ ◁ θ ≫ (α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ C₁'.inv ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom =
      F₁ ◁ (S' ◁ θ) ≫ F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫
        (α_ _ _ _).hom ≫ F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) := by
  rw [g1eB33_far_in, g1eB33_yb H T rest]

/-- The swap identity of `blockInterchange`: a box `f` passes a swapped pair of letters (the twin of
`sinkBottomPast_swap` / `srcBottomPast_swap`). -/
theorem g1eB33_bi_swap {X X' Y Y' Y'' Y₁ : B} (f : X ⟶ X') {g₁ : Y ⟶ Y'} {g₂ : Y' ⟶ Y''} {g₁' : Y ⟶ Y₁} {g₂' : Y₁ ⟶ Y''}
    (h : g₁ ≫ g₂ ≅ g₁' ≫ g₂') :
    (tlComp₂₂ X h).hom ▷ (f ⊗ₘ 𝟙 Y'') ≫ (squarePaste (blockInterchange f g₁') (blockInterchange f g₂')).hom =
      (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₂₂ X' h).hom := by
  have hc := congrArg Iso.hom (blockInterchange_comp_right f g₁ g₂)
  have hc' := congrArg Iso.hom (blockInterchange_comp_right f g₁' g₂')
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hc hc'
  have hs : (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom =
      (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ 𝟙 Y'') ≫ (blockInterchange f (g₁ ≫ g₂)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).inv := by
    rw [hc]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hs' : (squarePaste (blockInterchange f g₁') (blockInterchange f g₂')).hom =
      (tensorLeftComp X g₁' g₂').hom ▷ (f ⊗ₘ 𝟙 Y'') ≫ (blockInterchange f (g₁' ≫ g₂')).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁' g₂').inv := by
    rw [hc']
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [hs, hs']
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  rw [blockInterchange_natural_right_assoc]

end Generic

section Step33

variable (d : TwoDualizableData A)

/-- The box core of G4's `box_across_cross:s6,P` cell at a single-strand tail is `boxCoreT` at the trivial unit
constraint (its `Aux1` cell being `slideCrossNat A d.dual P (𝟙 d.dual)`). -/
theorem g1eB33_boxCore_eq (P : A ⟶ A) :
    whiskerLeftIso (slideCrossW A d.dual A d.dual) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P)
        (((tensorFun B).mapId (A, (d.dual ⊗ d.dual))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫
      (slideCrossNat A d.dual P (𝟙 d.dual)).symm = boxCoreT A d.dual P (Iso.refl (𝟙 d.dual)) := by
  simp only [boxCoreT, boxLetterMerge]
  rw [tlWhisk_refl d.dual (𝟙 d.dual)]
  erw [Iso.trans_refl]
  rw [map₂Iso_refl_refl P (𝟙 d.dual), tlWhisk_refl, tlWhisk_refl, Iso.refl_symm, whiskerRightIso_refl', Iso.trans_refl]

/-- The E8 hexagon of step 33 in the walk's hom-level shape: `slide:Ca,overT` with `E8` after the sink, `E8` past
the slid sink (under `U_A`) and across `s6` (the W-bundle brick `g1eBSrcWAcross4 = srcAcrossWg …`), is `E8` past the
closed sink and the slide over the bundle `(A, d.dual, A)`. `X` is whatever follows under the bundle crossing. -/
theorem g1eB33_hexE8 {W : B} (r : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ W)
    {t' : A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ⟶ W}
    (X : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ sinkAtF d.coevDual d.dual))) ≫ r ⟶ t')
    {v : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ W}
    (f : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual d.dual))) ≫ (bundleCrossW A d.dual A d.dual A d.dual ≫ t') ⟶ v) :
    (slideOverT d.coevDual A d.dual).hom ▷ ((𝟙 A ⊗ₘ srcAt d.evDual d.dual) ≫ r) ≫ (α_ _ _ _).hom ≫
        slideCrossW A d.dual A d.dual ◁ ((α_ _ _ _).inv ≫
          (tlComp₂₂ A (srcBottomPast d.evDual (sinkAtF d.coevDual d.dual))).hom ▷ r ≫ (α_ _ _ _).hom ≫
          (𝟙 A ⊗ₘ srcAt d.evDual (A ⊗ (d.dual ⊗ d.dual))) ◁ X) ≫
        (α_ _ _ _).inv ≫ (srcAcrossWg d.evDual A d.dual A d.dual).hom ▷ t' ≫ (α_ _ _ _).hom ≫ f =
      (α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ srcAt d.evDual d.dual)).inv ▷ r ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ srcAt d.evDual d.dual))) ◁
          ((slideBundle d.coevDual A d.dual A d.dual).hom ▷ r ≫ (α_ _ _ _).hom ≫
            bundleCrossW A d.dual A d.dual A d.dual ◁ X) ≫ f := by
  conv_lhs => rw [Bicategory.whiskerLeft_comp_assoc, Bicategory.whiskerLeft_comp_assoc, Bicategory.whiskerLeft_comp_assoc,
    g1eB33_far]
  have hE8 := srcAcrossWg_slide_isModif d.coevDual d.evDual A d.dual
  rw [tlComp₂₂_symm] at hE8
  rw [g1eB33_hex_tail _ _ hE8]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]

/-- The C7 hexagon of step 33: the slide over the bundle with `C7` after the slid sink, `C7` past it and across the
bundle crossing (the W-bundle sink brick `g1eBSinkWAcross2 = sinkAcrossWg …`), is `C7` past the closed sink and the
slide over `A`. `Y` is whatever follows under `s6`. -/
theorem g1eB33_hexC7 {W : B} (r : A ⊗ d.dual ⟶ W) {t' : A ⊗ (A ⊗ (d.dual ⊗ d.dual)) ⟶ W}
    (Y : (𝟙 A ⊗ₘ sinkAtF d.coevDual d.dual) ≫ r ⟶ t') {v : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⟶ W}
    (f : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (A ⊗ d.dual))) ≫ (slideCrossW A d.dual A d.dual ≫ t') ⟶ v) :
    (slideBundle d.coevDual A d.dual A d.dual).hom ▷ (sinkAtF d.coevDual (A ⊗ d.dual) ≫ r) ≫ (α_ _ _ _).hom ≫
        bundleCrossW A d.dual A d.dual A d.dual ◁ ((α_ _ _ _).inv ≫
          (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ sinkAtF d.coevDual d.dual)).hom ▷ r ≫ (α_ _ _ _).hom ≫
          sinkAtF d.coevDual (A ⊗ (A ⊗ (d.dual ⊗ d.dual))) ◁ Y) ≫
        (α_ _ _ _).inv ≫ (sinkAcrossWg d.coevDual A d.dual A d.dual).hom ▷ t' ≫ (α_ _ _ _).hom ≫ f =
      (α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (sinkAtF d.coevDual (A ⊗ d.dual))).inv ▷ r ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (A ⊗ d.dual))) ◁
          ((slideOverT d.coevDual A d.dual).hom ▷ r ≫ (α_ _ _ _).hom ≫ slideCrossW A d.dual A d.dual ◁ Y) ≫ f := by
  conv_lhs => rw [Bicategory.whiskerLeft_comp_assoc, Bicategory.whiskerLeft_comp_assoc, Bicategory.whiskerLeft_comp_assoc,
    g1eB33_far]
  rw [g1eB33_hex_tail _ _ (sinkAcrossWg_slide_isModif d.coevDual d.coevDual A d.dual)]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]

/-- The P box of step 33: the slide over `A` with the box `P` after the slid sink, `P` past it and across `s6`
(`boxCoreT` at the trivial unit constraint), is `P` past the closed sink and the slide. -/
theorem g1eB33_hexP (P : A ⟶ A) {W : B} (r : A ⊗ d.dual ⟶ W) :
    (slideOverT d.coevDual A d.dual).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ r) ≫ (α_ _ _ _).hom ≫
        slideCrossW A d.dual A d.dual ◁ ((α_ _ _ _).inv ≫
          (blockInterchange P (sinkAtF d.coevDual d.dual)).hom ▷ r ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (boxCoreT A d.dual P (Iso.refl (𝟙 d.dual))).hom ▷ ((𝟙 A ⊗ₘ sinkAtF d.coevDual d.dual) ≫ r) ≫
        (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ r ≫ (α_ _ _ _).hom ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((slideOverT d.coevDual A d.dual).hom ▷ r ≫ (α_ _ _ _).hom) := by
  conv_lhs => rw [Bicategory.whiskerLeft_comp_assoc, Bicategory.whiskerLeft_comp_assoc]
  rw [g1eB33_hex_tail' _ _ (boxCoreT_slide_isModif d.coevDual P (Iso.refl (𝟙 d.dual)))]

/-- `E8` (the source `d.evDual`) passes the pair `(s5, E6)` swapped by `swap:E6,s5` (the swap identity with tails). -/
theorem g1eB33_swapE8 (T : B) (rest : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T) {t₀ : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T} (θ : t₀ ⟶ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual)) ≫ rest) (u : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A ⟶ T) (f : (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest ⟶ u) :
    (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) t₀).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))).hom ▷ t₀ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) t₀).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ◁ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ θ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ f = (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ◁ θ ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ lunitInv (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.evDual ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom ≫ f) :=
  g1eB33_swap_tail_in (tlComp_lift_swap A (tlComp_lift_swap d.dual (tlComp_lift_swap A
    (srcBottomPast_swap d.evDual (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) T rest θ u f

/-- `C7` (the sink `d.coevDual`) passes the pair `(s5, E6)` swapped (deepened once), with a further continuation. -/
theorem g1eB33_swapC7 (T : B) (rest : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T) {t₀ : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T} (θ : t₀ ⟶ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ rest) (u : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A ⟶ T) (f : (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest ⟶ u) (v' : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A ⟶ T) (g : (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ u ⟶ v') :
    (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) t₀).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))))).hom ▷ t₀ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) t₀).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ◁ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ θ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ f ≫ g = (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ◁ θ ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom ≫ f) ≫ g :=
  g1eB33_swap_tail₂_in (tlComp_lift_swap A (tlComp_lift_swap d.dual (sinkBottomPast_swap d.coevDual
    (tlComp₂₂ A (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) T rest θ u f v' g

/-- The box `P` passes the pair `(s5, E6)` swapped (deepened twice). -/
theorem g1eB33_swapP (P : A ⟶ A) (T : B) (rest : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T) {t₀ : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T} (θ : t₀ ⟶ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ rest) (u : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A ⟶ T) (f : (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest ⟶ u) :
    (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) t₀).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))).hom ▷ t₀ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) t₀).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ◁ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ θ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ f = (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ◁ θ ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ A ⊗ d.dual) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual)) ≫ lunit (d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (sinkBottomPast d.ev (braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual))))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ assocInv d.dual A (d.dual ⊗ d.dual ⊗ A) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ d.dual ⊗ A)) ≫ lunit (d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom ≫ f) :=
  g1eB33_swap_tail_in (tlComp_lift_swap A (tlComp_lift_swap d.dual (g1eB33_bi_swap P
    (sinkBottomPast d.ev ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))) T rest θ u f

/-- The Yang–Baxter triple `(s5, C7, P)`: the sink `C7` passes the pair `(P ⊗ U, s5)` swapped by
`blockInterchange P s5` (`box_across:s5,P`), read with the two `swap:C7,P` cells inverted. -/
theorem g1eB33_ybP (P : A ⟶ A) (T : B) (rest : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T) {t₀ : A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual ⟶ T} (θ : t₀ ⟶ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ rest) :
    (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) t₀).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ t₀ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) t₀).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ θ ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A))))).inv ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ≫ rest)).hom = (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ◁ θ ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual))))).inv ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) rest).hom) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ rest)).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))))).hom ▷ ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ rest) ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) ((𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ rest)).hom ≫ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ P ⊗ₘ 𝟙 (d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ◁ ((α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ A ⊗ d.dual)) rest).inv ≫ (tlComp₂₂ A (tlComp₂₂ d.dual (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual)))).hom ▷ rest ≫ (α_ (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ assocInv A d.dual (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) ≫ lunit (A ⊗ d.dual ⊗ A ⊗ d.dual ⊗ d.dual ⊗ A)) (𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ 𝟙 d.dual ⊗ₘ 𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual) rest).hom) :=
  g1eB33_yb_in (tlComp_lift_swap A (tlComp_lift_swap d.dual (sinkBottomPast_swap d.coevDual
    (blockInterchange P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual)))))))) T rest θ

end Step33

end TwoDualizableData

end Cattrace
