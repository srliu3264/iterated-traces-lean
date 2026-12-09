import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.EqStepsB36p7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Blk514Helpers
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBrickTailNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxTailHex

/-! HELPERS block for the walk block `g1eBSq36Blk331` (G2; prefix `g1eB36_`). Scratch: filled as the body is built. -/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section GenericBicategory

variable {C : Type*} [Bicategory C]

/-- A letter rewritten into two (`σ : x ⟶ a' ≫ b'`, the slide) passes a 2-cell acting deeper: the interchange law and the
associator's naturality (the twin of `g1eB33_far` for a one-into-two rewriting). -/
theorem g1eB36_slideFar {P Q R U : C} {x : P ⟶ R} {a' : P ⟶ Q} {b' : Q ⟶ R} (σ : x ⟶ a' ≫ b') {t t' : R ⟶ U}
    (θ : t ⟶ t') {v : P ⟶ U} (f : a' ≫ (b' ≫ t') ⟶ v) :
    σ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) ≫ f = x ◁ θ ≫ σ ▷ t' ≫ (α_ a' b' t').hom ≫ f := by
  rw [whisker_exchange_assoc, associator_naturality_right_assoc]

theorem g1eB36_slideFar' {P Q R U : C} {x : P ⟶ R} {a' : P ⟶ Q} {b' : Q ⟶ R} (σ : x ⟶ a' ≫ b') {t t' : R ⟶ U}
    (θ : t ⟶ t') :
    σ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) = x ◁ θ ≫ σ ▷ t' ≫ (α_ a' b' t').hom := by
  rw [whisker_exchange_assoc, associator_naturality_right]

/-- `g1eB33_far` for a deep 2-cell at the end of a merged whisker: `a ◁ (ρ ≫ b ◁ θ)` before `γ` is `a ◁ ρ` before `γ`
followed by `a' ◁ (b' ◁ θ)`. -/
theorem g1eB36_far_out {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {u : Q ⟶ U} {t t' : R ⟶ U} (ρ : u ⟶ b ≫ t) (θ : t ⟶ t') {v : P ⟶ U} (f : a' ≫ (b' ≫ t') ⟶ v) :
    a ◁ (ρ ≫ b ◁ θ) ≫ (α_ a b t').inv ≫ γ ▷ t' ≫ (α_ a' b' t').hom ≫ f =
      a ◁ ρ ≫ (α_ a b t).inv ≫ γ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) ≫ f := by
  rw [Bicategory.whiskerLeft_comp, Category.assoc, g1eB33_far]

/-- `g1eB36_far_out` for a merged whisker of four cells and the deep cell. -/
theorem g1eB36_far_out4 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {u u₁ u₂ u₃ : Q ⟶ U} {t t' : R ⟶ U} (ρ₁ : u ⟶ u₁) (ρ₂ : u₁ ⟶ u₂) (ρ₃ : u₂ ⟶ u₃) (ρ₄ : u₃ ⟶ b ≫ t) (θ : t ⟶ t')
    {v : P ⟶ U} (f : a' ≫ (b' ≫ t') ⟶ v) :
    a ◁ (ρ₁ ≫ ρ₂ ≫ ρ₃ ≫ ρ₄ ≫ b ◁ θ) ≫ (α_ a b t').inv ≫ γ ▷ t' ≫ (α_ a' b' t').hom ≫ f =
      a ◁ (ρ₁ ≫ ρ₂ ≫ ρ₃ ≫ ρ₄) ≫ (α_ a b t).inv ≫ γ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) ≫ f := by
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [g1eB33_far]

/-- `g1eB36_far_out` for a merged whisker of three cells and the deep cell. -/
theorem g1eB36_far_out3 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {u u₁ u₂ : Q ⟶ U} {t t' : R ⟶ U} (ρ₁ : u ⟶ u₁) (ρ₂ : u₁ ⟶ u₂) (ρ₃ : u₂ ⟶ b ≫ t) (θ : t ⟶ t')
    {v : P ⟶ U} (f : a' ≫ (b' ≫ t') ⟶ v) :
    a ◁ (ρ₁ ≫ ρ₂ ≫ ρ₃ ≫ b ◁ θ) ≫ (α_ a b t').inv ≫ γ ▷ t' ≫ (α_ a' b' t').hom ≫ f =
      a ◁ (ρ₁ ≫ ρ₂ ≫ ρ₃) ≫ (α_ a b t).inv ≫ γ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) ≫ f := by
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [g1eB33_far]

/-- **A brick's tail naturality in the walk's shape**: from the modification axiom `h` of two bricks `θ' : c ≫ e ⟶ b ≫ u`
(at the tail `T`) and `θ : c' ≫ e' ⟶ b' ≫ u'` (at `T'`) along the squares `p₁` (the event passes the crossing `c`), `p₂`
(the event passes the letter `e` after it), `q₁` (the event passes the letter `b` before the crossing), `q₂` (the event
passes the bundle crossing `u`): the event's pass `p₂` under `c` followed by the brick at `T` equals the event moved above
the crossing (`p₁⁻¹`), the brick at `T'` under the event, the pass `q₁` and the pass `q₂` under `b`. -/
theorem g1eB36_brick_tail {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) {w : S ⟶ Z} (ρ : w ⟶ x₁ ≫ (e' ≫ r)) {v : P ⟶ Z} (f : b ≫ (u ≫ (y ≫ r)) ⟶ v) :
    c ◁ (ρ ≫ (α_ x₁ e' r).inv ≫ p₂.hom ▷ r ≫ (α_ e y r).hom) ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫
        (α_ b u (y ≫ r)).hom ≫ f =
      c ◁ ρ ≫ (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫ (α_ x c' (e' ≫ r)).hom ≫
        x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom) ≫ (α_ x b' (u' ≫ r)).inv ≫ q₁.hom ▷ (u' ≫ r) ≫
        (α_ b x₂ (u' ≫ r)).hom ≫ b ◁ ((α_ x₂ u' r).inv ≫ q₂.hom ▷ r ≫ (α_ u y r).hom) ≫ f := by
  have hE := h.eq
  simp only [compNat_hom, Category.assoc] at hE
  have hZ : c ◁ p₂.hom ≫ (α_ c e y).inv ≫ θ' ▷ y =
      (α_ c x₁ e').inv ≫ p₁.inv ▷ e' ≫ (α_ x c' e').hom ≫ x ◁ θ ≫ (α_ x b' u').inv ≫ q₁.hom ▷ u' ≫
        (α_ b x₂ u').hom ≫ b ◁ q₂.hom ≫ (α_ b u y).inv := by
    rw [← cancel_epi ((α_ x c' e').inv ≫ p₁.hom ▷ e' ≫ (α_ c x₁ e').hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    exact hE.symm
  have L : c ◁ (ρ ≫ (α_ x₁ e' r).inv ≫ p₂.hom ▷ r ≫ (α_ e y r).hom) ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫
      (α_ b u (y ≫ r)).hom ≫ f =
      c ◁ ρ ≫ c ◁ (α_ x₁ e' r).inv ≫ (α_ c (x₁ ≫ e') r).inv ≫
        (c ◁ p₂.hom ≫ (α_ c e y).inv ≫ θ' ▷ y) ▷ r ≫ (α_ (b ≫ u) y r).hom ≫ (α_ b u (y ≫ r)).hom ≫ f := by
    simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    bicategory
  rw [L, hZ]
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

/-- `g1eB36_far_out` without a continuation. -/
theorem g1eB36_far_out' {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {u : Q ⟶ U} {t t' : R ⟶ U} (ρ : u ⟶ b ≫ t) (θ : t ⟶ t') :
    a ◁ (ρ ≫ b ◁ θ) ≫ (α_ a b t').inv ≫ γ ▷ t' ≫ (α_ a' b' t').hom =
      a ◁ ρ ≫ (α_ a b t).inv ≫ γ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) := by
  have e := g1eB36_far_out γ ρ θ (𝟙 _)
  simpa only [Category.comp_id] using e

/-- `g1eB36_brick_tail` without the cells before the pass. -/
theorem g1eB36_brick_tail₀ {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) {v : P ⟶ Z} (f : b ≫ (u ≫ (y ≫ r)) ⟶ v) :
    c ◁ ((α_ x₁ e' r).inv ≫ p₂.hom ▷ r ≫ (α_ e y r).hom) ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫
        (α_ b u (y ≫ r)).hom ≫ f =
      (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫ (α_ x c' (e' ≫ r)).hom ≫
        x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom) ≫ (α_ x b' (u' ≫ r)).inv ≫ q₁.hom ▷ (u' ≫ r) ≫
        (α_ b x₂ (u' ≫ r)).hom ≫ b ◁ ((α_ x₂ u' r).inv ≫ q₂.hom ▷ r ≫ (α_ u y r).hom) ≫ f := by
  have e := g1eB36_brick_tail h r (𝟙 _) f
  simpa only [Category.id_comp, Bicategory.whiskerLeft_id] using e

/-- `g1eB36_brick_tail` without a continuation. -/
theorem g1eB36_brick_tail' {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) {w : S ⟶ Z} (ρ : w ⟶ x₁ ≫ (e' ≫ r)) :
    c ◁ (ρ ≫ (α_ x₁ e' r).inv ≫ p₂.hom ▷ r ≫ (α_ e y r).hom) ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫
        (α_ b u (y ≫ r)).hom =
      c ◁ ρ ≫ (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫ (α_ x c' (e' ≫ r)).hom ≫
        x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom) ≫ (α_ x b' (u' ≫ r)).inv ≫ q₁.hom ▷ (u' ≫ r) ≫
        (α_ b x₂ (u' ≫ r)).hom ≫ b ◁ ((α_ x₂ u' r).inv ≫ q₂.hom ▷ r ≫ (α_ u y r).hom) := by
  have e := g1eB36_brick_tail h r ρ (𝟙 _)
  simpa only [Category.comp_id] using e

/-- `g1eB36_brick_tail` without the cells before the pass and without a continuation. -/
theorem g1eB36_brick_tail₀' {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) :
    c ◁ ((α_ x₁ e' r).inv ≫ p₂.hom ▷ r ≫ (α_ e y r).hom) ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫
        (α_ b u (y ≫ r)).hom =
      (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫ (α_ x c' (e' ≫ r)).hom ≫
        x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom) ≫ (α_ x b' (u' ≫ r)).inv ≫ q₁.hom ▷ (u' ≫ r) ≫
        (α_ b x₂ (u' ≫ r)).hom ≫ b ◁ ((α_ x₂ u' r).inv ≫ q₂.hom ▷ r ≫ (α_ u y r).hom) := by
  have e := g1eB36_brick_tail₀ h r (𝟙 _)
  simpa only [Category.comp_id] using e

/-- **A brick's strand naturality in the walk's shape** (the configuration read backwards): the event passes the letter
`e` (as `p₂⁻¹`, under `c`), then the crossing `c` (as `p₁⁻¹`), then the brick `θ` under the event, equals the brick `θ'`
followed by the event passing the other crossing `u` (as `q₂⁻¹`, under `b`) and the letter `b` (as `q₁⁻¹`). -/
theorem g1eB36_strand_tail {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) {w : S ⟶ Z} (ρ : w ⟶ e ≫ (y ≫ r)) {v₁ : Q ⟶ Z} (g : b' ≫ (u' ≫ r) ⟶ v₁) {v : P ⟶ Z}
    (f : x ≫ v₁ ⟶ v) :
    c ◁ (ρ ≫ (α_ e y r).inv ≫ p₂.inv ▷ r ≫ (α_ x₁ e' r).hom) ≫ (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫
        (α_ x c' (e' ≫ r)).hom ≫ x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom ≫ g) ≫ f =
      c ◁ ρ ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫ (α_ b u (y ≫ r)).hom ≫
        b ◁ ((α_ u y r).inv ≫ q₂.inv ▷ r ≫ (α_ x₂ u' r).hom) ≫ (α_ b x₂ (u' ≫ r)).inv ≫ q₁.inv ▷ (u' ≫ r) ≫
        (α_ x b' (u' ≫ r)).hom ≫ x ◁ g ≫ f := by
  have hE := h.eq
  simp only [compNat_hom, Category.assoc] at hE
  have hZ : c ◁ p₂.inv ≫ (α_ c x₁ e').inv ≫ p₁.inv ▷ e' ≫ (α_ x c' e').hom ≫ x ◁ θ =
      (α_ c e y).inv ≫ θ' ▷ y ≫ (α_ b u y).hom ≫ b ◁ q₂.inv ≫ (α_ b x₂ u').inv ≫ q₁.inv ▷ u' ≫
        (α_ x b' u').hom := by
    rw [← cancel_mono ((α_ x b' u').inv ≫ q₁.hom ▷ u' ≫ (α_ b x₂ u').hom ≫ b ◁ q₂.hom ≫ (α_ b u y).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      inv_hom_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hE]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      inv_hom_whiskerRight_assoc]
  have L : c ◁ (ρ ≫ (α_ e y r).inv ≫ p₂.inv ▷ r ≫ (α_ x₁ e' r).hom) ≫ (α_ c x₁ (e' ≫ r)).inv ≫
      p₁.inv ▷ (e' ≫ r) ≫ (α_ x c' (e' ≫ r)).hom ≫ x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom ≫ g) ≫ f =
      c ◁ ρ ≫ c ◁ (α_ e y r).inv ≫ (α_ c (e ≫ y) r).inv ≫
        (c ◁ p₂.inv ≫ (α_ c x₁ e').inv ≫ p₁.inv ▷ e' ≫ (α_ x c' e').hom ≫ x ◁ θ) ▷ r ≫
        (α_ x (b' ≫ u') r).hom ≫ x ◁ (α_ b' u' r).hom ≫ x ◁ g ≫ f := by
    simp only [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    bicategory
  rw [L, hZ]
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

/-- `g1eB36_strand_tail` without the outer continuation. -/
theorem g1eB36_strand_tail' {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) {w : S ⟶ Z} (ρ : w ⟶ e ≫ (y ≫ r)) {v₁ : Q ⟶ Z} (g : b' ≫ (u' ≫ r) ⟶ v₁) :
    c ◁ (ρ ≫ (α_ e y r).inv ≫ p₂.inv ▷ r ≫ (α_ x₁ e' r).hom) ≫ (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫
        (α_ x c' (e' ≫ r)).hom ≫ x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom ≫ g) =
      c ◁ ρ ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫ (α_ b u (y ≫ r)).hom ≫
        b ◁ ((α_ u y r).inv ≫ q₂.inv ▷ r ≫ (α_ x₂ u' r).hom) ≫ (α_ b x₂ (u' ≫ r)).inv ≫ q₁.inv ▷ (u' ≫ r) ≫
        (α_ x b' (u' ≫ r)).hom ≫ x ◁ g := by
  have e := g1eB36_strand_tail h r ρ g (𝟙 _)
  simpa only [Category.comp_id] using e

/-- A transport `p : x ≫ c' ≅ cc ≫ x₁` and its inverse, with a cell `φ` on the tail between them,
cancel: the cell passes to the right of the whisker. -/
theorem g1eB36_cancel_transport {P Q R S T : C} {x : P ⟶ Q} {c' : Q ⟶ R} {cc : P ⟶ S} {x₁ : S ⟶ R}
    (p : x ≫ c' ≅ cc ≫ x₁) {r r' : R ⟶ T} (φ : r ⟶ r') {v : P ⟶ T} (f : x ≫ (c' ≫ r') ⟶ v) :
    (α_ x c' r).inv ≫ p.hom ▷ r ≫ (α_ cc x₁ r).hom ≫ cc ◁ (x₁ ◁ φ) ≫ (α_ cc x₁ r').inv ≫
        p.inv ▷ r' ≫ (α_ x c' r').hom ≫ f =
      x ◁ (c' ◁ φ) ≫ f := by
  rw [← Bicategory.associator_naturality_right_assoc, Iso.hom_inv_id_assoc,
    ← Bicategory.whisker_exchange_assoc, Bicategory.hom_inv_whiskerRight_assoc,
    Bicategory.associator_naturality_right_assoc, Iso.inv_hom_id_assoc]

/-- `g1eB36_cancel_transport` with the right-hand whisker continuing a merged chain. -/
theorem g1eB36_cancel_transport_merge {P Q R S T : C} {x : P ⟶ Q} {c' : Q ⟶ R} {cc : P ⟶ S} {x₁ : S ⟶ R}
    (p : x ≫ c' ≅ cc ≫ x₁) {r r' : R ⟶ T} (φ : r ⟶ r') {w : Q ⟶ T} (ψ : c' ≫ r' ⟶ w) {v : P ⟶ T}
    (f : x ≫ w ⟶ v) :
    (α_ x c' r).inv ≫ p.hom ▷ r ≫ (α_ cc x₁ r).hom ≫ cc ◁ (x₁ ◁ φ) ≫ (α_ cc x₁ r').inv ≫
        p.inv ▷ r' ≫ (α_ x c' r').hom ≫ x ◁ ψ ≫ f =
      x ◁ (c' ◁ φ ≫ ψ) ≫ f := by
  rw [g1eB36_cancel_transport, Bicategory.whiskerLeft_comp, Category.assoc]

end GenericBicategory


section Carries

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The source carry past a letter split in two** (`ν : H ≅ G₁ ≫ G₂`, the slide): read with the source as the mover, the
carry past `H` and the pasting of the carries past `G₁`, `G₂` satisfy the modification axiom from the split after the carry
(`U ⊗ (U ⊗ ν)` as `tlComp₁₂`) to the split before it (`srcBottomPast_natural_right`, `srcBottomPast_comp`). -/
theorem g1eB36_srcCarry_split {z₁ z₂ R R₁ R₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {H : R ⟶ R₂} {G₁ : R ⟶ R₁}
    {G₂ : R₁ ⟶ R₂} (ν : H ≅ G₁ ≫ G₂) :
    IsModif (srcBottomPast S H).symm (compNat (srcBottomPast S G₁).symm (srcBottomPast S G₂).symm)
      (tlComp₁₂ z₁ (tlComp₁₂ z₂ ν)).hom ν.hom := by
  have h := srcBottomPast_natural_right S ν.hom
  rw [srcBottomPast_comp] at h
  have hw : (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ ν.hom)) =
      (tlWhisk z₁ (tlWhisk z₂ ν)).hom := by
    simp only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [hw] at h
  simp only [Iso.trans_hom, whiskerLeftIso_hom] at h
  have e : tlComp₁₂ z₁ (tlComp₁₂ z₂ ν) =
      tlWhisk z₁ (tlWhisk z₂ ν) ≪≫ (tlComp₂₁ z₁ (tensorLeftComp z₂ G₁ G₂)).symm := by
    simp only [tlComp₁₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]
  have sp : (compNat (srcBottomPast S G₁).symm (srcBottomPast S G₂).symm).hom =
      (squarePaste (srcBottomPast S G₁) (srcBottomPast S G₂)).inv := by
    simp only [compNat_hom, squarePaste, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv, Category.assoc]
  unfold IsModif
  rw [e, sp]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← cancel_epi (srcBottomPast S H).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono ((squarePaste (srcBottomPast S G₁) (srcBottomPast S G₂)).hom ≫
      (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ G₁ G₂)).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h.symm

/-- The sink carry past a letter split in two (the twin of `g1eB36_srcCarry_split`: `sinkBottomPast_natural_right`,
`sinkBottomPast_comp`). -/
theorem g1eB36_sinkCarry_split {y₁ y₂ R R₁ R₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {H : R ⟶ R₂} {G₁ : R ⟶ R₁}
    {G₂ : R₁ ⟶ R₂} (ν : H ≅ G₁ ≫ G₂) :
    IsModif (sinkBottomPast F H).symm (compNat (sinkBottomPast F G₁).symm (sinkBottomPast F G₂).symm)
      ν.hom (tlComp₁₂ y₁ (tlComp₁₂ y₂ ν)).hom := by
  have h := sinkBottomPast_natural_right F ν.hom
  rw [sinkBottomPast_comp] at h
  have hw : (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 y₂) ×ₘ ν.hom)) =
      (tlWhisk y₁ (tlWhisk y₂ ν)).hom := by
    simp only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [hw] at h
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom] at h
  have e : tlComp₁₂ y₁ (tlComp₁₂ y₂ ν) =
      tlWhisk y₁ (tlWhisk y₂ ν) ≪≫ (tlComp₂₁ y₁ (tensorLeftComp y₂ G₁ G₂)).symm := by
    simp only [tlComp₁₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_symm, Iso.trans_assoc]
  have sp : (compNat (sinkBottomPast F G₁).symm (sinkBottomPast F G₂).symm).hom =
      (squarePaste (sinkBottomPast F G₁) (sinkBottomPast F G₂)).inv := by
    simp only [compNat_hom, squarePaste, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv, Category.assoc]
  unfold IsModif
  rw [e, sp]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.comp_whiskerRight]
  rw [← cancel_epi (sinkBottomPast F H).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (squarePaste (sinkBottomPast F G₁) (sinkBottomPast F G₂)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.symm

/-- The box passing a letter split in two (the twin of `g1eB36_srcCarry_split` for `blockInterchange`:
`blockInterchange_natural_right`, `blockInterchange_comp_right`). -/
theorem g1eB36_blockCarry_split {X X' R R₁ R₂ : B} (P : X ⟶ X') {H : R ⟶ R₂} {G₁ : R ⟶ R₁} {G₂ : R₁ ⟶ R₂}
    (ν : H ≅ G₁ ≫ G₂) :
    IsModif (blockInterchange P H).symm (compNat (blockInterchange P G₁).symm (blockInterchange P G₂).symm)
      (tlComp₁₂ X' ν).hom (tlComp₁₂ X ν).hom := by
  have h := blockInterchange_natural_right P ν.hom
  rw [blockInterchange_comp_right] at h
  have hw : ∀ (Z : B), (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ ν.hom) = (tlWhisk Z ν).hom := by
    intro Z; simp only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [hw, hw] at h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h
  have sp : (compNat (blockInterchange P G₁).symm (blockInterchange P G₂).symm).hom =
      (squarePaste (blockInterchange P G₁) (blockInterchange P G₂)).inv := by
    simp only [compNat_hom, squarePaste, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      Iso.symm_inv, Category.assoc]
  unfold IsModif
  rw [sp]
  simp only [tlComp₁₂, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight,
    Category.assoc]
  rw [← cancel_epi (blockInterchange P H).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono ((squarePaste (blockInterchange P G₁) (blockInterchange P G₂)).hom ≫
      (P ⊗ₘ 𝟙 R) ◁ (tensorLeftComp X' G₁ G₂).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h.symm

/-- The sink carry past a letter rewritten by `μ`, read backwards: the glue on the letter after the carry moves to before
it (`sinkBottomPast_natural_iso`). -/
theorem g1eB36_sink_glue {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E E' : R ⟶ R'} (μ : E ≅ E') :
    (sinkBottomPast F E).inv ≫ (tlWhisk y₁ (tlWhisk y₂ μ)).hom ▷ (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R') =
      (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ μ.hom ≫ (sinkBottomPast F E').inv := by
  have h := congrArg Iso.hom (sinkBottomPast_natural_iso F μ)
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [← cancel_mono (sinkBottomPast F E').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (sinkBottomPast F E).hom, Iso.hom_inv_id_assoc]
  exact h

end Carries

section SplitTail

variable {C : Type*} [Bicategory C]

/-- The hom-level form, in the walk's shape, of a modification axiom `IsModif n (compNat n₁' n₂') θ θ'` between a square `n`
and the pasting of two squares along the letters (the mover `x` passes the letter `s` split by `θ` into `s₁ ≫ s₂`; `θ'` the
split of the letter `t` before the carry): with a rest `r` and a continuation `f`, the split before the carry followed by
the two carries equals the single carry followed by the split after it. -/
theorem g1eB36_split_tail {P Q R S T U V : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ T} {y : T ⟶ R}
    {s₁ : Q ⟶ S} {s₂ : S ⟶ R} {t₁ : P ⟶ U} {x₁ : U ⟶ S} {t₂ : U ⟶ T}
    {n : x ≫ s ≅ t ≫ y} {n₁' : x ≫ s₁ ≅ t₁ ≫ x₁} {n₂' : x₁ ≫ s₂ ≅ t₂ ≫ y} {θ : s ⟶ s₁ ≫ s₂} {θ' : t ⟶ t₁ ≫ t₂}
    (h : IsModif n (compNat n₁' n₂') θ θ') (r : R ⟶ V) {v : P ⟶ V} (f : x ≫ (s₁ ≫ (s₂ ≫ r)) ⟶ v) :
    θ' ▷ (y ≫ r) ≫ (α_ t₁ t₂ (y ≫ r)).hom ≫ t₁ ◁ ((α_ t₂ y r).inv ≫ n₂'.inv ▷ r ≫ (α_ x₁ s₂ r).hom) ≫
        (α_ t₁ x₁ (s₂ ≫ r)).inv ≫ n₁'.inv ▷ (s₂ ≫ r) ≫ (α_ x s₁ (s₂ ≫ r)).hom ≫ f =
      (α_ t y r).inv ≫ n.inv ▷ r ≫ (α_ x s r).hom ≫ x ◁ (θ ▷ r ≫ (α_ s₁ s₂ r).hom) ≫ f := by
  have e := h.eq
  simp only [compNat_hom] at e
  have hZ : n.inv ≫ x ◁ θ = θ' ▷ y ≫ (α_ t₁ t₂ y).hom ≫ t₁ ◁ n₂'.inv ≫ (α_ t₁ x₁ s₂).inv ≫ n₁'.inv ▷ s₂ ≫
      (α_ x s₁ s₂).hom := by
    rw [← cancel_mono ((α_ x s₁ s₂).inv ≫ n₁'.hom ▷ s₂ ≫ (α_ t₁ x₁ s₂).hom ≫ t₁ ◁ n₂'.hom ≫ (α_ t₁ t₂ y).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      inv_hom_whiskerRight_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_epi n.hom, Iso.hom_inv_id_assoc]
    exact e
  conv_rhs => rw [Bicategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, hZ]
  simp only [comp_whiskerRight, Category.assoc]
  bicategory

theorem g1eB36_split_tail' {P Q R S T U V : C} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ T} {y : T ⟶ R}
    {s₁ : Q ⟶ S} {s₂ : S ⟶ R} {t₁ : P ⟶ U} {x₁ : U ⟶ S} {t₂ : U ⟶ T}
    {n : x ≫ s ≅ t ≫ y} {n₁' : x ≫ s₁ ≅ t₁ ≫ x₁} {n₂' : x₁ ≫ s₂ ≅ t₂ ≫ y} {θ : s ⟶ s₁ ≫ s₂} {θ' : t ⟶ t₁ ≫ t₂}
    (h : IsModif n (compNat n₁' n₂') θ θ') (r : R ⟶ V) :
    θ' ▷ (y ≫ r) ≫ (α_ t₁ t₂ (y ≫ r)).hom ≫ t₁ ◁ ((α_ t₂ y r).inv ≫ n₂'.inv ▷ r ≫ (α_ x₁ s₂ r).hom) ≫
        (α_ t₁ x₁ (s₂ ≫ r)).inv ≫ n₁'.inv ▷ (s₂ ≫ r) ≫ (α_ x s₁ (s₂ ≫ r)).hom =
      (α_ t y r).inv ≫ n.inv ▷ r ≫ (α_ x s r).hom ≫ x ◁ (θ ▷ r ≫ (α_ s₁ s₂ r).hom) := by
  have e := g1eB36_split_tail h r (𝟙 _)
  simpa only [Category.comp_id] using e

end SplitTail



section SlideTails

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **The source carry past the slide, in the walk's shape**: the slide `ν : H ≅ G₁ ≫ G₂` of a tail letter under
`U_W ⊗ −` followed by the source carries past `G₂` (under `G₁`) and `G₁` equals the carry past `H` followed by the slide
after the source (`U_W ⊗ (U ⊗ (U ⊗ ν))`). -/
theorem g1eB36_src_slide_tail {z₁ z₂ R R₁ R₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {H : R ⟶ R₂} {G₁ : R ⟶ R₁}
    {G₂ : R₁ ⟶ R₂} (ν : H ≅ G₁ ≫ G₂) {V : B} (r : W ⊗ (z₁ ⊗ (z₂ ⊗ R₂)) ⟶ V) :
    (tlComp₁₂ W ν).hom ▷ ((𝟙 W ⊗ₘ lunitInv R₂ ≫ (S ⊗ₘ 𝟙 R₂) ≫ assoc z₁ z₂ R₂) ≫ r) ≫
      (α_ (𝟙 W ⊗ₘ G₁) (𝟙 W ⊗ₘ G₂) ((𝟙 W ⊗ₘ lunitInv R₂ ≫ (S ⊗ₘ 𝟙 R₂) ≫ assoc z₁ z₂ R₂) ≫ r)).hom ≫
        (𝟙 W ⊗ₘ G₁) ◁
            ((α_ (𝟙 W ⊗ₘ G₂) (𝟙 W ⊗ₘ lunitInv R₂ ≫ (S ⊗ₘ 𝟙 R₂) ≫ assoc z₁ z₂ R₂) r).inv ≫
              (tlComp₂₂ W (srcBottomPast S G₂)).hom ▷ r ≫
                (α_ (𝟙 W ⊗ₘ lunitInv R₁ ≫ (S ⊗ₘ 𝟙 R₁) ≫ assoc z₁ z₂ R₁) (𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₂) r).hom) ≫
          (α_ (𝟙 W ⊗ₘ G₁) (𝟙 W ⊗ₘ lunitInv R₁ ≫ (S ⊗ₘ 𝟙 R₁) ≫ assoc z₁ z₂ R₁) ((𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₂) ≫ r)).inv ≫
            (tlComp₂₂ W (srcBottomPast S G₁)).hom ▷ ((𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₂) ≫ r) ≫
              (α_ (𝟙 W ⊗ₘ lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₁)
                  ((𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₂) ≫ r)).hom =
    (α_ (𝟙 W ⊗ₘ H) (𝟙 W ⊗ₘ lunitInv R₂ ≫ (S ⊗ₘ 𝟙 R₂) ≫ assoc z₁ z₂ R₂) r).inv ≫
      (tlComp₂₂ W (srcBottomPast S H)).hom ▷ r ≫
        (α_ (𝟙 W ⊗ₘ lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ H) r).hom ≫
          (𝟙 W ⊗ₘ lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁
            ((tlComp₁₂ W (tlComp₁₂ z₁ (tlComp₁₂ z₂ ν))).hom ▷ r ≫
              (α_ (𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₁) (𝟙 W ⊗ₘ 𝟙 z₁ ⊗ₘ 𝟙 z₂ ⊗ₘ G₂) r).hom) := by
  have h := IsModif.tlComp₁₂ W (g1eB36_srcCarry_split S ν)
  simp only [tlComp₂₂_symm] at h
  have e := g1eB36_split_tail' h r
  simpa only [Iso.symm_inv] using e

/-- The sink carry past the slide, in the walk's shape (the twin of `g1eB36_src_slide_tail`). -/
theorem g1eB36_sink_slide_tail {y₁ y₂ R R₁ R₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {H : R ⟶ R₂} {G₁ : R ⟶ R₁}
    {G₂ : R₁ ⟶ R₂} (ν : H ≅ G₁ ≫ G₂) {V : B} (r : R₂ ⟶ V) :
    (tlComp₁₂ y₁ (tlComp₁₂ y₂ ν)).hom ▷ ((assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) ≫ r) ≫
      (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₁) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₂) ((assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) ≫ r)).hom ≫
        (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₁) ◁
            ((α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₂) (assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) r).inv ≫
              (sinkBottomPast F G₂).hom ▷ r ≫ (α_ (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁) G₂ r).hom) ≫
          (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₁) (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁) (G₂ ≫ r)).inv ≫
            (sinkBottomPast F G₁).hom ▷ (G₂ ≫ r) ≫ (α_ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) G₁ (G₂ ≫ r)).hom =
    (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ H) (assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) r).inv ≫
      (sinkBottomPast F H).hom ▷ r ≫
        (α_ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) H r).hom ≫
          (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ (ν.hom ▷ r ≫ (α_ G₁ G₂ r).hom) := by
  have e := g1eB36_split_tail' (g1eB36_sinkCarry_split F ν) r
  simpa only [Iso.symm_inv] using e

/-- The box past the slide, in the walk's shape (the twin of `g1eB36_src_slide_tail` for `blockInterchange`). -/
theorem g1eB36_block_slide_tail {X X' R R₁ R₂ : B} (P : X ⟶ X') {H : R ⟶ R₂} {G₁ : R ⟶ R₁} {G₂ : R₁ ⟶ R₂}
    (ν : H ≅ G₁ ≫ G₂) {V : B} (r : X' ⊗ R₂ ⟶ V) :
    (tlComp₁₂ X ν).hom ▷ ((P ⊗ₘ 𝟙 R₂) ≫ r) ≫
      (α_ (𝟙 X ⊗ₘ G₁) (𝟙 X ⊗ₘ G₂) ((P ⊗ₘ 𝟙 R₂) ≫ r)).hom ≫
        (𝟙 X ⊗ₘ G₁) ◁
            ((α_ (𝟙 X ⊗ₘ G₂) (P ⊗ₘ 𝟙 R₂) r).inv ≫
              (blockInterchange P G₂).hom ▷ r ≫ (α_ (P ⊗ₘ 𝟙 R₁) (𝟙 X' ⊗ₘ G₂) r).hom) ≫
          (α_ (𝟙 X ⊗ₘ G₁) (P ⊗ₘ 𝟙 R₁) ((𝟙 X' ⊗ₘ G₂) ≫ r)).inv ≫
            (blockInterchange P G₁).hom ▷ ((𝟙 X' ⊗ₘ G₂) ≫ r) ≫ (α_ (P ⊗ₘ 𝟙 R) (𝟙 X' ⊗ₘ G₁) ((𝟙 X' ⊗ₘ G₂) ≫ r)).hom =
    (α_ (𝟙 X ⊗ₘ H) (P ⊗ₘ 𝟙 R₂) r).inv ≫
      (blockInterchange P H).hom ▷ r ≫
        (α_ (P ⊗ₘ 𝟙 R) (𝟙 X' ⊗ₘ H) r).hom ≫
          (P ⊗ₘ 𝟙 R) ◁ ((tlComp₁₂ X' ν).hom ▷ r ≫ (α_ (𝟙 X' ⊗ₘ G₁) (𝟙 X' ⊗ₘ G₂) r).hom) := by
  have e := g1eB36_split_tail' (g1eB36_blockCarry_split P ν) r
  simpa only [Iso.symm_inv] using e

/-- The sink carry past the slide, in the walk's shape (the twin of `g1eB36_src_slide_tail`). -/
theorem g1eB36_sink_slide_tail_f {y₁ y₂ R R₁ R₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {H : R ⟶ R₂} {G₁ : R ⟶ R₁}
    {G₂ : R₁ ⟶ R₂} (ν : H ≅ G₁ ≫ G₂) {V : B} (r : R₂ ⟶ V) {v : _} (f : (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ (G₁ ≫ (G₂ ≫ r)) ⟶ v) :
    (tlComp₁₂ y₁ (tlComp₁₂ y₂ ν)).hom ▷ ((assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) ≫ r) ≫
      (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₁) (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₂) ((assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) ≫ r)).hom ≫
        (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₁) ◁
            ((α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₂) (assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) r).inv ≫
              (sinkBottomPast F G₂).hom ▷ r ≫ (α_ (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁) G₂ r).hom) ≫
          (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ G₁) (assocInv y₁ y₂ R₁ ≫ (F ⊗ₘ 𝟙 R₁) ≫ lunit R₁) (G₂ ≫ r)).inv ≫
            (sinkBottomPast F G₁).hom ▷ (G₂ ≫ r) ≫ (α_ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) G₁ (G₂ ≫ r)).hom ≫ f =
    (α_ (𝟙 y₁ ⊗ₘ 𝟙 y₂ ⊗ₘ H) (assocInv y₁ y₂ R₂ ≫ (F ⊗ₘ 𝟙 R₂) ≫ lunit R₂) r).inv ≫
      (sinkBottomPast F H).hom ▷ r ≫
        (α_ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) H r).hom ≫
          (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ◁ (ν.hom ▷ r ≫ (α_ G₁ G₂ r).hom) ≫ f := by
  have e := g1eB36_split_tail (g1eB36_sinkCarry_split F ν) r f
  simpa only [Iso.symm_inv] using e

/-- The box past the slide, in the walk's shape (the twin of `g1eB36_src_slide_tail` for `blockInterchange`). -/
theorem g1eB36_block_slide_tail_f {X X' R R₁ R₂ : B} (P : X ⟶ X') {H : R ⟶ R₂} {G₁ : R ⟶ R₁} {G₂ : R₁ ⟶ R₂}
    (ν : H ≅ G₁ ≫ G₂) {V : B} (r : X' ⊗ R₂ ⟶ V) {v : _} (f : (P ⊗ₘ 𝟙 R) ≫ ((𝟙 X' ⊗ₘ G₁) ≫ ((𝟙 X' ⊗ₘ G₂) ≫ r)) ⟶ v) :
    (tlComp₁₂ X ν).hom ▷ ((P ⊗ₘ 𝟙 R₂) ≫ r) ≫
      (α_ (𝟙 X ⊗ₘ G₁) (𝟙 X ⊗ₘ G₂) ((P ⊗ₘ 𝟙 R₂) ≫ r)).hom ≫
        (𝟙 X ⊗ₘ G₁) ◁
            ((α_ (𝟙 X ⊗ₘ G₂) (P ⊗ₘ 𝟙 R₂) r).inv ≫
              (blockInterchange P G₂).hom ▷ r ≫ (α_ (P ⊗ₘ 𝟙 R₁) (𝟙 X' ⊗ₘ G₂) r).hom) ≫
          (α_ (𝟙 X ⊗ₘ G₁) (P ⊗ₘ 𝟙 R₁) ((𝟙 X' ⊗ₘ G₂) ≫ r)).inv ≫
            (blockInterchange P G₁).hom ▷ ((𝟙 X' ⊗ₘ G₂) ≫ r) ≫ (α_ (P ⊗ₘ 𝟙 R) (𝟙 X' ⊗ₘ G₁) ((𝟙 X' ⊗ₘ G₂) ≫ r)).hom ≫ f =
    (α_ (𝟙 X ⊗ₘ H) (P ⊗ₘ 𝟙 R₂) r).inv ≫
      (blockInterchange P H).hom ▷ r ≫
        (α_ (P ⊗ₘ 𝟙 R) (𝟙 X' ⊗ₘ H) r).hom ≫
          (P ⊗ₘ 𝟙 R) ◁ ((tlComp₁₂ X' ν).hom ▷ r ≫ (α_ (𝟙 X' ⊗ₘ G₁) (𝟙 X' ⊗ₘ G₂) r).hom) ≫ f := by
  have e := g1eB36_split_tail (g1eB36_blockCarry_split P ν) r f
  simpa only [Iso.symm_inv] using e

end SlideTails

section HexGlue

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The box's letter merge `U_{y₁ ⊗ (y₂ ⊗ T)} ≅ U_{y₁} ⊗ (U_{y₂} ⊗ U_T)` at the idle tail. -/
abbrev g1eB36_blm (y₁ y₂ T : B) : 𝟙 (y₁ ⊗ (y₂ ⊗ T)) ≅ 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T) :=
  boxLetterMerge y₁ y₂ (Iso.refl (𝟙 T))

theorem g1eB36_blm_symm (y₁ y₂ T : B) :
    (g1eB36_blm y₁ y₂ T).symm =
      tlWhisk y₁ (tlWhisk y₂ (Iso.refl (𝟙 T)) ≪≫ (tensorFun B).mapId (y₂, T)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ T) := by
  simp only [g1eB36_blm, boxLetterMerge, Iso.trans_symm, Iso.symm_symm_eq, ← tlWhisk_symm, tlWhisk_refl,
    Iso.refl_trans]
  ext
  simp

/-- `(whiskerLeftIso f e).symm` is the whiskering of the inverse. -/
theorem g1eB36_whiskerLeftIso_symm {C : Type*} [Bicategory C] {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (e : g ≅ h) :
    (whiskerLeftIso f e).symm = whiskerLeftIso f e.symm :=
  Iso.ext rfl

theorem g1eB36_blm_split (y₁ y₂ : B) {T : B} {t : T ⟶ T} (ν : 𝟙 T ≅ t) :
    boxLetterMerge y₁ y₂ ν ≪≫ (tlWhisk y₁ (tlWhisk y₂ ν)).symm = g1eB36_blm y₁ y₂ T := by
  simp only [g1eB36_blm, boxLetterMerge, tlWhisk_refl, Iso.trans_assoc, ← tlWhisk_symm,
    ← tlWhisk_trans, Iso.self_symm_id]

/-- `boxCoreT` at the trivial letterwise identity: the merge of the box's letter and the inverse crossing. -/
theorem g1eB36_boxCoreT_refl (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) (T : B) :
    boxCoreT y₁ y₂ P (Iso.refl (𝟙 T)) =
      whiskerLeftIso (slideCrossW y₁ y₂ Z T) ((tensorFun B).map₂Iso (a := (Z, y₁ ⊗ (y₂ ⊗ T))) (b := (Z, y₁ ⊗ (y₂ ⊗ T)))
          (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T))) ≪≫
        (slideCrossNat y₁ y₂ P (𝟙 T)).symm := by
  unfold boxCoreT
  rw [map₂Iso_refl_refl P (𝟙 T), tlWhisk_refl, tlWhisk_refl, Iso.refl_symm, whiskerRightIso_refl', Iso.trans_refl]

/-- `boxCoreT` does not depend on the letterwise identity of the tail (`slideCrossNat_merge`). -/
theorem g1eB36_boxCoreT_eq_refl (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T : B} {t : T ⟶ T} (ν : 𝟙 T ≅ t) :
    boxCoreT y₁ y₂ P ν = boxCoreT y₁ y₂ P (Iso.refl (𝟙 T)) := by
  rw [g1eB36_boxCoreT_refl]
  have hm := congrArg Iso.inv (slideCrossNat_merge y₁ y₂ P ν)
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv] at hm
  have hg : ((tensorFun B).map₂Iso (a := (Z, y₁ ⊗ (y₂ ⊗ T))) (b := (Z, y₁ ⊗ (y₂ ⊗ T)))
        (Iso.prod (Iso.refl P) (boxLetterMerge y₁ y₂ ν))).hom ≫
      ((tensorFun B).map₂Iso (a := (Z, y₁ ⊗ (y₂ ⊗ T))) (b := (Z, y₁ ⊗ (y₂ ⊗ T)))
        (Iso.prod (Iso.refl P) (tlWhisk y₁ (tlWhisk y₂ ν)))).inv =
      ((tensorFun B).map₂Iso (a := (Z, y₁ ⊗ (y₂ ⊗ T))) (b := (Z, y₁ ⊗ (y₂ ⊗ T)))
        (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T))).hom := by
    rw [← g1eB36_blm_split y₁ y₂ ν]
    simp only [PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, Iso.refl_inv]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl
  ext
  simp only [boxCoreT, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [hm, ← whiskerLeft_comp_assoc, hg]

/-- The hom of `boxCoreT`. -/
theorem g1eB36_boxCoreT_hom (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T : B} {t : T ⟶ T} (ν : 𝟙 T ≅ t) :
    (boxCoreT y₁ y₂ P ν).hom =
      slideCrossW y₁ y₂ Z T ◁ ((tensorFun B).map₂Iso (a := (Z, y₁ ⊗ (y₂ ⊗ T))) (b := (Z, y₁ ⊗ (y₂ ⊗ T)))
          (Iso.prod (Iso.refl P) (boxLetterMerge y₁ y₂ ν))).hom ≫
        (slideCrossNat y₁ y₂ P t).inv ≫
        (tlWhisk y₁ (tlWhisk y₂ ((tensorFun B).map₂Iso (a := (Z, T)) (b := (Z, T)) (Iso.prod (Iso.refl P) ν)))).inv ▷
          slideCrossW y₁ y₂ Z T := by
  simp only [boxCoreT, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]

/-- `Obj.swap₂` after the crossing (the swap of `P ⊗ (U ⊗ (U ⊗ U_T))` with `U_Z ⊗ (U ⊗ (U ⊗ e))`) is the block
interchange of `P` with the letter `U ⊗ (U ⊗ e)` conjugated by the box's letter merges. -/
theorem g1eB36_swap₂_tgt_eq (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T T' : B} (e : T ⟶ T') :
    Obj.swap₂ (σ := Obj.atom T) (σ' := Obj.atom T') P e (hsNatBT_tgt y₁ y₂) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T).symm))
          (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≪≫
        (blockInterchange P (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))).symm ≪≫
        whiskerLeftIso (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e)))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T').symm)).symm := by
  show postNat (tensorFun B) (Iso.prod (idNat P) (tlComp₂₂ y₁ (tlComp₂₂ y₂
      (whiskerRightIso (Iso.refl (𝟙 T)) e ≪≫ (λ_ e ≪≫ (ρ_ e).symm) ≪≫ whiskerLeftIso e (Iso.refl (𝟙 T')).symm))) :
      (P ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T))) ≫ (𝟙 Z ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≅
        (𝟙 Z ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≫ (P ×ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 T')))) = _
  have h₀ : (whiskerRightIso (Iso.refl (𝟙 T)) e ≪≫ (λ_ e ≪≫ (ρ_ e).symm) ≪≫ whiskerLeftIso e (Iso.refl (𝟙 T')).symm) =
      unitSwapIso (Iso.refl (𝟙 T)) (Iso.refl (𝟙 T')) e := by
    rw [Iso.trans_assoc]; rfl
  rw [h₀, tlComp₂₂_unitSwapIso, tlComp₂₂_unitSwapIso, postNat_idNat_unitSwapIso, g1eB36_blm_symm, g1eB36_blm_symm]

/-- The modification behind `slideCrossNat_box_tail_hex` (`transport₂_hex` along the crossing word), with the swap
after the crossing as `Obj.swap₂`. -/
theorem g1eB36_hex_isModif_raw (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (tlComp₂₂ y₁ (tlComp₂₂ y₂ (blockInterchange P e))).symm (slideCrossNat y₁ y₂ P (𝟙 T')))
      (compNat (slideCrossNat y₁ y₂ P (𝟙 T))
        (Obj.swap₂ (σ := Obj.atom T) (σ' := Obj.atom T') P e (hsNatBT_tgt y₁ y₂)))
      (slideCrossNat y₁ y₂ (𝟙 Z) e).hom (slideCrossNat y₁ y₂ (𝟙 Z) e).hom := by
  have H := transport₂_hex (σ := Obj.atom T) (σ' := Obj.atom T') P e (hsNatBT_crossW y₁ y₂)
  rw [hsNatBT_transportI, hsNatBT_transportI, hsNatBT_transportO, hsNatBT_swap₂_src] at H
  exact H

/-- **The box-tail hexagon with the box's letters merged**: the modification from the swap of `P` past the tail
event `e` before the crossing pasted with the box across the crossing at `T'` (`boxCoreT`, read backwards), to the box
across the crossing at `T` pasted with the block interchange of `P` with `U ⊗ (U ⊗ e)` after the crossing (read
backwards), along the transports of `e`. -/
theorem g1eB36_hex_isModif (y₁ y₂ : B) {Z : B} (P : Z ⟶ Z) {T T' : B} (e : T ⟶ T') :
    IsModif (compNat (tlComp₂₂ y₁ (tlComp₂₂ y₂ (blockInterchange P e))).symm
        (boxCoreT y₁ y₂ P (Iso.refl (𝟙 T'))).symm)
      (compNat (boxCoreT y₁ y₂ P (Iso.refl (𝟙 T))).symm (blockInterchange P (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))).symm)
      (slideCrossNat y₁ y₂ (𝟙 Z) e).hom (slideCrossNat y₁ y₂ (𝟙 Z) e).hom := by
  have H := g1eB36_hex_isModif_raw y₁ y₂ P e
  rw [g1eB36_swap₂_tgt_eq] at H
  have H₂ : IsModif (compNat (tlComp₂₂ y₁ (tlComp₂₂ y₂ (blockInterchange P e))).symm (slideCrossNat y₁ y₂ P (𝟙 T')))
      (compNat (slideCrossNat y₁ y₂ P (𝟙 T))
        (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T).symm))
            (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))) ≪≫
          (blockInterchange P (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e))).symm ≪≫
          whiskerLeftIso (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ e)))
            ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T').symm)).symm))
      (slideCrossNat y₁ y₂ (𝟙 Z) e).hom (slideCrossNat y₁ y₂ (𝟙 Z) e).hom := H
  have H' := IsModif.conj_letters H₂ (Iso.refl _)
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (g1eB36_blm y₁ y₂ T').symm))
  simp only [whiskerRightIso_refl', Iso.refl_trans] at H'
  refine IsModif.congr_sq H' ?_ ?_
  · conv_rhs => rw [g1eB36_boxCoreT_refl, Iso.trans_symm, Iso.symm_symm_eq, g1eB36_whiskerLeftIso_symm,
      compNat_conj_last]
    rfl
  · conv_rhs => rw [g1eB36_boxCoreT_refl, Iso.trans_symm, Iso.symm_symm_eq, g1eB36_whiskerLeftIso_symm,
      compNat_conj_middle]
    rw [← compNat_conj_last]
    simp only [Iso.trans_assoc, whiskerLeftIso_symm_self, Iso.trans_refl]
    rfl

end HexGlue

section WalkVariants

variable {C : Type*} [Bicategory C]

/-- `g1eB36_strand_tail'` without the continuation under the letter `x`. -/
theorem g1eB36_strand_tail_nog {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) {w : S ⟶ Z} (ρ : w ⟶ e ≫ (y ≫ r)) :
    c ◁ (ρ ≫ (α_ e y r).inv ≫ p₂.inv ▷ r ≫ (α_ x₁ e' r).hom) ≫ (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫
        (α_ x c' (e' ≫ r)).hom ≫ x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom) =
      c ◁ ρ ≫ (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫ (α_ b u (y ≫ r)).hom ≫
        b ◁ ((α_ u y r).inv ≫ q₂.inv ▷ r ≫ (α_ x₂ u' r).hom) ≫ (α_ b x₂ (u' ≫ r)).inv ≫ q₁.inv ▷ (u' ≫ r) ≫
        (α_ x b' (u' ≫ r)).hom := by
  have e := g1eB36_strand_tail' h r ρ (𝟙 _)
  simpa only [Category.comp_id, Bicategory.whiskerLeft_id] using e

/-- `g1eB36_strand_tail_nog` without the leading cell under the letter `c`. -/
theorem g1eB36_strand_tail_noρ {P Q R S T U V W Z : C} {x : P ⟶ Q} {c' : Q ⟶ R} {c : P ⟶ S} {x₁ : S ⟶ R}
    {e' : R ⟶ T} {e : S ⟶ U} {y : U ⟶ T} {b' : Q ⟶ V} {b : P ⟶ W} {x₂ : W ⟶ V} {u' : V ⟶ T} {u : W ⟶ U}
    {p₁ : x ≫ c' ≅ c ≫ x₁} {p₂ : x₁ ≫ e' ≅ e ≫ y} {q₁ : x ≫ b' ≅ b ≫ x₂} {q₂ : x₂ ≫ u' ≅ u ≫ y}
    {θ : c' ≫ e' ⟶ b' ≫ u'} {θ' : c ≫ e ⟶ b ≫ u} (h : IsModif (compNat p₁ p₂) (compNat q₁ q₂) θ θ')
    (r : T ⟶ Z) :
    c ◁ ((α_ e y r).inv ≫ p₂.inv ▷ r ≫ (α_ x₁ e' r).hom) ≫ (α_ c x₁ (e' ≫ r)).inv ≫ p₁.inv ▷ (e' ≫ r) ≫
        (α_ x c' (e' ≫ r)).hom ≫ x ◁ ((α_ c' e' r).inv ≫ θ ▷ r ≫ (α_ b' u' r).hom) =
      (α_ c e (y ≫ r)).inv ≫ θ' ▷ (y ≫ r) ≫ (α_ b u (y ≫ r)).hom ≫
        b ◁ ((α_ u y r).inv ≫ q₂.inv ▷ r ≫ (α_ x₂ u' r).hom) ≫ (α_ b x₂ (u' ≫ r)).inv ≫ q₁.inv ▷ (u' ≫ r) ≫
        (α_ x b' (u' ≫ r)).hom := by
  have e := g1eB36_strand_tail_nog h r (𝟙 _)
  simpa only [Category.id_comp, Bicategory.whiskerLeft_id] using e

end WalkVariants

section SinkGlue

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The naturality of the sink's bottom pass in its letter, under two idle strands, in the walk form. -/
theorem g1eB36_sink_glue₂ (Z₁ Z₂ : B) {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E E' : R ⟶ R'} (μ : E ≅ E') :
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (sinkBottomPast F E'))).inv ≫
        (tlWhisk Z₁ (tlWhisk Z₂ (tlWhisk y₁ (tlWhisk y₂ μ)))).inv ▷
          (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R'))) =
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R))) ◁ (tlWhisk Z₁ (tlWhisk Z₂ μ)).inv ≫
        (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (sinkBottomPast F E))).inv := by
  have h₂ := congrArg (fun n => whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) n)) (sinkBottomPast_natural_iso F μ)
  simp only [whiskerNatLeft_whiskerRightIso, whiskerNatLeft_whiskerLeftIso] at h₂
  have h₃ := congrArg Iso.inv h₂
  simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv] at h₃
  exact h₃

end SinkGlue

section Aux36

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

/-! The identifications of G4's cells of `EqStepsB36p7` with the library's bricks and transports (all by `rfl`, or by
unfolding the generated `Word.transport`). -/

theorem g1eB36_auxB6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSrcWAcross6 d M N P = srcAcrossWg d.evDual A d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) := rfl

theorem g1eB36_auxB4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSrcWAcross4 d M N P = srcAcrossWg d.evDual A d.dual A d.dual := rfl

theorem g1eB36_auxS4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSinkWAcross4 d M N P = sinkAcrossWg d.coevDual A d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) := rfl

theorem g1eB36_auxS2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSinkWAcross2 d M N P = sinkAcrossWg d.coevDual A d.dual A d.dual := rfl

set_option maxHeartbeats 1000000 in
theorem g1eB36_auxU4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry35U4Aux1 d M N P = slideCrossNat A d.dual (𝟙 A) (sinkAtF d.ev (d.dual ⊗ (A ⊗ d.dual))) := by
  unfold g1eBCarry35U4Aux1 slideCrossNat
  simp only [Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft, whiskerNatRight]
  rfl

set_option maxHeartbeats 1000000 in
theorem g1eB36_auxU5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBCarry35U5Aux1 d M N P = slideCrossNat A d.dual (𝟙 A) (sinkAtF d.ev d.dual) := by
  unfold g1eBCarry35U5Aux1 slideCrossNat
  simp only [Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft, whiskerNatRight]
  rfl

set_option maxHeartbeats 1000000 in
theorem g1eB36_auxC320 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSq36C320Aux1 d M N P = slideCrossNat A d.dual (𝟙 A) (sinkAtF d.ev d.dual) := by
  unfold g1eBSq36C320Aux1 slideCrossNat
  simp only [Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft, whiskerNatRight]
  rfl

set_option maxHeartbeats 1000000 in
theorem g1eB36_auxC324 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSq36C324Aux1 d M N P = slideCrossNat A d.dual (𝟙 A) (sinkAtF d.ev (d.dual ⊗ (A ⊗ d.dual))) := by
  unfold g1eBSq36C324Aux1 slideCrossNat
  simp only [Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft, whiskerNatRight]
  rfl

set_option maxHeartbeats 1000000 in
theorem g1eB36_auxA300 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSq36C300Aux1 d M N P = slideCrossNat A d.dual P (𝟙 d.dual) := by
  unfold g1eBSq36C300Aux1 slideCrossNat
  simp only [Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft, whiskerNatRight]
  rfl

/-- The P cell's core `g1eBSq36C300` is `boxCoreT` at the idle tail `d.dual` (through `g1eB33_boxCore_eq`). -/
theorem g1eB36_auxBox (d : TwoDualizableData A) (M N P : A ⟶ A) :
    whiskerLeftIso (slideCrossW A d.dual A d.dual) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P)
        (((tensorFun B).mapId (A, (d.dual ⊗ d.dual))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, d.dual)).symm)))) ≪≫
      (g1eBSq36C300Aux1 d M N P).symm = boxCoreT A d.dual P (Iso.refl (𝟙 d.dual)) := by
  rw [g1eB36_auxA300]; exact g1eB33_boxCore_eq d P

set_option maxHeartbeats 1000000 in
/-- The transport of the box with the long tail (`g1eBSq36C276Aux1`), as the seven-letter `compNat`. -/
theorem g1eB36_auxC276 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eBSq36C276Aux1 d M N P =
    compNat (compNat (compNat (compNat
        (whiskerNatLeft (𝟙 A) (whiskerNatLeft (𝟙 d.dual)
          (compNat (whiskerNatLeft (𝟙 A) (assocInvNat (𝟙 d.dual) P (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))
            (assocInvNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))))
        (assocInvNat (𝟙 A) (𝟙 d.dual) ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)))))))
      (assocInvNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))
      (whiskerNatRight (braidNat (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P))) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))
      (compNat (assocNat (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ P)) (𝟙 A ⊗ₘ 𝟙 d.dual) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)))))
        (compNat (assocNat (𝟙 A) (𝟙 d.dual ⊗ₘ P) ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))
          (whiskerNatLeft (𝟙 A) (compNat (assocNat (𝟙 d.dual) P ((𝟙 A ⊗ₘ 𝟙 d.dual) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))
            (whiskerNatLeft (𝟙 d.dual) (whiskerNatLeft P (assocNat (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))))))))))) := by
  unfold g1eBSq36C276Aux1
  simp only [Word.transport, Word.fill, Obj.fill, Word.eval, Obj.eval, Obj.hom, compNat, whiskerNatLeft, whiskerNatRight]
  rfl

end Aux36

end Cattrace.TwoDualizableData
