import Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# Passenger routes against cells of the rest of a word, and the pasting of passenger cubes (abstract, any bicategory)

Six theorems and two cells over an ARBITRARY bicategory, proved, no `sorry` (proved by SHEAF G4 hand PK, 2026-12-02). Companion of
`Cattrace.Bicategory.Monoidal.ShadowEvents.Passenger.PassCore`, for the cells that act on the letters BETWEEN the box letter and the
place where the passenger starts.

* `passTail_cell`: a cell `ω` of the rest of the word passes the merge of the passenger with the box letter (interchange).
* `passCross_whisker`: a cell `ω` of the rest passes one more crossing `passCross a' k_z` (interchange).
* `passCross_cell`: a cell `κ : p ≅ q` of the letters being crossed, natural for the passenger (`hN`: the crossing of `p`, then `κ`, is
  `κ`, then the crossing of `q`), carries `passCross p x_p χ` to `passCross q x_q χ`.
* `passCube_of_paste`, `passCube_paste`: the CUBE of a letter `f` with a cell `β : f ⊙ b' ≅ b ⊙ g` (in the use: the braiding's
  pseudonaturality cell at `f`), the passenger's cells `σ`, `σ'` through `b`, `b'` and its crossings `k`, `c` of `f` and `g`; the cube
  of a composite `f₁ ⊙ f₂` is the pasting (the landed `squarePaste`, `Cattrace/Bicategory/Monoidal/SlotRemovalSteps.lean`) of the
  cubes of `f₁` and `f₂` — two interchanges.
* `cubeSrc`, `cubeTgt`, `passCube_natural`: the cube of a letter says that its cell `β` is natural for the passenger, in the form
  that `passCross_cell` takes.

**Source.** No document states it; it is the agents' bookkeeping (the passenger calculus of G4's direct route for the weak big
square). No monoidal structure enters the statements.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Passenger

open Cattrace Cattrace.MonoidalBicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- A cell `ω` of the rest of the word passes the merge of the passenger with the box letter. -/
theorem passTail_cell {V W Y : C} (bN : V ⟶ W) {bz : W ⟶ W} {bNz : V ⟶ W} (μ : bN ≫ bz ≅ bNz) {r rz r' rz' : W ⟶ Y}
    (χ : rz ≅ bz ≫ r) (χ' : rz' ≅ bz ≫ r') (ω : r ⟶ r') (ωz : rz ⟶ rz') (h : χ.hom ≫ bz ◁ ω = ωz ≫ χ'.hom) :
    (passTail bN μ χ).hom ≫ bNz ◁ ω = bN ◁ ωz ≫ (passTail bN μ χ').hom := by
  simp only [passTail, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ bN ◁ (χ.hom ≫ bz ◁ ω) ⊗≫ (μ.hom ▷ r' ≫ 𝟙 _) := by
        rw [Category.comp_id, Category.assoc, Category.assoc, ← whisker_exchange]
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- A cell `ω` of the rest of the word passes one more crossing of the passenger. -/
theorem passCross_whisker {V' W Y : C} (a' : V' ⟶ W) {bz : W ⟶ W} {bz' : V' ⟶ V'} (kz : a' ≫ bz ≅ bz' ≫ a')
    {r rz r' rz' : W ⟶ Y} (χ : rz ≅ bz ≫ r) (χ' : rz' ≅ bz ≫ r') (ω : r ⟶ r') (ωz : rz ⟶ rz')
    (h : χ.hom ≫ bz ◁ ω = ωz ≫ χ'.hom) :
    (passCross a' kz χ).hom ≫ bz' ◁ (a' ◁ ω) = a' ◁ ωz ≫ (passCross a' kz χ').hom := by
  simp only [passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ a' ◁ χ.hom ⊗≫ (kz.hom ▷ r ≫ (bz' ≫ a') ◁ ω) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ a' ◁ (χ.hom ≫ bz ◁ ω) ⊗≫ kz.hom ▷ r' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = _ := by
        rw [h]
        bicategory

/-- A cell `κ : p ≅ q` of the letters being crossed, natural for the passenger, carries the crossing of `p` to the crossing of `q`. -/
theorem passCross_cell {V' W Y : C} {p q : V' ⟶ W} (κ : p ≅ q) {bz : W ⟶ W} {bz' : V' ⟶ V'}
    (xp : p ≫ bz ≅ bz' ≫ p) (xq : q ≫ bz ≅ bz' ≫ q) (hN : xp.hom ≫ bz' ◁ κ.hom = κ.hom ▷ bz ≫ xq.hom)
    {r rz : W ⟶ Y} (χ : rz ≅ bz ≫ r) :
    (passCross p xp χ).hom ≫ bz' ◁ (κ.hom ▷ r) = κ.hom ▷ rz ≫ (passCross q xq χ).hom := by
  simp only [passCross, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ p ◁ χ.hom ⊗≫ (xp.hom ≫ bz' ◁ κ.hom) ▷ r ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (p ◁ χ.hom ≫ κ.hom ▷ (bz ≫ r)) ⊗≫ xq.hom ▷ r ⊗≫ 𝟙 _ := by
        rw [hN]
        bicategory
    _ = 𝟙 _ ⊗≫ (κ.hom ▷ rz ≫ q ◁ χ.hom) ⊗≫ xq.hom ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **The cube of a letter, from its two pasted squares.** If the crossing `k` of `f`, followed by the pasting of the passenger's cell
`σ` through `b` with `β`, is the pasting of `β` with the passenger's cell `σ'` through `b'`, followed by the crossing `c` of `g`, then the
cube holds in the form with `σ`, `σ'` inverted (the form that pastes). -/
theorem passCube_of_paste {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} {b : X ⟶ Y} {b' : X' ⟶ Y'}
    {s : X ⟶ X} {s' : X' ⟶ X'} {t : Y ⟶ Y} {t' : Y' ⟶ Y'}
    (β : f ≫ b' ≅ b ≫ g) (σ : s ≫ b ≅ b ≫ t) (σ' : s' ≫ b' ≅ b' ≫ t') (k : f ≫ s' ≅ s ≫ f) (c : g ≫ t' ≅ t ≫ g)
    (hE : k.hom ▷ b' ≫ (squarePaste σ β).hom = (squarePaste β σ').hom ≫ b ◁ c.hom) :
    f ◁ σ'.inv ≫ (α_ f s' b').inv ≫ k.hom ▷ b' ≫ (α_ s f b').hom ≫ s ◁ β.hom =
      (α_ f b' t').inv ≫ β.hom ▷ t' ≫ (α_ b g t').hom ≫ b ◁ c.hom ≫ (α_ b t g).inv ≫ σ.inv ▷ g ≫ (α_ s b g).hom := by
  have h := hE
  rw [squarePaste_hom, squarePaste_hom] at h
  simp only [Category.assoc] at h
  have h' : k.hom ▷ b' ≫ (α_ s f b').hom ≫ s ◁ β.hom =
      (α_ f s' b').hom ≫ f ◁ σ'.hom ≫ (α_ f b' t').inv ≫ β.hom ▷ t' ≫ (α_ b g t').hom ≫ b ◁ c.hom ≫
        (α_ b t g).inv ≫ σ.inv ▷ g ≫ (α_ s b g).hom := by
    rw [← cancel_mono ((α_ s b g).inv ≫ σ.hom ▷ g ≫ (α_ b t g).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
    exact h
  rw [h']
  simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- **The cube of a composite of two letters is the pasting of their cubes.** -/
theorem passCube_paste {X₀ X₁ X₂ Y₀ Y₁ Y₂ : C} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂} {g₁ : Y₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂}
    {b₀ : X₀ ⟶ Y₀} {b₁ : X₁ ⟶ Y₁} {b₂ : X₂ ⟶ Y₂}
    {s₀ : X₀ ⟶ X₀} {s₁ : X₁ ⟶ X₁} {s₂ : X₂ ⟶ X₂} {t₀ : Y₀ ⟶ Y₀} {t₁ : Y₁ ⟶ Y₁} {t₂ : Y₂ ⟶ Y₂}
    (β₁ : f₁ ≫ b₁ ≅ b₀ ≫ g₁) (β₂ : f₂ ≫ b₂ ≅ b₁ ≫ g₂)
    (σ₀ : s₀ ≫ b₀ ≅ b₀ ≫ t₀) (σ₁ : s₁ ≫ b₁ ≅ b₁ ≫ t₁) (σ₂ : s₂ ≫ b₂ ≅ b₂ ≫ t₂)
    (k₁ : f₁ ≫ s₁ ≅ s₀ ≫ f₁) (k₂ : f₂ ≫ s₂ ≅ s₁ ≫ f₂) (c₁ : g₁ ≫ t₁ ≅ t₀ ≫ g₁) (c₂ : g₂ ≫ t₂ ≅ t₁ ≫ g₂)
    (h₁ : f₁ ◁ σ₁.inv ≫ (α_ f₁ s₁ b₁).inv ≫ k₁.hom ▷ b₁ ≫ (α_ s₀ f₁ b₁).hom ≫ s₀ ◁ β₁.hom =
      (α_ f₁ b₁ t₁).inv ≫ β₁.hom ▷ t₁ ≫ (α_ b₀ g₁ t₁).hom ≫ b₀ ◁ c₁.hom ≫ (α_ b₀ t₀ g₁).inv ≫ σ₀.inv ▷ g₁ ≫
        (α_ s₀ b₀ g₁).hom)
    (h₂ : f₂ ◁ σ₂.inv ≫ (α_ f₂ s₂ b₂).inv ≫ k₂.hom ▷ b₂ ≫ (α_ s₁ f₂ b₂).hom ≫ s₁ ◁ β₂.hom =
      (α_ f₂ b₂ t₂).inv ≫ β₂.hom ▷ t₂ ≫ (α_ b₁ g₂ t₂).hom ≫ b₁ ◁ c₂.hom ≫ (α_ b₁ t₁ g₂).inv ≫ σ₁.inv ▷ g₂ ≫
        (α_ s₁ b₁ g₂).hom) :
    (f₁ ≫ f₂) ◁ σ₂.inv ≫ (α_ (f₁ ≫ f₂) s₂ b₂).inv ≫ (squarePaste k₁ k₂).hom ▷ b₂ ≫ (α_ s₀ (f₁ ≫ f₂) b₂).hom ≫
        s₀ ◁ (squarePaste β₁ β₂).hom =
      (α_ (f₁ ≫ f₂) b₂ t₂).inv ≫ (squarePaste β₁ β₂).hom ▷ t₂ ≫ (α_ b₀ (g₁ ≫ g₂) t₂).hom ≫
        b₀ ◁ (squarePaste c₁ c₂).hom ≫ (α_ b₀ t₀ (g₁ ≫ g₂)).inv ≫ σ₀.inv ▷ (g₁ ≫ g₂) ≫ (α_ s₀ b₀ (g₁ ≫ g₂)).hom := by
  simp only [squarePaste_hom]
  calc _ = 𝟙 _ ⊗≫ f₁ ◁ (f₂ ◁ σ₂.inv) ⊗≫ f₁ ◁ (k₂.hom ▷ b₂) ⊗≫ (k₁.hom ▷ (f₂ ≫ b₂) ≫ (s₀ ≫ f₁) ◁ β₂.hom) ⊗≫
          s₀ ◁ (β₁.hom ▷ g₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ (f₂ ◁ σ₂.inv ≫ (α_ f₂ s₂ b₂).inv ≫ k₂.hom ▷ b₂ ≫ (α_ s₁ f₂ b₂).hom ≫ s₁ ◁ β₂.hom) ⊗≫
          k₁.hom ▷ (b₁ ≫ g₂) ⊗≫ s₀ ◁ (β₁.hom ▷ g₂) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ (β₂.hom ▷ t₂) ⊗≫ f₁ ◁ (b₁ ◁ c₂.hom) ⊗≫
          (f₁ ◁ σ₁.inv ≫ (α_ f₁ s₁ b₁).inv ≫ k₁.hom ▷ b₁ ≫ (α_ s₀ f₁ b₁).hom ≫ s₀ ◁ β₁.hom) ▷ g₂ ⊗≫ 𝟙 _ := by
        rw [h₂]
        bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ (β₂.hom ▷ t₂) ⊗≫ ((f₁ ≫ b₁) ◁ c₂.hom ≫ β₁.hom ▷ (t₁ ≫ g₂)) ⊗≫ b₀ ◁ (c₁.hom ▷ g₂) ⊗≫
          (σ₀.inv ▷ g₁) ▷ g₂ ⊗≫ 𝟙 _ := by
        rw [h₁]
        bicategory
    _ = 𝟙 _ ⊗≫ f₁ ◁ (β₂.hom ▷ t₂) ⊗≫ (β₁.hom ▷ (g₂ ≫ t₂) ≫ (b₀ ≫ g₁) ◁ c₂.hom) ⊗≫ b₀ ◁ (c₁.hom ▷ g₂) ⊗≫
          (σ₀.inv ▷ g₁) ▷ g₂ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- The crossing of the two-letter word `f ⊙ b'` by the passenger: through `b'` by `σ'` inverted, then through `f` by `k`. -/
def cubeSrc {X X' Y' : C} {f : X ⟶ X'} {b' : X' ⟶ Y'} {s : X ⟶ X} {s' : X' ⟶ X'} {t' : Y' ⟶ Y'}
    (σ' : s' ≫ b' ≅ b' ≫ t') (k : f ≫ s' ≅ s ≫ f) : (f ≫ b') ≫ t' ≅ s ≫ (f ≫ b') :=
  α_ f b' t' ≪≫ whiskerLeftIso f σ'.symm ≪≫ (α_ f s' b').symm ≪≫ whiskerRightIso k b' ≪≫ α_ s f b'

/-- The crossing of the two-letter word `b ⊙ g` by the passenger: through `g` by `c`, then through `b` by `σ` inverted. -/
def cubeTgt {X Y Y' : C} {g : Y ⟶ Y'} {b : X ⟶ Y} {s : X ⟶ X} {t : Y ⟶ Y} {t' : Y' ⟶ Y'}
    (σ : s ≫ b ≅ b ≫ t) (c : g ≫ t' ≅ t ≫ g) : (b ≫ g) ≫ t' ≅ s ≫ (b ≫ g) :=
  α_ b g t' ≪≫ whiskerLeftIso b c ≪≫ (α_ b t g).symm ≪≫ whiskerRightIso σ.symm g ≪≫ α_ s b g

/-- The cube of a letter says that its cell `β` is natural for the passenger: the form `passCross_cell` takes. -/
theorem passCube_natural {X X' Y Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} {b : X ⟶ Y} {b' : X' ⟶ Y'}
    {s : X ⟶ X} {s' : X' ⟶ X'} {t : Y ⟶ Y} {t' : Y' ⟶ Y'}
    (β : f ≫ b' ≅ b ≫ g) (σ : s ≫ b ≅ b ≫ t) (σ' : s' ≫ b' ≅ b' ≫ t') (k : f ≫ s' ≅ s ≫ f) (c : g ≫ t' ≅ t ≫ g)
    (h : f ◁ σ'.inv ≫ (α_ f s' b').inv ≫ k.hom ▷ b' ≫ (α_ s f b').hom ≫ s ◁ β.hom =
      (α_ f b' t').inv ≫ β.hom ▷ t' ≫ (α_ b g t').hom ≫ b ◁ c.hom ≫ (α_ b t g).inv ≫ σ.inv ▷ g ≫ (α_ s b g).hom) :
    (cubeSrc σ' k).hom ≫ s ◁ β.hom = β.hom ▷ t' ≫ (cubeTgt σ c).hom := by
  simp only [cubeSrc, cubeTgt, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [h]
  simp only [Iso.hom_inv_id_assoc]

end Cattrace.Passenger
