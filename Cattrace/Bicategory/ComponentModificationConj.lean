import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.Struct

/-!
# Conjugating the squares of a modification axiom by 2-isomorphisms of the box

Six theorems over an ARBITRARY bicategory, proved, no `sorry` (proved by SHEAF G4 hand SXC, 2026-12-02). They belong to the
componentwise calculus of modifications `Cattrace.IsModif` (`Cattrace.Bicategory.ComponentModification`): for squares
`n : x ⊙ s ≅ t ⊙ y`, `n' : x ⊙ s' ≅ t' ⊙ y` at a box `x` and 2-cells `θ : s ⟹ s'`, `θ' : t ⟹ t'`, `IsModif n n' θ θ'` is the modification
axiom of the pair `(θ, θ')` at the box. The theorems pass from the axiom at a box `x` to the axiom at an isomorphic box `x'`. The
declarations stand in the namespace `Cattrace.ComponentModificationConj`; no cell of a monoidal structure occurs.

* `isModif_conj`: if the squares `m`, `m'` at `(x', y')` are the squares `n`, `n'` at `(x, y)` conjugated by `ι : x ≅ x'`, `κ : y ≅ y'`
  (`ι ▷ s ; m = n ; t ◁ κ`, and the same for the primed squares), then `IsModif n n' θ θ'` gives `IsModif m m' θ θ'`. Two interchanges.
* `isModif_conj_left`: the case where `y` does not change (`ι ▷ s ; m = n`).
* `compNat_conj`: the conjugation relation is compatible with the vertical composite of squares `compNat`
  (`Cattrace.Bicategory.Monoidal.Struct`): if `m₁` is `n₁` conjugated by `(ι, κ₁)` and `m₂` is `n₂` conjugated by `(κ₁, κ)`, then
  `compNat m₁ m₂` is `compNat n₁ n₂` conjugated by `(ι, κ)`. By `compNat_hom` and the naturality of the associator, three times.
* `compNat_conj_left`: the case where the last box `y` does not change; `compNat_conj_fst`: the case where only the first box
  changes and the second square is the same.
* `idNat_conj`: the identity squares `idNat x`, `idNat x'` at isomorphic boxes are conjugate, by the naturality of the unitors.

**The class.** The six theorems bind a bicategory, nothing else. Landed facts: the definitions `IsModif`, `idNat` and the lemmas
`compNat_hom`, `idNat_hom` (`Cattrace.Bicategory.ComponentModification`), the interchange law and the naturality of the associator
and of the unitors (Mathlib).

**Source.** No document states them; they are generic bookkeeping, used where a modification axiom is known at a box `x` and wanted
at an isomorphic box `x'` — in a later module (the saddle exchange of the weak big square) the two boxes differ by a unit
constraint of `⊗`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace ComponentModificationConj

open MonoidalBicategory (compNat)

variable {C : Type u} [Bicategory.{w, v} C]

/-- The modification axiom is invariant under conjugation of its two squares by 2-isomorphisms `ι : x ≅ x'`, `κ : y ≅ y'` of the
boxes. Proof: cancel `ι ▷ s`; exchange `ι` with `θ`; the hypothesis for `n'`; the axiom; exchange `θ'` with `κ`; the hypothesis for
`n`. -/
theorem isModif_conj {P Q R S : C} {x x' : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y y' : S ⟶ R}
    (ι : x ≅ x') (κ : y ≅ y')
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {m : x' ≫ s ≅ t ≫ y'} {m' : x' ≫ s' ≅ t' ≫ y'}
    {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (hn : ι.hom ▷ s ≫ m.hom = n.hom ≫ t ◁ κ.hom) (hn' : ι.hom ▷ s' ≫ m'.hom = n'.hom ≫ t' ◁ κ.hom)
    (h : IsModif n n' θ θ') : IsModif m m' θ θ' := by
  unfold IsModif at *
  rw [← cancel_epi (ι.hom ▷ s), ← whisker_exchange_assoc, hn', reassoc_of% h, ← whisker_exchange,
    reassoc_of% hn]

/-- `isModif_conj` when the box `y` does not change. -/
theorem isModif_conj_left {P Q R S : C} {x x' : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    (ι : x ≅ x')
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {m : x' ≫ s ≅ t ≫ y} {m' : x' ≫ s' ≅ t' ≫ y}
    {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (hn : ι.hom ▷ s ≫ m.hom = n.hom) (hn' : ι.hom ▷ s' ≫ m'.hom = n'.hom)
    (h : IsModif n n' θ θ') : IsModif m m' θ θ' :=
  isModif_conj ι (Iso.refl y)
    (by rw [hn, Iso.refl_hom, whiskerLeft_id, Category.comp_id])
    (by rw [hn', Iso.refl_hom, whiskerLeft_id, Category.comp_id]) h

/-- The conjugation relation of squares is compatible with `compNat`: if `m₁` is `n₁` conjugated by `(ι, κ₁)` and `m₂` is `n₂`
conjugated by `(κ₁, κ)`, then `compNat m₁ m₂` is `compNat n₁ n₂` conjugated by `(ι, κ)`. -/
theorem compNat_conj {P Q R S T U : C} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ y₁' : T ⟶ R} {t₂ : T ⟶ U} {y y' : U ⟶ S} (ι : x ≅ x') (κ₁ : y₁ ≅ y₁') (κ : y ≅ y')
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {m₁ : x' ≫ s₁ ≅ t₁ ≫ y₁'} {m₂ : y₁' ≫ s₂ ≅ t₂ ≫ y'}
    (h₁ : ι.hom ▷ s₁ ≫ m₁.hom = n₁.hom ≫ t₁ ◁ κ₁.hom) (h₂ : κ₁.hom ▷ s₂ ≫ m₂.hom = n₂.hom ≫ t₂ ◁ κ.hom) :
    ι.hom ▷ (s₁ ≫ s₂) ≫ (compNat m₁ m₂).hom = (compNat n₁ n₂).hom ≫ (t₁ ≫ t₂) ◁ κ.hom := by
  simp only [compNat_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h₂, whiskerLeft_comp_assoc,
    associator_inv_naturality_right]

/-- `compNat_conj` when the last box `y` does not change. -/
theorem compNat_conj_left {P Q R S T U : C} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ y₁' : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (ι : x ≅ x') (κ₁ : y₁ ≅ y₁')
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {m₁ : x' ≫ s₁ ≅ t₁ ≫ y₁'} {m₂ : y₁' ≫ s₂ ≅ t₂ ≫ y}
    (h₁ : ι.hom ▷ s₁ ≫ m₁.hom = n₁.hom ≫ t₁ ◁ κ₁.hom) (h₂ : κ₁.hom ▷ s₂ ≫ m₂.hom = n₂.hom) :
    ι.hom ▷ (s₁ ≫ s₂) ≫ (compNat m₁ m₂).hom = (compNat n₁ n₂).hom := by
  have h := compNat_conj ι κ₁ (Iso.refl y) h₁
    (show κ₁.hom ▷ s₂ ≫ m₂.hom = n₂.hom ≫ t₂ ◁ (Iso.refl y).hom by
      rw [h₂, Iso.refl_hom, whiskerLeft_id, Category.comp_id])
  rw [h, Iso.refl_hom, whiskerLeft_id, Category.comp_id]

/-- `compNat_conj` when only the first box changes and the second square is the same. -/
theorem compNat_conj_fst {P Q R S T U : C} {x x' : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S} (ι : x ≅ x')
    {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {m₁ : x' ≫ s₁ ≅ t₁ ≫ y₁}
    (h₁ : ι.hom ▷ s₁ ≫ m₁.hom = n₁.hom) :
    ι.hom ▷ (s₁ ≫ s₂) ≫ (compNat m₁ n₂).hom = (compNat n₁ n₂).hom :=
  compNat_conj_left ι (Iso.refl y₁)
    (by rw [h₁, Iso.refl_hom, whiskerLeft_id, Category.comp_id])
    (by rw [Iso.refl_hom, id_whiskerRight, Category.id_comp])

/-- The identity squares at isomorphic boxes are conjugate (naturality of the unitors). -/
theorem idNat_conj {P Q : C} {x x' : P ⟶ Q} (ι : x ≅ x') :
    ι.hom ▷ 𝟙 Q ≫ (idNat x').hom = (idNat x).hom ≫ 𝟙 P ◁ ι.hom := by
  simp only [idNat_hom, Category.assoc]
  rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality]

end ComponentModificationConj

end Cattrace
