import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Two abstract lemmas of the pure-braid core of the saddle exchange: (ZZ) and (Z″)

Three theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02), in an arbitrary bicategory; the module imports
Mathlib only. (ZZ) says that the two ways of cancelling two of three copies of `x = a₂ ⊙ β ⊙ ai₂` by a 2-cell `ω : x ⊙ x ⟹ 𝟙` agree;
(Z″) is the exchange of the strands' pairing: on a word with three copies of `x`, cancelling the first two equals cancelling the
last two up to the cancellation `ν` of `p′ ⊙ p`.

## The letters

1-cells `a₂ : o₁ ⟶ o₅`, `β : o₅ ⟶ o₅`, `ai₂ : o₅ ⟶ o₁`, `p : o₃ ⟶ o₁`, `p′ : o₁ ⟶ o₃`, and `x = a₂ ⊙ β ⊙ ai₂ : o₁ ⟶ o₁`. Isomorphisms
`ε : ai₂ ⊙ a₂ ≅ 𝟙` and `η : 𝟙 ≅ a₂ ⊙ ai₂` (a counit and a unit), `ν_β : β ⊙ β ≅ 𝟙`, `ν : p′ ⊙ p ≅ 𝟙`. `l`, `r`, `α` are the unitors and
the associator.

## The theorems

* `core_cancel_assoc` — (ZZ). Hypotheses: the two zigzag identities of `η`, `ε` (`zig₂`, at `ai₂`; `zig₂'`, at `a₂`, written with `ε⁻¹`, `η⁻¹`);
  `h7`: `ν_β ▷ β ; l = α ; β ◁ ν_β ; r`; and a 2-cell `ω : x ⊙ x ⟹ 𝟙` which is (`hω`) "`ε` on the middle pair `ai₂ ⊙ a₂`, then `ν_β` on
  `β ⊙ β`, then `η⁻¹`". Conclusion: `ω ▷ x ; l = α ; x ◁ ω ; r` — the two ways of cancelling two of three copies of `x` agree.
* `core_pairingExchange_aux` — (Z″) with `x` and `ω` arbitrary. For an endo-1-cell `x : o₁ ⟶ o₁`, a 2-cell `ω : x ⊙ x ⟹ 𝟙` with
  `ω ▷ x ; l = α ; x ◁ ω ; r` (`hZZ`), and `σ̃ : (x ⊙ p′) ⊙ (p ⊙ x) ⟹ 𝟙` with `σ̃ = x ◁ (ν ▷ x) ; ω` (`hσt`): on the word
  `(x p′)(p x)(p′ p x)`, cancelling the FIRST `(x p′)(p x)` by `σ̃` equals cancelling the SECOND by `σ̃`, then `x ◁ ν` on the remaining
  `p′ p`, then `ν⁻¹ ▷ x` in front — `σ̃ ▷ (p′ ⊙ p ⊙ x) = (x ⊙ p′ ⊙ p) ◁ σ̃ ; x ◁ ν ; ν⁻¹ ▷ x`, with the structural 2-cells between them.
* `core_pairingExchange` — (Z″). For `σ : (β ⊙ ai₂ ⊙ p′) ⊙ (p ⊙ a₂ ⊙ β) ≅ 𝟙` with `σ = (β ⊙ ai₂) ◁ ν ▷ (a₂ ⊙ β) ; β ◁ ε ▷ β ; ν_β` (`hσ`), the hypotheses
  `zig₂`, `zig₂'`, `h7` of `core_cancel_assoc`, and `σ̃` with `σ̃ = a₂ ◁ σ ▷ ai₂ ; η⁻¹` (`hσt`): the conclusion of `core_pairingExchange_aux` at
  `x = a₂ ⊙ β ⊙ ai₂`.

**The class.** The three theorems bind a bicategory, nothing else.

**Proof.** `core_cancel_assoc`: `zig₂'` is solved for `η⁻¹ ▷ a₂` (it is `a₂ ◁ ε`) and `zig₂` for `ai₂ ◁ η⁻¹` (it is `ε ▷ ai₂`); then three uses of
the interchange law (`whisker_exchange`, Mathlib) and one of `h7`, with the tactic `bicategory` between them: both sides are "`ε` on both
pairs `ai₂ ⊙ a₂`, then `ν_β` on two of the three `β`". `core_pairingExchange_aux`: `ν ; ν⁻¹ = 𝟙` is inserted, then three interchanges and one use of
`hZZ`. `core_pairingExchange`: `core_pairingExchange_aux` at `x = a₂ ⊙ β ⊙ ai₂`, with `ω` the composite of `hω` and `core_cancel_assoc` for `hZZ`; its last argument
`σ̃ = x ◁ (ν ▷ x) ; ω` follows from `hσt`, `hσ` and the tactic `bicategory`, which also identifies the two bracketings of the statement.

**The consumer.** `core_pairingExchange` is the hypothesis `hZ` of `core_main` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.CoreAbstract`).
`sxCore` (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Core`) supplies it at `a₂ = a_{A′,A,A}`, `ai₂ = a•_{A′,A,A}` with
`ε = assocCounit A′ A A`, `η = assocUnit A′ A A`; `β = U_{A′} ⊗ b_{A,A}` with `ν_β = whiskerLeftEquivCounit A′ (syllepsis A A)`;
`p′ = b_{A′,A} ⊗ U_A`, `p = b_{A,A′} ⊗ U_A` with `ν = whiskerRightEquivCounit (syllepsis A′ A) A`; `σ = syllepsisHexSStrands A′ A A`
and `h7 = syllepsis_symmetry_counit_form A′ A A` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`);
`zig₂ = assocUnit_assocCounit_right A′ A A`, `zig₂' = assocCounit_inv_assocUnit_inv_right A′ A A`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles`).

**Source.** No document states them; they are two steps of the proof of the pure-braid core of the saddle exchange.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.SXCoreAbstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **ZZ.** For `ε : ai₂ ⊙ a₂ ≅ 1`, `η : 1 ≅ a₂ ⊙ ai₂` with the two zigzags, `ν_β : β ⊙ β ≅ 1` with `ν_β ▷ β ; l = α ; β ◁ ν_β ; r` (`h7`), and
`ω : x ⊙ x ⟹ 1` on `x = a₂ ⊙ β ⊙ ai₂` (`ε` on the middle pair, `ν_β`, `η⁻¹`): `ω ▷ x ; l = α ; x ◁ ω ; r`. -/
theorem core_cancel_assoc {o₁ o₅ : C} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (εa₂ : ai₂ ≫ a₂ ≅ 𝟙 o₅) (ηa₂ : 𝟙 o₁ ≅ a₂ ≫ ai₂) (νβ : β ≫ β ≅ 𝟙 o₅)
    (zig₂ : ai₂ ◁ ηa₂.hom ≫ (α_ ai₂ a₂ ai₂).inv ≫ εa₂.hom ▷ ai₂ = (ρ_ ai₂).hom ≫ (λ_ ai₂).inv)
    (zig₂' : a₂ ◁ εa₂.inv ≫ (α_ a₂ ai₂ a₂).inv ≫ ηa₂.inv ▷ a₂ = (ρ_ a₂).hom ≫ (λ_ a₂).inv)
    (h7 : νβ.hom ▷ β ≫ (λ_ β).hom = (α_ β β β).hom ≫ β ◁ νβ.hom ≫ (ρ_ β).hom)
    (ω : (a₂ ≫ β ≫ ai₂) ≫ (a₂ ≫ β ≫ ai₂) ⟶ 𝟙 o₁)
    (hω : ω = 𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫ a₂ ◁ (νβ.hom ▷ ai₂) ⊗≫ ηa₂.inv) :
    ω ▷ (a₂ ≫ β ≫ ai₂) ≫ (λ_ (a₂ ≫ β ≫ ai₂)).hom =
      (α_ (a₂ ≫ β ≫ ai₂) (a₂ ≫ β ≫ ai₂) (a₂ ≫ β ≫ ai₂)).hom ≫ (a₂ ≫ β ≫ ai₂) ◁ ω ≫
        (ρ_ (a₂ ≫ β ≫ ai₂)).hom := by
  -- the zigzag `zig₂'`, solved for `η⁻¹ ▷ a₂`
  have zA : ηa₂.inv ▷ a₂ = (α_ a₂ ai₂ a₂).hom ≫ a₂ ◁ εa₂.hom ≫ (ρ_ a₂).hom ≫ (λ_ a₂).inv := by
    have h := congrArg (fun t => (α_ a₂ ai₂ a₂).hom ≫ a₂ ◁ εa₂.hom ≫ t) zig₂'
    simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc] at h
    exact h
  -- the zigzag `zig₂`, solved for `ai₂ ◁ η⁻¹`
  have zB : ai₂ ◁ ηa₂.inv = (α_ ai₂ a₂ ai₂).inv ≫ εa₂.hom ▷ ai₂ ≫ (λ_ ai₂).hom ≫ (ρ_ ai₂).inv := by
    have h := congrArg (fun t => ai₂ ◁ ηa₂.inv ≫ t ≫ (λ_ ai₂).hom ≫ (ρ_ ai₂).inv) zig₂
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h.symm
  subst hω
  calc _ = 𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ ((β ≫ ai₂) ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          a₂ ◁ (νβ.hom ▷ (ai₂ ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫ (ηa₂.inv ▷ a₂) ▷ (β ≫ ai₂) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ ((β ≫ ai₂) ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          a₂ ◁ (νβ.hom ▷ ((ai₂ ≫ a₂) ≫ (β ≫ ai₂)) ≫ 𝟙 o₅ ◁ (εa₂.hom ▷ (β ≫ ai₂))) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        rw [zA]
        bicategory
    _ = 𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ ((β ≫ ai₂) ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          a₂ ◁ ((β ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ≫ νβ.hom ▷ (𝟙 o₅ ≫ (β ≫ ai₂))) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ ((β ≫ ai₂) ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          (a₂ ≫ β ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫ a₂ ◁ ((νβ.hom ▷ β ≫ (λ_ β).hom) ▷ ai₂) ⊗≫
          𝟙 (a₂ ≫ β ≫ ai₂) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ ((β ≫ ai₂) ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
          (a₂ ≫ β ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫ a₂ ◁ (((α_ β β β).hom ≫ β ◁ νβ.hom ≫ (ρ_ β).hom) ▷ ai₂) ⊗≫
          𝟙 (a₂ ≫ β ≫ ai₂) := by
        rw [h7]
    _ = 𝟙 _ ⊗≫
          (a₂ ≫ β) ◁ (εa₂.hom ▷ (β ≫ ((ai₂ ≫ a₂) ≫ (β ≫ ai₂))) ≫ 𝟙 o₅ ◁ (β ◁ (εa₂.hom ▷ (β ≫ ai₂)))) ⊗≫
          a₂ ◁ (((α_ β β β).hom ≫ β ◁ νβ.hom ≫ (ρ_ β).hom) ▷ ai₂) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (a₂ ≫ β) ◁ ((ai₂ ≫ a₂) ◁ (β ◁ (εa₂.hom ▷ (β ≫ ai₂))) ≫ εa₂.hom ▷ (β ≫ (𝟙 o₅ ≫ (β ≫ ai₂)))) ⊗≫
          a₂ ◁ (((α_ β β β).hom ≫ β ◁ νβ.hom ≫ (ρ_ β).hom) ▷ ai₂) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((a₂ ≫ β ≫ ai₂) ≫ a₂ ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫
          (a₂ ≫ β) ◁ (εa₂.hom ▷ ((β ≫ β) ≫ ai₂) ≫ 𝟙 o₅ ◁ (νβ.hom ▷ ai₂)) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((a₂ ≫ β ≫ ai₂) ≫ a₂ ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫
          (a₂ ≫ β) ◁ ((ai₂ ≫ a₂) ◁ (νβ.hom ▷ ai₂) ≫ εa₂.hom ▷ (𝟙 o₅ ≫ ai₂)) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((a₂ ≫ β ≫ ai₂) ≫ a₂ ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫
          ((a₂ ≫ β ≫ ai₂) ≫ a₂) ◁ (νβ.hom ▷ ai₂) ⊗≫ (a₂ ≫ β) ◁ (ai₂ ◁ ηa₂.inv) ⊗≫ 𝟙 (a₂ ≫ β ≫ ai₂) := by
        rw [zB]
        bicategory
    _ = _ := by
        bicategory

/-- **Z″ with `x` and `ω` abstract.** For an endo-1-cell `x`, `ν : p′ ⊙ p ≅ 1`, a 2-cell `ω : x ⊙ x ⟹ 1` with `ω ▷ x ; l = α ; x ◁ ω ; r`
(`hZZ`) and `σ̃ = x ◁ (ν ▷ x) ; ω : (x ⊙ p′) ⊙ (p ⊙ x) ⟹ 1`: on `(x p′)(p x)(p′ p x)`, cancelling the first `(x p′)(p x)` by `σ̃` is cancelling the
second by `σ̃`, then `ν` on the remaining `p′ p`, then `ν⁻¹` in front. -/
theorem core_pairingExchange_aux {o₁ o₃ : C} {x : o₁ ⟶ o₁} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} (νp' : p' ≫ p ≅ 𝟙 o₁)
    (ω : x ≫ x ⟶ 𝟙 o₁) (hZZ : ω ▷ x ≫ (λ_ x).hom = (α_ x x x).hom ≫ x ◁ ω ≫ (ρ_ x).hom)
    (σt : (x ≫ p') ≫ (p ≫ x) ⟶ 𝟙 o₁) (hσt : σt = 𝟙 _ ⊗≫ x ◁ (νp'.hom ▷ x) ⊗≫ ω) :
    𝟙 (((x ≫ p') ≫ (p ≫ x)) ≫ (p' ≫ p ≫ x)) ⊗≫ σt ▷ (p' ≫ p ≫ x) ⊗≫ 𝟙 (p' ≫ p ≫ x) =
      𝟙 _ ⊗≫ (x ≫ p' ≫ p) ◁ σt ⊗≫ x ◁ νp'.hom ⊗≫ νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
  subst hσt
  calc _ = 𝟙 _ ⊗≫ (x ◁ (νp'.hom ▷ x)) ▷ (p' ≫ p ≫ x) ⊗≫ ω ▷ ((p' ≫ p) ≫ x) ⊗≫
          (νp'.hom ≫ νp'.inv) ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        rw [Iso.hom_inv_id]
        bicategory
    _ = 𝟙 _ ⊗≫ (x ◁ (νp'.hom ▷ x)) ▷ (p' ≫ p ≫ x) ⊗≫
          (ω ▷ ((p' ≫ p) ≫ x) ≫ 𝟙 o₁ ◁ (νp'.hom ▷ x)) ⊗≫ νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (x ◁ (νp'.hom ▷ x)) ▷ (p' ≫ p ≫ x) ⊗≫
          ((x ≫ x) ◁ (νp'.hom ▷ x) ≫ ω ▷ (𝟙 o₁ ≫ x)) ⊗≫ νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (x ◁ (νp'.hom ▷ x)) ▷ (p' ≫ p ≫ x) ⊗≫ (x ≫ x) ◁ (νp'.hom ▷ x) ⊗≫
          (ω ▷ x ≫ (λ_ x).hom) ⊗≫ νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (x ◁ (νp'.hom ▷ x)) ▷ (p' ≫ p ≫ x) ⊗≫ (x ≫ x) ◁ (νp'.hom ▷ x) ⊗≫
          ((α_ x x x).hom ≫ x ◁ ω ≫ (ρ_ x).hom) ⊗≫ νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        rw [hZZ]
    _ = 𝟙 _ ⊗≫ x ◁ (νp'.hom ▷ (x ≫ ((p' ≫ p) ≫ x)) ≫ 𝟙 o₁ ◁ (x ◁ (νp'.hom ▷ x))) ⊗≫ x ◁ ω ⊗≫
          νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        bicategory
    _ = 𝟙 _ ⊗≫ x ◁ ((p' ≫ p) ◁ (x ◁ (νp'.hom ▷ x)) ≫ νp'.hom ▷ (x ≫ (𝟙 o₁ ≫ x))) ⊗≫ x ◁ ω ⊗≫
          νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (x ≫ p' ≫ p) ◁ (x ◁ (νp'.hom ▷ x)) ⊗≫ x ◁ (νp'.hom ▷ (x ≫ x) ≫ 𝟙 o₁ ◁ ω) ⊗≫
          νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (x ≫ p' ≫ p) ◁ (x ◁ (νp'.hom ▷ x)) ⊗≫ x ◁ ((p' ≫ p) ◁ ω ≫ νp'.hom ▷ 𝟙 o₁) ⊗≫
          νp'.inv ▷ x ⊗≫ 𝟙 (p' ≫ p ≫ x) := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **Z″** (the hypothesis `hZ` of `core_assembly`). For `σ : (β ⊙ ai₂ ⊙ p′) ⊙ (p ⊙ a₂ ⊙ β) ≅ 1` with
`σ = (β ai₂) ◁ ν_{p′} ▷ (a₂ β) ; β ◁ ε_{a₂} ▷ β ; ν_β` (`hσ`) and `σ̃ = a₂ ◁ σ ▷ ai₂ ; η_{a₂}⁻¹`: on the word `(x p′)(p x)(p′ p x)`, `x = a₂ ⊙ β ⊙ ai₂`,
cancelling the FIRST `(x p′)(p x)` by `σ̃` equals cancelling the SECOND by `σ̃`, then `ν_{p′}` on the remaining `p′ p`, then `ν_{p′}⁻¹` in
front. -/
theorem core_pairingExchange {o₁ o₃ o₅ : C} {p : o₃ ⟶ o₁} {p' : o₁ ⟶ o₃} {a₂ : o₁ ⟶ o₅} {β : o₅ ⟶ o₅} {ai₂ : o₅ ⟶ o₁}
    (νp' : p' ≫ p ≅ 𝟙 o₁) (εa₂ : ai₂ ≫ a₂ ≅ 𝟙 o₅) (ηa₂ : 𝟙 o₁ ≅ a₂ ≫ ai₂) (νβ : β ≫ β ≅ 𝟙 o₅)
    (σ : (β ≫ ai₂ ≫ p') ≫ (p ≫ a₂ ≫ β) ≅ 𝟙 o₅)
    (hσ : σ.hom = 𝟙 _ ⊗≫ (β ≫ ai₂) ◁ (νp'.hom ▷ (a₂ ≫ β)) ⊗≫ β ◁ (εa₂.hom ▷ β) ⊗≫ νβ.hom)
    (zig₂ : ai₂ ◁ ηa₂.hom ≫ (α_ ai₂ a₂ ai₂).inv ≫ εa₂.hom ▷ ai₂ = (ρ_ ai₂).hom ≫ (λ_ ai₂).inv)
    (zig₂' : a₂ ◁ εa₂.inv ≫ (α_ a₂ ai₂ a₂).inv ≫ ηa₂.inv ▷ a₂ = (ρ_ a₂).hom ≫ (λ_ a₂).inv)
    (h7 : νβ.hom ▷ β ≫ (λ_ β).hom = (α_ β β β).hom ≫ β ◁ νβ.hom ≫ (ρ_ β).hom)
    (σt : ((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂)) ⟶ 𝟙 o₁)
    (hσt : σt = 𝟙 _ ⊗≫ a₂ ◁ (σ.hom ▷ ai₂) ⊗≫ ηa₂.inv) :
    𝟙 ((((a₂ ≫ β ≫ ai₂) ≫ p') ≫ (p ≫ (a₂ ≫ β ≫ ai₂))) ≫ (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂))) ⊗≫
        σt ▷ (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) ⊗≫ 𝟙 (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) =
      𝟙 _ ⊗≫ ((a₂ ≫ β ≫ ai₂) ≫ p' ≫ p) ◁ σt ⊗≫ (a₂ ≫ β ≫ ai₂) ◁ νp'.hom ⊗≫ νp'.inv ▷ (a₂ ≫ β ≫ ai₂) ⊗≫
        𝟙 (p' ≫ p ≫ (a₂ ≫ β ≫ ai₂)) := by
  -- the last argument: `σ̃ = x ◁ (ν_{p′} ▷ x) ; ω`, by `hσ` and coherence
  have h := core_pairingExchange_aux (x := a₂ ≫ β ≫ ai₂) νp'
    (𝟙 _ ⊗≫ (a₂ ≫ β) ◁ (εa₂.hom ▷ (β ≫ ai₂)) ⊗≫ a₂ ◁ (νβ.hom ▷ ai₂) ⊗≫ ηa₂.inv)
    (core_cancel_assoc εa₂ ηa₂ νβ zig₂ zig₂' h7 _ rfl) σt (by rw [hσt, hσ]; bicategory)
  -- `h` is the statement with the structural cells found at an atomic `x`; the two bracketings agree by coherence
  calc _ = _ := by bicategory
    _ = _ := h
    _ = _ := by bicategory

end Cattrace.SXCoreAbstract
