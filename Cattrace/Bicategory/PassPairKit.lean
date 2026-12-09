import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The pass-pair kit: passing a 1-cell through a word, pairing two passes, conjugates by trivialized endo-1-cells

DAG node `lem_pass_pair_kit` (G1, 2026-11-14; a kit of general lemmas about a bare bicategory that Mathlib lacks, extracted from
the proof of `lem_necklace_swap_involutive_lower_weak`, `Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`, so that its
upper mirror `lem_necklace_swap_involutive_upper_weak` (`…NecklaceSwapInvolutiveUpperWeak`) and the class-level kit
`Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit` cite one public copy). Not in the paper: it is the calculus behind
Campbell–Ponto's "all regions commute by the naturality of the monoidal symmetry map and the unit maps"
(`literature/iterated_traces-src/iterated_traces.tex` line 1111) when a 1-cell `β` (a braiding) is carried through a word
`w₀ ⊙ w₁ ⊙ ⋯` of 1-cells by one square per letter, twice.

## The notions

In a bicategory `C`, composition diagrammatic (`f ≫ g` is `f ⊙ g`, `α ≫ β` is "`α` then `β`"):

* `nuConj νX νY w = (νX ▷ w) ; l° ; r°⁻¹ ; (w ◁ νY⁻¹) : eX ⊙ w ⇒ w ⊙ eY` for trivializations `νX : eX ≅ U`, `νY : eY ≅ U` of
  endo-1-cells: the conjugate of `w`; `nuConjEnd ν W = (ν ▷ W) ; l° : e ⊙ W ⇒ W`, the conjugate at the end of a word where the
  endo-1-cell is absorbed.
* `pairPass p p'`: two squares `p : β ⊙ w ⇒ w' ⊙ γ`, `p' : β' ⊙ w' ⇒ w ⊙ γ'` pasted one above the other, `(β' ⊙ β) ⊙ w ⇒ w ⊙ (γ' ⊙ γ)`.
* `passConsEnd p Q`: the pass of `β` through `w₀ ⊙ W` by the square `p` at `w₀` and a pass `Q : γ ⊙ W ⇒ W'` of the rest, which
  absorbs the 1-cell; `pairEnd Q Q'`: two absorbing passes pasted, `(γ' ⊙ γ) ⊙ W ⇒ W`; `swapEnd ins Q`: insert after a prefix
  (`ins : l ⇒ l ⊙ β`), then pass through the rest.

## The laws

* `pairEnd_passConsEnd`: pasting two passes level by level — the square of the second pass commutes with the rest of the first
  (one `whisker_exchange`, `mathlib_whisker_exchange`); `swapEnd_comp`: two swaps compose to the swap of the paired passes (one
  `whisker_exchange`).
* `passConsEnd_nuConj`: the conjugates telescope, `ν_Y⁻¹ ; ν_Y = id` between consecutive letters; `swapEnd_nuConjEnd`: the swap of
  an end conjugate between the matching unit ends is the identity.
* `whiskerRight_comp_eq_whiskerLeft_comp`: Eckmann–Hilton at a 2-cell `β : b ⇒ U`, the two orders of killing `b ⊙ b`.

* Added 2026-11-14: `pairPass3`, `pairEnd3`, `swapEnd2`, `conj`, `conjEnd` and their laws `pairEnd3_passConsEnd`, `swapEnd2_comp`,
  `passConsEnd_conj`, `swapEnd2_conj` — the same calculus when the letter changes at each swap, the prefix has two letters and the
  passing word is changed by an isomorphism `θ` instead of being trivialized (see the section's header; users: the two
  `IntrinsicCompose` modules of the swaps-compose twins).

Every proof is coherence (`mathlib_bicategory_coherence`, the `bicategory` tactic) plus the named `whisker_exchange` or the
cancellation `Iso.inv_hom_id`. Users: `Cattrace.Bicategory.Monoidal.SyllepsisPassPairKit`, `…NecklaceSwapInvolutiveWeak`,
`…NecklaceSwapInvolutiveUpperWeak`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.PassPair

variable {C : Type u} [Bicategory.{w, v} C]

/-- `(ν_X ▷ w) ; l° ; r°⁻¹ ; (w ◁ ν_Y⁻¹) : e_X ⊙ w ⇒ w ⊙ e_Y`: the conjugate of `w` by two trivialized endo-1-cells (the
right-hand sides of steps 4-7, with `e = b ⊙ b^{sw}` and `ν` the syllepsis). -/
def nuConj {X Y : C} {eX : X ⟶ X} {eY : Y ⟶ Y} (νX : eX ≅ 𝟙 X) (νY : eY ≅ 𝟙 Y) (w : X ⟶ Y) :
    eX ≫ w ⟶ w ≫ eY :=
  νX.hom ▷ w ≫ (λ_ w).hom ≫ (ρ_ w).inv ≫ w ◁ νY.inv

/-- `(ν ▷ W) ; l° : e ⊙ W ⇒ W`: the conjugate at the end of the word, where the pair has been removed (the unit cells of (s4),
(s4') composed, step 3). -/
def nuConjEnd {X Y : C} {e : X ⟶ X} (ν : e ≅ 𝟙 X) (W : X ⟶ Y) : e ≫ W ⟶ W :=
  ν.hom ▷ W ≫ (λ_ W).hom

/-- The level pair of step 2: the square `p : β ⊙ w ⇒ w' ⊙ γ` of the first swap pasted under the square `p' : β' ⊙ w' ⇒ w ⊙ γ'`
of the second, `(β' ⊙ β) ⊙ w ⇒ w ⊙ (γ' ⊙ γ)`. -/
def pairPass {X X' Y Y' : C} {β : X' ⟶ X} {β' : X ⟶ X'} {γ : Y' ⟶ Y} {γ' : Y ⟶ Y'}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} (p : β ≫ w ⟶ w' ≫ γ) (p' : β' ≫ w' ⟶ w ≫ γ') :
    (β' ≫ β) ≫ w ⟶ w ≫ (γ' ≫ γ) :=
  (α_ β' β w).hom ≫ β' ◁ p ≫ (α_ β' w' γ).inv ≫ p' ▷ γ ≫ (α_ w γ' γ).hom

/-- The pass of `β` through `w₀ ⊙ W`: the square `p` at `w₀`, then the pass `Q` through the rest `W`, which absorbs the
braiding. -/
def passConsEnd {X X' Y Y' Z : C} {β : X' ⟶ X} {γ : Y' ⟶ Y} {w₀ : X ⟶ Y} {w₀' : X' ⟶ Y'}
    {W : Y ⟶ Z} {W' : Y' ⟶ Z} (p : β ≫ w₀ ⟶ w₀' ≫ γ) (Q : γ ≫ W ⟶ W') : β ≫ (w₀ ≫ W) ⟶ w₀' ≫ W' :=
  (α_ β w₀ W).inv ≫ p ▷ W ≫ (α_ w₀' γ W).hom ≫ w₀' ◁ Q

/-- The pair of two absorbing passes, `(γ' ⊙ γ) ⊙ W ⇒ W`: `Q` of the first swap, then `Q'` of the second. -/
def pairEnd {Y Y' Z : C} {γ : Y' ⟶ Y} {γ' : Y ⟶ Y'} {W : Y ⟶ Z} {W' : Y' ⟶ Z}
    (Q : γ ≫ W ⟶ W') (Q' : γ' ≫ W' ⟶ W) : (γ' ≫ γ) ≫ W ⟶ W :=
  (α_ γ' γ W).hom ≫ γ' ◁ Q ≫ Q'

/-- The swap shape: insert `β` after the prefix `l` (`ins`), then pass it through the rest, which absorbs it (`Q`). -/
def swapEnd {A X Z : C} {l : A ⟶ X} {β : X ⟶ X} {W W' : X ⟶ Z} (ins : l ⟶ l ≫ β) (Q : β ≫ W ⟶ W') :
    l ≫ W ⟶ l ≫ W' :=
  ins ▷ W ≫ (α_ l β W).hom ≫ l ◁ Q

/-- Step 2 at one level: the square of the second swap passes the rest of the first swap's pass, cells on consecutive disjoint
factors (`whisker_exchange`), the associators of `C` supplying the bracketing. -/
theorem pairEnd_passConsEnd {X X' Y Y' Z : C} {β : X' ⟶ X} {β' : X ⟶ X'} {γ : Y' ⟶ Y} {γ' : Y ⟶ Y'}
    {w₀ : X ⟶ Y} {w₀' : X' ⟶ Y'} {W : Y ⟶ Z} {W' : Y' ⟶ Z}
    (p : β ≫ w₀ ⟶ w₀' ≫ γ) (Q : γ ≫ W ⟶ W') (p' : β' ≫ w₀' ⟶ w₀ ≫ γ') (Q' : γ' ≫ W' ⟶ W) :
    pairEnd (passConsEnd p Q) (passConsEnd p' Q') = passConsEnd (pairPass p p') (pairEnd Q Q') := by
  calc pairEnd (passConsEnd p Q) (passConsEnd p' Q')
      = 𝟙 _ ⊗≫ β' ◁ (p ▷ W) ⊗≫ ((β' ≫ w₀') ◁ Q ≫ p' ▷ W') ⊗≫ w₀ ◁ Q' := by
        dsimp only [pairEnd, passConsEnd]; bicategory
    _ = 𝟙 _ ⊗≫ β' ◁ (p ▷ W) ⊗≫ (p' ▷ (γ ≫ W) ≫ (w₀ ≫ γ') ◁ Q) ⊗≫ w₀ ◁ Q' := by
        rw [whisker_exchange]
    _ = passConsEnd (pairPass p p') (pairEnd Q Q') := by
        dsimp only [pairPass, passConsEnd, pairEnd]; bicategory

/-- Step 2, the sorting of the two swaps: the second swap's insertion passes the first swap's pass (`whisker_exchange`). -/
theorem swapEnd_comp {A X Z : C} {l : A ⟶ X} {β β' : X ⟶ X} {W W' : X ⟶ Z}
    (ins : l ⟶ l ≫ β) (Q : β ≫ W ⟶ W') (ins' : l ⟶ l ≫ β') (Q' : β' ≫ W' ⟶ W) :
    swapEnd ins Q ≫ swapEnd ins' Q' = swapEnd (ins ≫ ins' ▷ β ≫ (α_ l β' β).hom) (pairEnd Q Q') := by
  calc swapEnd ins Q ≫ swapEnd ins' Q'
      = 𝟙 _ ⊗≫ ins ▷ W ⊗≫ (l ◁ Q ≫ ins' ▷ W') ⊗≫ l ◁ Q' := by
        dsimp only [swapEnd]; bicategory
    _ = 𝟙 _ ⊗≫ ins ▷ W ⊗≫ (ins' ▷ (β ≫ W) ≫ (l ≫ β') ◁ Q) ⊗≫ l ◁ Q' := by
        rw [whisker_exchange]
    _ = swapEnd (ins ≫ ins' ▷ β ≫ (α_ l β' β).hom) (pairEnd Q Q') := by
        dsimp only [swapEnd, pairEnd]; bicategory

/-- Step 8 at one level: `ν_Y⁻¹ ; ν_Y = id` between the conjugates of consecutive letters, the unitors composing by the
coherence of `C`. -/
theorem passConsEnd_nuConj {X Y Z : C} {eX : X ⟶ X} {eY : Y ⟶ Y} (νX : eX ≅ 𝟙 X) (νY : eY ≅ 𝟙 Y)
    (w₀ : X ⟶ Y) (W : Y ⟶ Z) :
    passConsEnd (nuConj νX νY w₀) (nuConjEnd νY W) = nuConjEnd νX (w₀ ≫ W) := by
  calc passConsEnd (nuConj νX νY w₀) (nuConjEnd νY W)
      = 𝟙 _ ⊗≫ νX.hom ▷ (w₀ ≫ W) ⊗≫ w₀ ◁ ((νY.inv ≫ νY.hom) ▷ W) ⊗≫ 𝟙 _ := by
        dsimp only [passConsEnd, nuConj, nuConjEnd]; bicategory
    _ = nuConjEnd νX (w₀ ≫ W) := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; dsimp only [nuConjEnd]; bicategory

/-- Step 8, the final cancellation: the swap of the end conjugate between the matching unit ends is the identity. -/
theorem swapEnd_nuConjEnd {A X Z : C} {l : A ⟶ X} {e : X ⟶ X} {W : X ⟶ Z} (ν : e ≅ 𝟙 X) :
    swapEnd ((ρ_ l).inv ≫ l ◁ ν.inv) (nuConjEnd ν W) = 𝟙 (l ≫ W) := by
  calc swapEnd ((ρ_ l).inv ≫ l ◁ ν.inv) (nuConjEnd ν W)
      = 𝟙 _ ⊗≫ l ◁ ((ν.inv ≫ ν.hom) ▷ W) ⊗≫ 𝟙 _ := by
        dsimp only [swapEnd, nuConjEnd]; bicategory
    _ = 𝟙 (l ≫ W) := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; bicategory

/-- Eckmann–Hilton at a 2-cell `β : b ⇒ U`: killing the first copy of `b ⊙ b` first or the second first is the same 2-cell
`b ⊙ b ⇒ U` (`leftUnitor_naturality`, `rightUnitor_naturality`, `whisker_exchange`, `unitors_equal`). -/
theorem whiskerRight_comp_eq_whiskerLeft_comp {X : C} {b : X ⟶ X} (β : b ⟶ 𝟙 X) :
    β ▷ b ≫ (λ_ b).hom ≫ β = b ◁ β ≫ (ρ_ b).hom ≫ β := by
  rw [← leftUnitor_naturality, ← rightUnitor_naturality]
  conv_rhs => rw [← Category.assoc, whisker_exchange, Category.assoc, ← unitors_equal]


/-! ### The pairs with a changing letter, the two-letter prefix, and conjugation by a change of word

Added 2026-11-14 (G1 hand IV; the G1 lead's order of 14:4xZ, G4 agreed) from the proofs of the intrinsic swaps-compose rows (C)/(C°)
(`lem_three_block_swaps_intrinsic_compose`, `Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.IntrinsicCompose`, G4;
`lem_three_block_swaps_intrinsic_compose_upper`, `…SwapsComposeUpper.IntrinsicCompose`, G1), where the two bottom swaps paste into the top
swap: there the letter order changes at every swap (`w → w' → w''`), the prefix of the necklace has two letters, and the pair of the two
bottom words is not trivialized but CHANGED into the top word by an isomorphism `θ` (`r ≪≫ Ξ ▷ a`), whose conjugates telescope as the
`ν`-conjugates above do. `pairPass3`/`pairEnd3` are `pairPass`/`pairEnd` with a free third word (they specialize to them at `w'' = w`,
`W'' = W`), `swapEnd2` is `swapEnd` with the prefix `l₁ ⊙ l₂`, `conj θ θ' q = (θ ▷ w) ; q ; (w'' ◁ θ'⁻¹)` and `conjEnd θ Q = (θ ▷ W) ; Q`
the conjugates by a change of word (`nuConj ν ν' w = conj ν ν' (l° ; r°⁻¹)` up to the unitors). The passing words need not be
endo-1-cells (`e e' : X₁ ⟶ X₂`). -/

/-- The level pair when the letter changes at each swap: `p : β ⊙ w ⇒ w' ⊙ γ` of the first swap under `p' : β' ⊙ w' ⇒ w'' ⊙ γ'` of the
second, `(β' ⊙ β) ⊙ w ⇒ w'' ⊙ (γ' ⊙ γ)` (the kit's `pairPass` with a free `w''`). -/
def pairPass3 {X X' X'' Y Y' Y'' : C} {β : X' ⟶ X} {β' : X'' ⟶ X'} {γ : Y' ⟶ Y} {γ' : Y'' ⟶ Y'}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (p : β ≫ w ⟶ w' ≫ γ) (p' : β' ≫ w' ⟶ w'' ≫ γ') :
    (β' ≫ β) ≫ w ⟶ w'' ≫ (γ' ≫ γ) :=
  (α_ β' β w).hom ≫ β' ◁ p ≫ (α_ β' w' γ).inv ≫ p' ▷ γ ≫ (α_ w'' γ' γ).hom

/-- Two absorbing passes with changing rests: `(γ' ⊙ γ) ⊙ W ⇒ W''` (the kit's `pairEnd` with a free `W''`). -/
def pairEnd3 {Y Y' Y'' Z : C} {γ : Y' ⟶ Y} {γ' : Y'' ⟶ Y'} {W : Y ⟶ Z} {W' : Y' ⟶ Z} {W'' : Y'' ⟶ Z}
    (Q : γ ≫ W ⟶ W') (Q' : γ' ≫ W' ⟶ W'') : (γ' ≫ γ) ≫ W ⟶ W'' :=
  (α_ γ' γ W).hom ≫ γ' ◁ Q ≫ Q'

/-- The swap shape with a two-letter prefix `l₁ ⊙ l₂`: insert `β` after it (`ins`), then pass it through the rest (`Q`). -/
def swapEnd2 {A A' X Z : C} {l₁ : A ⟶ A'} {l₂ : A' ⟶ X} {β : X ⟶ X} {W W' : X ⟶ Z}
    (ins : l₁ ≫ l₂ ⟶ l₁ ≫ (l₂ ≫ β)) (Q : β ≫ W ⟶ W') : l₁ ≫ (l₂ ≫ W) ⟶ l₁ ≫ (l₂ ≫ W') :=
  (α_ l₁ l₂ W).inv ≫ ins ▷ W ≫ (α_ l₁ (l₂ ≫ β) W).hom ≫ l₁ ◁ (α_ l₂ β W).hom ≫ l₁ ◁ (l₂ ◁ Q)

/-- The conjugate of a square `q : e' ⊙ w ⇒ w'' ⊙ d'` by changes of word `θ : e ≅ e'`, `θ' : d ≅ d'`: `(θ ▷ w) ; q ; (w'' ◁ θ'⁻¹)`. -/
def conj {X₁ X₂ Y₁ Y₂ : C} {e e' : X₁ ⟶ X₂} {d d' : Y₁ ⟶ Y₂} (θ : e ≅ e') (θ' : d ≅ d') {w : X₂ ⟶ Y₂}
    {w'' : X₁ ⟶ Y₁} (q : e' ≫ w ⟶ w'' ≫ d') : e ≫ w ⟶ w'' ≫ d :=
  θ.hom ▷ w ≫ q ≫ w'' ◁ θ'.inv

/-- The conjugate of an absorbing pass `Q : e' ⊙ W ⇒ W'` by `θ : e ≅ e'`: `(θ ▷ W) ; Q`. -/
def conjEnd {X₁ X₂ Z : C} {e e' : X₁ ⟶ X₂} (θ : e ≅ e') {W : X₂ ⟶ Z} {W' : X₁ ⟶ Z} (Q : e' ≫ W ⟶ W') :
    e ≫ W ⟶ W' :=
  θ.hom ▷ W ≫ Q

/-- Pasting two passes level by level when the letter changes at each swap: the second swap's square passes the rest of the first
swap's pass (one `whisker_exchange`; the kit's `pairEnd_passConsEnd` with free third words). -/
theorem pairEnd3_passConsEnd {X X' X'' Y Y' Y'' Z : C} {β : X' ⟶ X} {β' : X'' ⟶ X'} {γ : Y' ⟶ Y} {γ' : Y'' ⟶ Y'}
    {w₀ : X ⟶ Y} {w₀' : X' ⟶ Y'} {w₀'' : X'' ⟶ Y''} {W : Y ⟶ Z} {W' : Y' ⟶ Z} {W'' : Y'' ⟶ Z}
    (p : β ≫ w₀ ⟶ w₀' ≫ γ) (Q : γ ≫ W ⟶ W') (p' : β' ≫ w₀' ⟶ w₀'' ≫ γ') (Q' : γ' ≫ W' ⟶ W'') :
    pairEnd3 (passConsEnd p Q) (passConsEnd p' Q') = passConsEnd (pairPass3 p p') (pairEnd3 Q Q') := by
  calc pairEnd3 (passConsEnd p Q) (passConsEnd p' Q')
      = 𝟙 _ ⊗≫ β' ◁ (p ▷ W) ⊗≫ ((β' ≫ w₀') ◁ Q ≫ p' ▷ W') ⊗≫ w₀'' ◁ Q' := by
        dsimp only [pairEnd3, passConsEnd]; bicategory
    _ = 𝟙 _ ⊗≫ β' ◁ (p ▷ W) ⊗≫ (p' ▷ (γ ≫ W) ≫ (w₀'' ≫ γ') ◁ Q) ⊗≫ w₀'' ◁ Q' := by
        rw [whisker_exchange]
    _ = passConsEnd (pairPass3 p p') (pairEnd3 Q Q') := by
        dsimp only [pairPass3, passConsEnd, pairEnd3]; bicategory

/-- Two swaps with a two-letter prefix compose to the swap of the paired passes: the second insertion passes the first swap's
pass (one `whisker_exchange`; the kit's `swapEnd_comp` for `swapEnd2`). -/
theorem swapEnd2_comp {A A' X Z : C} {l₁ : A ⟶ A'} {l₂ : A' ⟶ X} {β β' : X ⟶ X} {W W' W'' : X ⟶ Z}
    (ins : l₁ ≫ l₂ ⟶ l₁ ≫ (l₂ ≫ β)) (Q : β ≫ W ⟶ W') (ins' : l₁ ≫ l₂ ⟶ l₁ ≫ (l₂ ≫ β')) (Q' : β' ≫ W' ⟶ W'') :
    swapEnd2 ins Q ≫ swapEnd2 ins' Q' =
      swapEnd2 (ins ≫ (α_ l₁ l₂ β).inv ≫ ins' ▷ β ≫ (α_ l₁ (l₂ ≫ β') β).hom ≫ l₁ ◁ (α_ l₂ β' β).hom)
        (pairEnd3 Q Q') := by
  calc swapEnd2 ins Q ≫ swapEnd2 ins' Q'
      = 𝟙 _ ⊗≫ ins ▷ W ⊗≫ ((l₁ ≫ l₂) ◁ Q ≫ ins' ▷ W') ⊗≫ l₁ ◁ (l₂ ◁ Q') := by
        dsimp only [swapEnd2]; bicategory
    _ = 𝟙 _ ⊗≫ ins ▷ W ⊗≫ (ins' ▷ (β ≫ W) ≫ (l₁ ≫ (l₂ ≫ β')) ◁ Q) ⊗≫ l₁ ◁ (l₂ ◁ Q') := by
        rw [whisker_exchange]
    _ = swapEnd2 (ins ≫ (α_ l₁ l₂ β).inv ≫ ins' ▷ β ≫ (α_ l₁ (l₂ ≫ β') β).hom ≫ l₁ ◁ (α_ l₂ β' β).hom)
          (pairEnd3 Q Q') := by
        dsimp only [swapEnd2, pairEnd3]; bicategory

/-- The conjugates telescope: the trailing `θ'⁻¹` of a level and the leading `θ'` of the next cancel (the kit's
`passConsEnd_nuConj` for a change of word in place of a trivialization). -/
theorem passConsEnd_conj {X₁ X₂ Y₁ Y₂ Z : C} {e e' : X₁ ⟶ X₂} {d d' : Y₁ ⟶ Y₂} (θ : e ≅ e') (θ' : d ≅ d')
    {w₀ : X₂ ⟶ Y₂} {w₀'' : X₁ ⟶ Y₁} (q : e' ≫ w₀ ⟶ w₀'' ≫ d') {W : Y₂ ⟶ Z} {W' : Y₁ ⟶ Z} (Q : d' ≫ W ⟶ W') :
    passConsEnd (conj θ θ' q) (conjEnd θ' Q) = conjEnd θ (passConsEnd q Q) := by
  calc passConsEnd (conj θ θ' q) (conjEnd θ' Q)
      = 𝟙 _ ⊗≫ θ.hom ▷ (w₀ ≫ W) ⊗≫ q ▷ W ⊗≫ w₀'' ◁ ((θ'.inv ≫ θ'.hom) ▷ W) ⊗≫ w₀'' ◁ Q := by
        dsimp only [passConsEnd, conj, conjEnd]; bicategory
    _ = conjEnd θ (passConsEnd q Q) := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; dsimp only [passConsEnd, conjEnd]; bicategory

/-- At the prefix: an insertion ending in `θ⁻¹` against a pass beginning with `θ` is the plain swap (the kit's `swapEnd_nuConjEnd`
for a change of word). -/
theorem swapEnd2_conj {A A' X Z : C} {l₁ : A ⟶ A'} {l₂ : A' ⟶ X} {e e' : X ⟶ X} (θ : e ≅ e') {W W' : X ⟶ Z}
    (ins : l₁ ≫ l₂ ⟶ l₁ ≫ (l₂ ≫ e')) (Q : e' ≫ W ⟶ W') :
    swapEnd2 (ins ≫ l₁ ◁ (l₂ ◁ θ.inv)) (conjEnd θ Q) = swapEnd2 ins Q := by
  calc swapEnd2 (ins ≫ l₁ ◁ (l₂ ◁ θ.inv)) (conjEnd θ Q)
      = 𝟙 _ ⊗≫ ins ▷ W ⊗≫ l₁ ◁ (l₂ ◁ ((θ.inv ≫ θ.hom) ▷ W)) ⊗≫ l₁ ◁ (l₂ ◁ Q) := by
        dsimp only [swapEnd2, conjEnd]; bicategory
    _ = swapEnd2 ins Q := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]; dsimp only [swapEnd2]; bicategory


end Cattrace.PassPair
