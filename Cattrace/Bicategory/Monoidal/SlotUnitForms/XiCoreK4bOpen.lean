import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part3
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# XiCoreK4bOpen: the B half of the K4 link (frozen statements + rfl readings, G3 a0426; consumer: the K4 assembly of `XiCoreK4`)

K4 (`INVENTORY_348.md` §3/§5, `xcK4_sinkHalves_stmt.lean` → `XiCoreK4`): the `(7,3)` pair — B2's `ν_{7,3}⁻¹` (`tenStrandBraidCompatB`) and the
S4 slides of C2 over 3 (Step27, s2) and of E6 over 7 (Step31, s3) against the sink-halves law for E6 at 7. The core is generic in
`P x a y b T` = strands `1 | 2 7 4 3 | 9` with `F₁ = C2 = d.coevDual` on `(a y) = (7 4)`, `F₂ = E6 = d.ev` on `(x b) = (2 3)`; both routes end at
`s2 ⊙ E6 ⊙ C2`, Route A's tail being Step31⁻¹ `= (tlComp₁₂ P (slideOverT F₂ a (y ⊗ T)))⁻¹` and Route B's head `tlComp₁₂ P (sinkSlideDownT F₂ a (y ⊗ T))`.
This module supplies what the core leaves to the assembly on the B side:

* `xcK4b_S27_eq`, `xcK4b_S30_eq`, `xcK4b_S31_eq` (rfl readings): Step27 = `slideOverT d.coevDual A d.dual` under `tlComp₁₂ A (tlComp₁₂ d.dual ·)`
  (C2 on `(7 4)` over `3`, rest `9`; context `1 2`; `gamma1S4Word26`: `[1 2 | 7 4 | 3 | 9]`, 14 head factors `Cc … s1 ⊙ C7 ⊙ Ed`); Step30 =
  `tlComp₂₂ A (sinkBottomPast d.ev (C2's firing on (7 4) with rest 9))` under `(α_).symm ≪≫ … ≪≫ α_` (E6 past C2: `gamma1S4Word29`
  `[1 | 2 3 | 7 4 | 9]`, 15 head factors); Step31 = `slideOverT d.ev A (d.dual ⊗ d.dual)` under one `tlComp₁₂ A` (E6 on `(2 3)` over `7`, rest
  `(4 9)`; `gamma1S4Word30`: `[1 | 2 3 | 7 | 4 9]`, 15 head factors `Cc … s2 ⊙ C7 ⊙ Ed`). Step31's inner cell IS the core's
  `tlComp₁₂ P.eval (slideOverT F₂ a.eval (y.tensor T).eval)` at `P := Obj.atom A`, `a := Obj.atom A`, `y := T := Obj.atom d.dual` (`xcK4b_S31_core`,
  rfl); Step27's inner cell is the core's nested `tlComp₁₂ P (tlComp₁₂ x (slideOverT F₁ b T))` verbatim — no depth collapse is needed in K4.
* The station words: at `gamma1S4Word30` (after Step30, before Step31) the factors are `… s2 ⊙ C7 ⊙ Ed ⊙ E6 ⊙ C2 ⊙ Ca` with E6 = `xcK4b_E6fac`
  (`𝟙 A ⊗ₘ (a• ⊙ (d.ev ⊗ U) ⊙ L)` on `(2 3)` with rest `7 ⊗ (4 ⊗ 9)`) and C2 = `xcK4b_C2fac` (`𝟙 A ⊗ₘ (a• ⊙ (d.coevDual ⊗ U) ⊙ L)` on `(7 4)`, rest `9`)
  — the core's `𝟙 P ⊗ xcK4_fireE F₂ (a ⊗ (y ⊗ T))` and `𝟙 P ⊗ xcK4_fireC F₁` at the instance: the core's end station `s2 ⊙ E6 ⊙ C2` is word 30
  (the six-strand words: `C7 = (5 6)` and `Ed = (8 10)` have fired at factors 13/14, before s2 moved past them at Steps 28–29).
* `xcK4b_fireExchangeIso` (frozen): a bottom sink's firing passes an iso `η : s ≅ s'` on the strands above (`sinkBottomPast F s ≪≫
  whiskerLeftIso (fire R) η = whiskerRightIso (tlIso y₁ (tlIso y₂ η)) (fire R') ≪≫ sinkBottomPast F s'`) — C7's firing (`5 6`, the bottom pair)
  past B2's cell. Route: `sinkBottomPast_natural_right F η.hom`, `ext`, `bicategory`.
* `xcK4b_rightPass` (frozen): a 1-cell `g` on the right block passes an iso `η : f ≅ f'` on the left block (`blockInterchange f g ≪≫
  whiskerRightIso (trWhisk η Y) (𝟙 X' ⊗ g) = whiskerLeftIso (𝟙 X ⊗ g) (trWhisk η Y') ≪≫ blockInterchange f' g`) — Ed's firing (`8 10`, inside
  B2's right rest `X₄ ⊗ (X₉ ⊗ (X₈ ⊗ X₁₀))`) past B2's cell. Route: `blockInterchange_natural_left`, `ext`, `bicategory`.
  With these two, B2's ten-strand context `tlW (X₅⊗(X₆⊗(X₁⊗X₂))) (trW (nuW X₇ X₃) (X₄⊗(X₉⊗(X₈⊗X₁₀))))` (`[5 6 1 2 | 7 3 | 4 9 8 10]`) becomes the
  six-strand one `[1 2 | 7 3 | 4 9]` of the core's Route A at `[P x | a b | y T]`; the remaining difference is the bracketing of `1 2` as one block
  vs `P ⊗ (x ⊗ −)` — associators, an outer `rebr`.
* `xcK4b_cancel_tail` (proved): `f ≪≫ t = g ≪≫ t → f = g` — the common tail of both routes after the core's end station (Step30 backwards, s2's
  passes Steps 28–29 backwards, Step27 backwards, down to `gamma1S4Word26`) is cancelled in the comparison.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section EV

/-- **A bottom sink's firing passes an iso on the strands above** (frozen; route in the module docstring). -/
theorem xcK4b_fireExchangeIso {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} {s s' : R ⟶ R'} (η : s ≅ s') :
    sinkBottomPast F s ≪≫ whiskerLeftIso (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) η =
      whiskerRightIso (tlIso y₁ (tlIso y₂ η)) (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R') ≪≫ sinkBottomPast F s' := by
  ext
  have key := sinkBottomPast_natural_right F η.hom
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tlIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom] at key ⊢
  exact key.symm

/-- **A right-block 1-cell passes an iso on the left block** (frozen; route in the module docstring). -/
theorem xcK4b_rightPass {X X' Y Y' : B} {f f' : X ⟶ X'} (η : f ≅ f') (g : Y ⟶ Y') :
    blockInterchange f g ≪≫ whiskerRightIso (trWhisk η Y) (𝟙 X' ⊗ₘ g) =
      whiskerLeftIso (𝟙 X ⊗ₘ g) (trWhisk η Y') ≪≫ blockInterchange f' g := by
  -- hom level: `blockInterchange_natural_left η.hom g`, read backwards (`trWhisk η Y` is `⊗` on `(η.hom, 𝟙)`).
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, trWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact (blockInterchange_natural_left η.hom g).symm

end EV

end

/-- The common tail cancels: two isos with the same continuation are equal. -/
theorem xcK4b_cancel_tail {C : Type*} [Category C] {X Y Z : C} (f g : X ≅ Y) (t : Y ≅ Z) (h : f ≪≫ t = g ≪≫ t) : f = g := by
  ext
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom] at h'
  exact (cancel_mono t.hom).1 h'

end BraidedMonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- E6's factor at `gamma1S4Word30` (factor 15): `d.ev` on `(2 3)` at depth 1 (strand 1 below), rest `7 ⊗ (4 ⊗ 9)` — the core's
`𝟙 P ⊗ xcK4_fireE F₂ (a ⊗ (y ⊗ T))`. -/
abbrev xcK4b_E6fac (d : TwoDualizableData A) : A ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ d.dual)))) ⟶ A ⊗ (A ⊗ (d.dual ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ d.dual)) ≫ (d.ev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ d.dual))) ≫ lunit (A ⊗ (d.dual ⊗ d.dual)))

/-- C2's factor at `gamma1S4Word30` (factor 16): `d.coevDual` on `(7 4)` at depth 1, rest `9` — the core's `𝟙 P ⊗ xcK4_fireC F₁`. -/
abbrev xcK4b_C2fac (d : TwoDualizableData A) : A ⊗ (A ⊗ (d.dual ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  𝟙 A ⊗ₘ (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)

/-- Step27's brick read: `slideOverT d.coevDual A d.dual` (C2 over `3`, rest `9`) under `tlComp₁₂ A (tlComp₁₂ d.dual ·)` (strands `1 2`), the 14
head factors `Cc … s1 ⊙ C7 ⊙ Ed` and the tail `E6 ⊙ Ca` of `gamma1S4Word26` (`rfl`). -/
theorem xcK4b_S27_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1S4Step27 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ A (tlComp₁₂ d.dual (slideOverT d.coevDual A d.dual))) _ ≪≫ α_ _ _ _)))))))))))))) := rfl

/-- Step30's brick read: E6 past C2 — `sinkBottomPast d.ev` at C2's firing (on `(7 4)`, rest `9`) under `tlComp₂₂ A` (strand `1`), the 15 head
factors `Cc … s2 ⊙ C7 ⊙ Ed` and the tail `Ca` of `gamma1S4Word29` (`rfl`). -/
theorem xcK4b_S30_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1S4Step30 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev (assocInv A d.dual d.dual ≫ (d.coevDual ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) _ ≪≫ α_ _ _ _))))))))))))))) := rfl

/-- Step31's brick read: `slideOverT d.ev A (d.dual ⊗ d.dual)` (E6 over `7`, rest `4 9`) under one `tlComp₁₂ A` (strand `1`), the 15 head factors
`Cc … s2 ⊙ C7 ⊙ Ed` and the tail `C2 ⊙ Ca` of `gamma1S4Word30` (`rfl`). -/
theorem xcK4b_S31_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1S4Step31 d M N P = whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (tlComp₁₂ A (slideOverT d.ev A (d.dual ⊗ d.dual))) _ ≪≫ α_ _ _ _))))))))))))))) := rfl

/-- Step31's inner cell is the core's `tlComp₁₂ P.eval (slideOverT F₂ a.eval (y.tensor T).eval)` at `P := Obj.atom A`, `a := Obj.atom A`,
`y := T := Obj.atom d.dual`, `F₂ := d.ev` (`rfl`: no depth collapse in K4). -/
theorem xcK4b_S31_core (d : TwoDualizableData A) :
    tlComp₁₂ A (slideOverT d.ev A (d.dual ⊗ d.dual)) =
      tlComp₁₂ (Obj.atom A : Obj B).eval
        (slideOverT d.ev (Obj.atom A : Obj B).eval ((Obj.atom d.dual).tensor (Obj.atom d.dual) : Obj B).eval) := rfl

end

end TwoDualizableData
end Cattrace
