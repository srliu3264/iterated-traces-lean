import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The ν-split of the syllepsis of a tensor product, S-form, in variation form

Part module of `Cattrace.Bicategory.Monoidal.Weak.CyclicShiftBraidXiForm` (DAG node `lem_cyclic_shift_braid_halves_xi_form`, part R = brick G″ of the
residue (Σ) of `lem_three_block_cyclic_shift_compat_weak`; G3 hand GR for G2 under the text protocol, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §3). Source: Stay's sylleptic axiom (3) (`literature/stay-compact-closed-bicategories/src/ccb.tex`
l. 1942-1954), in its landed counit form `syllepsis_hexS_counit_form` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`).

In the three-block cell `Ξ` (`threeBlockXiIso`) and in the halves of `cyclicShiftBraid` the hexagons occur in their VARIED forms: `R_1 = hexRVar₁`
opening a braiding `b_{Z,X⊗Y}` and `S'_1 = hexSVarFirst` opening `b_{X⊗Y,Z} ⊙ a•_{Z,X,Y}`. This module rewrites the kit identity into those letters:

* `syllepsis_hexS_counit_form_varFirst X Y Z`: on the word `b_{X⊗Y,Z} ⊙ a•_{Z,X,Y} ⊙ hexRTgt Z X Y` (the first crossing still a block, the second
  opened into the strands `(b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b_{Z,Y})`), the composite "insert `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` at the end (`ε_a⁻¹`), close the
  strands to `b_{Z,X⊗Y}` by `R_1(Z,X,Y)⁻¹`, cancel `b_{X⊗Y,Z} ⊙ b_{Z,X⊗Y}` by `ν_{X⊗Y,Z}`" equals "open the first crossing by `S'_1(X,Y,Z)`, cancel the
  strands by `syllepsisHexSStrands X Y Z` (`ν_{X,Z} ⊗ Y`, `ε_a`, `X ⊗ ν_{Y,Z}`)", both ending at `a_{X,Y,Z}`.

**Proof.** `R_1(Z,X,Y)⁻¹` is `R_{Z,X,Y}⁻¹` followed by `ε_{a,(Z,X,Y)}` and `η⁻¹_{a,(X,Y,Z)}`; the inserted `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` passes the first two by the
interchange law and meets `η⁻¹_{a,(X,Y,Z)}` in the right zigzag of `a• ⊣ a` (`assocCounit_inv_assocUnit_inv_right`), so the left side is
`Ψ := R⁻¹_{Z,X,Y} ; ε_{a,(Z,X,Y)} ; ν_{X⊗Y,Z}`. On the right side `S'_1(X,Y,Z) = η_{a,(X,Y,Z)} ; S_{X,Y,Z}`, and by the kit identity with `R ; R⁻¹`
cancelled (`hE1`) `S ; strands = R⁻¹ ; bundle`, the bundle being `ε_{a,(Z,X,Y)} ; ν_{X⊗Y,Z} ; ε_{a,(X,Y,Z)}`; so the right side is `η ; a ◁ a• ◁ Ψ ; a ◁ ε`, the
insertion `η` passes `Ψ` by the interchange law and meets `ε` in the left zigzag of `a ⊣ a•` (`assocUnit_assocCounit_left`). The glue is `bicategory`.
No axiom beyond Stay's (3); binder `[SyllepticMonoidalBicategoryWeak B]`. Edge check: for `Y = I` or `X = I` the statement is still this equation (no
letter degenerates over weak `B`); in the degree model both sides are `⟨X ⊗ Y, Z⟩ = ⟨X, Z⟩ + ⟨Y, Z⟩`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **The ν-split, S-form, in variation form** (helper of `cyclicShiftBraidR_eq_xi_syllepsis`): `ν_{X⊗Y,Z}` after the closing `R_1(Z,X,Y)⁻¹` of the
strand-opened second crossing (with `a•_{X,Y,Z} ⊙ a_{X,Y,Z}` inserted behind it) is the opening `S'_1(X,Y,Z)` of the first crossing followed by the
syllepses of the single strands, `syllepsisHexSStrands X Y Z`. Stay's axiom (3) (`syllepsis_hexS_counit_form X Y Z`) with the two zigzags of
`a_{X,Y,Z}`; the proof is in the module docstring. -/
theorem syllepsis_hexS_counit_form_varFirst (X Y Z : B) :
    𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
      (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ◁ (assocCounit X Y Z).inv ⊗≫
      braid (X ⊗ Y) Z ◁ ((hexRVar₁ Z X Y).inv ▷ assoc X Y Z) ⊗≫
      (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
      𝟙 (assoc X Y Z) =
    𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
      (hexSVarFirst X Y Z).hom ▷ hexRTgt Z X Y ⊗≫
      assoc X Y Z ◁ (syllepsisHexSStrands X Y Z).hom ⊗≫
      𝟙 (assoc X Y Z) := by
  have hk := syllepsis_hexS_counit_form X Y Z
  have hE1 : hexSSrc X Y Z ◁ (hexR Z X Y).inv ≫ (syllepsisHexSBundle X Y Z).hom =
      (hexS X Y Z).hom ▷ hexRTgt Z X Y ≫ (syllepsisHexSStrands X Y Z).hom := by
    rw [← hk, whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]
  have tri1 := assocCounit_inv_assocUnit_inv_right X Y Z
  have tri2 := assocUnit_assocCounit_left X Y Z
  have ex1 := whisker_exchange
    (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        𝟙 (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y) ≫ assoc X Y Z))
    (assocCounit X Y Z).inv
  have ex2 := whisker_exchange (assocUnit X Y Z).hom
    (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
        𝟙 (assoc X Y Z))
  trans (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
        𝟙 (assoc X Y Z))
  · calc _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          ((braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ◁ (assocCounit X Y Z).inv ≫
        (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        𝟙 (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y) ≫ assoc X Y Z)) ▷ (assocInv X Y Z ≫ assoc X Y Z)) ⊗≫
          (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ assoc X Y Z) ⊗≫
          (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
          𝟙 (assoc X Y Z) := by
          simp only [hexRVar₁, varSrcLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
            whiskerLeftIso_inv, whiskerRightIso_inv]
          bicategory
      _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          ((𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        𝟙 (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y) ≫ assoc X Y Z)) ▷ 𝟙 (X ⊗ (Y ⊗ Z)) ≫
        (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y) ≫ assoc X Y Z) ◁ (assocCounit X Y Z).inv) ⊗≫
          (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y)) ◁ ((assocUnit X Y Z).inv ▷ assoc X Y Z) ⊗≫
          (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
          𝟙 (assoc X Y Z) := by
          rw [ex1]
      _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
          braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
          (braid (X ⊗ Y) Z ≫ braid Z (X ⊗ Y)) ◁ (assoc X Y Z ◁ (assocCounit X Y Z).inv ≫ (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).inv ≫ (assocUnit X Y Z).inv ▷ assoc X Y Z) ⊗≫
          (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
          𝟙 (assoc X Y Z) := by
          bicategory
      _ = _ := by
          rw [tri1]; bicategory
  · symm
    calc _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          (assocUnit X Y Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          assoc X Y Z ◁ ((hexS X Y Z).hom ▷ hexRTgt Z X Y ≫ (syllepsisHexSStrands X Y Z).hom) ⊗≫
          𝟙 (assoc X Y Z) := by
          simp only [hexSVarFirst, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          (assocUnit X Y Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          assoc X Y Z ◁ (hexSSrc X Y Z ◁ (hexR Z X Y).inv ≫ (syllepsisHexSBundle X Y Z).hom) ⊗≫
          𝟙 (assoc X Y Z) := by
          rw [hE1]
      _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          ((assocUnit X Y Z).hom ▷ (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ≫
        (assoc X Y Z ≫ assocInv X Y Z) ◁ (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
        𝟙 (assoc X Y Z))) ⊗≫
          assoc X Y Z ◁ (assocCounit X Y Z).hom ⊗≫
          𝟙 (assoc X Y Z) := by
          simp only [syllepsisHexSBundle, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
          bicategory
      _ = 𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
          (𝟙 ((X ⊗ Y) ⊗ Z) ◁ (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
        𝟙 (assoc X Y Z)) ≫
        (assocUnit X Y Z).hom ▷ assoc X Y Z) ⊗≫
          assoc X Y Z ◁ (assocCounit X Y Z).hom ⊗≫
          𝟙 (assoc X Y Z) := by
          rw [← ex2]
      _ = (𝟙 (braid (X ⊗ Y) Z ≫ assocInv Z X Y ≫ hexRTgt Z X Y) ⊗≫
        (braid (X ⊗ Y) Z ≫ assocInv Z X Y) ◁ (hexR Z X Y).inv ⊗≫
        braid (X ⊗ Y) Z ◁ ((assocCounit Z X Y).hom ▷ (braid Z (X ⊗ Y) ≫ assoc X Y Z)) ⊗≫
        (syllepsis (X ⊗ Y) Z).hom ▷ assoc X Y Z ⊗≫
        𝟙 (assoc X Y Z)) ⊗≫
          ((assocUnit X Y Z).hom ▷ assoc X Y Z ≫ (α_ (assoc X Y Z) (assocInv X Y Z) (assoc X Y Z)).hom ≫ assoc X Y Z ◁ (assocCounit X Y Z).hom) ⊗≫
          𝟙 (assoc X Y Z) := by
          bicategory
      _ = _ := by
          rw [tri2]; bicategory

end BraidedMonoidalBicategory

end Cattrace
