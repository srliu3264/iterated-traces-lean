import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn.Core

/-!
# The associativity of `Ξ` on a full turn (the three-letter core of brick TΞ)

DAG node `lem_three_block_xi_full_turn` (region E3 of `lem_three_block_xi_associativity`, brick TΞ of the residue (Σ) of
`lem_three_block_cyclic_shift_compat_weak`; G2 hand tx, 2026-12-02; region split `lean/.sandbox/G2/txi_tx/REGIONS.md`). Source: Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, the two sylleptic axioms (l. 1942-2087), the modification axiom of the
syllepsis and the Breen polytope (l. 1793-1940); the statement is the agent's.

On the cyclic word of THREE blocks `A B C` (no remainder) the rotation by `A` followed by the rotation by `B ⊗ C` is a full turn,
`b_{A,B⊗C} ⊙ b_{B⊗C,A}`, and so is the rotation by `A ⊗ B` followed by the rotation by `C`, `b_{A⊗B,C} ⊙ b_{C,A⊗B}`. There are two
2-cells from the first to the second (framed by `a•_{A,B,C}`, `a_{A,B,C}`):

* `xiTurnTop`: close the first full turn by the syllepsis `ν_{A,B⊗C}`, open the second by `ν_{A⊗B,C}⁻¹`;
* `xiTurnBot`: split the second rotation by `Ξ⁻¹_{A,B,C} : ρ_{B⊗C} ⇒ ρ_B ; ρ_C`, then merge the first two by
  `Ξ_{C,A,B} : ρ_A ; ρ_B ⇒ ρ_{A⊗B}`.

`threeBlockXi_fullTurn_assoc : xiTurnTop = xiTurnBot` is the associativity square `threeBlockXi_assoc` with the remainder block `D`
removed (at `D = I` the cells `Ξ_{D,A,B⊗C}`, `Ξ_{D,A⊗B,C}` are the two syllepses); the four-letter brick is its image under "the block
`D` passes" (regions SqT, SqB of the split: `ThreeBlockXiAssoc.Frame`, `ThreeBlockXiAssoc.BotSquare`). Proved by G3's hand RC in seven part
modules `ThreeBlockXiAssoc/FullTurn/{Modif, SFrames, NuRVar, XiPair, NuSForm, BreenRoute, Core}`.
Twist count (degree model, `ν_{X,Y} = ⟨X,Y⟩` bilinear, every other cell `0`):
top `⟨A,B+C⟩ − ⟨A+B,C⟩`, bottom `−⟨B,C⟩ + ⟨A,B⟩`: equal for every bilinear form, so the symmetry axiom is not used; the binder is the
sylleptic class.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (A B₁ C : B)

/-- The full turn `ρ_A ; ρ_{B⊗C} = b_{A,B⊗C} ⊙ b_{B⊗C,A}` of the word `A (B C)`. -/
abbrev xiTurnSrc : A ⊗ (B₁ ⊗ C) ⟶ A ⊗ (B₁ ⊗ C) :=
  braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A

/-- The full turn `ρ_{A⊗B} ; ρ_C = b_{A⊗B,C} ⊙ b_{C,A⊗B}` of the word `(A B) C`, framed by `a•_{A,B,C}` and `a_{A,B,C}`. -/
abbrev xiTurnTgt : A ⊗ (B₁ ⊗ C) ⟶ A ⊗ (B₁ ⊗ C) :=
  assocInv A B₁ C ≫ braid (A ⊗ B₁) C ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C

/-- The upper route: `ν_{A,B⊗C}`, the counit of `a` inserting `a•_{A,B,C} ⊙ a_{A,B,C}`, `ν_{A⊗B,C}⁻¹`. -/
def xiTurnTop : xiTurnSrc A B₁ C ≅ xiTurnTgt A B₁ C :=
  Iso.refl _ ≪⊗≫
    syllepsis A (B₁ ⊗ C) ≪⊗≫
    (assocCounit A B₁ C).symm ≪⊗≫
    whiskerLeftIso (assocInv A B₁ C) (whiskerRightIso (syllepsis (A ⊗ B₁) C).symm (assoc A B₁ C)) ≪⊗≫
    Iso.refl _

/-- The lower route: the unit of `a` at `(B,C,A)` and the counit of `a` at `(A,B,C)` framing `b_{B⊗C,A}` as the target of `Ξ_{A,B,C}`;
`Ξ⁻¹_{A,B,C}`; `Ξ_{C,A,B}` on `b_{A,B⊗C} ⊙ a_{B,C,A} ⊙ b_{B,C⊗A}`; the counit of `a` at `(C,A,B)`. -/
def xiTurnBot : xiTurnSrc A B₁ C ≅ xiTurnTgt A B₁ C :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (braid A (B₁ ⊗ C)) (whiskerRightIso (assocUnit B₁ C A) (braid (B₁ ⊗ C) A)) ≪⊗≫
    whiskerLeftIso (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A ≫ braid (B₁ ⊗ C) A)
      (assocCounit A B₁ C).symm ≪⊗≫
    whiskerLeftIso (braid A (B₁ ⊗ C) ≫ assoc B₁ C A)
      (whiskerRightIso (threeBlockXiIso A B₁ C).symm (assoc A B₁ C)) ≪⊗≫
    whiskerRightIso (threeBlockXiIso C A B₁) (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ≪⊗≫
    whiskerLeftIso (assocInv A B₁ C ≫ braid (A ⊗ B₁) C)
      (whiskerRightIso (assocCounit C A B₁) (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ≪⊗≫
    Iso.refl _

end Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **Region E3 of brick TΞ** (DAG node `lem_three_block_xi_full_turn`): on a full turn of three blocks the two routes
`xiTurnTop`, `xiTurnBot` agree.

Proof (in words; the route as proved, parts in `ThreeBlockXiAssoc/FullTurn/`; each axiom ONCE; `U_X` the identity 1-cell of `X`).
The invertible cells `ν_{A⊗B,C}`, `ε_{a,(A,B,C)}` that end `xiTurnTop` are moved to the other side. The upper route then is
`ν_{A,B⊗C}` (two inverse pairs), and the claim is `fullTurn_core A B C`: the chain of `xiTurnBot ; ν_{A⊗B,C} ; ε_{a,(A,B,C)}` is
`ν_{A,B⊗C}`. With `Ξ_{X,Y,Z} = R_1(Y,Z,X) ; ε_{a,(Z,X,Y)} ; R_1(Z,X,Y) ; S⁻¹ ; b_{(b_{Y,Z},U_X)} ; X ⊗ ν_{Y,Z}` unfolded (`threeBlockXiIso`) that
chain is c1 `η_{a,(B,C,A)}`, c2 `ε⁻¹_{a,(A,B,C)}`, c3 `(A ⊗ ν_{B,C})⁻¹`, c4 `b_{(b_{B,C},U_A)}⁻¹`, s1 the `S`-hexagon of `Ξ⁻¹_{A,B,C}` (letters
`(C,B,A)`), c8 `R_1(C,A,B)⁻¹`, c9 `ε⁻¹_{a,(C,A,B)}`, c10 `R_1(B,C,A)⁻¹`, c11 `R_1(A,B,C)`, c12 `ε_{a,(B,C,A)}`, c13 `R_1(B,C,A)`, s2 the
`S`-hexagon of `Ξ_{C,A,B}` inverted (letters `(B,A,C)`), c17 `b_{(b_{A,B},U_C)}`, c18 `C ⊗ ν_{A,B}`, c19 `ε_{a,(C,A,B)}`, c20 `ν_{A⊗B,C}`,
c21 `ε_{a,(A,B,C)}`.
(1) (`fullTurn_xiPair`) The pair c10 ; c13, `R_1(B,C,A)⁻¹ ; R_1(B,C,A)`, cancels after one interchange with c11, c12; c1, c11, c12 is the
right zigzag of `a_{B,C,A}` (`assocUnit_assocCounit_right`).
(2) (`fullTurn_nuS_split`) c2, c8, c9 are `a•_{C,A,B} ◁ R⁻¹_{C,A,B}` by the right zigzag of `a• ⊣ a` at `(A,B,C)`
(`assocCounit_inv_assocUnit_inv_right`). By the sylleptic axiom in its `S`-form, `syllepsis_hexS_counit_form A B C`
(`Weak.SyllepsisCounitForms`), the tail c19, c20, c21 is `S_{A,B|C}`, `ν_{A,C} ⊗ B`, `ε_{a,(A,C,B)}`, `A ⊗ ν_{B,C}`; the `R_{C,A,B}` of the form
cancels the `R⁻¹_{C,A,B}`.
(3) (`fullTurn_hexSVar₁_pair`, `syllepsis_hexR_counit_form_var₁`, `fullTurn_breenRoute`) s1 ; s2 are `S'_1(B,A,C)⁻¹ ; S''_1(C,B,A)` (right
zigzag of `a_{C,B,A}`; the two `S`-hexagons do not cancel as a pair). By the sylleptic axiom in its `R`-form, `syllepsis_hexR_counit_form A C B`
stated on the variations (with the right zigzags of `a_{C,A,B}`, `a_{A,C,B}`), the cells `S''_1(C,B,A)`, `C ⊗ ν_{A,B}`, `S_{A,B|C}`,
`ν_{A,C} ⊗ B`, `ε_{a,(A,C,B)}` are `S''_1(A,B,C)`, `R_1(A,C,B)⁻¹`, `ν_{A,C⊗B}`. Then `R_1(A,B,C)`, `S'_1(B,A,C)⁻¹`, `b_{(b_{A,B},U_C)}`,
`S''_1(A,B,C)`, `R_1(A,C,B)⁻¹` is `b_{(U_A,b_{B,C})}⁻¹`: Breen's axiom, through the landed `braidNat_snd_eq_viaBreen A B C`
(`Weak.SyllepsisYangBaxterMirror`), not through the field `breen`.
(4) (`fullTurn_syllepsis_modif`) `(A ⊗ ν_{B,C})⁻¹`, `b_{(b_{B,C},U_A)}⁻¹`, `b_{(U_A,b_{B,C})}⁻¹`, `ν_{A,C⊗B}`, `A ⊗ ν_{B,C}` is `ν_{A,B⊗C}`: the
modification axiom of the syllepsis, the field `syllepsis_naturality (𝟙 A) (braid B C)` (`Weak.Sylleptic`).
The symmetry axiom is not used. Landed lemmas cited by the parts, none restated: `syllepsis_hexS_counit_form`, `syllepsis_hexR_counit_form`,
`braidNat_snd_eq_viaBreen`, `hexSVarLast_assocUnit_inv_eq_hexS` (`Weak.CyclicShiftSyllepsisMate.BrickKillYangBaxterR1`),
`assocUnit_assocCounit_right`, `assocCounit_inv_assocUnit_inv_right` (`Weak.ThreeBlockCells.AssocEquivTriangles`).
Edge checks: `B = I` or `C = I` is not a degenerate case of the statement (no unit cell occurs); in the quasistrict class both routes
are casts (probe `lean/.sandbox/G2/txi_tx/probe/Q2.lean`); twist count in the module docstring. -/
theorem threeBlockXi_fullTurn_assoc (A B₁ C : B) : xiTurnTop A B₁ C = xiTurnBot A B₁ C := by
  -- the invertible cells `ν_{A⊗B,C}`, `ε^a_{A,B,C}` that end `xiTurnTop` are moved to the other side; then both routes are `ν_{A,B⊗C}`:
  -- the upper one by two cancellations, the lower one by `fullTurn_core` (parts `XiPair`, `NuSForm`, `BreenRoute`, `Modif`)
  apply Iso.ext
  refine (Iso.cancel_iso_hom_right _ _
    (Iso.refl (xiTurnTgt A B₁ C) ≪⊗≫
      whiskerLeftIso (assocInv A B₁ C) (whiskerRightIso (syllepsis (A ⊗ B₁) C) (assoc A B₁ C)) ≪⊗≫
      assocCounit A B₁ C ≪⊗≫ Iso.refl (𝟙 (A ⊗ (B₁ ⊗ C))))).mp ?_
  calc _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ⊗≫
          (assocCounit A B₁ C).inv ⊗≫
          assocInv A B₁ C ◁ (((syllepsis (A ⊗ B₁) C).inv ≫ (syllepsis (A ⊗ B₁) C).hom) ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          simp only [xiTurnTop, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ⊗≫
          ((assocCounit A B₁ C).inv ≫ (assocCounit A B₁ C).hom) ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [Iso.inv_hom_id (syllepsis (A ⊗ B₁) C)]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          (syllepsis A (B₁ ⊗ C)).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) := by
          rw [Iso.inv_hom_id (assocCounit A B₁ C)]
          bicategory
    _ = 𝟙 (braid A (B₁ ⊗ C) ≫ braid (B₁ ⊗ C) A) ⊗≫
          braid A (B₁ ⊗ C) ◁ ((assocUnit B₁ C A).hom ▷ braid (B₁ ⊗ C) A) ⊗≫
          (braid A (B₁ ⊗ C) ≫ assoc B₁ C A ≫ assocInv B₁ C A ≫ braid (B₁ ⊗ C) A) ◁ (assocCounit A B₁ C).inv ⊗≫
          (braid A (B₁ ⊗ C) ≫ assoc B₁ C A) ◁ ((threeBlockXiIso A B₁ C).inv ▷ assoc A B₁ C) ⊗≫
          (threeBlockXiIso C A B₁).hom ▷ (assoc C A B₁ ≫ braid C (A ⊗ B₁) ≫ assoc A B₁ C) ⊗≫
          (assocInv A B₁ C ≫ braid (A ⊗ B₁) C) ◁ ((assocCounit C A B₁).hom ▷ (braid C (A ⊗ B₁) ≫ assoc A B₁ C)) ⊗≫
          assocInv A B₁ C ◁ ((syllepsis (A ⊗ B₁) C).hom ▷ assoc A B₁ C) ⊗≫
          (assocCounit A B₁ C).hom ⊗≫
          𝟙 (𝟙 (A ⊗ (B₁ ⊗ C))) :=
          (fullTurn_core A B₁ C).symm
    _ = _ := by
          simp only [xiTurnBot, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom]
          bicategory

end BraidedMonoidalBicategory

end Cattrace
