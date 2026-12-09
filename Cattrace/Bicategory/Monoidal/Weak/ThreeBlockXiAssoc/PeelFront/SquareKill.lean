import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.HalfSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.KillFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.KillCore
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# Junction PEEL-FRONT of brick TΞ, part `SquareKill`: the square of the step (x5), the nested counit

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront` (DAG node `lem_three_block_xi_peel_front`; statement by G2 hand tx, 2026-12-02, after G2 hand pb's
PEEL-BACK; the letter-level words, vertex isomorphisms and letter cells are those of `…PeelFront.Cells`).
Closing input: `whiskerLeftEquivCounit_nested_eq D X (syllepsis Y Z)` (landed, `…CyclicShiftSyllepsisMate.Region6fT20f`): ONE layer (in
PEEL-BACK there are three, `…PeelBack.KillLayers`). No pass of `ν`, no axiom of the syllepsis: `ν` enters as a 2-cell only.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (x5) of the junction PEEL-FRONT.** `(D ⊗ X) ⊗ ν_{Y,Z}` followed by the letter-level opening of `Ρ_{D⊗X,Y,Z}` is the letter-level opening of
`xiHalf₂Word₃ (D ⊗ X) Y Z` followed by `D ⊗ (X ⊗ ν_{Y,Z})`.

Proof (in words; the statement is the agent's). The cells `R_1(Y⊗Z,D,X)`, `π•⁻¹_{Y,Z,D,X}`, `D ⊗ η_{a,(Y,Z,X)}`, `π•⁻¹_{D,X,Y,Z}` are the same on both
sides (the cells of `xiFrontTgtOpen` are those of `xiFrontVert₃` without the two naturality cells of `a•`) and act on letters that the counits do not
touch (`whisker_exchange`). On the trimmed window `a•_{D,X,Y⊗Z} ⊙ ((D⊗X) ⊗ b_{Y,Z}) ⊙ ((D⊗X) ⊗ b_{Z,Y})` the claim is: closing by `(D ⊗ X) ⊗ ν_{Y,Z}`
equals carrying `b_{Y,Z}`, then `b_{Z,Y}`, through `a•_{D,X,−}` (the naturality of `a•` at `(U_D,U_X,−)` with the unit constraint `tensorIdLeft`,
twice) and closing by `D ⊗ (X ⊗ ν_{Y,Z})`: the nested counit form `whiskerLeftEquivCounit_nested_eq D X (syllepsis Y Z)` — the 2-naturality of `a•` at
the 2-cell `ν_{Y,Z}` and the tensorators. -/
theorem xiFront_square_kill (X Y Z D : B) :
    xiHalf₂Kill (D ⊗ X) Y Z ≪≫ xiFrontTgtOpen X Y Z D = xiFrontVert₃ X Y Z D ≪≫ xiFrontLetKill X Y Z D := by
  -- the core: ONE layer, the landed `xiBack_kill_layer_assocInv` at the letters `(D, X)` (`whiskerLeftEquivCounit_nested_eq D X ν`)
  have core := xiPeel_kill_core_front (xiBack_kill_layer_assocInv D Y Z X)
  have key := xiPeel_kill_frame_front
    (a₁ := assocInv Y Z (D ⊗ X) ≫ braid (Y ⊗ Z) (D ⊗ X)) (t := assocInv (D ⊗ X) Y Z)
    (P' := (𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫
      (𝟙 D ⊗ₘ braid (Y ⊗ Z) X))
    (j' := assocInv D X (Y ⊗ Z))
    (P'' := (𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫
      (𝟙 D ⊗ₘ assoc Y Z X) ≫ (𝟙 D ⊗ₘ assocInv Y Z X) ≫ (𝟙 D ⊗ₘ braid (Y ⊗ Z) X))
    (Gt := (𝟙 D ⊗ₘ assocInv X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv Y Z (D ⊗ X)) (hexRVar₁ (Y ⊗ Z) D X) ≪⊗≫
      whiskerRightIso (pentRev Y Z D X).symm
        ((braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫ (𝟙 D ⊗ₘ braid (Y ⊗ Z) X) ≫ assocInv D X (Y ⊗ Z)) ≪⊗≫ Iso.refl _)
    (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫
        assoc D (Y ⊗ Z) X)
      (whiskerRightIso (whiskerLeftEquivUnit D (assocUnit Y Z X)) (𝟙 D ⊗ₘ braid (Y ⊗ Z) X)) ≪⊗≫ Iso.refl _)
    (whiskerLeftEquivCounit (D ⊗ X) (syllepsis Y Z))
    (whiskerLeftIso (assocInv D X (Y ⊗ Z)) (tensorIdLeft D X (braid Y Z)).symm ≪≫ (assocInvNat (𝟙 D) (𝟙 X) (braid Y Z)).symm)
    (whiskerLeftIso (assocInv D X (Z ⊗ Y)) (tensorIdLeft D X (braid Z Y)).symm ≪≫ (assocInvNat (𝟙 D) (𝟙 X) (braid Z Y)).symm)
    (pentRev D X Y Z).symm
    (whiskerLeftEquivCounit D (whiskerLeftEquivCounit X (syllepsis Y Z)))
    core
  have key' := congrArg (fun t => (𝟙 (xiHalf₂Word₃ (D ⊗ X) Y Z) ⊗≫ t ⊗≫ 𝟙 (xiFrontWord₄ X Y Z D) :
      xiHalf₂Word₃ (D ⊗ X) Y Z ⟶ xiFrontWord₄ X Y Z D)) key
  ext
  refine Eq.trans ?_ (key'.trans ?_)
  · simp only [xiHalf₂Kill, xiFrontTgtOpen, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · simp only [xiFrontVert₃, xiFrontLetKill, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
