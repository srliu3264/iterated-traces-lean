import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.HalfSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.PassFrame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.PassCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.PassCells
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic

/-!
# Junction PEEL-FRONT of brick TΞ, part `SquarePass`: the square of the step (x4), the modification axiom of `R_1`

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront` (DAG node `lem_three_block_xi_peel_front`; statement by G2 hand tx, 2026-12-02, after G2 hand pb's
PEEL-BACK; the letter-level words, vertex isomorphisms and letter cells are those of `…PeelFront.Cells`).
Closing input: `hexRVar₁_isModif (braid Y Z) (𝟙 D) (𝟙 X)` (`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`), one instance; in
solved form G1's `braidNat_block_passes_fst_eq_strands (braid Y Z) D X` (`…CyclicShiftSyllepsisMate.BrickSlideBlockFst`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (x4) of the junction PEEL-FRONT.** `b_{(b_{Y,Z},U_{D⊗X})}` followed by the letter-level opening of `xiHalf₂Word₃ (D ⊗ X) Y Z` is the
letter-level opening of `xiHalf₂Word₂ (D ⊗ X) Y Z` followed by `D ⊗ b_{(b_{Y,Z},U_X)}`.

Proof (in words). Source: Stay, `ccb.tex`, the modification axiom of `R` l. 1142-1160, in the landed form `hexRVar₁_isModif f g h` at `f = b_{Y,Z}`,
`g = U_D`, `h = U_X`: `(f ⊗ (g ⊗ h)) ◁ R_1(Z⊗Y,D,X)` followed by the composite square `compNat (assocInvNat f g h) (compNat (whiskerNatRight (braidNat
f g) h) (compNat (assocNat g f h) (compNat (whiskerNatLeft g (braidNat f h)) (assocInvNat g h f))))` equals `braidNat f (g ⊗ h)` followed by
`R_1(Y⊗Z,D,X) ▷ ((g ⊗ h) ⊗ f)`. (1) The unit constraint `U_D ⊗ U_X ≅ U_{D⊗X}`: `braidNat f (𝟙 (D ⊗ X))` is `braidNat f (𝟙 D ⊗ₘ 𝟙 X)` conjugated by
`tensorIdRight`/`tensorIdLeft` (`braidNat_natural` at `tensor.mapId (D, X)`); these are the unit constraints inside the naturality cells of `a•` in
`xiFrontVert₂` (in front) and in `xiFrontVert₃` (behind). (2) The five squares of the composite are, in this order: the naturality of `a•` at
`(b_{Y,Z},U_D,U_X)`, the pass `b_{(b_{Y,Z},U_D)} ⊗ X` (`whiskerNatRight (braidNat f (𝟙 D)) (𝟙 X)` between tensorators, `whiskerNatRight_id_hom`) and
the naturality of `a` at `(U_D,b_{Y,Z},U_X)` — three cells of `xiFrontVert₂` —, then `xiFrontLetPass` (`whiskerNatLeft (𝟙 D) (braidNat f (𝟙 X))`,
literally), and the naturality of `a•` at `(U_D,U_X,b_{Y,Z})` — a cell of `xiFrontVert₃`, inverted. (3) The remaining cells (`π•⁻¹_{Y,Z,D,X}`, `D ⊗
η_{a,(Y,Z,X)}`, the naturality of `a•` at `(U_D,U_X,b_{Z,Y})`, `π•⁻¹_{D,X,Y,Z}`) are the same on both sides and act on other letters
(`whisker_exchange`). -/
theorem xiFront_square_pass (X Y Z D : B) :
    xiHalf₂Pass (D ⊗ X) Y Z ≪≫ xiFrontVert₃ X Y Z D = xiFrontVert₂ X Y Z D ≪≫ xiFrontLetPass X Y Z D := by
  have key := xiPeel_pass_frame_front
    (A := assocInv Y Z (D ⊗ X)) (t₁ := 𝟙 (D ⊗ X) ⊗ₘ braid Z Y) (t₂ := assocInv (D ⊗ X) Y Z)
    (pre₀ := (𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X))
    (e := 𝟙 D ⊗ₘ assoc Y Z X) (e' := 𝟙 D ⊗ₘ assocInv Y Z X)
    (k₂ := 𝟙 D ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) (j₂ := assocInv D X (Y ⊗ Z))
    (Gt := (𝟙 D ⊗ₘ assocInv X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))
    (braidNat (braid Y Z) (𝟙 (D ⊗ X))) (hexRVar₁ (Z ⊗ Y) D X) (hexRVar₁ (Y ⊗ Z) D X)
    (xiBackFrontNat D Y Z X)
    (tensorRightComp (braid Y Z ⊗ₘ 𝟙 D) (braid (Z ⊗ Y) D) X ≪≫ tensorRightIso₁₁ (braidNat (braid Y Z) (𝟙 D)) X ≪≫
      (tensorRightComp (braid (Y ⊗ Z) D) (𝟙 D ⊗ₘ braid Y Z) X).symm)
    (assocNat (𝟙 D) (braid Y Z) (𝟙 X))
    (pentRev Y Z D X).symm
    (whiskerLeftEquivUnit D (assocUnit Y Z X))
    (whiskerLeftIso (assocInv D X (Y ⊗ Z)) (tensorIdLeft D X (braid Y Z)).symm ≪≫ (assocInvNat (𝟙 D) (𝟙 X) (braid Y Z)).symm)
    (whiskerLeftIso (assocInv D X (Z ⊗ Y)) (tensorIdLeft D X (braid Z Y)).symm ≪≫ (assocInvNat (𝟙 D) (𝟙 X) (braid Z Y)).symm)
    (pentRev D X Y Z).symm
    (whiskerNatLeft (𝟙 D) (braidNat (braid Y Z) (𝟙 X)))
    (xiFront_pass_core X Y Z D)
  have key' := congrArg (fun t => (𝟙 (xiHalf₂Word₂ (D ⊗ X) Y Z) ⊗≫ t ⊗≫ 𝟙 (xiFrontWord₃ X Y Z D) :
      xiHalf₂Word₂ (D ⊗ X) Y Z ⟶ xiFrontWord₃ X Y Z D)) key
  ext
  refine Eq.trans ?_ (key'.trans ?_)
  · simp only [xiHalf₂Pass, xiFrontVert₃, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · simp only [xiFrontVert₂, xiFrontLetPass, xiBackFrontNat, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
