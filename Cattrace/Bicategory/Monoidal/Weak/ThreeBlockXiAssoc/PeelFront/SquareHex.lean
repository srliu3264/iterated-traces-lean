import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.HalfSteps
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.HexCore
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.SquareHexL
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront.SquareHexR

/-!
# Junction PEEL-FRONT of brick TΞ, part `SquareHex`: the square of the step (x3), Stay's (2,2)

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront` (DAG node `lem_three_block_xi_peel_front`; G2 hand tx, 2026-12-02; the method and the
shape of the parts are those of G2 hand pb's PEEL-BACK, `…ThreeBlockXiAssoc.PeelBack.*`). Closing input: `blockBraiding_openLeft_eq_openRight Z Y D X` (the landed opened (2,2) shuffle form),
as a citation through `xiFrontHexL_eq` (`…PeelFront.HexCore`): the vertex cells are the brick's own (`blockBraidHalfLToWordL`, `blockBraidDressing`
in `xiFrontVert₀`; `blockBraidFramedToHalfR` in `xiFrontVert₁`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (x3) of the junction PEEL-FRONT.** `S⁻¹_{Z,Y,D⊗X}` followed by the letter-level opening of `xiHalf₂Word₁ (D ⊗ X) Y Z` is the
letter-level opening of `xiMid (D ⊗ X) Y Z` followed by `(D ⊗ S_{Z,Y,X})⁻¹`.

Proof (in words). Source: Stay, `ccb.tex`, the axiom (2,2) l. 1508-1792, in the landed form `blockBraiding_openLeft_eq_openRight Z Y D X :
blockBraidOpenR ≪≫ blockBraidDressing = blockBraidOpenL`. (1) In `xiFrontVert₀` the cell on the framed hexagon target is `xiFrontHexL` (the cells
of the brick, then the merge `S⁻¹_{Z,Y,D} ⊗ X`); by `xiFrontHexL_eq` it is `S⁻¹_{Z,Y,D⊗X}` in the frame, the opening by `R_{Z⊗Y,D,X}` and `π₃(D,Z,Y,X)`
(the fifth and sixth cells of `xiFrontVert₁`), and `D ⊗ S_{Z,Y,X}`. (2) The four unit/counit insertions of segment A act on letters outside the
hexagon and commute with `S⁻¹_{Z,Y,D⊗X}`; `D ⊗ S_{Z,Y,X}` acts on the three letters under `D ⊗ −` that the segments B and C do not touch, so it
commutes with them and cancels `xiFrontLetHex = (D ⊗ S_{Z,Y,X})⁻¹`: the abstract frame `xiPeel_hex_frame_front` (four interchanges). (3) Two framing
coherence steps (`xiFront_square_hex_left`, `xiFront_square_hex_right`). No frame comparison: all cells are the brick's. -/
theorem xiFront_square_hex (X Y Z D : B) :
    xiHalf₂Hex (D ⊗ X) Y Z ≪≫ xiFrontVert₁ X Y Z D = xiFrontVert₀ X Y Z D ≪≫ xiFrontLetHex X Y Z D := by
  have hc : (xiFrontHexL X Y Z D).hom ≫ (xiFrontHexS X Y Z D).inv =
      (blockBraidFramedToHalfL Z Y D X).inv ≫ (xiFrontHexR X Y Z D).hom := by
    rw [xiFrontHexL_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have key := xiPeel_hex_frame_front
      (P := assocInv Y Z (D ⊗ X) ≫ (braid Y Z ⊗ₘ 𝟙 (D ⊗ X)) ≫ assoc Z Y (D ⊗ X))
      (x := (𝟙 Z ⊗ₘ assocInv Y D X) ≫ assocInv Z (Y ⊗ D) X)
      (Hs := hexSTgt Z Y (D ⊗ X))
      (Ht := hexSSrc Z Y (D ⊗ X))
      (y := (assoc D X Z ⊗ₘ 𝟙 Y) ≫ assoc D (X ⊗ Z) Y)
      (Q := assoc (D ⊗ X) Z Y ≫ (𝟙 (D ⊗ X) ⊗ₘ braid Z Y) ≫ assocInv (D ⊗ X) Y Z)
      (g := (assocInv Z Y D ⊗ₘ 𝟙 X) ≫ (braid (Z ⊗ Y) D ⊗ₘ 𝟙 X) ≫ (assocInv D Z Y ⊗ₘ 𝟙 X) ≫ assoc (D ⊗ Z) Y X ≫ assoc D Z (Y ⊗ X))
      (T := (𝟙 D ⊗ₘ (𝟙 Z ⊗ₘ braid Y X)) ≫ (𝟙 D ⊗ₘ assocInv Z X Y) ≫ (𝟙 D ⊗ₘ (braid Z X ⊗ₘ 𝟙 Y)))
      (x' := assoc Z (Y ⊗ D) X ≫ (𝟙 Z ⊗ₘ assoc Y D X))
      (y' := assocInv D (X ⊗ Z) Y ≫ (assocInv D X Z ⊗ₘ 𝟙 Y))
      (T' := (𝟙 D ⊗ₘ assocInv Z Y X) ≫ (𝟙 D ⊗ₘ braid (Z ⊗ Y) X) ≫ (𝟙 D ⊗ₘ assocInv X Z Y))
      (F' := (𝟙 Y ⊗ₘ assocInv Z D X) ≫ assocInv Y (Z ⊗ D) X ≫ (assocInv Y Z D ⊗ₘ 𝟙 X) ≫ (braid (Y ⊗ Z) D ⊗ₘ 𝟙 X) ≫ assoc D (Y ⊗ Z) X ≫
          (𝟙 D ⊗ₘ assoc Y Z X) ≫ (𝟙 D ⊗ₘ assocInv Y Z X) ≫ (𝟙 D ⊗ₘ (braid Y Z ⊗ₘ 𝟙 X)) ≫ (𝟙 D ⊗ₘ assoc Z Y X))
      (G' := (𝟙 D ⊗ₘ assoc X Z Y) ≫ (𝟙 D ⊗ₘ (𝟙 X ⊗ₘ braid Z Y)) ≫ (𝟙 D ⊗ₘ assocInv X Y Z) ≫ assocInv D (X ⊗ Y) Z ≫ (assocInv D X Y ⊗ₘ 𝟙 Z))
      (hexS Z Y (D ⊗ X)).inv (𝟙 _ ⊗≫ (xiFrontUnitsFront X Y Z D).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (xiFrontUnitsBack X Y Z D).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (xiFrontHexL X Y Z D).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (xiFrontHexR X Y Z D).hom ⊗≫ 𝟙 _) (tensorLeftIso₃₃ D (hexS Z Y X)).inv
      (𝟙 _ ⊗≫ (xiFrontSegB X Y Z D).hom ⊗≫ 𝟙 _) (𝟙 _ ⊗≫ (xiFrontSegC X Y Z D).hom ⊗≫ 𝟙 _)
      (by
        calc _ = 𝟙 _ ⊗≫ ((xiFrontHexL X Y Z D).hom ≫ (xiFrontHexS X Y Z D).inv) ⊗≫ 𝟙 _ := by
              simp only [xiFrontHexS, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, bicategoricalIsoComp]
              bicategory
          _ = 𝟙 _ ⊗≫ ((blockBraidFramedToHalfL Z Y D X).inv ≫ (xiFrontHexR X Y Z D).hom) ⊗≫ 𝟙 _ := by rw [hc]
          _ = _ := by
              simp only [blockBraidFramedToHalfL, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp]
              bicategory)
  ext
  rw [xiFront_square_hex_left, xiFront_square_hex_right, key]

end BraidedMonoidalBicategory

end Cattrace
