import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.SquareHexL
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.SquareHexR

/-!
# Junction PEEL-BACK of brick TΞ, part `SquareHex`: the square of the step (x3), Stay's (2,2)

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
Closing input: `blockBraiding_openLeft_eq_openRight Z Y X D` (the landed opened (2,2) shuffle form), a citation in `…PeelBack.HexCore`; here the core, the abstract frame `xiPeel_hex_frame` and the two framing steps are put together.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (x3) of the junction PEEL-BACK.** `S⁻¹_{Z,Y,X⊗D}` followed by the letter-level opening of `xiHalf₂Word₁ (X ⊗ D) Y Z` is the letter-level opening of `xiMid (X ⊗ D) Y Z` followed by `(S_{Z,Y,X} ⊗ D)⁻¹`.

Proof. Source: Stay, `ccb.tex`, the axiom (2,2) l. 1508-1792, cited once, as `blockBraiding_openLeft_eq_openRight Z Y X D`, in `xiBackHexOpenL_eq` (`…PeelBack.HexCore`): on the framed hexagon target the cell of tx's segment A is `S⁻¹_{Z,Y,X⊗D}` in the frame, the opening `xiBackHexOpenR` by `R_{Z⊗Y,X,D}` and `π₃`, and `S_{Z,Y,X} ⊗ D`. This is the hypothesis of the abstract frame `xiPeel_hex_frame` (`…PeelBack.HexFrame`: the two inserted pairs, the cells of segment B in front and of segment C behind act on other letters; four interchanges). The two sides of the square are the two routes of the frame at the blocks of the junction's words (`xiBack_square_hex_left`, `xiBack_square_hex_right`: one framing coherence step each). No frame comparison: every cell on the hexagon is a cell of the brick. -/
theorem xiBack_square_hex (X Y Z D : B) :
    xiHalf₂Hex (X ⊗ D) Y Z ≪≫ xiBackVert₁ X Y Z D = xiBackVert₀ X Y Z D ≪≫ xiBackLetHex X Y Z D := by
  have hc : (xiBackHexOpenL X Y Z D).hom ≫ (xiBackHexOpenS X Y Z D).inv =
      (blockBraidFramedToHalfL Z Y X D).inv ≫ (xiBackHexOpenR X Y Z D).hom := by
    rw [xiBackHexOpenL_eq]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have key := xiPeel_hex_frame
      (P := assocInv Y Z (X ⊗ D) ≫ (braid Y Z ⊗ₘ 𝟙 (X ⊗ D)) ≫ assoc Z Y (X ⊗ D))
      (x := (𝟙 Z ⊗ₘ assocInv Y X D) ≫ assocInv Z (Y ⊗ X) D)
      (Hs := hexSTgt Z Y (X ⊗ D))
      (Ht := hexSSrc Z Y (X ⊗ D))
      (y := (assoc X D Z ⊗ₘ 𝟙 Y) ≫ assoc X (D ⊗ Z) Y)
      (Q := assoc (X ⊗ D) Z Y ≫ (𝟙 (X ⊗ D) ⊗ₘ braid Z Y) ≫ assocInv (X ⊗ D) Y Z)
      (T := ((𝟙 Z ⊗ₘ braid Y X) ⊗ₘ 𝟙 D) ≫ (assocInv Z X Y ⊗ₘ 𝟙 D) ≫ ((braid Z X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 D))
      (g := assoc (X ⊗ Z) Y D ≫ assoc X Z (Y ⊗ D) ≫ (𝟙 X ⊗ₘ assocInv Z Y D) ≫ (𝟙 X ⊗ₘ braid (Z ⊗ Y) D) ≫ (𝟙 X ⊗ₘ assocInv D Z Y))
      (x' := assoc Z (Y ⊗ X) D ≫ (𝟙 Z ⊗ₘ assoc Y X D))
      (y' := assocInv X (D ⊗ Z) Y ≫ (assocInv X D Z ⊗ₘ 𝟙 Y))
      (T' := (assocInv Z Y X ⊗ₘ 𝟙 D) ≫ (braid (Z ⊗ Y) X ⊗ₘ 𝟙 D) ≫ (assocInv X Z Y ⊗ₘ 𝟙 D))
      (F' := (𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ ((braid Y Z ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 D) ≫ (assoc Z Y X ⊗ₘ 𝟙 D))
      (G' := (assoc X Z Y ⊗ₘ 𝟙 D) ≫ ((𝟙 X ⊗ₘ braid Z Y) ⊗ₘ 𝟙 D) ≫ (assocInv X Y Z ⊗ₘ 𝟙 D) ≫ (assoc X Y Z ⊗ₘ 𝟙 D) ≫ assoc X (Y ⊗ Z) D ≫
          (𝟙 X ⊗ₘ braid (Y ⊗ Z) D) ≫ assocInv X D (Y ⊗ Z) ≫ assocInv (X ⊗ D) Y Z)
      (hexS Z Y (X ⊗ D)).inv (𝟙 _ ⊗≫ (xiBackUnitsFront X Y Z D).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (xiBackUnitsBack X Y Z D).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (xiBackHexOpenL X Y Z D).hom ⊗≫ 𝟙 _)
      (𝟙 _ ⊗≫ (xiBackHexOpenR X Y Z D).hom ⊗≫ 𝟙 _) (tensorRightIso₃₃ (hexS Z Y X) D).inv
      (𝟙 _ ⊗≫ (xiBackFront X Y Z D).hom ⊗≫ 𝟙 _) (𝟙 _ ⊗≫ (xiBackBack X Y Z D).hom ⊗≫ 𝟙 _)
      (by
        calc _ = 𝟙 _ ⊗≫ ((xiBackHexOpenL X Y Z D).hom ≫ (xiBackHexOpenS X Y Z D).inv) ⊗≫ 𝟙 _ := by
              simp only [xiBackHexOpenS, Iso.trans_inv, Iso.refl_inv, whiskerRightIso_inv, bicategoricalIsoComp]
              bicategory
          _ = 𝟙 _ ⊗≫ ((blockBraidFramedToHalfL Z Y X D).inv ≫ (xiBackHexOpenR X Y Z D).hom) ⊗≫ 𝟙 _ := by rw [hc]
          _ = _ := by
              simp only [blockBraidFramedToHalfL, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, bicategoricalIsoComp]
              bicategory)
  ext
  rw [xiBack_square_hex_left, xiBack_square_hex_right, key]

end BraidedMonoidalBicategory

end Cattrace
