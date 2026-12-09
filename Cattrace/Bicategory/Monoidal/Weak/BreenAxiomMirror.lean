import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.BrickBreenBridge

/-!
# The mirror of the Breen axiom

Kit brick of the upper swaps residue (Σ°) (instance `threeBlockSwapsResidueMirror_weak` of DAG node `lem_three_block_cyclic_shift_compat_weak`;
used by the mirror of brick G″ of `lem_cyclic_shift_braid_halves_xi_form`, part `RBreenRoute`). Source: Stay's Breen axiom
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1793-1940; the field `BraidedMonoidalBicategoryWeak.breen`,
`Cattrace.Bicategory.Monoidal.Weak.Braided` l. 454), read through the mirror dictionary of
`lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` §5 (tensor factors reversed, `a ↔ a•`, `b_{X,Y} ↔ b_{Y,X}`, `R ↔ S`).

The class `BraidedMonoidalBicategoryWeak` states the Breen axiom in one chirality only: the second-slot slide `b_{(U_X, b_{Y,Z})}` between the
openings `R_1` against the first-slot slide `b_{(b_{X,Y}, U_Z)}` between the openings `S'_1`, `S''_1`. Its token mirror — the first-slot slide
`b_{(b_{Z,Y}, U_X)}` between the openings `S_1` against the second-slot slide `b_{(U_Z, b_{Y,X})}` between the openings `R'_1`, `R''_1`
(`hexRVarFirst`, `hexRVarLast`) — is not a field; it is a THEOREM, `breen_mirror` below, with the statement of the field mirrored token by
token (the parameters `X Y Z` kept, the letters reversed inside, as for every mirror twin of the residues). A mirrored proof that cites the
field `breen X Y Z` cites `breen_mirror X Y Z`.

**Proof.** G1's landed `braidNat_fst_eq_viaBreenR Z Y X` (`Weak.CyclicShiftMirrorSyllepsisMate.BrickBreenBridge`, proved there from the field
`breen`) writes the first-slot cell as `(b_{Z,Y} ⊗ X) ◁ S_1(Y,Z,X)` ; `breenFramedIsoMirrorR Z Y X⁻¹` ; `S_1(Z,Y,X)⁻¹ ▷ (X ⊗ b_{Z,Y})`. Its inverse
is `S_1(Z,Y,X) ▷ …` ; `breenFramedIsoMirrorR Z Y X` ; `… ◁ S_1(Y,Z,X)⁻¹`. Substituted into the left side, the two pairs `S_1⁻¹ ; S_1` cancel
(`Iso.inv_hom_id`), and what is left is `breenFramedIsoMirrorR Z Y X` — by definition `R'_1(Z,X,Y)⁻¹`, the second-slot slide framed by the two `a`,
`R''_1(Z,Y,X)`: the right side. The glue is `bicategory`. Binder `[BraidedMonoidalBicategoryWeak B]`. Edge check: `X = Y = Z` is a non-trivial
instance over weak `B`, as for the field.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **The mirror of the Breen axiom**: the statement of the field `BraidedMonoidalBicategoryWeak.breen X Y Z` read through the mirror
dictionary (tensor factors reversed, `a ↔ a•`, `b_{X,Y} ↔ b_{Y,X}`, `R ↔ S`; parameters kept, letters reversed inside). Both sides are
2-cells from `a_{Z,Y,X} ⊙ (Z ⊗ b_{Y,X}) ⊙ a•_{Z,X,Y} ⊙ (b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b_{Z,Y})` to
`(b_{Z,Y} ⊗ X) ⊙ a_{Y,Z,X} ⊙ (Y ⊗ b_{Z,X}) ⊙ a•_{Y,X,Z} ⊙ (b_{Y,X} ⊗ Z) ⊙ a_{X,Y,Z}`. Left side: `S_1(Z,Y,X)⁻¹` (`hexSVar₁`), the naturality of `b`
at `(b_{Z,Y}, U_X)` (inverse direction), `S_1(Y,Z,X)`. Right side: `R'_1(Z,X,Y)⁻¹` (`hexRVarFirst`), the naturality of `b` at `(U_Z, b_{Y,X})`,
`R''_1(Z,Y,X)` (`hexRVarLast`). From G1's `braidNat_fst_eq_viaBreenR Z Y X` with two cancellations; the proof is in the module docstring. -/
theorem breen_mirror (X Y Z : B) :
    𝟙 (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y)) ⊗≫
      (hexSVar₁ Z Y X).inv ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫
      (braidNat (braid Z Y) (𝟙 X)).inv ⊗≫
      (braid Z Y ⊗ₘ 𝟙 X) ◁ (hexSVar₁ Y Z X).hom ⊗≫
      𝟙 ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) =
    𝟙 (assoc Z Y X ≫ (𝟙 Z ⊗ₘ braid Y X) ≫ assocInv Z X Y ≫ (braid Z X ⊗ₘ 𝟙 Y) ≫ assoc X Z Y ≫ (𝟙 X ⊗ₘ braid Z Y)) ⊗≫
      assoc Z Y X ◁ (𝟙 Z ⊗ₘ braid Y X) ◁ (hexRVarFirst Z X Y).inv ⊗≫
      assoc Z Y X ◁ ((braidNat (𝟙 Z) (braid Y X)).hom ▷ assoc X Y Z) ⊗≫
      (hexRVarLast Z Y X).hom ▷ ((braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) ⊗≫
      𝟙 ((braid Z Y ⊗ₘ 𝟙 X) ≫ assoc Y Z X ≫ (𝟙 Y ⊗ₘ braid Z X) ≫ assocInv Y X Z ≫ (braid Y X ⊗ₘ 𝟙 Z) ≫ assoc X Y Z) := by
  have hN : (braidNat (braid Z Y) (𝟙 X)).inv =
      𝟙 _ ⊗≫ (hexSVar₁ Z Y X).hom ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫ (breenFramedIsoMirrorR Z Y X).hom ⊗≫
        (braid Z Y ⊗ₘ 𝟙 X) ◁ (hexSVar₁ Y Z X).inv ⊗≫ 𝟙 _ := by
    rw [braidNat_fst_eq_viaBreenR Z Y X]
    simp only [braidNatFstViaBreenR, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    bicategory
  rw [hN]
  trans (𝟙 _ ⊗≫ ((hexSVar₁ Z Y X).inv ≫ (hexSVar₁ Z Y X).hom) ▷ (𝟙 X ⊗ₘ braid Z Y) ⊗≫ (breenFramedIsoMirrorR Z Y X).hom ⊗≫
      (braid Z Y ⊗ₘ 𝟙 X) ◁ ((hexSVar₁ Y Z X).inv ≫ (hexSVar₁ Y Z X).hom) ⊗≫ 𝟙 _)
  · bicategory
  rw [Iso.inv_hom_id, Iso.inv_hom_id]
  simp only [breenFramedIsoMirrorR, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
