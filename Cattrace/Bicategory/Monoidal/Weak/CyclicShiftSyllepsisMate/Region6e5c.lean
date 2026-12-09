import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a

/-!
# Region 6e₅c: the slide of a strand across an R-hexagon-opened crossing (bricks N1/N2 at `hexR`)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's DESIGN57.md §7.4.4a, for step 6e₁₂). The `hexR`
twin of CS's Region6e5b, generic in `(u, x, y, z)`, by the same two proofs:
* `braidNat_id_hexRSrc u x y z`: the slide of `u` across `hexRSrc x y z = a_{x,y,z} ⊙ b_{x,y⊗z} ⊙ a_{y,z,x}` is the slide across
  `hexRTgt x y z = (b_{x,y} ⊗ z) ⊙ a_{y,x,z} ⊙ (y ⊗ b_{x,z})` conjugated by `tlWhisk u (hexR x y z)` and `trWhisk (hexR x y z) u`
  (`braidNat_id_conj_weak`, Region6e5a); the braiding's 0-cells are the source `(x ⊗ y) ⊗ z` and the target `y ⊗ (z ⊗ x)` of the hexagon's words;
* `braidNat_id_hexRTgt_expand u x y z`: the slide across `hexRTgt x y z` is the pasting of the three slides across `b_{x,y} ⊗ z`, `a_{y,x,z}`,
  `y ⊗ b_{x,z}` between the tensorators (`braidNat_id_comp_weak` twice); the first and third are then `braidNat_tensor_snd_right/left`
  (BraidingNaturalityTensorFactor), which expose the single-strand slides `braidNat (𝟙 u) (braid x y)`, `braidNat (𝟙 u) (braid x z)`.
Instance for 6e₁₂: `(u, x, y, z) = (R, R', S', S)` — the Θ side's slide R6 across the letter `b_{R',V}` (Region6eT12).
Mirror: generic (BB's mirror uses the second-slot twins).
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The slide of `u` across the R-hexagon's source word `a_{x,y,z} ⊙ b_{x,y⊗z} ⊙ a_{y,z,x}` is the slide across its target word
`(b_{x,y} ⊗ z) ⊙ a_{y,x,z} ⊙ (y ⊗ b_{x,z})` conjugated by `u ⊗ R_{x,y,z}` and `R_{x,y,z} ⊗ u` (N1 at `hexR`). -/
theorem braidNat_id_hexRSrc (u x y z : B) :
    braidNat (𝟙 u) (hexRSrc x y z) =
      whiskerRightIso (tlWhisk u (hexR x y z)) (braid u (y ⊗ (z ⊗ x))) ≪≫ braidNat (𝟙 u) (hexRTgt x y z) ≪≫
        whiskerLeftIso (braid u ((x ⊗ y) ⊗ z)) (trWhisk (hexR x y z) u).symm := by
  rw [braidNat_id_conj_weak u (hexR x y z)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The slide of `u` across the R-hexagon's target word, letter by letter (N2 twice): the slides across `b_{x,y} ⊗ z`, `a_{y,x,z}`,
`y ⊗ b_{x,z}` pasted between the tensorators. -/
theorem braidNat_id_hexRTgt_expand (u x y z : B) :
    braidNat (𝟙 u) (hexRTgt x y z) =
      whiskerRightIso (tensorLeftComp u (braid x y ⊗ₘ 𝟙 z) (assoc y x z ≫ (𝟙 y ⊗ₘ braid x z))).symm (braid u (y ⊗ (z ⊗ x))) ≪≫
        squarePaste (braidNat (𝟙 u) (braid x y ⊗ₘ 𝟙 z))
          (whiskerRightIso (tensorLeftComp u (assoc y x z) (𝟙 y ⊗ₘ braid x z)).symm (braid u (y ⊗ (z ⊗ x))) ≪≫
            squarePaste (braidNat (𝟙 u) (assoc y x z)) (braidNat (𝟙 u) (𝟙 y ⊗ₘ braid x z)) ≪≫
            whiskerLeftIso (braid u ((y ⊗ x) ⊗ z)) (tensorRightComp (assoc y x z) (𝟙 y ⊗ₘ braid x z) u)) ≪≫
        whiskerLeftIso (braid u ((x ⊗ y) ⊗ z)) (tensorRightComp (braid x y ⊗ₘ 𝟙 z) (assoc y x z ≫ (𝟙 y ⊗ₘ braid x z)) u) := by
  show braidNat (𝟙 u) ((braid x y ⊗ₘ 𝟙 z) ≫ assoc y x z ≫ (𝟙 y ⊗ₘ braid x z)) = _
  rw [braidNat_id_comp_weak, braidNat_id_comp_weak]

end BraidedMonoidalBicategory
end Cattrace
