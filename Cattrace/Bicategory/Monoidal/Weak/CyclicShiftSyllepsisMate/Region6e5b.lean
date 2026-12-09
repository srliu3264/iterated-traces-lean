import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a

/-!
# Region 6e₅b: the slide of a strand across a hexagon-opened block crossing (bricks N1/N2 at `hexS`)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₅). Generic in `(u, x, y, z)`:
* `braidNat_id_hexSSrc u x y z`: the slide of `u` across `hexSSrc y z x = a•_{y,z,x} ⊙ b_{y⊗z,x} ⊙ a•_{x,y,z}` is the slide across
  `hexSTgt y z x` conjugated by `tlWhisk u (hexS y z x)` and `trWhisk (hexS y z x) u` (`braidNat_id_conj_weak`, Region6e5a);
* `braidNat_id_hexSTgt_expand u x y z`: the slide across `hexSTgt y z x` is the pasting of the three slides across `y ⊗ b_{z,x}`, `a•_{y,x,z}`,
  `b_{y,x} ⊗ z` between the tensorators (`braidNat_id_comp_weak` twice); the first and third are then `braidNat_tensor_snd_left/right`
  (BraidingNaturalityTensorFactor), which expose the single-strand slides `braidNat (𝟙 u) (braid z x)`, `braidNat (𝟙 u) (braid y x)`.
Instance for 6e₅: `(u, x, y, z) = (S, S', R', R)` — slide_W of `Λ_R`'s core.
Mirror: generic (BB's mirror uses the second-slot twins).
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]


/-- The slide of `u` across the S-hexagon's source word `a•_{y,z,x} ⊙ b_{y⊗z,x} ⊙ a•_{x,y,z}` is the slide across its target word
`(y ⊗ b_{z,x}) ⊙ a•_{y,x,z} ⊙ (b_{y,x} ⊗ z)` conjugated by `u ⊗ S_{y,z,x}` and `S_{y,z,x} ⊗ u` (N1 at `hexS`). -/
theorem braidNat_id_hexSSrc (u x y z : B) :
    braidNat (𝟙 u) (hexSSrc y z x) =
      whiskerRightIso (tlWhisk u (hexS y z x)) (braid u ((x ⊗ y) ⊗ z)) ≪≫ braidNat (𝟙 u) (hexSTgt y z x) ≪≫
        whiskerLeftIso (braid u (y ⊗ (z ⊗ x))) (trWhisk (hexS y z x) u).symm := by
  rw [braidNat_id_conj_weak u (hexS y z x)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The slide of `u` across the S-hexagon's target word, letter by letter (N2 twice): the slides across `y ⊗ b_{z,x}`, `a•_{y,x,z}`,
`b_{y,x} ⊗ z` pasted between the tensorators. -/
theorem braidNat_id_hexSTgt_expand (u x y z : B) :
    braidNat (𝟙 u) (hexSTgt y z x) =
      whiskerRightIso (tensorLeftComp u (𝟙 y ⊗ₘ braid z x) (assocInv y x z ≫ (braid y x ⊗ₘ 𝟙 z))).symm (braid u ((x ⊗ y) ⊗ z)) ≪≫
        squarePaste (braidNat (𝟙 u) (𝟙 y ⊗ₘ braid z x))
          (whiskerRightIso (tensorLeftComp u (assocInv y x z) (braid y x ⊗ₘ 𝟙 z)).symm (braid u ((x ⊗ y) ⊗ z)) ≪≫
            squarePaste (braidNat (𝟙 u) (assocInv y x z)) (braidNat (𝟙 u) (braid y x ⊗ₘ 𝟙 z)) ≪≫
            whiskerLeftIso (braid u (y ⊗ (x ⊗ z))) (tensorRightComp (assocInv y x z) (braid y x ⊗ₘ 𝟙 z) u)) ≪≫
        whiskerLeftIso (braid u (y ⊗ (z ⊗ x))) (tensorRightComp (𝟙 y ⊗ₘ braid z x) (assocInv y x z ≫ (braid y x ⊗ₘ 𝟙 z)) u) := by
  show braidNat (𝟙 u) ((𝟙 y ⊗ₘ braid z x) ≫ assocInv y x z ≫ (braid y x ⊗ₘ 𝟙 z)) = _
  rw [braidNat_id_comp_weak, braidNat_id_comp_weak]


end BraidedMonoidalBicategory
end Cattrace
