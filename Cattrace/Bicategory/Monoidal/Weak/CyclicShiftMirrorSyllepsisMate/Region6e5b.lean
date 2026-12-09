import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a

/-!
# Region 6e₅b of the MIRROR mate identity: the second-slot slide of a strand across a hexagon-opened block crossing (N1ᵐ/N2ᵐ at `hexR`)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5b` (landing 3035587, md5 24678f08) through the dictionary
(`hexS y z x ↦ hexR x z y` — the hexagons exchange with the letters reversed —, `braidNat (𝟙 u) G ↦ braidNat G (𝟙 u)`, `tlWhisk u ↔ trWhisk _ u`,
`tensorLeftComp u ↔ tensorRightComp _ u`). Generic in `(u, x, y, z)`:
* `braidNat_hexRSrc_id u x y z`: the slide of `u` (second slot) across `hexRSrc x z y = a_{x,z,y} ⊙ b_{x,z⊗y} ⊙ a_{z,y,x}` is the slide across
  `hexRTgt x z y` conjugated by `trWhisk (hexR x z y) u` and `tlWhisk u (hexR x z y)` (`braidNat_conj_id_weak`, the mirror Region6e5a);
* `braidNat_hexRTgt_id_expand u x y z`: the slide across `hexRTgt x z y` is the pasting of the three slides across `b_{x,z} ⊗ y`, `a_{z,x,y}`,
  `z ⊗ b_{x,y}` between the tensorators (`braidNat_comp_id_weak` twice); the first and third are then `braidNat_tensor_fst_right/left`
  (BraidingNaturalityTensorFactor), which expose the single-strand slides `braidNat (braid x z) (𝟙 u)`, `braidNat (braid x y) (𝟙 u)`.
Instance for the mirror 6e₅: `(u, x, y, z) = (S, S', R', R)` — the same letters as CS's: `hexRSrc S' R R' = a_{S',R,R'} ⊙ b_{S',Wᵐ} ⊙ a_{R,R',S'}`
contains slide_Wᵐ's event `b_{S',Wᵐ}` of `cyclicShiftMirrorLambdaRCore` after R8ᵐ's `a_{S',R,R'}` (the mirror of CS's `a•_{R',R,S'} ⊙ b_{W,S'}`).
Written by hand (two declarations); the proofs are CS's with the slots exchanged.
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The second-slot slide of `u` across the R-hexagon's source word `a_{x,z,y} ⊙ b_{x,z⊗y} ⊙ a_{z,y,x}` is the slide across its target word
`(b_{x,z} ⊗ y) ⊙ a_{z,x,y} ⊙ (z ⊗ b_{x,y})` conjugated by `R_{x,z,y} ⊗ u` and `u ⊗ R_{x,z,y}` (N1ᵐ at `hexR`; the mirror of `braidNat_id_hexSSrc`). -/
theorem braidNat_hexRSrc_id (u x y z : B) :
    braidNat (hexRSrc x z y) (𝟙 u) =
      whiskerRightIso (trWhisk (hexR x z y) u) (braid (z ⊗ (y ⊗ x)) u) ≪≫ braidNat (hexRTgt x z y) (𝟙 u) ≪≫
        whiskerLeftIso (braid ((x ⊗ z) ⊗ y) u) (tlWhisk u (hexR x z y)).symm := by
  rw [braidNat_conj_id_weak u (hexR x z y)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The second-slot slide of `u` across the R-hexagon's target word, letter by letter (N2ᵐ twice): the slides across `b_{x,z} ⊗ y`, `a_{z,x,y}`,
`z ⊗ b_{x,y}` pasted between the tensorators (the mirror of `braidNat_id_hexSTgt_expand`). -/
theorem braidNat_hexRTgt_id_expand (u x y z : B) :
    braidNat (hexRTgt x z y) (𝟙 u) =
      whiskerRightIso (tensorRightComp (braid x z ⊗ₘ 𝟙 y) (assoc z x y ≫ (𝟙 z ⊗ₘ braid x y)) u).symm (braid (z ⊗ (y ⊗ x)) u) ≪≫
        squarePaste (braidNat (braid x z ⊗ₘ 𝟙 y) (𝟙 u))
          (whiskerRightIso (tensorRightComp (assoc z x y) (𝟙 z ⊗ₘ braid x y) u).symm (braid (z ⊗ (y ⊗ x)) u) ≪≫
            squarePaste (braidNat (assoc z x y) (𝟙 u)) (braidNat (𝟙 z ⊗ₘ braid x y) (𝟙 u)) ≪≫
            whiskerLeftIso (braid ((z ⊗ x) ⊗ y) u) (tensorLeftComp u (assoc z x y) (𝟙 z ⊗ₘ braid x y))) ≪≫
        whiskerLeftIso (braid ((x ⊗ z) ⊗ y) u) (tensorLeftComp u (braid x z ⊗ₘ 𝟙 y) (assoc z x y ≫ (𝟙 z ⊗ₘ braid x y))) := by
  show braidNat ((braid x z ⊗ₘ 𝟙 y) ≫ assoc z x y ≫ (𝟙 z ⊗ₘ braid x y)) (𝟙 u) = _
  rw [braidNat_comp_id_weak, braidNat_comp_id_weak]

end BraidedMonoidalBicategory
end Cattrace
