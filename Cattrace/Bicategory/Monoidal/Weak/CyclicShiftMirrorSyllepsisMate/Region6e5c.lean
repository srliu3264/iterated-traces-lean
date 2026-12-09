import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a

/-!
# Region 6e₅c of the MIRROR mate identity: the first-slot slide of a strand across an S-hexagon-opened crossing (N1ᵐ/N2ᵐ at `hexS`)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of SU2's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5c` (md5 4ec0bc8e) through the dictionary (`hexR x y z ↦ hexS z y x` — the
hexagons exchange with the letters reversed —, `braidNat (𝟙 u) G ↦ braidNat Gᵐ (𝟙 u)`, `tlWhisk u ↔ trWhisk _ u`, `tensorLeftComp u ↔ tensorRightComp _ u`);
the `hexS` twin of BB's mirror Region6e5b, as SU2's module is the `hexR` twin of CS's Region6e5b. Generic in `(u, x, y, z)`:
* `braidNat_hexSSrc_id u x y z`: the slide of `u` (first slot) across `hexSSrc z y x = a•_{z,y,x} ⊙ b_{z⊗y,x} ⊙ a•_{x,z,y}` is the slide across
  `hexSTgt z y x = (z ⊗ b_{y,x}) ⊙ a•_{z,x,y} ⊙ (b_{z,x} ⊗ y)` conjugated by `trWhisk (hexS z y x) u` and `tlWhisk u (hexS z y x)`
  (`braidNat_conj_id_weak`, the mirror Region6e5a); the braiding's 0-cells are the source `z ⊗ (y ⊗ x)` and the target `(x ⊗ z) ⊗ y` of the hexagon's words;
* `braidNat_hexSTgt_id_expand u x y z`: the slide across `hexSTgt z y x` is the pasting of the three slides across `z ⊗ b_{y,x}`, `a•_{z,x,y}`,
  `b_{z,x} ⊗ y` between the tensorators (`braidNat_comp_id_weak` twice); the first and third are then `braidNat_tensor_fst_left/right`
  (BraidingNaturalityTensorFactor), which expose the single-strand slides `braidNat (braid y x) (𝟙 u)`, `braidNat (braid z x) (𝟙 u)`.
Instance for the mirror 6e₁₂: `(u, x, y, z) = (R, R', S', S)` — the same letters as SU2's: the Θᵐ side's slide S6 `braidNat (braid (S ⊗ S') R') (𝟙 R)`
across the letter `b_{Vᵐ,R'}` (`Vᵐ = S ⊗ S'`), which sits in `hexSSrc S S' R' = a•_{S,S',R'} ⊙ b_{Vᵐ,R'} ⊙ a•_{R',S,S'}` (the mirror Region6eT12).
Written by hand (two declarations); the proofs are SU2's with the slots exchanged.
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The first-slot slide of `u` across the S-hexagon's source word `a•_{z,y,x} ⊙ b_{z⊗y,x} ⊙ a•_{x,z,y}` is the slide across its target word
`(z ⊗ b_{y,x}) ⊙ a•_{z,x,y} ⊙ (b_{z,x} ⊗ y)` conjugated by `S_{z,y,x} ⊗ u` and `u ⊗ S_{z,y,x}` (N1ᵐ at `hexS`; the mirror of `braidNat_id_hexRSrc`). -/
theorem braidNat_hexSSrc_id (u x y z : B) :
    braidNat (hexSSrc z y x) (𝟙 u) =
      whiskerRightIso (trWhisk (hexS z y x) u) (braid ((x ⊗ z) ⊗ y) u) ≪≫ braidNat (hexSTgt z y x) (𝟙 u) ≪≫
        whiskerLeftIso (braid (z ⊗ (y ⊗ x)) u) (tlWhisk u (hexS z y x)).symm := by
  rw [braidNat_conj_id_weak u (hexS z y x)]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- The first-slot slide of `u` across the S-hexagon's target word, letter by letter (N2ᵐ twice): the slides across `z ⊗ b_{y,x}`, `a•_{z,x,y}`,
`b_{z,x} ⊗ y` pasted between the tensorators (the mirror of `braidNat_id_hexRTgt_expand`). -/
theorem braidNat_hexSTgt_id_expand (u x y z : B) :
    braidNat (hexSTgt z y x) (𝟙 u) =
      whiskerRightIso (tensorRightComp (𝟙 z ⊗ₘ braid y x) (assocInv z x y ≫ (braid z x ⊗ₘ 𝟙 y)) u).symm (braid ((x ⊗ z) ⊗ y) u) ≪≫
        squarePaste (braidNat (𝟙 z ⊗ₘ braid y x) (𝟙 u))
          (whiskerRightIso (tensorRightComp (assocInv z x y) (braid z x ⊗ₘ 𝟙 y) u).symm (braid ((x ⊗ z) ⊗ y) u) ≪≫
            squarePaste (braidNat (assocInv z x y) (𝟙 u)) (braidNat (braid z x ⊗ₘ 𝟙 y) (𝟙 u)) ≪≫
            whiskerLeftIso (braid (z ⊗ (x ⊗ y)) u) (tensorLeftComp u (assocInv z x y) (braid z x ⊗ₘ 𝟙 y))) ≪≫
        whiskerLeftIso (braid (z ⊗ (y ⊗ x)) u) (tensorLeftComp u (𝟙 z ⊗ₘ braid y x) (assocInv z x y ≫ (braid z x ⊗ₘ 𝟙 y))) := by
  show braidNat ((𝟙 z ⊗ₘ braid y x) ≫ assocInv z x y ≫ (braid z x ⊗ₘ 𝟙 y)) (𝟙 u) = _
  rw [braidNat_comp_id_weak, braidNat_comp_id_weak]

end BraidedMonoidalBicategory
end Cattrace
