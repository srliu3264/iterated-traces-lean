import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a

/-!
# Region 6e₅a of the MIRROR mate identity: the slide of a strand in the SECOND tensor slot across a composite / a 2-cell (bricks N1ᵐ, N2ᵐ)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e5a` (landing 3034706, md5 3cb19daf). In the mirror chain the moving strand `S`
sits in the SECOND tensor slot: the slides of `Mᵐ₅` are `braidNat (braid S' (R ⊗ R')) (𝟙 S)`, `braidNat (assoc S' R R') (𝟙 S)` (`cyclicShiftMirrorLambdaRCore`)
and `braidNat (braid R' (S' ⊗ R)) (𝟙 S)` (`cyclicShiftMirrorLambdaLCore`) — the pseudonatural braiding at `(−, 𝟙 S)`, where CS's chain has it at
`(𝟙 S, −)`. CS's weak twins N1/N2 (`braidNat_id_conj_weak`, `braidNat_id_comp_weak`) fix the unit in the FIRST slot and do not apply; this module
states their slot twins by the same proofs, from the same two slot-symmetric facts `braidNat_natural` (BraidingNaturality: `(α ×ₘ β)` in both slots)
and `braidNat_comp` (SlotRemovalSteps: `(f ≫ g) (h ≫ k)` in both slots), through CS's own slot-generic `braidNat_comp_conj_weak` (cited, not restated).

* `braidNat_comp_id_weak (Z) g g'` (N2ᵐ): `braidNat (g ⊙ g') (𝟙 Z)` is the pasting of `braidNat g (𝟙 Z)` and `braidNat g' (𝟙 Z)` between the tensorators
  `tensorRightComp g g' Z` and `tensorLeftComp Z g g'` (CS's N2 with `tensorLeftComp`/`tensorRightComp` exchanged);
* `braidNat_conj_id_weak (Z) μ` (N1ᵐ): `braidNat − (𝟙 Z)` is natural in the event: along `μ : G' ≅ G` it is conjugated by `trWhisk μ Z` and `tlWhisk Z μ`
  (CS's N1 with `tlWhisk`/`trWhisk` exchanged).

Dictionary (`lean/.sandbox/G1/direct_plans/BB/cs/DICTIONARY.md`, Region 5t): `braidNat (𝟙 u) f ↔ braidNat f (𝟙 u)`, `tensorLeftComp u ↔ tensorRightComp _ u`,
`tlWhisk u ↔ trWhisk _ u`, `Iso.prod I₁ I₂ ↔ Iso.prod I₂ I₁`. Binder `BraidedMonoidalBicategoryStructWeak`, generic in `Z`; written by hand (two
declarations), the proofs are CS's with the two product slots exchanged. Cite these for the mirror chain, not CS's first-slot twins.
-/

universe w v u
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- N2ᵐ: `braidNat (g ⊙ g') (𝟙 Z)` is the pasting of `braidNat g (𝟙 Z)` and `braidNat g' (𝟙 Z)` between the tensorators `tensorRightComp`,
`tensorLeftComp` (the second-slot twin of CS's `braidNat_id_comp_weak`; from `braidNat_comp_conj_weak` at `(Iso.refl (g ≫ g'), (λ_ (𝟙 Z)).symm)`). -/
theorem braidNat_comp_id_weak (Z : B) {Y Y' Y'' : B} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    braidNat (g ≫ g') (𝟙 Z) =
      whiskerRightIso (tensorRightComp g g' Z).symm (braid Y'' Z) ≪≫
        squarePaste (braidNat g (𝟙 Z)) (braidNat g' (𝟙 Z)) ≪≫
        whiskerLeftIso (braid Y Z) (tensorLeftComp Z g g') := by
  rw [braidNat_comp_conj_weak (Iso.refl (g ≫ g')) (λ_ (𝟙 Z)).symm]
  rfl

/-- N1ᵐ: `braidNat − (𝟙 Z)` is natural in the event: along `μ : G' ≅ G` it is conjugated by `trWhisk μ Z` and `tlWhisk Z μ` (the second-slot twin of
CS's `braidNat_id_conj_weak`; `braidNat_natural μ.hom (𝟙 (𝟙 Z))`). -/
theorem braidNat_conj_id_weak (Z : B) {W W' : B} {G' G : W ⟶ W'} (μ : G' ≅ G) :
    braidNat G (𝟙 Z) =
      whiskerRightIso (trWhisk μ Z).symm (braid W' Z) ≪≫ braidNat G' (𝟙 Z) ≪≫
        whiskerLeftIso (braid W Z) (tlWhisk Z μ) := by
  have hn := braidNat_natural μ.hom (𝟙 (𝟙 Z))
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, tlWhisk, trWhisk,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom]
  rw [← hn, ← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  have : (μ.inv ×ₘ 𝟙 (𝟙 Z)) ≫ (μ.hom ×ₘ 𝟙 (𝟙 Z)) = 𝟙 _ := Prod.ext (by simp) (by simp)
  rw [this, PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Category.id_comp]

end BraidedMonoidalBicategory
end Cattrace
