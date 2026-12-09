import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5c

/-!
# Region 6f₀ of the lower mate identity: the two middles and the reduction of `(γ)` to their comparison

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.A). `M₃ = cyclicShiftMateStrand` and
`Θ₃ = cyclicShiftThetaStrand` (Region7a) are isos `f' ⊙ P' ≅ P ⊙ g'`. Region5a opens both words fully in two ways (`cyclicShiftOpen₀ : f' ⊙ P' ≅
cyclicShiftOpenWord₀`, M's openings; `cyclicShiftOpen₀Θ`, Θ's; `cyclicShiftOpen₅`, `cyclicShiftOpen₅Θ` for `P ⊙ g'`), and Region5c relates them by
the dressings: `cyclicShiftOpen₀ ≪≫ cyclicShiftDressing₀ = cyclicShiftOpen₀Θ`, `cyclicShiftOpen₅ ≪≫ cyclicShiftDressing₅ = cyclicShiftOpen₅Θ`.

* `cyclicShiftMiddleM := O₀⁻¹ ≪≫ M₃ ≪≫ O₅ : Word₀ ≅ Word₅` (X_M), `cyclicShiftMiddleΘ := O₀Θ⁻¹ ≪≫ Θ₃ ≪≫ O₅Θ : Word₀Θ ≅ Word₅Θ` (X_Θ);
* `mateStrand_eq_middle`, `thetaStrand_eq_middle` — the two factorisations (Iso algebra);
* `cyclicShiftStrand_eq_of_middles` — `(γ)` follows from `X_M = D₀ ≪≫ X_Θ ≪≫ D₅⁻¹` (Region5c, Iso algebra);
* `cyclicShiftMinWord` — the minimal word `σ₁ σ₂ σ₃` (R passes S', S, R' in turn), the frozen target of the canonical reductions of §7.5.B.

Nothing here is a 2-cell computation; the content of `(γ)` is the hypothesis of `cyclicShiftStrand_eq_of_middles`, proved in two halves
(`middleM_eq_canon`, `middleΘ_eq_canon`, §7.5.C). Mirror (BB): transcribe with the mirror openings of 5a/5c.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `X_M`: `M₃` between the fully opened words, M's openings. -/
def cyclicShiftMiddleM (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  (cyclicShiftOpen₀ R R' S S').symm ≪≫ cyclicShiftMateStrand R R' S S' ≪≫ cyclicShiftOpen₅ R R' S S'

/-- `X_Θ`: `Θ₃` between the fully opened words, Θ's openings. -/
def cyclicShiftMiddleΘ (R R' S S' : B) : cyclicShiftOpenWord₀Θ R R' S S' ≅ cyclicShiftOpenWord₅Θ R R' S S' :=
  (cyclicShiftOpen₀Θ R R' S S').symm ≪≫ cyclicShiftThetaStrand R R' S S' ≪≫ cyclicShiftOpen₅Θ R R' S S'

/-- `M₃ = O₀ ≪≫ X_M ≪≫ O₅⁻¹`. -/
theorem mateStrand_eq_middle (R R' S S' : B) :
    cyclicShiftMateStrand R R' S S' =
      cyclicShiftOpen₀ R R' S S' ≪≫ cyclicShiftMiddleM R R' S S' ≪≫ (cyclicShiftOpen₅ R R' S S').symm := by
  simp only [cyclicShiftMiddleM, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `Θ₃ = O₀Θ ≪≫ X_Θ ≪≫ O₅Θ⁻¹`. -/
theorem thetaStrand_eq_middle (R R' S S' : B) :
    cyclicShiftThetaStrand R R' S S' =
      cyclicShiftOpen₀Θ R R' S S' ≪≫ cyclicShiftMiddleΘ R R' S S' ≪≫ (cyclicShiftOpen₅Θ R R' S S').symm := by
  simp only [cyclicShiftMiddleΘ, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `(γ)` reduced to the middles: if `X_M = D₀ ≪≫ X_Θ ≪≫ D₅⁻¹` then `M₃ = Θ₃` (Region5c's two dressing identities). -/
theorem cyclicShiftStrand_eq_of_middles (R R' S S' : B)
    (h : cyclicShiftMiddleM R R' S S' =
      cyclicShiftDressing₀ R R' S S' ≪≫ cyclicShiftMiddleΘ R R' S S' ≪≫ (cyclicShiftDressing₅ R R' S S').symm) :
    cyclicShiftMateStrand R R' S S' = cyclicShiftThetaStrand R R' S S' := by
  rw [mateStrand_eq_middle, thetaStrand_eq_middle, h, ← cyclicShiftOpen₀_dressing, ← cyclicShiftOpen₅_dressing]
  simp only [Iso.trans_assoc, Iso.trans_symm]

/-- The minimal word `σ₁ σ₂ σ₃`: `R` passes `S'`, `S`, `R'` in turn — the frozen target of the canonical reductions (§7.5.B). -/
def cyclicShiftMinWord (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫
    (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ assocInv S' S (R' ⊗ R)

end BraidedMonoidalBicategory
end Cattrace
