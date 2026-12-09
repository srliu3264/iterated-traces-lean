import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region7a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5c

/-!
# Region 6f₀ of the upper (mirror) mate identity: the two middles and the reduction of `(γ)ᵐ` to their comparison

Part module of `lem_cyclic_shift_braiding_syllepsis_compat`, mirror chain (G1 hand SU2, 2026-11-18; the mirror of CS's Region6f0 5d84ac07, DESIGN57.md
§7.5.A, by BB's dictionary). `Mᵐ₃ = cyclicShiftMirrorMateStrand` and `Θᵐ₃ = cyclicShiftMirrorThetaStrand` (mirror Region7a) are isos `f'ᵐ ⊙ P'ᵐ ≅ Pᵐ ⊙ g'ᵐ`
(`f'ᵐ = b_{Qᵐ,Zᵐ}`, `g'ᵐ = b_{Vᵐ,Wᵐ}`, `Qᵐ = R' ⊗ S`, `Zᵐ = S' ⊗ R`, `Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`). The mirror Region5a opens both words fully in two
ways (`cyclicShiftMirrorOpen₀ : f'ᵐ ⊙ P'ᵐ ≅ cyclicShiftMirrorOpenWord₀`, Mᵐ's openings; `cyclicShiftMirrorOpen₀Θ`, Θᵐ's; `…Open₅`, `…Open₅Θ` for `Pᵐ ⊙ g'ᵐ`),
and the mirror Region5c relates them by the dressings (`cyclicShiftMirrorOpen₀_dressing`, `cyclicShiftMirrorOpen₅_dressing`).

* `cyclicShiftMirrorMiddleM := O₀ᵐ⁻¹ ≪≫ Mᵐ₃ ≪≫ O₅ᵐ : Word₀ᵐ ≅ Word₅ᵐ` (X_Mᵐ), `cyclicShiftMirrorMiddleΘ := O₀Θᵐ⁻¹ ≪≫ Θᵐ₃ ≪≫ O₅Θᵐ` (X_Θᵐ);
* `mateStrandMirror_eq_middle`, `thetaStrandMirror_eq_middle` — the two factorisations (Iso algebra);
* `cyclicShiftMirrorStrand_eq_of_middles` — `(γ)ᵐ` follows from `X_Mᵐ = D₀ᵐ ≪≫ X_Θᵐ ≪≫ D₅ᵐ⁻¹` (mirror Region5c, Iso algebra); it is the theorem that
  closes the mirror node's named sorry `cyclicShiftMirrorStrand_eq` once the two halves exist;
* `cyclicShiftMirrorMinWord` — the mirror's minimal word (`R` passes `S'`, `S`, `R'` from the right), the frozen target of the mirror's canonical reductions.

Nothing here is a 2-cell computation. What does not mirror textually: only the minimal word (letters reversed, `braid X Y ↦ braid Y X`,
`assoc ↦ assocInv`); the three theorems transcribe verbatim (the name pass `cyclicShift… ↦ cyclicShiftMirror…`; Region5c's dressing identities
keep their statements' shape in the mirror).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `X_M`: `M₃` between the fully opened words, M's openings. -/
def cyclicShiftMirrorMiddleM (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₅ R R' S S' :=
  (cyclicShiftMirrorOpen₀ R R' S S').symm ≪≫ cyclicShiftMirrorMateStrand R R' S S' ≪≫ cyclicShiftMirrorOpen₅ R R' S S'

/-- `X_Θ`: `Θ₃` between the fully opened words, Θ's openings. -/
def cyclicShiftMirrorMiddleΘ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀Θ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Θ R R' S S' :=
  (cyclicShiftMirrorOpen₀Θ R R' S S').symm ≪≫ cyclicShiftMirrorThetaStrand R R' S S' ≪≫ cyclicShiftMirrorOpen₅Θ R R' S S'

/-- `M₃ = O₀ ≪≫ X_M ≪≫ O₅⁻¹`. -/
theorem mateStrandMirror_eq_middle (R R' S S' : B) :
    cyclicShiftMirrorMateStrand R R' S S' =
      cyclicShiftMirrorOpen₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleM R R' S S' ≪≫ (cyclicShiftMirrorOpen₅ R R' S S').symm := by
  simp only [cyclicShiftMirrorMiddleM, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `Θ₃ = O₀Θ ≪≫ X_Θ ≪≫ O₅Θ⁻¹`. -/
theorem thetaStrandMirror_eq_middle (R R' S S' : B) :
    cyclicShiftMirrorThetaStrand R R' S S' =
      cyclicShiftMirrorOpen₀Θ R R' S S' ≪≫ cyclicShiftMirrorMiddleΘ R R' S S' ≪≫ (cyclicShiftMirrorOpen₅Θ R R' S S').symm := by
  simp only [cyclicShiftMirrorMiddleΘ, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- `(γ)` reduced to the middles: if `X_M = D₀ ≪≫ X_Θ ≪≫ D₅⁻¹` then `M₃ = Θ₃` (Region5c's two dressing identities). -/
theorem cyclicShiftMirrorStrand_eq_of_middles (R R' S S' : B)
    (h : cyclicShiftMirrorMiddleM R R' S S' =
      cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleΘ R R' S S' ≪≫ (cyclicShiftMirrorDressing₅ R R' S S').symm) :
    cyclicShiftMirrorMateStrand R R' S S' = cyclicShiftMirrorThetaStrand R R' S S' := by
  rw [mateStrandMirror_eq_middle, thetaStrandMirror_eq_middle, h, ← cyclicShiftMirrorOpen₀_dressing, ← cyclicShiftMirrorOpen₅_dressing]
  simp only [Iso.trans_assoc, Iso.trans_symm]

/-- The mirror's minimal word: `R` passes `S'`, `S`, `R'` in turn from the right (the cyclic shift of `R` in the reversed word) — the frozen
target of the mirror's canonical reductions; the mirror image, letter by letter, of `cyclicShiftMinWord` (`braid X Y ↦ braid Y X`,
`assoc ↦ assocInv` at the reversed letters, `𝟙 X ⊗ₘ f ↦ f ⊗ₘ 𝟙 X`); its associator dressing is a convention, as the lower one's. -/
def cyclicShiftMirrorMinWord (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫
    (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'

end BraidedMonoidalBicategory
end Cattrace
