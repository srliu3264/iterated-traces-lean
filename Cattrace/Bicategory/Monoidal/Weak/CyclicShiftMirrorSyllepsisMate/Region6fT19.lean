import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6fT17
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1c

/-!
# Region 6f of the MIRROR mate identity, Θᵐ-half, Stage 3, part 0 — `Ωᵐ : Midᵐ_Θ ≅ MinWordᵐ` and the reduction of the Θᵐ-half goal to the two halves

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-11-18): the mirror of CR's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT19` (md5 6b406c1f; generator `gen_region6fT19_mirror.py`). `cyclicShiftMirrorMid S S' R R'`
is the single block crossing `(S' ⊗ Qᵐ) × R` (`Qᵐ = R' ⊗ S`) whose crossing sequence is the minimal word's (`S'×R · S×R · R'×R`): `Ωᵐ` opens it by
`hexS (R' ⊗ S) S' R`, `hexS R' S R` and frames. Since `Yᵐ_Θ = HeadΘᵐ ≪≫ TailΘᵐ` through `Midᵐ_Θ`, the Θᵐ-half goal splits into (Θᵐ-head)
`Dᵐ₀ ≪≫ HeadΘᵐ ≪≫ Ωᵐ = Reduceᵐ₀` and (Θᵐ-tail) `Ωᵐ⁻¹ ≪≫ TailΘᵐ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₅⁻¹`.

ASYMMETRY with CR's Ω: `R` passes from the RIGHT, so both the `R`-slot and the `S'`-slot of CR's cells are flipped (`hexR R S' Q ↦ hexS Qᵐ S' R`,
`tensorLeftIso₃₃ S' (hexR R S R') ↦ tensorRightIso₃₃ (hexS R' S R) S'`, `pentRev S' S R' R ↦ pentagonator R R' S S'`, the whiskered counits/units with
`whiskerLeftEquiv… S' ↦ whiskerRightEquiv… S'`); the cell order and the Iso algebra are CR's.

* `cyclicShiftMirrorThetaOmega : cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorMinWord R R' S S'`;
* `middleThetaMirror_eq_canon_of_halves` — (Θᵐ-head) and (Θᵐ-tail) imply `cyclicShiftMirrorDressing₀ ≪≫ cyclicShiftMirrorMiddleΘ ≪≫ (cyclicShiftMirrorDressing₅).symm =
  cyclicShiftMirrorReduce₀ ≪≫ (cyclicShiftMirrorReduce₅).symm` — PROVED (`middleThetaMirror_eq_stage2`, `middleThetaMirror_eq₁₃`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Ωᵐ`: the opening of the block crossing `(S' ⊗ Qᵐ) × R` of `cyclicShiftMirrorMid S S' R R'` (`Qᵐ = R' ⊗ S`) into the minimal word
`cyclicShiftMirrorMinWord` (`R` passes `S'`, `S`, `R'` in turn, from the right): the counit `a•_{R,Qᵐ,S'} ⊙ a_{R,Qᵐ,S'}` inverted after the braid,
`S_{Qᵐ,S',R}` (`hexS (R' ⊗ S) S' R`), the units `(a_{R',S,R} ⊗ S') ⊙ (a•_{R',S,R} ⊗ S')` and `(a•_{R,R',S} ⊗ S') ⊙ (a_{R,R',S} ⊗ S')` around `b_{Qᵐ,R} ⊗ S'`,
`S_{R',S,R} ⊗ S'` (`tensorRightIso₃₃ (hexS R' S R) S'`), then the frame closes: `pentagonator R R' S S'` turns `(a_{R,R',S} ⊗ S') ⊙ a_{R,Qᵐ,S'} ⊙ (R ⊗ a_{R',S,S'})`
into `a_{Wᵐ,S,S'} ⊙ a_{R,R',Vᵐ}` (`Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`) and `η⁻¹_{R,R',Vᵐ}` kills `a_{R,R',Vᵐ} ⊙ a•_{R,R',Vᵐ}` — the mirror of CR's `cyclicShiftThetaOmega`
(all cells landed; the slot of `R` and the slot of `S'` both flipped). -/
def cyclicShiftMirrorThetaOmega (R R' S S' : B) : cyclicShiftMirrorMid S S' R R' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ braid ((R' ⊗ S) ⊗ S') R)
      (whiskerRightIso ((assocCounit R (R' ⊗ S) S').symm) ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (hexS (R' ⊗ S) S' R) (assoc R (R' ⊗ S) S' ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S')
      (whiskerRightIso (whiskerRightEquivCounit (assocUnit R' S R).symm S').symm
        ((braid (R' ⊗ S) R ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≫ (assocInv R' S R ⊗ₘ 𝟙 S') ≫ (braid (R' ⊗ S) R ⊗ₘ 𝟙 S'))
      (whiskerRightIso (whiskerRightEquivCounit (assocCounit R R' S) S').symm (assoc R (R' ⊗ S) S' ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso (((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') ≫ (assoc R' S R ⊗ₘ 𝟙 S'))
      (whiskerRightIso (tensorRightIso₃₃ (hexS R' S R) S') ((assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ ((𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (((((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') ≫ (assoc R' S R ⊗ₘ 𝟙 S')) ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) ≫ assoc (R ⊗ R') S S') (assocUnit R R' (S ⊗ S')).symm ≪⊗≫
    Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')

/-- **The Θᵐ-half goal reduced to two comparisons of reductions of the same word** (the mirror of CR's `middleΘ_eq_canon_of_halves`). With
`Yᵐ_Θ = HeadΘᵐ ≪≫ TailΘᵐ` (`cyclicShiftMirrorMiddleΘ₁₃ = cyclicShiftMirrorMiddleHeadΘ₁₀ ≪≫ cyclicShiftMirrorMiddleTailΘ₉`, Region6fT17ᵐ), the Θᵐ-half goal
`Dᵐ₀ ≪≫ Xᵐ_Θ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₀ ≪≫ Reduceᵐ₅⁻¹` follows from (Θᵐ-head) `Dᵐ₀ ≪≫ HeadΘᵐ ≪≫ Ωᵐ = Reduceᵐ₀` and (Θᵐ-tail) `Ωᵐ⁻¹ ≪≫ TailΘᵐ ≪≫ Dᵐ₅⁻¹ = Reduceᵐ₅⁻¹`
by Iso algebra. (With PB'Θᵐ applied, `TailΘ₉` becomes `TailΘ₁₀` in (Θᵐ-tail): `middleThetaMirror_eq_canon_of_halves'`, Region6fT18ᵐ.) -/
theorem middleThetaMirror_eq_canon_of_halves (R R' S S' : B)
    (hH : cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleHeadΘ₁₀ R R' S S' ≪≫ cyclicShiftMirrorThetaOmega R R' S S' =
      cyclicShiftMirrorReduce₀ R R' S S')
    (hT : (cyclicShiftMirrorThetaOmega R R' S S').symm ≪≫ cyclicShiftMirrorMiddleTailΘ₉ R R' S S' ≪≫ (cyclicShiftMirrorDressing₅ R R' S S').symm =
      (cyclicShiftMirrorReduce₅ R R' S S').symm) :
    cyclicShiftMirrorDressing₀ R R' S S' ≪≫ cyclicShiftMirrorMiddleΘ R R' S S' ≪≫ (cyclicShiftMirrorDressing₅ R R' S S').symm =
      cyclicShiftMirrorReduce₀ R R' S S' ≪≫ (cyclicShiftMirrorReduce₅ R R' S S').symm := by
  rw [middleThetaMirror_eq_stage2, middleThetaMirror_eq₁₃, ← hH, ← hT]
  unfold cyclicShiftMirrorMiddleΘ₁₃
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]

end BraidedMonoidalBicategory
end Cattrace
