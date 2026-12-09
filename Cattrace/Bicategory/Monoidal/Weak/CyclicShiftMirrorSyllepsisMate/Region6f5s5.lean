import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5s0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5jd0

/-!
# Region 6f5s5 of the MIRROR mate identity: the tail of Pᵐ3: the reduction sides of JD-1ᵐ, JD-2ᵐ behind the pair's head

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5s5` (md5 8106f347; DESIGN57.md §7.6.P0 M-(B), block B1). `bjPairHeadMirror_red_eq_path₃`.
ASYMMETRY (as in Region6f5a0H1ᵐ): CS's end words `cyclicShiftOpenWord₀/₅` are `blockBraidWordR` words, the landed mirror words `blockBraidWordL`
words; the cells run between SU2's letterwise `cyclicShiftMirrorOpenWord₀Fr/₅Fr`, and a head `Wordᵐ₀ ≅ Wordᵐ₅` is framed by
`cyclicShiftMirrorFrame₀` in front and `(cyclicShiftMirrorFrame₅)⁻¹` behind.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
FRAME: the mirror paths run from `cyclicShiftMirrorOpenWord₀`, the cells of the surgery from SU2's letterwise word `cyclicShiftMirrorOpenWord₀Fr`; the
chain of cells therefore begins with the frame change `cyclicShiftMirrorFrame₀` (Region6f1bᵐ) — the one place where the statement is not the
letterwise image (as `cyclicShiftMirrorBHead₁`, Region6f5a0H1ᵐ).
PROOF, not the lower one: the lower statement is a coherence identity (the cells of both sides stand in the same order); here the frame change
stands in front of the pair's opening on one side and behind it (inside `cyclicShiftMirrorReduce₀`) on the other. With the landed
`bPathMirror₃_eq_reduce₀` (Region6f5a0P3ᵐ) the frame is split off both sides (`congr 1`); what is left — the pair opened, the six steps of
`cyclicShiftMirrorReduce₀` under the pair, the pair closed, is the six steps — is one `whisker_exchange` and one cancellation, as in BB's proof of
`bPathMirror₃_eq_reduce₀`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `bjPairHead_red_eq_path₃` (lower module Region6f5s5). -/
theorem bjPairHeadMirror_red_eq_path₃ (R R' S S' : B) :
    cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorBJPairHead R R' S S' ≪≫ cyclicShiftMirrorBJDRed₁ R R' S S' ≪≫ cyclicShiftMirrorBJDRed₂ R R' S S' =
      cyclicShiftMirrorBPath₃ R R' S S' := by
  rw [bPathMirror₃_eq_reduce₀]
  unfold cyclicShiftMirrorReduce₀ cyclicShiftMirrorBJDRed₁ cyclicShiftMirrorBJDRed₂
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  congr 1
  ext
  simp only [cyclicShiftMirrorBJPairHead, cyclicShiftMirrorBPairOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (cyclicShiftMirrorOpenWord₀Fr R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').inv ≫ ((cyclicShiftMirrorReduce₀Step1 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step2 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step3 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step4 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step5 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step6 R R' S S').hom) ▷ cyclicShiftMirrorBPairWord R R' S S') ⊗≫ cyclicShiftMirrorMinWord R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((cyclicShiftMirrorReduce₀Step1 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step2 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step3 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step4 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step5 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step6 R R' S S').hom) ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≫ cyclicShiftMirrorMinWord R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').inv) ⊗≫ cyclicShiftMirrorMinWord R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((cyclicShiftMirrorReduce₀Step1 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step2 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step3 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step4 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step5 R R' S S').hom ≫ (cyclicShiftMirrorReduce₀Step6 R R' S S').hom) ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ⊗≫ cyclicShiftMirrorMinWord R R' S S' ◁ ((cyclicShiftMirrorBPairClose R R' S S').inv ≫ (cyclicShiftMirrorBPairClose R R' S S').hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace

