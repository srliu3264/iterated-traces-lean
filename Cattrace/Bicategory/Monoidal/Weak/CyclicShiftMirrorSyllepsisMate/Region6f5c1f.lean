import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1x
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f5c1W

/-!
# Region 6f₅c₁f of the MIRROR mate identity: the tail of `cyclicShiftMirrorBHead₁` as `blockReorderSrc` of its cores

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB3, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1f` (md5 8fbba14c; DESIGN57.md §7.6.P0 M-(B), block B1). The regrouped cores `cyclicShiftMirrorBCSixA … BCWinA` and `bhTailMirror_eq_src`: the tail `Step₆ ≪≫ … ≪≫ Step₁₀` is CS's generic chain
`blockReorderSrc` (lower Region6f5c1x, a bare-bicategory lemma, cited as it is) of the mirror cores.
ASYMMETRY (as in Region6f5a0H1ᵐ): CS's end words `cyclicShiftOpenWord₀/₅` are `blockBraidWordR` words, the landed mirror words `blockBraidWordL`
words; the cells run between SU2's letterwise `cyclicShiftMirrorOpenWord₀Fr/₅Fr`, and a head `Wordᵐ₀ ≅ Wordᵐ₅` is framed by
`cyclicShiftMirrorFrame₀` in front and `(cyclicShiftMirrorFrame₅)⁻¹` behind.
Letterwise mirror by hand BB's generator (`gen_region.py` on `gm.py`, run from `BB3/s3/`: objects reversed, `assoc ↔ assocInv`, `hexR ↔ hexS`,
`pentagonator ↔ pentRev`, `assocNat ↔ assocInvNat`, `tensorLeftComp ↔ tensorRightComp`, `whiskerLeftEquiv* X ε ↔ whiskerRightEquiv* εᵐ X`,
`assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same
`R R' S S'`; generic declarations are twins at the lower argument lists: `slide… ↦ slideR…`, `HexS ↦ HexR`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftBCSuf₆` (lower module Region6f5c1f). -/
abbrev cyclicShiftMirrorBCSuf₆ (R R' S S' : B) :
    (R ⊗ (S ⊗ S')) ⊗ R' ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assoc R (S ⊗ S') R' ≫ (𝟙 R ⊗ₘ assoc S S' R') ≫ (𝟙 R ⊗ₘ (𝟙 S ⊗ₘ braid S' R')) ≫ cyclicShiftMirrorBHTail R R' S S'

/-- The letterwise mirror of `cyclicShiftBCFive₁` (lower module Region6f5c1f). -/
abbrev cyclicShiftMirrorBCFive₁ (R R' S S' : B) :
    ((S ⊗ S') ⊗ R) ⊗ R' ⟶ ((S ⊗ R) ⊗ S') ⊗ R' :=
  (assoc S S' R ⊗ₘ 𝟙 R') ≫ ((𝟙 S ⊗ₘ braid S' R) ⊗ₘ 𝟙 R') ≫ (assocInv S R S' ⊗ₘ 𝟙 R')

/-- The letterwise mirror of `cyclicShiftBCFive₂` (lower module Region6f5c1f). -/
abbrev cyclicShiftMirrorBCFive₂ (R R' S S' : B) :
    ((S ⊗ R) ⊗ S') ⊗ R' ⟶ (R ⊗ (S ⊗ S')) ⊗ R' :=
  ((braid S R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R') ≫ (assoc R S S' ⊗ₘ 𝟙 R')

/-- The letterwise mirror of `cyclicShiftBCPre₉` (lower module Region6f5c1f). -/
abbrev cyclicShiftMirrorBCPre₉ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (S ⊗ S') ⊗ (R' ⊗ R) :=
  cyclicShiftMirrorBHPre₄' R R' S S' ≫ assoc (S ⊗ S') R' R

/-- The letterwise mirror of `cyclicShiftBCFar₀` (lower module Region6f5c1f). -/
abbrev cyclicShiftMirrorBCFar₀ (R R' S S' : B) :
    (S ⊗ S') ⊗ (R' ⊗ R) ⟶ (S' ⊗ S) ⊗ (R ⊗ R') :=
  (braid S S' ⊗ₘ 𝟙 (R' ⊗ R)) ≫ (𝟙 (S' ⊗ S) ⊗ₘ braid R' R)

/-- The letterwise mirror of `cyclicShiftBCSixA` (lower module Region6f5c1f). -/
def cyclicShiftMirrorBCSixA (R R' S S' : B) :
    cyclicShiftMirrorBCTail₅ R R' S S' ≅ assocInv S' S (R ⊗ R') ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≫ cyclicShiftMirrorBCSuf₆ R R' S S' :=
  cyclicShiftMirrorBCSix R R' S S' ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCYbA` (lower module Region6f5c1f). -/
def cyclicShiftMirrorBCYbA (R R' S S' : B) :
    cyclicShiftMirrorBWin₁₁Yb R R' S S' ≅ ((braid S' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 R') ≫ cyclicShiftMirrorBCFive₁ R R' S S' ≫ cyclicShiftMirrorBCFive₂ R R' S S' :=
  tensorRightIso₆₆ (breenFramedIsoMirrorR S' S R) R' ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCSevenA` (lower module Region6f5c1f). -/
def cyclicShiftMirrorBCSevenA (R R' S S' : B) :
    cyclicShiftMirrorBCFive₂ R R' S S' ≫ cyclicShiftMirrorBCSuf₆ R R' S S' ≅
      cyclicShiftMirrorBCSeven₁ R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorBCSeven R R' S S'

/-- The letterwise mirror of `cyclicShiftBCNineA` (lower module Region6f5c1f). -/
def cyclicShiftMirrorBCNineA (R R' S S' : B) :
    cyclicShiftMirrorBCLeft₈ R R' S S' ≫ cyclicShiftMirrorBCMid R R' S S' ≅
      cyclicShiftMirrorBCPre₉ R R' S S' ≫ cyclicShiftMirrorBCFar₀ R R' S S' ≫ assoc S' S (R ⊗ R') :=
  cyclicShiftMirrorBCNine R R' S S' ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `cyclicShiftBCTenA` (lower module Region6f5c1f). -/
def cyclicShiftMirrorBCTenA (R R' S S' : B) :
    cyclicShiftMirrorBCPre₉ R R' S S' ≫ (𝟙 (S ⊗ S') ⊗ₘ braid R' R) ≫ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBCFive₁ R R' S S' ≫ cyclicShiftMirrorBCSeven₁ R R' S S' ≅
      cyclicShiftMirrorOpenWord₅Fr R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftMirrorBCTen R R' S S'

/-- The letterwise mirror of `cyclicShiftBCWinA` (lower module Region6f5c1f). -/
def cyclicShiftMirrorBCWinA (R R' S S' : B)
    (W : (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≅ assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBWin₁₁Five R R' S S') :
    (braid S S' ⊗ₘ 𝟙 (R ⊗ R')) ≫ assocInv (S' ⊗ S) R R' ≫ cyclicShiftMirrorBWin₁₁Yb R R' S S' ≅
      assocInv (S ⊗ S') R R' ≫ cyclicShiftMirrorBCFive₁ R R' S S' ≫ cyclicShiftMirrorBCFive₂ R R' S S' :=
  W ≪⊗≫ Iso.refl _

/-- The letterwise mirror of `bhTail_eq_src` (lower module Region6f5c1f). -/
theorem bhTailMirror_eq_src (R R' S S' : B) :
    cyclicShiftMirrorBHStep₆ R R' S S' ≪≫ cyclicShiftMirrorBHStep₇ R R' S S' ≪≫ cyclicShiftMirrorBHStep₈ R R' S S' ≪≫ cyclicShiftMirrorBHStep₉ R R' S S' ≪≫ cyclicShiftMirrorBHStep₁₀ R R' S S' =
      Iso.refl _ ≪⊗≫ blockReorderSrc (cyclicShiftMirrorBCSixA R R' S S') (cyclicShiftMirrorBCYbA R R' S S') (cyclicShiftMirrorBCSevenA R R' S S') (cyclicShiftMirrorBCEight R R' S S') (cyclicShiftMirrorBCNineA R R' S S') ((assocUnit S' S (R ⊗ R')).symm) (braidInterchange S R' S' R) (cyclicShiftMirrorBCKill R R' S S') (cyclicShiftMirrorBCTenA R R' S S') ≪⊗≫
      Iso.refl _ := by
  rw [bhStepMirror₆_eq_core, bhStepMirror₇_eq_core, bhStepMirror₈_eq_core, bhStepMirror₉_eq_core, bhStepMirror₁₀_eq_core]
  ext
  simp only [blockReorderSrc, cyclicShiftMirrorBCSixA, cyclicShiftMirrorBCYbA, cyclicShiftMirrorBCSevenA, cyclicShiftMirrorBCNineA, cyclicShiftMirrorBCTenA, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace

