import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1c

/-!
# Region 6f₄f-D of the MIRROR mate identity: the canonical reduction `Redᵐ(Wordᵐ₅)` of `Wordᵐ₅` — the definitions

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f4fD` (md5 f7b2bde6; CS's `P0_M_A_REGIONS.md` §(C), `P0_M_B_REGIONS.md`). The mirror
reduction `cyclicShiftMirrorReduce₅` (SU2's Region6f1cᵐ) reduces `Wordᵐ₅` by `s1ᵐ … s6ᵐ`; the canonical form `cyclicShiftMirrorRedWord₅` keeps `s1ᵐ`, `s2ᵐ`,
`s6ᵐ` and replaces `s3ᵐ–s5ᵐ` by `cyclicShiftMirrorRedMiddle₅` = far move, inverse Yang–Baxter, kill, in the mirror bricks' own cells:

* `cyclicShiftMirrorRedFrame₅A`: `assocInvNat (braid R' S) (𝟙 S') (𝟙 R)` with `tensorIdRight`, the mirror frame F, `assocNat (𝟙 S) (𝟙 R') (braid S' R)` with
  `tensorIdLeft`;
* `cyclicShiftMirrorRedFar₅`: the far move `braidInterchange R' S' S R` (the mirror image of `(braidInterchange R S S' R').symm`);
* `cyclicShiftMirrorRedFrame₅B`: the mirror frame E, `assocInvNat (𝟙 S) (braid R' R) (𝟙 S')`, the unit pair, `pentRev S R' R S'`, the mirror unit cell
  `(assocUnit S R' (R ⊗ S')).symm`, `assocInvNat (braid R' S) (𝟙 R) (𝟙 S')` with `tensorIdRight`;
* `cyclicShiftMirrorRedYBi₅`: `(breenFramedIsoMirrorR R' S R).symm` under `− ⊗ S'` (`tensorRightIso₆₆`);
* `cyclicShiftMirrorRedKill₅`: `whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S'`.

The intermediate words `cyclicShiftMirrorRedW₅a–d` are abbrevs; every cell is a definition. The theorem `reduceMirror₅_eq_red` is in Region6f4fᵐ.
ASYMMETRY with the lower module: the mirror node's `cyclicShiftMirrorOpenWord₅` is not the letterwise image of `cyclicShiftOpenWord₅` (that image is
SU2's `cyclicShiftMirrorOpenWord₅Fr`), and `cyclicShiftMirrorReduce₅` begins with the frame change `cyclicShiftMirrorFrame₅`; so does
`cyclicShiftMirrorRedWord₅` (the one cell that is not a transcription).
A letterwise transcription (generator `BB/cs/s3/gen_region.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `assocNat ↔ assocInvNat`, `tensorIdLeft ↔ tensorIdRight`, `pentagonator ↔ pentRev`, `whiskerLeftEquiv* X ε ↦ whiskerRightEquiv* εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`, `syllepsis X Y ↦ syllepsis Y X`, `braidInterchange X Y Z W ↦ (braidInterchange W Z Y X).symm`, `tensorLeftIso₆₆ X e ↦ tensorRightIso₆₆ eᵐ X`, `breenFramedIsoMirror X Y Z ↦ breenFramedIsoMirrorR Z Y X`, `cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letterwise mirror of `cyclicShiftRedW₅a` (lower module Region6f4fD). -/
abbrev cyclicShiftMirrorRedW₅a (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) ≫ (𝟙 (S ⊗ R') ⊗ₘ braid S' R) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- The letterwise mirror of `cyclicShiftRedW₅b` (lower module Region6f4fD). -/
abbrev cyclicShiftMirrorRedW₅b (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- The letterwise mirror of `cyclicShiftRedW₅c` (lower module Region6f4fD). -/
abbrev cyclicShiftMirrorRedW₅c (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ ((braid R' S ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- The letterwise mirror of `cyclicShiftRedW₅d` (lower module Region6f4fD). -/
abbrev cyclicShiftMirrorRedW₅d (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- The letterwise mirror of `cyclicShiftRedFrame₅A` (lower module Region6f4fD). -/
def cyclicShiftMirrorRedFrame₅A (R R' S S' : B) :
    cyclicShiftMirrorWord₅₂ R R' S S' ≅ cyclicShiftMirrorRedW₅a R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso ((assocInvNat (braid R' S) (𝟙 S') (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' S) S' R) (assocInv (S ⊗ R') S' R)) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R))) (whiskerRightIso (cyclicShiftMirrorFrameF R R' S S') ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((braid R' S ⊗ₘ 𝟙 (S' ⊗ R))) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R') (braid S' R)).symm ≪≫ whiskerRightIso (tensorIdLeft S R' (braid S' R)) (assoc S R' (R ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRedFar₅` (lower module Region6f4fD). -/
def cyclicShiftMirrorRedFar₅ (R R' S S' : B) :
    cyclicShiftMirrorRedW₅a R R' S S' ≅ cyclicShiftMirrorRedW₅b R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (braidInterchange R' S' S R) (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRedFrame₅B` (lower module Region6f4fD). -/
def cyclicShiftMirrorRedFrame₅B (R R' S S' : B) :
    cyclicShiftMirrorRedW₅b R R' S S' ≅ cyclicShiftMirrorRedW₅c R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorFrameE R R' S S') (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S')) (whiskerRightIso (assocInvNat (𝟙 S) (braid R' R) (𝟙 S')) ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S').symm (((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (pentRev S R' R S') ((assoc S R' R ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S'))) (whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R' S) R S').symm (assocInv (S ⊗ R') R S') ≪≫ assocInvNat (braid R' S) (𝟙 R) (𝟙 S')) ((assoc S R' R ⊗ₘ 𝟙 S') ≫ ((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRedYBi₅` (lower module Region6f4fD). -/
def cyclicShiftMirrorRedYBi₅ (R R' S S' : B) :
    cyclicShiftMirrorRedW₅c R R' S S' ≅ cyclicShiftMirrorRedW₅d R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S R).symm S') (((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRedKill₅` (lower module Region6f4fD). -/
def cyclicShiftMirrorRedKill₅ (R R' S S' : B) :
    cyclicShiftMirrorRedW₅d R R' S S' ≅ cyclicShiftMirrorWord₅₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S') (assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- The letterwise mirror of `cyclicShiftRedMiddle₅` (lower module Region6f4fD). -/
def cyclicShiftMirrorRedMiddle₅ (R R' S S' : B) :
    cyclicShiftMirrorWord₅₂ R R' S S' ≅ cyclicShiftMirrorWord₅₅ R R' S S' :=
  cyclicShiftMirrorRedFrame₅A R R' S S' ≪≫ cyclicShiftMirrorRedFar₅ R R' S S' ≪≫ cyclicShiftMirrorRedFrame₅B R R' S S' ≪≫ cyclicShiftMirrorRedYBi₅ R R' S S' ≪≫ cyclicShiftMirrorRedKill₅ R R' S S'

/-- The canonical reduction of `Wordᵐ₅`: the frame change `cyclicShiftMirrorFrame₅`, then `s1ᵐ ≪≫ s2ᵐ ≪≫ cyclicShiftMirrorRedMiddle₅ ≪≫ s6ᵐ`
(the mirror of `cyclicShiftRedWord₅`; the frame change is the mirror chain's, as in `cyclicShiftMirrorReduce₅`). -/
def cyclicShiftMirrorRedWord₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  cyclicShiftMirrorFrame₅ R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step1 R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step2 R R' S S' ≪≫
    cyclicShiftMirrorRedMiddle₅ R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step6 R R' S S'

end BraidedMonoidalBicategory
end Cattrace

