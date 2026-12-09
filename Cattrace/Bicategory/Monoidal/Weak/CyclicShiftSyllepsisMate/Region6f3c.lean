import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3b

/-!
# Region 6f₃c: the M-half, Stage 2, P2.2b — slide_Z's letter preparation exposed; FB's LHS `cyclicShiftFPartKZ`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.5.D''''). Inside `cyclicShiftSlideZHex` the first
four cells — `(tlWhisk S μ_Z)⁻¹`, two tensorator unfusions, `tlWhisk S (hexS R S' R')` — prepare the letter `S ⊗ b_{Z,R'}` as
`(S ⊗ a_{R,S',R'}) ⊙ (S ⊗ hexSTgt R S' R') ⊙ (S ⊗ a_{R',R,S'})` before any strand of `S` slides; only the slide of `S ⊗ a_{R',R,S'}` (on the letter after)
is interleaved, and one interchange (`squarePaste_whiskerRight_trans`, generic) puts it after. The four cells are `cyclicShiftSlideZPrep`, the partner of
the second-stage re-closing of `S ⊗ b_{Z,R'}` in `cyclicShiftFPart`; with `cyclicShiftKillLOpen` (Region6f3b) they form FB's LHS `cyclicShiftFPartKZ`.

* `squarePaste_whiskerRight_trans` (generic: a whiskered iso in front of the first square passes the second square);
* `cyclicShiftSlideZPrep`, `cyclicShiftSlideZHexRest`, `slideZHex_eq_prep`;
* `cyclicShiftLambdaLCoreΦ₂`, `cyclicShiftLambdaLCore₃Pre₃`, `lambdaLCore₃Pre₂_eq₃`; `cyclicShiftMiddlePSide₃`, `middlePSide₂_eq₃`;
* `cyclicShiftFPartKZ` (FB's LHS, SU2's brick `fPartKZ_eq_frame` is about it), `cyclicShiftMiddleM₉ : Word₀ ≅ Word₅`, `middleM_eq₉` — PROVED.

Mirror (BB) / Θ-half (CR): the same split of the slide's hex form at the mirrored / Θ letters.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

omit [SymmetricMonoidalBicategoryWeak B] in
/-- A whiskered iso `δ ▷ w'` in front of the first square of a pasting passes the second square (which acts on the letter after). -/
theorem squarePaste_whiskerRight_trans {X X' X'' Y Y' Y'' : B} {a a₂ : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (δ : a ≅ a₂) (σ : a₂ ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerRightIso δ w' ≪≫ σ) τ = whiskerRightIso (whiskerRightIso δ b) w'' ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom]
  calc _ = 𝟙 ((a ≫ b) ≫ w'') ⊗≫ (a ◁ τ.hom ≫ δ.hom ▷ (w' ≫ b')) ⊗≫ σ.hom ▷ b' ⊗≫ 𝟙 (w ≫ (a' ≫ b')) := by bicategory
    _ = 𝟙 ((a ≫ b) ≫ w'') ⊗≫ (δ.hom ▷ (b ≫ w'') ≫ a₂ ◁ τ.hom) ⊗≫ σ.hom ▷ b' ⊗≫ 𝟙 (w ≫ (a' ≫ b')) := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- slide_Z's letter preparation: `(tlWhisk S μ_Z)⁻¹`, the two unfusions, `tlWhisk S (hexS R S' R')` — from `S ⊗ b_{Z,R'}` to
`(S ⊗ a_{R,S',R'}) ⊙ (S ⊗ hexSTgt R S' R') ⊙ (S ⊗ a_{R',R,S'})`. The partner of the re-closing of `S ⊗ b_{Z,R'}` (FB). -/
def cyclicShiftSlideZPrep (R R' S S' : B) :
    (𝟙 S ⊗ₘ braid (R ⊗ S') R') ≅ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S') :=
  (tlWhisk S (cyclicShiftSlideZLetter R R' S')).symm ≪≫
    (tensorLeftComp S (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S')).symm ≪≫
    whiskerLeftIso (𝟙 S ⊗ₘ assoc R S' R')
      ((tensorLeftComp S (hexSSrc R S' R') (assoc R' R S')).symm ≪≫ whiskerRightIso (tlWhisk S (hexS R S' R')) (𝟙 S ⊗ₘ assoc R' R S'))

/-- `cyclicShiftSlideZHex` after the preparation: the slides of the letters of `S ⊗ hexSTgt R S' R'`, of `S ⊗ a_{R',R,S'}` and `S ⊗ a_{R,S',R'}` across `S`,
the fusions, `(trWhisk (hexS R S' R') S)⁻¹` and `trWhisk μ_Z S` — the same cells as in `cyclicShiftSlideZHex`. -/
def cyclicShiftSlideZHexRest (R R' S S' : B) :
    ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S')) ≅ braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) :=
  squarePaste (braidNat (𝟙 S) (assoc R S' R'))
      (squarePaste
          (              (whiskerRightIso (tensorLeftComp S (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S'))).symm (braid S ((R' ⊗ R) ⊗ S')) ≪≫
                squarePaste (braidNat (𝟙 S) (𝟙 R ⊗ₘ braid S' R'))
                  (whiskerRightIso (tensorLeftComp S (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S')).symm (braid S ((R' ⊗ R) ⊗ S')) ≪≫
                    squarePaste (braidNat (𝟙 S) (assocInv R R' S')) (braidNat (𝟙 S) (braid R R' ⊗ₘ 𝟙 S')) ≪≫
                    whiskerLeftIso (braid S (R ⊗ (R' ⊗ S'))) (tensorRightComp (assocInv R R' S') (braid R R' ⊗ₘ 𝟙 S') S)) ≪≫
                whiskerLeftIso (braid S (R ⊗ (S' ⊗ R'))) (tensorRightComp (𝟙 R ⊗ₘ braid S' R') (assocInv R R' S' ≫ (braid R R' ⊗ₘ 𝟙 S')) S)) ≪≫
              whiskerLeftIso (braid S (R ⊗ (S' ⊗ R'))) (trWhisk (hexS R S' R') S).symm)
          (braidNat (𝟙 S) (assoc R' R S')) ≪≫
        whiskerLeftIso (braid S (R ⊗ (S' ⊗ R'))) (tensorRightComp (hexSSrc R S' R') (assoc R' R S') S)) ≪≫
    whiskerLeftIso (braid S ((R ⊗ S') ⊗ R')) (tensorRightComp (assoc R S' R') (hexSSrc R S' R' ≫ assoc R' R S') S) ≪≫
    whiskerLeftIso (braid S ((R ⊗ S') ⊗ R')) (trWhisk (cyclicShiftSlideZLetter R R' S') S)

set_option maxHeartbeats 1000000 in
/-- slide_Z's hex form is the preparation (whiskered by the braid) followed by the rest: one interchange of `tlWhisk S (hexS R S' R')` with the slide of
`S ⊗ a_{R',R,S'}` (`squarePaste_whiskerRight_trans`), then coherence. -/
theorem slideZHex_eq_prep (R R' S S' : B) :
    cyclicShiftSlideZHex R R' S S' =
      whiskerRightIso (cyclicShiftSlideZPrep R R' S S') (braid S (R' ⊗ (R ⊗ S'))) ≪≫ cyclicShiftSlideZHexRest R R' S S' := by
  unfold cyclicShiftSlideZHex
  rw [squarePaste_whiskerRight_trans]
  ext
  simp only [cyclicShiftSlideZPrep, cyclicShiftSlideZHexRest, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- `Φ` after slide_Z: `L3''⁻¹`, `L3'⁻¹`, `L3⁻¹`, `η⁻¹_{S,Z,R'}`. -/
def cyclicShiftLambdaLCoreΦ₂ (R R' S S' : B) :
    assoc S (R ⊗ S') R' ≫ (braid S ((R ⊗ S') ⊗ R') ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S)) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅ (braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ≪⊗≫
    Iso.refl _

/-- `Λ_L`'s core₃Pre after KillL's opening block and slide_Z's preparation: the rest of slide_Z's hex form, `Φ₂`, the kill's rest. -/
def cyclicShiftLambdaLCore₃Pre₃ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') ≫ (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅ assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZHexRest R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R'))) (cyclicShiftLambdaLCoreΦ₂ R R' S S') ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLRest R R' S S') (assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftLambdaLCore₃Pre₂` is slide_Z's preparation first (`slideZHex_eq_prep`; regrouping). -/
theorem lambdaLCore₃Pre₂_eq₃ (R R' S S' : B) :
    cyclicShiftLambdaLCore₃Pre₂ R R' S S' = Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (whiskerRightIso (cyclicShiftSlideZPrep R R' S S') (braid S (R' ⊗ (R ⊗ S')))) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫ cyclicShiftLambdaLCore₃Pre₃ R R' S S' := by
  unfold cyclicShiftLambdaLCore₃Pre₂ cyclicShiftLambdaLCore₃Pre₃ cyclicShiftLambdaLCoreΦ cyclicShiftLambdaLCoreΦ₂
  rw [slideZHex_eq_prep]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The P-side cells after KillL's opening block and slide_Z's preparation. -/
def cyclicShiftMiddlePSide₃ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') ≫ (((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) ≫ braid S (R' ⊗ (R ⊗ S'))) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S ≅ (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) :=
  Iso.refl _ ≪⊗≫ cyclicShiftLambdaLCore₃Pre₃ R R' S S' ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R') (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerRightIso (assocUnit R S' (S ⊗ R')) (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHexToHalf R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerRightIso (blockStrandHalfToWord R S' S R') (assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- `cyclicShiftMiddlePSide₂` is slide_Z's preparation first (`lambdaLCore₃Pre₂_eq₃`; regrouping). -/
theorem middlePSide₂_eq₃ (R R' S S' : B) :
    cyclicShiftMiddlePSide₂ R R' S S' = Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (whiskerRightIso (whiskerRightIso (cyclicShiftSlideZPrep R R' S S') (braid S (R' ⊗ (R ⊗ S')))) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫ cyclicShiftMiddlePSide₃ R R' S S' := by
  unfold cyclicShiftMiddlePSide₂ cyclicShiftMiddlePSide₃
  rw [lambdaLCore₃Pre₂_eq₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- FB's LHS: the f'-cells of `Y_M` (`cyclicShiftFPart`), KillL's opening block, slide_Z's preparation — from the fully opened `f'` with `P'`'s frame to
`a•_{Z,S,R'} ⊙ ((a_{R,S',S} ⊗ R') ⊙ H1 ⊙ (a_{S,R,S'} ⊗ R')) ⊙ a_{S,Z,R'} ⊙ ((S ⊗ a_{R,S',R'}) ⊙ (S ⊗ hexSTgt R S' R') ⊙ (S ⊗ a_{R',R,S'}))`.
SU2's brick `fPartKZ_eq_frame` says it is a frame cell (DESIGN57 §7.5.D''''). -/
def cyclicShiftFPartKZ (R R' S S' : B) :
    (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S') ≅
      assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R' ≫ ((𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ hexSTgt R S' R') ≫ (𝟙 S ⊗ₘ assoc R' R S')) :=
  cyclicShiftFPart R R' S S' ≪⊗≫ cyclicShiftKillLOpen R R' S S' ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ ((assoc R S' S ⊗ₘ 𝟙 R') ≫ (((𝟙 R ⊗ₘ braid S' S) ⊗ₘ 𝟙 R') ≫ (assocInv R S S' ⊗ₘ 𝟙 R') ≫ ((braid R S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R')) ≫ (assoc S R S' ⊗ₘ 𝟙 R')) ≫ assoc S (R ⊗ S') R') (cyclicShiftSlideZPrep R R' S S') ≪⊗≫ Iso.refl _

/-- `M₉`: `M₈` with FB's LHS `cyclicShiftFPartKZ` as one cell, the rest of the P-side after it. -/
def cyclicShiftMiddleM₉ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R')
      (whiskerLeftIso (assoc S R' (R ⊗ S')) (whiskerRightIso (blockStrandNestedRest S R' R S').symm (assoc (S' ⊗ S) R' R))) ≪⊗≫
    whiskerLeftIso ((blockBraidFront R S' S R' ≫ blockBraidWordR R S' S R' ≫ blockBraidBack R S' S R') ≫ assoc S R' (R ⊗ S')) (cyclicShiftPPart R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftFPartKZ R R' S S') ((braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ≫ hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≪⊗≫
    whiskerRightIso (cyclicShiftMiddlePSide₃ R R' S S') (blockBraidFront R' R S' S ≫ blockBraidHalfR R' R S' S ≫ blockBraidBack R' R S' S) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ blockStrandWord R S' S R' ≫ assoc (R' ⊗ R) S' S) (whiskerLeftIso (blockBraidFront R' R S' S) (whiskerRightIso (blockBraidHalfRToWordR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- P2.2b: `cyclicShiftMiddleM₈ = cyclicShiftMiddleM₉` (`middlePSide₂_eq₃`; regrouping). -/
theorem middleM_eq₉ (R R' S S' : B) : cyclicShiftMiddleM₈ R R' S S' = cyclicShiftMiddleM₉ R R' S S' := by
  unfold cyclicShiftMiddleM₈ cyclicShiftMiddleM₉ cyclicShiftFPartKZ
  rw [middlePSide₂_eq₃]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
