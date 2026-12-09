import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1c

/-!
# Region 6f₄f-D: the canonical reduction `Red(Word₅)` of `Word₅` — the definitions

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand RB, 2026-11-18; CS's `P0_M_A_REGIONS.md` §(C) and `P0_M_B_REGIONS.md`,
item (C) `reduce₅_eq_red`). `cyclicShiftReduce₅` (Region6f1c) reduces `Word₅` by `s1 … s6`; in crossing words (after s2: `S×R' R×S' R×R' R×S R'×S`)
its s3, s4, s5 are `[YB(R;R',S)@2 ; F@0 ; K(S,R')@1]`. The canonical form `cyclicShiftRedWord₅` keeps s1, s2 and s6 and replaces s3–s5 by
`cyclicShiftRedMiddle₅ = [F@0 ; YBi(R;S,R')@1 ; K(S,R')@3]` in the bricks' own cells:

* `cyclicShiftRedFrame₅A` (frame): `assocNat (𝟙 R) (𝟙 S') (braid S R')` with `tensorIdLeft`, frame F (`cyclicShiftFrameF`), `assocInvNat (braid R S') (𝟙 R') (𝟙 S)`
  with `tensorIdRight` — s4's three frame cells, read on `Word₅₂`;
* `cyclicShiftRedFar₅` = F@0: `(braidInterchange R S S' R').symm` on the first two letters;
* `cyclicShiftRedFrame₅B` (frame): frame E (`cyclicShiftFrameE`), `assocNat (𝟙 S') (braid R R') (𝟙 S)`, the unit pair `(S' ⊗ a_{R,R',S}) ⊙ (S' ⊗ a•_{R,R',S})`,
  `pentagonator S' R R' S`, `assocCounit (S' ⊗ R) R' S`, `assocNat (𝟙 S') (𝟙 R) (braid S R')` with `tensorIdLeft` — s3's and s5's frame cells;
* `cyclicShiftRedYBi₅` = YBi(R;S,R')@1: `(breenFramedIsoMirror R S R').symm` under `S' ⊗ −` (`tensorLeftIso₆₆`) on letters 1–3 (six Lean letters);
* `cyclicShiftRedKill₅` = K(S,R')@3: `whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)` on `S' ⊗ (b_{S,R'} ⊗ R) ⊙ S' ⊗ (b_{R',S} ⊗ R)`.

YBi and K are the RIGHT side of `braid_kill_through_yangBaxter_second_eq R R' S` (BRK-K') read in the slot `S' ⊗ −`; s3's `breenFramedIsoMirror R R' S`
and s5's kill are its LEFT side there. The intermediate words are abbrevs; every cell is a definition. The theorem
`reduce₅_eq_red : cyclicShiftReduce₅ = cyclicShiftRedWord₅` is in Region6f4f.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `Word₅₂` after the frame A (s4's frame cells): `(𝟙 (R⊗S') ⊗ b_{S,R'}) ⊙ (b_{R,S'} ⊗ 𝟙 (R'⊗S)) ⊙ a•_{S'⊗R,R',S} ⊙ …`. -/
abbrev cyclicShiftRedW₅a (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (𝟙 (R ⊗ S') ⊗ₘ braid S R') ≫ (braid R S' ⊗ₘ 𝟙 (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- After the far move F@0: `(b_{R,S'} ⊗ 𝟙 (S⊗R')) ⊙ (𝟙 (S'⊗R) ⊗ b_{S,R'}) ⊙ a•_{S'⊗R,R',S} ⊙ …`. -/
abbrev cyclicShiftRedW₅b (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- After the frame B: the seven letters of BRK-K' at `(R, R', S)` under `S' ⊗ −`, between `(b_{R,S'} ⊗ 𝟙) ⊙ a_{S',R,S⊗R'}` and the tail. -/
abbrev cyclicShiftRedW₅c (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ (𝟙 R ⊗ₘ braid S R')) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- After YBi(R;S,R')@1: `Word₅₅` with the adjacent pair `S' ⊗ (b_{S,R'} ⊗ R) ⊙ S' ⊗ (b_{R',S} ⊗ R)` still in place. -/
abbrev cyclicShiftRedW₅d (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  (braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R

/-- Frame A: `assocNat (𝟙 R) (𝟙 S') (braid S R')` with `tensorIdLeft`, frame F, `assocInvNat (braid R S') (𝟙 R') (𝟙 S)` with `tensorIdRight`. -/
def cyclicShiftRedFrame₅A (R R' S S' : B) : cyclicShiftWord₅₂ R R' S S' ≅ cyclicShiftRedW₅a R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R) (𝟙 S') (braid S R')).symm ≪≫ whiskerRightIso (tensorIdLeft R S' (braid S R')) (assoc R S' (R' ⊗ S))) ((𝟙 R ⊗ₘ assocInv S' R' S) ≫ assocInv R (S' ⊗ R') S ≫ (assocInv R S' R' ⊗ₘ 𝟙 S) ≫ ((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ S') ⊗ₘ braid S R')) (whiskerRightIso (cyclicShiftFrameF R R' S S') (((braid R S' ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((𝟙 (R ⊗ S') ⊗ₘ braid S R')) (whiskerRightIso ((assocInvNat (braid R S') (𝟙 R') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R S') R' S) (assocInv (S' ⊗ R) R' S)) ((assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- F@0: the far move `(braidInterchange R S S' R').symm` of `S×R'` past `R×S'`. -/
def cyclicShiftRedFar₅ (R R' S S' : B) : cyclicShiftRedW₅a R R' S S' ≅ cyclicShiftRedW₅b R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (braidInterchange R S S' R').symm (assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S) ≫ (assocInv S' R' R ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R') R S ≫ assoc S' R' (R ⊗ S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    Iso.refl _

/-- Frame B: frame E, `assocNat (𝟙 S') (braid R R') (𝟙 S)`, the unit pair `(S' ⊗ a_{R,R',S}) ⊙ (S' ⊗ a•_{R,R',S})`, `pentagonator S' R R' S`,
`assocCounit (S' ⊗ R) R' S`, `assocNat (𝟙 S') (𝟙 R) (braid S R')` with `tensorIdLeft`. -/
def cyclicShiftRedFrame₅B (R R' S S' : B) : cyclicShiftRedW₅b R R' S S' ≅ cyclicShiftRedW₅c R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R R') ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftFrameE R R' S S') ((𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocNat (𝟙 S') (braid R R') (𝟙 S)) ((𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S ≫ (assoc S' R R' ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S) (whiskerRightIso (whiskerLeftEquivCounit S' (assocUnit R R' S).symm).symm ((𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R') ≫ assocInv (S' ⊗ R) R' S) (whiskerRightIso (pentagonator S' R R' S) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ (𝟙 (S' ⊗ R) ⊗ₘ braid S R')) (whiskerRightIso (assocCounit (S' ⊗ R) R' S) (assoc S' R (R' ⊗ S) ≫ (𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R'))) (whiskerRightIso (whiskerRightIso (tensorIdLeft S' R (braid S R')).symm (assoc S' R (R' ⊗ S)) ≪≫ assocNat (𝟙 S') (𝟙 R) (braid S R')) ((𝟙 S' ⊗ₘ assocInv R R' S) ≫ (𝟙 S' ⊗ₘ (braid R R' ⊗ₘ 𝟙 S)) ≫ (𝟙 S' ⊗ₘ assoc R' R S) ≫ (𝟙 S' ⊗ₘ (𝟙 R' ⊗ₘ braid R S)) ≫ (𝟙 S' ⊗ₘ assocInv R' S R) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- YBi(R;S,R')@1: `(breenFramedIsoMirror R S R').symm` under `S' ⊗ −`. -/
def cyclicShiftRedYBi₅ (R R' S S' : B) : cyclicShiftRedW₅c R R' S S' ≅ cyclicShiftRedW₅d R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R')) (whiskerRightIso (tensorLeftIso₆₆ S' (breenFramedIsoMirror R S R').symm) ((𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫ assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- K(S,R')@3: the kill of `{S, R'}` by `syllepsis S R'` through `S' ⊗ (− ⊗ R)`. -/
def cyclicShiftRedKill₅ (R R' S S' : B) : cyclicShiftRedW₅d R R' S S' ≅ cyclicShiftWord₅₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((braid R S' ⊗ₘ 𝟙 (S ⊗ R')) ≫ assoc S' R (S ⊗ R') ≫ (𝟙 S' ⊗ₘ assocInv R S R') ≫ (𝟙 S' ⊗ₘ (braid R S ⊗ₘ 𝟙 R')) ≫ (𝟙 S' ⊗ₘ assoc S R R') ≫ (𝟙 S' ⊗ₘ (𝟙 S ⊗ₘ braid R R')) ≫ (𝟙 S' ⊗ₘ assocInv S R' R)) (whiskerRightIso (whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)) (assocInv S' (S ⊗ R') R ≫ (assocInv S' S R' ⊗ₘ 𝟙 R) ≫ assoc (S' ⊗ S) R' R)) ≪⊗≫
    Iso.refl _

/-- The canonical middle `[F@0 ; YBi(R;S,R')@1 ; K(S,R')@3]` with its frames: `Word₅₂ ≅ Word₅₅`. -/
def cyclicShiftRedMiddle₅ (R R' S S' : B) : cyclicShiftWord₅₂ R R' S S' ≅ cyclicShiftWord₅₅ R R' S S' :=
  cyclicShiftRedFrame₅A R R' S S' ≪≫ cyclicShiftRedFar₅ R R' S S' ≪≫ cyclicShiftRedFrame₅B R R' S S' ≪≫
    cyclicShiftRedYBi₅ R R' S S' ≪≫ cyclicShiftRedKill₅ R R' S S'

/-- The canonical reduction of `Word₅`: `s1 ≪≫ s2 ≪≫ [F@0 ; YBi(R;S,R')@1 ; K(S,R')@3] ≪≫ s6`. -/
def cyclicShiftRedWord₅ (R R' S S' : B) : cyclicShiftOpenWord₅ R R' S S' ≅ cyclicShiftMinWord R R' S S' :=
  cyclicShiftReduce₅Step1 R R' S S' ≪≫ cyclicShiftReduce₅Step2 R R' S S' ≪≫ cyclicShiftRedMiddle₅ R R' S S' ≪≫
    cyclicShiftReduce₅Step6 R R' S S'

end BraidedMonoidalBicategory
end Cattrace
