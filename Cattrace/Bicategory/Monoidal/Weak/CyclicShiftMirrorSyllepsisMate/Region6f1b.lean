import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a

/-!
# Region 6f₁b (mirror): the canonical reduction of `Word₀ᵐ` (Mᵐ's fully opened `f'ᵐ ⊙ P'ᵐ`) to the mirror's minimal word

Part module of `lem_cyclic_shift_braiding_syllepsis_compat`, mirror chain (G1 hand SU2, 2026-11-18; the term-level mirror of CS's Region6f1b
b1f182c1 by BB's dictionary — tools/mirror_term.py in SU2's sandbox). Strands in the mirror order `R' S S' R`; `cyclicShiftMirrorOpenWord₀ R R' S S'` is the
mirror image of the lower braid word (`f'ᵐ` L-first: `S/S'`, `S/R`, `R'/S'`, `R'/R`; `P'ᵐ`: `S'/R`, `S'/R'`, `S/S'` — the same seven crossings, read in
the mirror), `cyclicShiftMirrorMinWord` is `R` passing `S'`, `S`, `R'` from the right. The six moves are the mirror images of r1 … r6, move for move:

* r1ᵐ: frame Aᵐ (`pentVar₃Mirror S' R R' S`), then the Yang–Baxter cell `(breenFramedIsoMirrorR R' S' R).symm` under `− ⊗ S`;
* r2ᵐ: `assocNat (𝟙 R) (braid R' S') (𝟙 S)`, then the kill of `{S', R'}` by `syllepsis R' S'` through `R ⊗ (− ⊗ S)`;
* r3ᵐ: frame Bᵐ (`pentVar₂Mirror R' S' R S`), `assocInvNat (𝟙 R') (braid S' R) (𝟙 S)`, a unit pair, then `(breenFramedIsoMirrorR S S' R).symm` under `R' ⊗ −`;
* r4ᵐ: `pentRev R' R S' S`, `assocInvNat` at the two crossings, then `(braidInterchange R' S R S').symm` (`R'×R` past `S×S'`);
* r5ᵐ: `pentagonator R R' S' S`, `assocNat (𝟙 R) (𝟙 R') (braid S S')`, the kill of `{S', S}` by `syllepsis S S'` through `R ⊗ (R' ⊗ −)`, `assocUnit`;
* r6ᵐ: the final frame (`pentagonator R' S S' R`, `assocNat`/`assocInvNat` at the three crossings, `pentVar₂Mirror R' S R S'`, `pentRev R' R S S'`, units);
* `cyclicShiftMirrorReduce₀ := Step1 ≪≫ … ≪≫ Step6 : cyclicShiftMirrorOpenWord₀ ≅ cyclicShiftMirrorMinWord`.

Every step is a definition (typechecking only). What does not mirror textually: the Yang–Baxter cell (the library's `breenFramedIso` is not the mirror
of `breenFramedIsoMirror`; `breenFramedIsoMirrorR` of Region6f1aᵐ is), `pentVar₃ ↦ pentVar₃Mirror` (new), and `braidInterchange X Y Z W ↦
(braidInterchange W Z Y X).symm` (the cell is self-mirror up to inversion); the braid content is the mirror image move for move (same pairs killed,
`{S',R'}` then `{S',S}`; the Yang–Baxter and far-commutativity steps at the mirror positions).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter-by-letter mirror of the lower `cyclicShiftOpenWord₀`: the same crossings and the same `P'ᵐ` part as BB's
`cyclicShiftMirrorOpenWord₀`, but node F's frame around `f'ᵐ` in the MIRRORED frame — `a•_{Qᵐ,S',R} ⊙ (a_{R',S,S'} ⊗ R) ⊙ a_{R',Vᵐ,R}` in front and
`a_{S',Wᵐ,S} ⊙ (S' ⊗ a_{R,R',S}) ⊙ a•_{S',R,Qᵐ}` behind, where BB's word has node F's `blockBraidFront/Back R' S S' R`. The mirrored reduction steps
below start from this word. -/
abbrev cyclicShiftMirrorOpenWord₀Fr (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ≫ ((𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) ≫ (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S)) ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S')

/-- The frame change from BB's `cyclicShiftMirrorOpenWord₀` (node F at the mirror letters) to the mirrored frame: `pentVar₂Mirror R' S S' R` in
front (`a_{R',S,Zᵐ} ⊙ (R' ⊗ a•_{S,S',R}) ⊙ a•_{R',Vᵐ,R} ≅ a•_{Qᵐ,S',R} ⊙ (a_{R',S,S'} ⊗ R)`) and `pentVar₁Mirror S' R R' S` behind
(`a•_{S',Wᵐ,S} ⊙ (a•_{S',R,R'} ⊗ S) ⊙ a_{S'⊗R,R',S} ≅ (S' ⊗ a_{R,R',S}) ⊙ a•_{S',R,Qᵐ}`); no braid content. -/
def cyclicShiftMirrorFrame₀ (R R' S S' : B) : cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorOpenWord₀Fr R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentVar₂Mirror R' S S' R).symm
      (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S ≫ assocInv S' (R ⊗ R') S ≫ (assocInv S' R R' ⊗ₘ 𝟙 S) ≫ assoc (S' ⊗ R) R' S ≫ assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S) ≫ assoc S' (R ⊗ R') S)
      (whiskerRightIso (pentVar₁Mirror S' R R' S).symm (assocInv (S' ⊗ R) R' S ≫ strandBlockWord S' R R' S ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftFrameA`: Frame A: `blockBraidBack R S' S R' ⊙ a_{S,R',Z} ≅ S ⊗ a_{R',R,S'}`. -/
def cyclicShiftMirrorFrameA (R R' S S' : B) :
    assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S ≅ assocInv S' R R' ⊗ₘ 𝟙 S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S ≫ (𝟙 S' ⊗ₘ assoc R R' S) ≫ assocInv S' R (R' ⊗ S) ≫ assocInv (S' ⊗ R) R' S) (whiskerRightEquivCounit ((assocUnit S' R R').symm) S).symm ≪⊗≫
    whiskerLeftIso (assoc S' (R ⊗ R') S) (whiskerRightIso (pentVar₃Mirror S' R R' S).symm (assocInv S' R R' ⊗ₘ 𝟙 S)) ≪⊗≫
    whiskerRightIso ((assocUnit S' (R ⊗ R') S).symm) (assocInv S' R R' ⊗ₘ 𝟙 S) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₀₁`: Word₀ after r1: the YB move on `(R, S', R')` inside the `S`-whisker (c3, c4, c5 → σ₂σ₃σ₂ pattern). -/
abbrev cyclicShiftMirrorWord₀₁ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ ((𝟙 R ⊗ₘ braid R' S') ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₀Step1`: r1: frame A, then the YB cell `(breenFramedIsoMirrorR R' S' R).symm` under `− ⊗ S`. -/
def cyclicShiftMirrorReduce₀Step1 (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀Fr R R' S S' ≅ cyclicShiftMirrorWord₀₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ ((braid R' S' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S) ≫ (assoc S' R' R ⊗ₘ 𝟙 S) ≫ ((𝟙 S' ⊗ₘ braid R' R) ⊗ₘ 𝟙 S)) (whiskerRightIso (cyclicShiftMirrorFrameA R R' S S') (((braid S' R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S) ≫ (assoc R S' R' ⊗ₘ 𝟙 S) ≫ assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR R' S' R).symm S) (assoc R (S' ⊗ R') S ≫ (𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₀₂`: Word₀ after r2: the pair `{S', R'}` killed. -/
abbrev cyclicShiftMirrorWord₀₂ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₀Step2`: r2: `a•_{S,R'⊗S',R}` moved left of the crossing `(R ⊗ b_{S',R'}) ⊗ S` (`assocInvNat`), then the two crossings `R ⊗ (b_{S',R'} ⊗ S)`,
`R ⊗ (b_{R',S'} ⊗ S)` killed by `syllepsis R' S'` through the two whiskers. -/
def cyclicShiftMirrorReduce₀Step2 (R R' S S' : B) :
    cyclicShiftMirrorWord₀₁ R R' S S' ≅ cyclicShiftMirrorWord₀₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S)) (whiskerRightIso (assocNat (𝟙 R) (braid R' S') (𝟙 S)) ((𝟙 R ⊗ₘ (braid S' R' ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≫ ((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerRightEquivCounit (syllepsis R' S') S)) ((𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftFrameB`: Frame B: `a_{S⊗R,S',R'} ⊙ a_{S,R,S'⊗R'} ⊙ (S ⊗ a•_{R,S',R'}) ≅ (a_{S,R,S'} ⊗ R') ⊙ a_{S,R⊗S',R'}` (`pentVar₂Mirror R' S' R S` and a unit). -/
def cyclicShiftMirrorFrameB (R R' S S' : B) :
    assocInv R' S' (R ⊗ S) ≫ assocInv (R' ⊗ S') R S ≫ (assoc R' S' R ⊗ₘ 𝟙 S) ≅ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv R' S' (R ⊗ S)) (pentVar₂Mirror R' S' R S) ≪⊗≫
    whiskerRightIso (assocCounit R' S' (R ⊗ S)) ((𝟙 R' ⊗ₘ assocInv S' R S) ≫ assocInv R' (S' ⊗ R) S) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₀₃`: Word₀ after r3: the YB on `(R, S', S)` done under `R' ⊗ −`; the inserted `R' ⊗ a_{S,S',R}` and the moved `a_{S,S'⊗R,R'}` follow. -/
abbrev cyclicShiftMirrorWord₀₃ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ (𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₀Step3`: r3: frame B, `assocInvNat (𝟙 R') (braid S' R) (𝟙 S)` inverted, the unit pair `(a•_{S,S',R} ⊗ R') ⊙ (a_{S,S',R} ⊗ R')`, then the YB cell
`(breenFramedIsoMirrorR S S' R).symm` through the whisker `R' ⊗ −`. -/
def cyclicShiftMirrorReduce₀Step3 (R R' S S' : B) :
    cyclicShiftMirrorWord₀₂ R R' S S' ≅ cyclicShiftMirrorWord₀₃ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R))) (whiskerRightIso (cyclicShiftMirrorFrameB R R' S S') (((𝟙 R' ⊗ₘ braid S' R) ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S)) (whiskerRightIso (assocInvNat (𝟙 R') (braid S' R) (𝟙 S)).symm ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ (braid S S' ⊗ₘ 𝟙 R)) ≫ (𝟙 R' ⊗ₘ assoc S' S R) ≫ (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid S R)) ≫ (𝟙 R' ⊗ₘ assocInv S' R S) ≫ (𝟙 R' ⊗ₘ (braid S' R ⊗ₘ 𝟙 S))) (whiskerRightIso (whiskerLeftEquivCounit R' ((assocUnit R S' S).symm)).symm (assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) (whiskerRightIso (tensorLeftIso₆₆ R' (breenFramedIsoMirrorR S S' R).symm) ((𝟙 R' ⊗ₘ assocInv R S' S) ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₀₄`: Word₀ after r4: the crossings S'×S and R×R' interchanged (`(braidInterchange R' S R S').symm`), in the `(R⊗R') ⊗ (S'⊗S)` frame. -/
abbrev cyclicShiftMirrorWord₀₄ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₀Step4`: r4: the pentagonator `π_{S,S',R,R'}` re-brackets the frame, `assocNat` carries the two crossings into the `(R⊗R') ⊗ (S'⊗S)` frame
(with `tensorIdRight`/`tensorIdLeft` for the identity letters), then `(braidInterchange R' S R S').symm`. -/
def cyclicShiftMirrorReduce₀Step4 (R R' S S' : B) :
    cyclicShiftMirrorWord₀₃ R R' S S' ≅ cyclicShiftMirrorWord₀₄ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S'))) (whiskerRightIso (pentRev R' R S' S) (((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (assocInvNat (𝟙 R') (𝟙 R) (braid S S') ≪≫ whiskerLeftIso (assocInv R' R (S ⊗ S')) (tensorIdLeft R' R (braid S S'))) (assocInv (R' ⊗ R) S' S ≫ ((braid R' R ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 S) ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (𝟙 (R' ⊗ R) ⊗ₘ braid S S')) (whiskerRightIso ((assocInvNat (braid R' R) (𝟙 S') (𝟙 S)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' R) S' S) (assocInv (R ⊗ R') S' S)) ((assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso ((braidInterchange R' S R S').symm) (assocInv (R ⊗ R') S' S ≫ (assoc R R' S' ⊗ₘ 𝟙 S) ≫ assoc R (R' ⊗ S') S ≫ (𝟙 R ⊗ₘ assoc R' S' S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₀₅`: Word₀ after r5: the pair {S', S} killed; what remains of the tail is `a•_{V,R',R} ⊙ a_{V,R',R}` (killed too, `assocCounit`). -/
abbrev cyclicShiftMirrorWord₀₅ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))

/-- Mirror of CS's `cyclicShiftReduce₀Step5`: r5: the inverse pentagon frame (`pentRev R R' S' S` inverted, `(assocCounit (R'⊗R) S' S).symm`), `assocNat (𝟙 R) (𝟙 R') (braid S S')`
(with `tensorIdRight`), the kill `syllepsis S S'` through `R ⊗ (R' ⊗ −)`, and `(assocUnit R R' (S'⊗S)).symm`. -/
def cyclicShiftMirrorReduce₀Step5 (R R' S S' : B) :
    cyclicShiftMirrorWord₀₄ R R' S S' ≅ cyclicShiftMirrorWord₀₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S') ≫ assocInv (R ⊗ R') S' S) (whiskerRightIso (pentagonator R R' S' S) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ (𝟙 (R ⊗ R') ⊗ₘ braid S S')) (whiskerRightIso (assocCounit (R ⊗ R') S' S) (assoc R R' (S' ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) (whiskerRightIso (whiskerRightIso (tensorIdLeft R R' (braid S S')).symm (assoc R R' (S' ⊗ S)) ≪≫ assocNat (𝟙 R) (𝟙 R') (braid S S')) ((𝟙 R ⊗ₘ (𝟙 R' ⊗ₘ braid S' S)) ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')) ≫ assoc R R' (S ⊗ S')) (whiskerRightIso (whiskerLeftEquivCounit R (whiskerLeftEquivCounit R' (syllepsis S S'))) (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ (𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftFrameC`: (i) `F ⊙ (a•_{R,S',S} ⊗ R') ≅ a•_{Z,S,R'}` (pentRev R S' S R', assocUnit R S' Q). -/
def cyclicShiftMirrorFrameC (R R' S S' : B) :
    assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≅ assoc R' S (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R) (pentagonator R' S S' R) ≪⊗≫
    whiskerRightIso (assocCounit (R' ⊗ S) S' R) (assoc R' S (S' ⊗ R)) ≪⊗≫
    Iso.refl _

def cyclicShiftMirrorReduce₀Step6 (R R' S S' : B) :
    cyclicShiftMirrorWord₀₅ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorFrameC R R' S S') ((𝟙 R' ⊗ₘ (𝟙 S ⊗ₘ braid S' R)) ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerRightIso ((assocNat (𝟙 R') (𝟙 S) (braid S' R)).symm ≪≫ whiskerRightIso (tensorIdLeft R' S (braid S' R)) (assoc R' S (R ⊗ S'))) ((𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S')) ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S') ≫ (𝟙 R' ⊗ₘ (braid S R ⊗ₘ 𝟙 S'))) (whiskerRightIso ((assocCounit R' (R ⊗ S) S').symm) ((𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assoc R' S (R ⊗ S') ≫ (𝟙 R' ⊗ₘ assocInv S R S')) (whiskerRightIso (assocInvNat (𝟙 R') (braid S R) (𝟙 S')) (assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (pentVar₂Mirror R' S R S').symm (((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S')))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S') ≫ (braid R' R ⊗ₘ 𝟙 (S ⊗ S'))) ((assocCounit (R ⊗ R') S S').symm) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S') ≫ assocInv R' R (S ⊗ S')) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R' R) S S').symm (assocInv (R ⊗ R') S S') ≪≫ assocInvNat (braid R' R) (𝟙 S) (𝟙 S')) (assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S' ≫ (𝟙 R' ⊗ₘ assoc R S S')) (whiskerRightIso (pentRev R' R S S').symm (((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ assoc R' (R ⊗ S) S') (whiskerRightIso (whiskerLeftEquivCounit R' ((assocUnit R S S').symm)) (assocInv R' (R ⊗ S) S' ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S')) (whiskerRightIso ((assocUnit R' (R ⊗ S) S').symm) ((assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')
  -- lower comments: -- (i) | -- (ii) the crossing R×S' out of the frame | -- (iii-a) the crossing R×S into the `S' ⊗ −` frame | -- (iii-b) pentVar₂ | -- (iii-c) the crossing R×R' into the `S' ⊗ (S ⊗ −)` frame | -- the pentagon frame `a•_{S',S⊗R,R'} ⊙ (a•_{S',S,R} ⊗ R') ⊙ a_{V,R,R'} ⊙ a_{S',S,R⊗R'} ≅ S' ⊗ a_{S,R,R'}`

/-- Mirror of CS's `cyclicShiftReduce₀`: The canonical reduction of `Word₀` to the minimal word: r1 … r6. -/
def cyclicShiftMirrorReduce₀ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  cyclicShiftMirrorFrame₀ R R' S S' ≪≫ cyclicShiftMirrorReduce₀Step1 R R' S S' ≪≫
    cyclicShiftMirrorReduce₀Step2 R R' S S' ≪≫
    cyclicShiftMirrorReduce₀Step3 R R' S S' ≪≫
    cyclicShiftMirrorReduce₀Step4 R R' S S' ≪≫
    cyclicShiftMirrorReduce₀Step5 R R' S S' ≪≫
    cyclicShiftMirrorReduce₀Step6 R R' S S'

end BraidedMonoidalBicategory
end Cattrace
