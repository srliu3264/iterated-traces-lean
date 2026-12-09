import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f0
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1a

/-!
# Region 6f₁c (mirror): the canonical reduction of `Word₅ᵐ` (Mᵐ's fully opened `Pᵐ ⊙ g'ᵐ`) to the mirror's minimal word

Part module of `lem_cyclic_shift_braiding_syllepsis_compat`, mirror chain (G1 hand SU2, 2026-11-18; the term-level mirror of CS's Region6f1b
b1f182c1 by BB's dictionary — tools/mirror_term.py in SU2's sandbox). The term-level mirror of CS's Region6f1c 51125346 (`cyclicShiftReduce₅`, six moves s1 … s6) by the same tool and dictionary:
`cyclicShiftMirrorOpenWord₅ R R' S S'` (`Pᵐ`'s crossings `R'/S, R'/S', R'/R`, then `g'ᵐ` S-first) reduces to `cyclicShiftMirrorMinWord` by s1ᵐ … s6ᵐ
(frame Dᵐ and `(breenFramedIsoMirrorR R' S' R).symm` under `S ⊗ −`; the kill of `{S', R'}`; frame Eᵐ and `breenFramedIsoMirrorR S R' R` under `− ⊗ S'`;
frame Fᵐ and `braidInterchange R' S' S R`; the kill of `{S, R'}`; the final frame). What does not mirror textually: as in Region6f1bᵐ.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letter-by-letter mirror of the lower `cyclicShiftOpenWord₅`: the same `Pᵐ` part and crossings as BB's `cyclicShiftMirrorOpenWord₅`, with node F's
frame around `g'ᵐ` in the MIRRORED frame (`a•_{Vᵐ,R,R'} ⊙ (a_{S,S',R} ⊗ R') ⊙ a_{S,Zᵐ,R'}` in front, `a_{R,Qᵐ,S'} ⊙ (R ⊗ a_{R',S,S'}) ⊙ a•_{R,R',Vᵐ}` behind). -/
abbrev cyclicShiftMirrorOpenWord₅Fr (R R' S S' : B) : (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ (assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R') ≫ ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S')) ≫ (assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))

/-- The frame change from BB's `cyclicShiftMirrorOpenWord₅` to the mirrored frame: `pentVar₂Mirror S S' R R'` in front of `g'ᵐ`'s crossings,
`pentVar₁Mirror R R' S S'` behind; no braid content. -/
def cyclicShiftMirrorFrame₅ (R R' S S' : B) : cyclicShiftMirrorOpenWord₅ R R' S S' ≅ cyclicShiftMirrorOpenWord₅Fr R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R'))
      (whiskerRightIso (pentVar₂Mirror S S' R R').symm
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ assocInv R (R' ⊗ S) S' ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ strandBlockWord R' S S' R ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S')
      (pentVar₁Mirror R R' S S').symm ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftFrameD`: Frame D: `a_{W,S',S} ⊙ a_{R',R,V} ⊙ (R' ⊗ a•_{R,S',S}) ⊙ a•_{R',Z,S} ≅ a_{R',R,S'} ⊗ S` (the pentagonator inverted, two unit cells). -/
def cyclicShiftMirrorFrameD (R R' S S' : B) :
    assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R' ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≅ 𝟙 S ⊗ₘ assocInv S' R R' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentRev S S' R R').symm ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R') ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S S' R) R') (assoc S (S' ⊗ R) R')) ≪⊗≫
    whiskerLeftIso (𝟙 S ⊗ₘ assocInv S' R R') (assocCounit S (S' ⊗ R) R') ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₅₁`: Word₅ after s1. -/
abbrev cyclicShiftMirrorWord₅₁ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid R' S')) ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₅Step1`: s1: frame D, then `(breenFramedIsoMirrorR R' S' R).symm` on (d2, d3, d4) under `S ⊗ −`. -/
def cyclicShiftMirrorReduce₅Step1 (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅Fr R R' S S' ≅ cyclicShiftMirrorWord₅₁ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ (braid R' S' ⊗ₘ 𝟙 R)) ≫ (𝟙 S ⊗ₘ assoc S' R' R) ≫ (𝟙 S ⊗ₘ (𝟙 S' ⊗ₘ braid R' R))) (whiskerRightIso (cyclicShiftMirrorFrameD R R' S S') ((𝟙 S ⊗ₘ (braid S' R ⊗ₘ 𝟙 R')) ≫ (𝟙 S ⊗ₘ assoc R S' R') ≫ (𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R) (whiskerRightIso (tensorLeftIso₆₆ S (breenFramedIsoMirrorR R' S' R).symm) ((𝟙 S ⊗ₘ (𝟙 R ⊗ₘ braid S' R')) ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₅₂`: Word₅ after s2: the pair {S', R'} killed. -/
abbrev cyclicShiftMirrorWord₅₂ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₅Step2`: s2: the kill of `{S', R'}` by `syllepsis R' S'` through `S ⊗ (R ⊗ −)` (the two crossings are adjacent). -/
def cyclicShiftMirrorReduce₅Step2 (R R' S S' : B) :
    cyclicShiftMirrorWord₅₁ R R' S S' ≅ cyclicShiftMirrorWord₅₂ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S')) ≫ (𝟙 S ⊗ₘ assoc R R' S')) (whiskerRightIso (whiskerLeftEquivCounit S (whiskerLeftEquivCounit R (syllepsis R' S'))) (assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftFrameE`: Frame E: `(a•_{S',R',R} ⊗ S) ⊙ a_{S'⊗R',R,S} ⊙ a_{S',R',R⊗S} ≅ a_{S',R'⊗R,S} ⊙ (S' ⊗ a_{R',R,S})` (pentagonator inverted, a counit). -/
def cyclicShiftMirrorFrameE (R R' S S' : B) :
    (𝟙 S ⊗ₘ assoc R R' S') ≫ assocInv S R (R' ⊗ S') ≫ assocInv (S ⊗ R) R' S' ≅ assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 S ⊗ₘ assoc R R' S')) (pentRev S R R' S').symm ≪⊗≫
    whiskerRightIso (whiskerLeftEquivCounit S ((assocUnit R R' S').symm)) (assocInv S (R ⊗ R') S' ≫ (assocInv S R R' ⊗ₘ 𝟙 S')) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₅₃`: Word₅ after s3. -/
abbrev cyclicShiftMirrorWord₅₃ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₅Step3`: s3: frame E, `assocInvNat (𝟙 S) (braid R' R) (𝟙 S')`, the unit pair `(S' ⊗ a_{R,R',S}) ⊙ (S' ⊗ a•_{R,R',S})`, then
`breenFramedIsoMirrorR S R' R` (σ₁σ₂σ₁ → σ₂σ₁σ₂ on (R, R', S)) under `− ⊗ S'`. -/
def cyclicShiftMirrorReduce₅Step3 (R R' S S' : B) :
    cyclicShiftMirrorWord₅₂ R R' S S' ≅ cyclicShiftMirrorWord₅₃ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ (𝟙 S ⊗ₘ (braid R' R ⊗ₘ 𝟙 S'))) (whiskerRightIso (cyclicShiftMirrorFrameE R R' S S') (((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S')) (whiskerRightIso (assocInvNat (𝟙 S) (braid R' R) (𝟙 S')) ((assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S') (whiskerRightIso (whiskerRightEquivCounit (assocCounit S R' R) S').symm (((𝟙 S ⊗ₘ braid R' R) ⊗ₘ 𝟙 S') ≫ (assocInv S R R' ⊗ₘ 𝟙 S') ≫ ((braid S R ⊗ₘ 𝟙 R') ⊗ₘ 𝟙 S') ≫ (assoc R S R' ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (assocInv (R' ⊗ S) S' R ≫ ((braid R' S ⊗ₘ 𝟙 S') ⊗ₘ 𝟙 R) ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S')) (whiskerRightIso (tensorRightIso₆₆ (breenFramedIsoMirrorR S R' R) S') (assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftFrameF`: Frame F: `a_{R,S',R'⊗S} ⊙ (R ⊗ a•_{S',R',S}) ⊙ a•_{R,S'⊗R',S} ⊙ (a•_{R,S',R'} ⊗ S) ≅ a•_{Z,R',S}` (pentRev R S' R' S, a unit). -/
def cyclicShiftMirrorFrameF (R R' S S' : B) :
    assocInv (S ⊗ R') S' R ≫ (assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≅ assoc S R' (S' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') S' R) (pentagonator S R' S' R) ≪⊗≫
    whiskerRightIso (assocCounit (S ⊗ R') S' R) (assoc S R' (S' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₅₄`: Word₅ after s4. -/
abbrev cyclicShiftMirrorWord₅₄ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₅Step4`: s4: `assocInvNat (braid R' S) (𝟙 S') (𝟙 R)` (with `tensorIdLeft`), frame F, `assocNat (𝟙 S) (𝟙 R') (braid S' R)` (with `tensorIdRight`),
then `(braidInterchange R' S' S R)`. -/
def cyclicShiftMirrorReduce₅Step4 (R R' S S' : B) :
    cyclicShiftMirrorWord₅₃ R R' S S' ≅ cyclicShiftMirrorWord₅₄ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((assocInvNat (braid R' S) (𝟙 S') (𝟙 R)).symm ≪≫ whiskerRightIso (tensorIdRight (braid R' S) S' R) (assocInv (S ⊗ R') S' R)) ((assoc S R' S' ⊗ₘ 𝟙 R) ≫ assoc S (R' ⊗ S') R ≫ (𝟙 S ⊗ₘ assoc R' S' R) ≫ (𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) (whiskerRightIso (cyclicShiftMirrorFrameF R R' S S') ((𝟙 S ⊗ₘ (𝟙 R' ⊗ₘ braid S' R)) ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso (braid R' S ⊗ₘ 𝟙 (S' ⊗ R)) (whiskerRightIso ((assocNat (𝟙 S) (𝟙 R') (braid S' R)).symm ≪≫ whiskerRightIso (tensorIdLeft S R' (braid S' R)) (assoc S R' (R ⊗ S'))) ((𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerRightIso (braidInterchange R' S' S R) (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ assocInv S (R' ⊗ R) S' ≫ (assocInv S R' R ⊗ₘ 𝟙 S') ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftWord₅₅`: Word₅ after s5: the pair {S, R'} killed. -/
abbrev cyclicShiftMirrorWord₅₅ (R R' S S' : B) :
    (R' ⊗ S) ⊗ (S' ⊗ R) ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  (𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S')

/-- Mirror of CS's `cyclicShiftReduce₅Step5`: s5: the pentagon frame (`pentRev S R' R S'`, `assocCounit`), `assocInvNat (braid R' S) (𝟙 R) (𝟙 S')` (with `tensorIdLeft`),
then the kill of `{S, R'}` by `syllepsis R' S` through `(− ⊗ R) ⊗ S'`. -/
def cyclicShiftMirrorReduce₅Step5 (R R' S S' : B) :
    cyclicShiftMirrorWord₅₄ R R' S S' ≅ cyclicShiftMirrorWord₅₅ R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S')) ≫ assoc S R' (R ⊗ S')) (whiskerRightIso (pentRev S R' R S') (((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ (braid R' S ⊗ₘ 𝟙 (R ⊗ S'))) (whiskerRightIso ((assocUnit S R' (R ⊗ S')).symm) (assocInv (S ⊗ R') R S' ≫ ((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R)) (whiskerRightIso (whiskerRightIso (tensorIdRight (braid R' S) R S').symm (assocInv (S ⊗ R') R S') ≪≫ assocInvNat (braid R' S) (𝟙 R) (𝟙 S')) (((braid S R' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 S') ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S') (whiskerRightIso (whiskerRightEquivCounit (whiskerRightEquivCounit (syllepsis R' S) R) S') ((assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ assoc R (R' ⊗ S) S' ≫ (𝟙 R ⊗ₘ assoc R' S S') ≫ assocInv R R' (S ⊗ S'))) ≪⊗≫
    Iso.refl _

/-- Mirror of CS's `cyclicShiftReduce₅Step6`: s6: the final frame — `(S' ⊗ a•_{S,R',R}) ⊙ a•_{S',Q,R} ⊙ (a•_{S',S,R'} ⊗ R) ⊙ a_{V,R',R} ≅ a•_{S',S,W}` (pentRev S' S R' R, assocCounit). -/
def cyclicShiftMirrorReduce₅Step6 (R R' S S' : B) :
    cyclicShiftMirrorWord₅₅ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S')) (whiskerRightIso (pentagonator R R' S S') (assocInv R R' (S ⊗ S'))) ≪⊗≫
    whiskerLeftIso ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S') ((assocUnit R R' (S ⊗ S')).symm) ≪⊗≫
    Iso.refl ((𝟙 (R' ⊗ S) ⊗ₘ braid S' R) ≫ assocInv (R' ⊗ S) R S' ≫ (assoc R' S R ⊗ₘ 𝟙 S') ≫ ((𝟙 R' ⊗ₘ braid S R) ⊗ₘ 𝟙 S') ≫ (assocInv R' R S ⊗ₘ 𝟙 S') ≫ ((braid R' R ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')

/-- Mirror of CS's `cyclicShiftReduce₅`: The canonical reduction of `Word₅` to the minimal word: s1 … s6. -/
def cyclicShiftMirrorReduce₅ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₅ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  cyclicShiftMirrorFrame₅ R R' S S' ≪≫ cyclicShiftMirrorReduce₅Step1 R R' S S' ≪≫
    cyclicShiftMirrorReduce₅Step2 R R' S S' ≪≫
    cyclicShiftMirrorReduce₅Step3 R R' S S' ≪≫
    cyclicShiftMirrorReduce₅Step4 R R' S S' ≪≫
    cyclicShiftMirrorReduce₅Step5 R R' S S' ≪≫
    cyclicShiftMirrorReduce₅Step6 R R' S S'

end BraidedMonoidalBicategory
end Cattrace
