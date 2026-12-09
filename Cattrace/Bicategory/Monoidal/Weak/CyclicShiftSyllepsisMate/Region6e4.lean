import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e6z
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB5

/-!
# Region 6e₄ of the lower mate identity: `M₁₀ = M₁₁ = M₁₂` — `P` in G′'s framing (brick B5)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.4.3, step 6e₄; §7.4.5 for the shape of B5).
The last three cells of `Λ_L`'s core (`cyclicShiftLambdaLCore₁`, Region6e6z) are L2⁻¹ = `(varSrcFirst (assocUnit Z S R').symm (hexS Z S R')).symm`
(on `a_{Z,S,R'} ⊙ hexSTgt Z S R'`, the letters 6–7 of the word), `η⁻¹_{S,Z,R'}` (letters 3–4) and `cyclicShiftKillLStrand` (letters 2 and 5). Two
pinned interchanges move L2⁻¹ last, where its whiskers are `a•_{Z,S,R'}` and `P`'s tail `(a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}`: it is then SU2's
`(cyclicShiftOpenP R R' S S').symm` (Region6eB5), and brick B5 (`cyclicShiftOpenP_eq_blockStrandFramedToHex`) writes `cyclicShiftOpenP` as G′'s
`cyclicShiftFramedLast R R' S S' ≪≫ a_{R,S',Q} ◁ blockStrandFramedToHex R S' S R' ▷ a_{W,S',S}` followed by the two unit cells
`η⁻¹_{R,S',Q} ▷ _`, `ε⁻¹_{Z,S,R'} ▷ _`.

* `cyclicShiftLambdaLTail` — the three cells, verbatim (a suffix of `cyclicShiftLambdaLCore₁`, so the core is `prefix ≪⊗≫ tail` by `rfl`);
* `cyclicShiftLambdaLTail₁` — `η⁻¹`, the kill (re-whiskered), then `(cyclicShiftOpenP R R' S S').symm`; `lambdaLTail_eq₁` — PROVED
  (`whisker_exchange (assocUnit S Z R').inv _`, `whisker_exchange (cyclicShiftKillLStrand R R' S S').hom _`, coherence);
* `cyclicShiftLambdaLTail₂` — with `(B5's right-hand side).symm`; `lambdaLTail_eq₂` — PROVED (`rw [B5]`);
* `cyclicShiftLambdaLCore₂`, `cyclicShiftLambdaLCore₃`, `lambdaLCore_eq₂/₃` (suffix `rw` + `rfl`); `cyclicShiftMateStrand₈` (= `M₁₁`),
  `cyclicShiftMateStrand₉` (= `M₁₂`: `P` in G′'s framing at the END of `Λ_L`'s core), `mateStrand_eq₈/₉` — PROVED.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6e4.lean`).** Atom map as in 6a–6e₆z; L2⁻¹'s mirror is the `varSrcLast`/`hexR`
form of 6b's dictionary, `η⁻¹ ↦ ε⁻¹`, the kill's mirror is the mirror of `cyclicShiftKillLStrand` (6c); `cyclicShiftOpenP ↦` its mirror (BB's twin of SU2's
B5 module, `hexR` for `hexS`, `assocCounit` for `assocUnit`), B5 ↦ the mirror brick; the two interchanges are self-mirror (read from the other side).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The tail of `cyclicShiftLambdaLCore₁` (its last three cells, verbatim): L2⁻¹, `η⁻¹_{S,Z,R'}`, `cyclicShiftKillLStrand`. -/
def cyclicShiftLambdaLTail (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≅ cyclicShift R R' S S' :=
  whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R') :
        braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≅ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R').symm) ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- The same tail with L2⁻¹ moved last: `η⁻¹_{S,Z,R'}`, the kill, then `(cyclicShiftOpenP R R' S S').symm`. -/
def cyclicShiftLambdaLTail₁ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    (cyclicShiftOpenP R R' S S').symm ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1000000 in
/-- Two pinned interchanges: L2⁻¹ (on `a_{Z,S,R'} ⊙ hexSTgt Z S R'`) past `η⁻¹_{S,Z,R'}` and past the kill (on the letters to its left). -/
theorem lambdaLTail_eq₁ (R R' S S' : B) :
    cyclicShiftLambdaLTail R R' S S' = cyclicShiftLambdaLTail₁ R R' S S' := by
  ext
  simp only [cyclicShiftLambdaLTail, cyclicShiftLambdaLTail₁, cyclicShiftOpenP, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  calc _ = 𝟙 ((assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) ◁ ((assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') ◁ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ◁ ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R')).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≫ (assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((cyclicShiftKillLStrand R R' S S').hom ▷ ((braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ 𝟙 (cyclicShift R R' S S') := by bicategory
    _ = 𝟙 ((assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≫ 𝟙 ((S ⊗ (R ⊗ S')) ⊗ R') ◁ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ◁ ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R')).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((cyclicShiftKillLStrand R R' S S').hom ▷ ((braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ 𝟙 (cyclicShift R R' S S') := by rw [whisker_exchange (assocUnit S (R ⊗ S') R').inv]
    _ = 𝟙 ((assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ⊗≫
        assocInv (R ⊗ S') S R' ◁ (((braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ◁ ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R')).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ (cyclicShiftKillLStrand R R' S S').hom ▷ ((braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ 𝟙 (cyclicShift R R' S S') := by bicategory
    _ = 𝟙 ((assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) ◁ ((assocUnit S (R ⊗ S') R').inv ▷ ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((cyclicShiftKillLStrand R R' S S').hom ▷ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ 𝟙 (((R ⊗ S') ⊗ S) ⊗ R') ◁ ((varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R')).inv ▷ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ 𝟙 (cyclicShift R R' S S') := by rw [whisker_exchange (cyclicShiftKillLStrand R R' S S').hom]
    _ = _ := by bicategory

/-- `Λ_L`'s core with its tail reordered (`cyclicShiftLambdaLTail₁`): it ends with `(cyclicShiftOpenP R R' S S').symm`. -/
def cyclicShiftLambdaLCore₂ (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZHex R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    cyclicShiftLambdaLTail₁ R R' S S'

/-- `cyclicShiftLambdaLCore₁ = cyclicShiftLambdaLCore₂` up to the tail. -/
theorem lambdaLCore_eq₂ (R R' S S' : B) :
    cyclicShiftLambdaLCore₁ R R' S S' = cyclicShiftLambdaLCore₂ R R' S S' := by
  rw [cyclicShiftLambdaLCore₂, ← lambdaLTail_eq₁]
  rfl

/-- The tail with `cyclicShiftOpenP` in G′'s form (brick B5: `cyclicShiftFramedLast`, `blockStrandFramedToHex R S' S R'`, two unit cells), inverted. -/
def cyclicShiftLambdaLTail₂ (R R' S S' : B) :
    (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R' ≫ (braid S (R ⊗ S') ⊗ₘ 𝟙 R')) ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R')) (whiskerRightIso (assocUnit S (R ⊗ S') R').symm ((braid S (R ⊗ S') ⊗ₘ 𝟙 R') ≫ ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R') (whiskerRightIso (cyclicShiftKillLStrand R R' S S') ((assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R') ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    ((cyclicShiftFramedLast R R' S S' ≪≫
          whiskerLeftIso (assoc R S' (S ⊗ R'))
            (whiskerRightIso (blockStrandFramedToHex R S' S R') (assoc (R' ⊗ R) S' S))) ≪⊗≫
        whiskerRightIso (assocUnit R S' (S ⊗ R')).symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        whiskerRightIso (assocCounit (R ⊗ S') S R').symm
          (hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≪⊗≫
        Iso.refl (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ hexSTgt (R ⊗ S') S R' ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)).symm ≪⊗≫
    Iso.refl _

/-- Brick B5 inside the tail. -/
theorem lambdaLTail_eq₂ (R R' S S' : B) :
    cyclicShiftLambdaLTail₁ R R' S S' = cyclicShiftLambdaLTail₂ R R' S S' := by
  unfold cyclicShiftLambdaLTail₁ cyclicShiftLambdaLTail₂
  rw [cyclicShiftOpenP_eq_blockStrandFramedToHex]

/-- `Λ_L`'s core ending with `P`'s G′-framing (B5). -/
def cyclicShiftLambdaLCore₃ (R R' S S' : B) :
    assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R' ≫ (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S) ≅ cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (cyclicShiftSlideZHex R R' S S') ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ braid S ((R ⊗ S') ⊗ R')) (whiskerRightIso (assocUnit (R ⊗ S') R' S) ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R') (whiskerRightIso (assocCounit S (R ⊗ S') R').symm (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)))
    ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (braid (R ⊗ S') S ⊗ₘ 𝟙 R') ≫ assoc S (R ⊗ S') R' ≫ assocInv S (R ⊗ S') R') (whiskerRightIso (hexR S (R ⊗ S') R') (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ≪⊗≫
    cyclicShiftLambdaLTail₂ R R' S S'

/-- `cyclicShiftLambdaLCore₂ = cyclicShiftLambdaLCore₃` up to the tail. -/
theorem lambdaLCore_eq₃ (R R' S S' : B) :
    cyclicShiftLambdaLCore₂ R R' S S' = cyclicShiftLambdaLCore₃ R R' S S' := by
  rw [cyclicShiftLambdaLCore₃, ← lambdaLTail_eq₂]
  rfl

/-- `M₁₁`: `M₁₀` with `Λ_L`'s core ending with `(cyclicShiftOpenP).symm`. -/
def cyclicShiftMateStrand₈ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₂ R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₁₀ = M₁₁`. -/
theorem mateStrand_eq₈ (R R' S S' : B) :
    cyclicShiftMateStrand₇ R R' S S' = cyclicShiftMateStrand₈ R R' S S' := by
  unfold cyclicShiftMateStrand₇ cyclicShiftMateStrand₈
  rw [lambdaLCore_eq₂]

/-- `M₁₂`: `M₁₁` with `P` in G′'s framing (brick B5) — `P` in G′'s form at the END of `Λ_L`'s core. -/
def cyclicShiftMateStrand₉ (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫ cyclicShift S S' R R' ≅ cyclicShift R R' S S' ≫ braid (R' ⊗ R) (S' ⊗ S) :=
  whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftFramedLast S S' R R') ≪⊗≫
    whiskerRightIso (cyclicShiftOpenF R R' S S') (blockStrandFramed S R' R S' ≫ assoc (S' ⊗ S) R' R) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (cyclicShiftLambdaRCore₄ R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftLambdaLCore₃ R R' S S') (braid (R' ⊗ R) (S' ⊗ S)) ≪⊗≫
    Iso.refl _

/-- `M₁₁ = M₁₂`. -/
theorem mateStrand_eq₉ (R R' S S' : B) :
    cyclicShiftMateStrand₈ R R' S S' = cyclicShiftMateStrand₉ R R' S S' := by
  unfold cyclicShiftMateStrand₈ cyclicShiftMateStrand₉
  rw [lambdaLCore_eq₃]

end BraidedMonoidalBicategory
end Cattrace
