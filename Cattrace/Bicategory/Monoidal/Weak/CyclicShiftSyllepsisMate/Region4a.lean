import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms

/-!
# Region 4a of the lower mate identity: the half-mate `Λ_L` in opened form

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`; G1 hand CS, 2026-11-17, `lean/.sandbox/G1/direct_plans/CS/DESIGN45.md` §4a).
Letters `Z = R ⊗ S'`, `Q = S ⊗ R'`, `W = R' ⊗ R`, `V = S' ⊗ S`; `f = b_{Q,Z}`, `f' = b_{Z,Q}`; `P = cyclicShift R R' S S' = a•_{Z,S,R'} ⊙ P_rest` with
`P_rest = b_{Z⊗S,R'} ⊙ a•_{R',Z,S} ⊙ (a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S}`; `Θ_L = cyclicShiftBraidL R R' S S' : f ⊙ P ≅ Mid`.

* `cyclicShiftBraidLTail`: the factors L2–L5 of `Θ_L` (`CyclicShiftBraiding.lean` l. 93-119) as the `≪⊗≫`-chain they already form inside
  `Θ_L`; `cyclicShiftBraidL_eq_tail : Θ_L = Iso.refl _ ≪⊗≫ (L1 ≪⊗≫ Tail)` is `rfl` (`≪⊗≫` is right-associative). L1 is the opening of
  `f = b_{S⊗R',Z}` by `S_{S,R',Z}` varied along `a•_{S,R',Z}` (`varSrcFirst (assocUnit S R' Z).symm (hexS S R' Z)`).
* `cyclicShiftKitL : f' ⊙ (a_{S,R',Z} ⊙ S_{S,R',Z}-target) ⊙ P_rest ≅ P`: the KIT-opened syllepsis — insert `a•_{Z,S,R'} ⊙ a_{Z,S,R'}` in front
  (`(assocCounit Z S R')⁻¹`), open `a_{Z,S,R'} ⊙ f' ⊙ a_{S,R',Z} = hexRSrc Z S R'` by `R_{Z,S,R'}` into `hexRTgt Z S R' = (b_{Z,S} ⊗ R') ⊙ a ⊙ (S ⊗ b_{Z,R'})`,
  cancel `hexRTgt Z S R' ⊙ hexSTgt S R' Z` by the strand syllepses `syllepsisHexRStrands Z S R'` (`S ⊗ ν_{Z,R'}`, `(η_a)⁻¹`, `ν_{Z,S} ⊗ R'`;
  G4's `Cattrace.Bicategory.Monoidal.Weak.SyllepsisCounitForms`), leaving `a•_{Z,S,R'} ⊙ P_rest = P`.
* `lambdaL_eq` (REGION 4a): `Λ_L := (varSrcFirst ν_{Z,Q} Θ_L).symm = (f' ◁ Tail⁻¹) ≪⊗≫ cyclicShiftKitL` — the half-mate of `Θ_L` along `f`
  undoes L2–L5 and then is the kit-opened syllepsis.

**Proof (region 4a).** `Λ_L.hom = (f' ◁ Θ_L⁻¹) ; a°⁻¹ ; (ν_{Z,Q} ▷ P) ; l°` (`varSrcFirst` unfolded) and `Θ_L⁻¹ = Tail⁻¹ ; L1⁻¹` (glued), so after
cancelling `f' ◁ Tail⁻¹` it remains to show `(f' ◁ L1⁻¹) ; a°⁻¹ ; (ν_{Z,Q} ▷ P) ; l° = cyclicShiftKitL.hom`. The kit identity
`syllepsis_hexR_counit_form Z S R'` reads `(R_{Z,S,R'} ▷ hexSSrc) ; (hexRTgt ◁ S_{S,R',Z}) ; Strands = Bundle` with `Bundle = syllepsisHexRBundle Z S R'`
= `ν_{Z,Q}` framed by `a_{Z,S,R'}, a_{S,R',Z}` and their inverses (cancelled by `(assocUnit)⁻¹` twice); solve it for `Strands`, substitute into
`cyclicShiftKitL`: the `R_{Z,S,R'}` opening cancels, `hexRTgt ◁ S_{S,R',Z}⁻¹` closes the `S`-opened `f` back as in `L1⁻¹` (`varSrcFirst` unfolded is
`a_{S,R',Z} ◁ S_{S,R',Z}⁻¹` then the `(assocUnit S R' Z)⁻¹` cancellation — the inner cancellation of the Bundle), the Bundle's `ν_{Z,Q}` is the
`ν_{Z,Q} ▷ P`, and its outer cancellation `a_{Z,S,R'} ⊙ a•_{Z,S,R'}` against the inserted `a•_{Z,S,R'} ⊙ a_{Z,S,R'}` is the triangle identity of the
adjoint equivalence `a` at `(Z, S, R')` (`assocEquiv`). Every other step is the coherence of `B` (`bicategory`).

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region4a.lean`).** `Z ↦ Z^m = S' ⊗ R`, `Q ↦ Q^m = R' ⊗ S`; `f' = b_{Z,Q} ↦ f'^m = b_{Q^m,Z^m}`;
`Θ_L ↦ cyclicShiftMirrorBraidL R R' S S'` (its L1 is `varSrcFirst (assocCounit Z^m R' S) (hexR Z^m R' S)`, the tail its L2–L5, `CyclicShiftBraidingMirror.lean`
l. 99-132); `(assocCounit Z S R')⁻¹ ↦ (assocUnit R' S Z^m).hom` (insert `a_{R',S,Z^m} ⊙ a•_{R',S,Z^m}` in front); `hexR Z S R' ↦ hexS R' S Z^m`;
`syllepsisHexRStrands Z S R' ↦ syllepsisHexSStrands R' S Z^m`; the kit identity `syllepsis_hexR_counit_form Z S R' ↦ syllepsis_hexS_counit_form R' S Z^m`;
`varSrcFirst ν_{Z,Q} ↦ varSrcFirst ν_{Q^m,Z^m}` (`syllepsis (R' ⊗ S) (S' ⊗ R)`); `P_rest ↦ b_{R',S⊗Z^m} ⊙ a_{S,Z^m,R'} ⊙ (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',W^m}`
(the mirror `cyclicShiftMirror R R' S S' = a_{R',S,Z^m} ⊙ P^m_rest`). A transcription; the triangle identity of `a` is used at `(R', S, Z^m)`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The factors L2–L5 of `Θ_L = cyclicShiftBraidL R R' S S'` as the `≪⊗≫`-chain they form inside it (`CyclicShiftBraiding.lean` l. 93-119,
copied): from the L1-opened word `(a_{S,R',Z} ⊙ (S ⊗ b_{R',Z}) ⊙ a•_{S,Z,R'} ⊙ (b_{S,Z} ⊗ R')) ⊙ (b_{Z⊗S,R'} ⊙ a•_{R',Z,S}) ⊙ ((a•_{R',R,S'} ⊗ S) ⊙ a_{W,S',S})`
to `Mid`. -/
def cyclicShiftBraidLTail (R R' S S' : B) :=
    -- L2
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')) ≫ assocInv S (R ⊗ S') R' ≫
        (braid S (R ⊗ S') ⊗ₘ 𝟙 R'))
      (whiskerRightIso (varSrcFirst (assocUnit (R ⊗ S') S R').symm (hexS (R ⊗ S') S R'))
        ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L3: `R⁻¹`
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')) ≫ assocInv S (R ⊗ S') R')
      (whiskerRightIso (hexR S (R ⊗ S') R').symm
        (assocInv (R ⊗ S') R' S ≫ (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
          assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L3: the two cancellations
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')))
      (whiskerRightIso (assocCounit S (R ⊗ S') R')
        (braid S ((R ⊗ S') ⊗ R') ≫ assoc (R ⊗ S') R' S ≫ assocInv (R ⊗ S') R' S ≫
          (braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')) ≫ braid S ((R ⊗ S') ⊗ R'))
      (whiskerRightIso (assocUnit (R ⊗ S') R' S).symm
        ((braid (R ⊗ S') R' ⊗ₘ 𝟙 S) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ braid R' (R ⊗ S')))
      (whiskerRightIso (braidNat (𝟙 S) (braid (R ⊗ S') R')).symm
        ((assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    -- L5
    whiskerLeftIso (assoc S R' (R ⊗ S'))
      (whiskerRightIso (whiskerLeftEquivCounit S (syllepsis R' (R ⊗ S')))
        (braid S (R' ⊗ (R ⊗ S')) ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl (cyclicShiftMid R R' S S')

/-- `Θ_L` is L1 followed by the tail, literally (`≪⊗≫` is right-associative). -/
theorem cyclicShiftBraidL_eq_tail (R R' S S' : B) :
    cyclicShiftBraidL R R' S S' =
      Iso.refl _ ≪⊗≫
        (whiskerRightIso (varSrcFirst (assocUnit S R' (R ⊗ S')).symm (hexS S R' (R ⊗ S')))
          (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
            assoc (R' ⊗ R) S' S) ≪⊗≫
        cyclicShiftBraidLTail R R' S S') :=
  rfl

/-- The KIT-opened syllepsis of `f' = b_{Z,Q}` against the L1-opened word: insert `a•_{Z,S,R'} ⊙ a_{Z,S,R'}` in front by the counit of `a`, open
`a_{Z,S,R'} ⊙ b_{Z,Q} ⊙ a_{S,R',Z} = hexRSrc Z S R'` by `R_{Z,S,R'}`, cancel `hexRTgt Z S R' ⊙ hexSTgt S R' Z` by `syllepsisHexRStrands Z S R'`
(`S ⊗ ν_{Z,R'}`, `(η_a)⁻¹`, `ν_{Z,S} ⊗ R'`), leaving `a•_{Z,S,R'} ⊙ P_rest = P`. -/
def cyclicShiftKitL (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ≫
        (assoc S R' (R ⊗ S') ≫ hexSTgt S R' (R ⊗ S')) ≫
        (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
          assoc (R' ⊗ R) S' S) ≅
      cyclicShift R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocCounit (R ⊗ S') S R').symm
      (braid (R ⊗ S') (S ⊗ R') ≫ (assoc S R' (R ⊗ S') ≫ hexSTgt S R' (R ⊗ S')) ≫
        (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
          assoc (R' ⊗ R) S' S)) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R')
      (whiskerRightIso (hexR (R ⊗ S') S R')
        (hexSTgt S R' (R ⊗ S') ≫
          (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
            assoc (R' ⊗ R) S' S))) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ S') S R')
      (whiskerRightIso (syllepsisHexRStrands (R ⊗ S') S R')
        (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫
          assoc (R' ⊗ R) S' S)) ≪⊗≫
    Iso.refl _

/-- REGION 4a: the half-mate `Λ_L = (varSrcFirst ν_{Z,Q} Θ_L).symm : f' ⊙ Mid ≅ P` undoes L2–L5 of `Θ_L` and is then the kit-opened syllepsis.
Proof: the module docstring (the kit identity `syllepsis_hexR_counit_form Z S R'` solved for `Strands`, the triangle identity of `a` at `(Z, S, R')`,
coherence). -/
theorem lambdaL_eq (R R' S S' : B) :
    (varSrcFirst (syllepsis (R ⊗ S') (S ⊗ R')) (cyclicShiftBraidL R R' S S')).symm =
      whiskerLeftIso (braid (R ⊗ S') (S ⊗ R')) (cyclicShiftBraidLTail R R' S S').symm ≪⊗≫
        cyclicShiftKitL R R' S S' := by
  have hk := syllepsis_hexR_counit_form (R ⊗ S') S R'
  have hS : (syllepsisHexRStrands (R ⊗ S') S R').hom =
      hexRTgt (R ⊗ S') S R' ◁ (hexS S R' (R ⊗ S')).inv ≫ (hexR (R ⊗ S') S R').inv ▷ hexSSrc S R' (R ⊗ S') ≫
        (syllepsisHexRBundle (R ⊗ S') S R').hom := by
    rw [← hk]; simp
  have htri := assocEquiv_right_triangle_inv (R ⊗ S') S R'
  ext
  rw [cyclicShiftBraidL_eq_tail]
  simp only [Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.refl_inv,
    bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp, varSrcFirst]
  congr 1
  have hBundle : (syllepsisHexRBundle (R ⊗ S') S R').hom = (𝟙 _ ⊗≫ (assoc (R ⊗ S') S R' ≫ braid (R ⊗ S') (S ⊗ R')) ◁ ((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')) ⊗≫ assoc (R ⊗ S') S R' ◁ ((syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R') ⊗≫ (assocUnit (R ⊗ S') S R').inv ⊗≫ 𝟙 _) := by
    simp only [syllepsisHexRBundle, compCounit₂, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    bicategory
  simp only [cyclicShiftKitL, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    bicategoricalIsoComp, hS, hBundle]
  calc _ = 𝟙 _ ⊗≫ braid (R ⊗ S') (S ⊗ R') ◁ ((assoc S R' (R ⊗ S') ◁ (hexS S R' (R ⊗ S')).inv) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ braid (R ⊗ S') (S ⊗ R') ◁ (((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ braid (R ⊗ S') (S ⊗ R') ◁ ((assoc S R' (R ⊗ S') ◁ (hexS S R' (R ⊗ S')).inv) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ braid (R ⊗ S') (S ⊗ R') ◁ (((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ (((assocCounit (R ⊗ S') S R').inv ▷ assocInv (R ⊗ S') S R' ≫ (α_ (assocInv (R ⊗ S') S R') (assoc (R ⊗ S') S R') (assocInv (R ⊗ S') S R')).hom ≫ assocInv (R ⊗ S') S R' ◁ (assocUnit (R ⊗ S') S R').inv) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        rw [htri]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((R ⊗ S') ⊗ (S ⊗ R')) ◁ (braid (R ⊗ S') (S ⊗ R') ◁ ((assoc S R' (R ⊗ S') ◁ (hexS S R' (R ⊗ S')).inv) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ ((α_ (assoc S R' (R ⊗ S')) (assocInv S R' (R ⊗ S')) (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')).inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ (((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ ((λ_ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')).hom ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ (α_ (braid (S ⊗ R') (R ⊗ S')) (assocInv (R ⊗ S') S R') (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)).hom ≫ (α_ (braid (R ⊗ S') (S ⊗ R')) (braid (S ⊗ R') (R ⊗ S')) (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))).inv ≫ (syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ (λ_ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))).hom) ≫ (assocCounit (R ⊗ S') S R').inv ▷ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assocUnit (R ⊗ S') S R').inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((assocCounit (R ⊗ S') S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ (assoc S R' (R ⊗ S') ≫ hexSTgt S R' (R ⊗ S')) ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R') ◁ (braid (R ⊗ S') (S ⊗ R') ◁ ((assoc S R' (R ⊗ S') ◁ (hexS S R' (R ⊗ S')).inv) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ ((α_ (assoc S R' (R ⊗ S')) (assocInv S R' (R ⊗ S')) (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')).inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ (((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ ((λ_ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R')).hom ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ braid (R ⊗ S') (S ⊗ R') ◁ (α_ (braid (S ⊗ R') (R ⊗ S')) (assocInv (R ⊗ S') S R') (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)).hom ≫ (α_ (braid (R ⊗ S') (S ⊗ R')) (braid (S ⊗ R') (R ⊗ S')) (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))).inv ≫ (syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ≫ (λ_ (assocInv (R ⊗ S') S R' ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S))).hom)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assocUnit (R ⊗ S') S R').inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ (assoc S R' (R ⊗ S') ≫ hexSTgt S R' (R ⊗ S')) ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((hexRSrc (R ⊗ S') S R' ◁ (hexS S R' (R ⊗ S')).inv) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ (((assoc (R ⊗ S') S R' ≫ braid (R ⊗ S') (S ⊗ R')) ◁ ((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R'))) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assoc (R ⊗ S') S R' ◁ ((syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assocUnit (R ⊗ S') S R').inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ (assoc S R' (R ⊗ S') ≫ hexSTgt S R' (R ⊗ S')) ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ (((hexRSrc (R ⊗ S') S R' ◁ (hexS S R' (R ⊗ S')).inv ≫ (hexR (R ⊗ S') S R').hom ▷ hexSSrc S R' (R ⊗ S')) ≫ (hexR (R ⊗ S') S R').inv ▷ hexSSrc S R' (R ⊗ S')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ (((assoc (R ⊗ S') S R' ≫ braid (R ⊗ S') (S ⊗ R')) ◁ ((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R'))) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assoc (R ⊗ S') S R' ◁ ((syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assocUnit (R ⊗ S') S R').inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ (assocCounit (R ⊗ S') S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ (assoc S R' (R ⊗ S') ≫ hexSTgt S R' (R ⊗ S')) ≫ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((((hexR (R ⊗ S') S R').hom ▷ hexSTgt S R' (R ⊗ S') ≫ hexRTgt (R ⊗ S') S R' ◁ (hexS S R' (R ⊗ S')).inv) ≫ (hexR (R ⊗ S') S R').inv ▷ hexSSrc S R' (R ⊗ S')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ (((assoc (R ⊗ S') S R' ≫ braid (R ⊗ S') (S ⊗ R')) ◁ ((assocUnit S R' (R ⊗ S')).inv ▷ (braid (S ⊗ R') (R ⊗ S') ≫ assocInv (R ⊗ S') S R'))) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assoc (R ⊗ S') S R' ◁ ((syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ assocInv (R ⊗ S') S R')) ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ assocInv (R ⊗ S') S R' ◁ ((assocUnit (R ⊗ S') S R').inv ▷ (braid ((R ⊗ S') ⊗ S) R' ≫ assocInv R' (R ⊗ S') S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≫ assoc (R' ⊗ R) S' S)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory

end Cattrace
