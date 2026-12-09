import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1

/-!
# Region 6e, brick B3 of the lower mate identity: the Θ-side opening of `f'` is node F's `blockBraidFramedToHalfL`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.1 brick B3, §7.4.3 steps 6e₇–6e₁₂).
Letters: `Q = S ⊗ R'`, `Z = R ⊗ S'`, `f' = b_{Z,Q}`, `Front = blockBraidFront R S' S R'`, `Back = blockBraidBack R S' S R'` (Region5a). Θ₃'s first cell
on `f'` (Region6d, `cyclicShiftThetaLStrand`'s L1) is `varSrcFirst (assocUnit R S' Q).symm (hexS R S' Q) : f' ⊙ a•_{Q,R,S'} ≅ a_{R,S',Q} ⊙ hexSTgt R S' Q`:
`η_{R,S',Q}` inserted in front of `f'`, then `S_{R,S',Q}` on `a•_{R,S',Q} ⊙ f' ⊙ a•_{Q,R,S'}`. Node F's opening is `blockBraidFramedIso R S' S R'`
(Region5a) then `Front ◁ blockBraidFramedToHalfL R S' S R' ▷ Back` (the same hexagon `S_{R,S',Q}`, no pentagon cell), landing in
`Front ⊙ a_{R,S'⊗S,R'} ⊙ (R ⊗ a_{S',S,R'}) ⊙ hexSTgt R S' Q ⊙ (a_{S,R',R} ⊗ S') ⊙ a_{S,R'⊗R,S'} ⊙ Back`. They differ by two UNIT-ONLY frame cells:

* `blockBraidFrontHalfLHead R R' S S' : Front ⊙ a_{R,S'⊗S,R'} ⊙ (R ⊗ a_{S',S,R'}) ≅ a_{R,S',Q}` — the cancellations `ε_{R,S'⊗S,R'}`, `R ⊗ ε_{S',S,R'}`
  (the two inner insertions of `blockBraidFrontUnit`, inverted);
* `blockBraidHalfLBackTail R R' S S' : (a_{S,R',R} ⊗ S') ⊙ a_{S,R'⊗R,S'} ⊙ Back ⊙ a•_{Q,R,S'} ≅ 𝟙` — the cancellations `η⁻¹_{S,R'⊗R,S'}`,
  `η⁻¹_{S,R',R} ⊗ S'`, `η⁻¹_{Q,R,S'}` (the two inner insertions of `blockBraidBackUnit`, inverted, then the unit of the whisker).

Round trips: `blockBraidFrontHalfLHead_roundtrip` (`u ; h₃ ▷ a•_{R,S',Q} = η_{R,S',Q}`, L1's own insertion) and `blockBraidHalfLBackTail_roundtrip`
(`v ▷ a• ; a• ◁ t₃ = 𝟙`: two cancellations and the left zigzag of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_left_id (S ⊗ R') R S'`). Then

* `cyclicShiftThetaOpenF_eq_blockBraidFramedToHalfL` (B3): `varSrcFirst (assocUnit R S' Q).symm (hexS R S' Q) =
  (blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfL ▷ Back) ▷ a•_{Q,R,S'} ≪⊗≫ h₃ ▷ _ ≪⊗≫ (a_{R,S',Q} ⊙ hexSTgt) ◁ t₃` — THREE interchanges
  (`h₃` past `S_{R,S',Q}`, `t₃` past `S_{R,S',Q}`, the head block past the tail block across `a•_{R,S',Q} ⊙ f'`) and the two round trips. The frame
  cells sit on F's side so that CS's Θ chain rewrites the L1 cell in place. The same shape as B1 (`Region6eB1`), with the pentagon mates replaced
  by plain unit cancellations.

**What §7.4.1 had differently.** "Units only" is right; the budget is three interchanges (not 1–2), and the tail needs one triangle identity
(the `ε⁻¹_{Q,R,S'}` of `blockBraidFramedIso` against the `η⁻¹_{Q,R,S'}` that closes the whisker), as in B1.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eB3.lean`).** Atom map as in 6a–6e₂; the L1 cell ↦ the mirror strand's first
cell (`varSrcLast`-type mate of the mirror hexagon); `blockBraidFramedToHalfL ↦` F's right-first opening at the mirror letters; the head/tail cells are
the same cancellations at the mirror letters (left/right whiskers swapped); the zigzag `assocCounit_inv_assocUnit_inv_left_id ↦
assocCounit_inv_assocUnit_inv_right_id`. No pentagon cell occurs, so BB's `pentVar₂`-vs-`pentRev` caveat does not apply to this brick.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The head frame cell of the Θ side: `Front ⊙ a_{R,S'⊗S,R'} ⊙ (R ⊗ a_{S',S,R'}) ≅ a_{R,S',Q}` (`Q = S ⊗ R'`) — the cancellations
`ε_{R,S'⊗S,R'}` and `R ⊗ ε_{S',S,R'}` (units only). -/
def blockBraidFrontHalfLHead (R R' S S' : B) :
    blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≅ assoc R S' (S ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (assocCounit R (S' ⊗ S) R') (𝟙 R ⊗ₘ assoc S' S R')) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R')) (whiskerLeftEquivCounit R (assocCounit S' S R')) ≪⊗≫
    Iso.refl _

/-- The tail frame cell of the Θ side: `(a_{S,R',R} ⊗ S') ⊙ a_{S,R'⊗R,S'} ⊙ Back ⊙ a•_{Q,R,S'} ≅ 𝟙` — the cancellations
`η⁻¹_{S,R'⊗R,S'}`, `η⁻¹_{S,R',R} ⊗ S'`, `η⁻¹_{Q,R,S'}` (units only). -/
def blockBraidHalfLBackTail (R R' S S' : B) :
    (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S' ≅
      𝟙 (((S ⊗ R') ⊗ R) ⊗ S') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S R' R ⊗ₘ 𝟙 S')
      (whiskerRightIso (assocUnit S (R' ⊗ R) S').symm
        ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ≪⊗≫
    whiskerRightIso (whiskerRightEquivCounit (assocUnit S R' R).symm S')
      (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S') ≪⊗≫
    (assocUnit (S ⊗ R') R S').symm ≪⊗≫
    Iso.refl _

/-- Head round trip: `u ; h₃ ▷ a•_{R,S',Q} = η_{R,S',Q}` (the two inner insertions of `u` cancel against `h₃`). -/
theorem blockBraidFrontHalfLHead_roundtrip (R R' S S' : B) :
    (blockBraidFrontUnit R R' S S').hom ⊗≫
      (blockBraidFrontHalfLHead R R' S S').hom ▷ assocInv R S' (S ⊗ R') ⊗≫
      𝟙 (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R')) =
    (assocUnit R S' (S ⊗ R')).hom := by
  simp only [blockBraidFrontUnit, blockBraidFrontHalfLHead, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (assocUnit R S' (S ⊗ R')).hom ⊗≫
        assoc R S' (S ⊗ R') ◁ ((whiskerLeftEquivCounit R (assocCounit S' S R')).inv ▷ assocInv R S' (S ⊗ R')) ⊗≫
        (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R')) ◁
          ((assocCounit R (S' ⊗ S) R').inv ▷ ((𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R')) ≫
            (assocCounit R (S' ⊗ S) R').hom ▷ ((𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R'))) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((whiskerLeftEquivCounit R (assocCounit S' S R')).hom ▷ assocInv R S' (S ⊗ R')) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocUnit R S' (S ⊗ R')).hom ⊗≫
        assoc R S' (S ⊗ R') ◁ ((whiskerLeftEquivCounit R (assocCounit S' S R')).inv ▷ assocInv R S' (S ⊗ R') ≫
          (whiskerLeftEquivCounit R (assocCounit S' S R')).hom ▷ assocInv R S' (S ⊗ R')) ⊗≫
        𝟙 _ := by
        rw [inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := by
        rw [inv_hom_whiskerRight, whiskerLeft_id]
        bicategory

/-- Tail round trip: `v ▷ a•_{Q,R,S'} ; a•_{Q,R,S'} ◁ t₃ = 𝟙` (the two inner insertions of `v` cancel against `t₃`; the outer pair
`ε⁻¹_{Q,R,S'} ▷ a• ; a• ◁ η⁻¹_{Q,R,S'}` is the left zigzag of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_left_id`). -/
theorem blockBraidHalfLBackTail_roundtrip (R R' S S' : B) :
    𝟙 (assocInv (S ⊗ R') R S') ⊗≫
      (blockBraidBackUnit R R' S S').hom ▷ assocInv (S ⊗ R') R S' ⊗≫
      assocInv (S ⊗ R') R S' ◁ (blockBraidHalfLBackTail R R' S S').hom ⊗≫ 𝟙 (assocInv (S ⊗ R') R S') =
    𝟙 (assocInv (S ⊗ R') R S') := by
  simp only [blockBraidBackUnit, blockBraidHalfLBackTail, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ (assocCounit (S ⊗ R') R S').inv ▷ assocInv (S ⊗ R') R S' ⊗≫
        assocInv (S ⊗ R') R S' ◁ ((whiskerRightEquivCounit (assocUnit S R' R).symm S').inv ▷
          (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ⊗≫
        (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S')) ◁
          ((assocUnit S (R' ⊗ R) S').hom ▷ ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S') ≫
            (assocUnit S (R' ⊗ R) S').inv ▷ ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ⊗≫
        assocInv (S ⊗ R') R S' ◁ ((whiskerRightEquivCounit (assocUnit S R' R).symm S').hom ▷
          (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ⊗≫
        assocInv (S ⊗ R') R S' ◁ (assocUnit (S ⊗ R') R S').inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit (S ⊗ R') R S').inv ▷ assocInv (S ⊗ R') R S' ⊗≫
        assocInv (S ⊗ R') R S' ◁ ((whiskerRightEquivCounit (assocUnit S R' R).symm S').inv ▷
            (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S') ≫
          (whiskerRightEquivCounit (assocUnit S R' R).symm S').hom ▷
            (assoc (S ⊗ R') R S' ≫ assocInv (S ⊗ R') R S')) ⊗≫
        assocInv (S ⊗ R') R S' ◁ (assocUnit (S ⊗ R') R S').inv ⊗≫ 𝟙 _ := by
        rw [hom_inv_whiskerRight, whiskerLeft_id]
        bicategory
    _ = (λ_ _).inv ≫ (assocCounit (S ⊗ R') R S').inv ▷ assocInv (S ⊗ R') R S' ≫ (α_ _ _ _).hom ≫
        assocInv (S ⊗ R') R S' ◁ (assocUnit (S ⊗ R') R S').inv ≫ (ρ_ _).hom := by
        rw [inv_hom_whiskerRight, whiskerLeft_id]
        bicategory
    _ = _ := assocCounit_inv_assocUnit_inv_left_id (S ⊗ R') R S'

/-- **Brick B3.** The Θ-side opening of `f'`, Region6d's L1 `varSrcFirst (assocUnit R S' Q).symm (hexS R S' Q)` on `f' ⊙ a•_{Q,R,S'}`,
is node F's `blockBraidFramedIso R S' S R' ≪≫ Front ◁ blockBraidFramedToHalfL R S' S R' ▷ Back`, whiskered by `a•_{Q,R,S'}`, followed by the
two unit-only frame cells. Three interchanges and the two round trips. -/
theorem cyclicShiftThetaOpenF_eq_blockBraidFramedToHalfL (R R' S S' : B) :
    varSrcFirst (assocUnit R S' (S ⊗ R')).symm (hexS R S' (S ⊗ R')) =
      whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
          whiskerLeftIso (blockBraidFront R S' S R')
            (whiskerRightIso (blockBraidFramedToHalfL R S' S R') (blockBraidBack R S' S R')))
        (assocInv (S ⊗ R') R S') ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfLHead R R' S S')
        (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
          assocInv (S ⊗ R') R S') ≪⊗≫
      whiskerLeftIso (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) (blockBraidHalfLBackTail R R' S S') ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [varSrcFirst, blockBraidFramedIso_eq_units, blockBraidFramedToHalfL, bicategoricalIsoComp,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv]
  symm
  calc _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (blockBraidFrontUnit R R' S S').hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫
            braid (R ⊗ S') (S ⊗ R')) ◁
          ((blockBraidBackUnit R R' S S').hom ▷ assocInv (S ⊗ R') R S') ⊗≫
        ((blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁
            ((hexS R S' (S ⊗ R')).hom ▷
              ((assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S')) ≫
          (blockBraidFrontHalfLHead R R' S S').hom ▷
            (hexSTgt R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
              assocInv (S ⊗ R') R S')) ⊗≫
        (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) ◁ (blockBraidHalfLBackTail R R' S S').hom ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) := by
        bicategory
    -- the head cell passes the hexagon `S_{R,S',Q}` (disjoint factors)
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (blockBraidFrontUnit R R' S S').hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫
            braid (R ⊗ S') (S ⊗ R')) ◁
          ((blockBraidBackUnit R R' S S').hom ▷ assocInv (S ⊗ R') R S') ⊗≫
        (blockBraidFrontHalfLHead R R' S S').hom ▷
          (hexSSrc R S' (S ⊗ R') ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
            assocInv (S ⊗ R') R S') ⊗≫
        assoc R S' (S ⊗ R') ◁
          ((hexS R S' (S ⊗ R')).hom ▷
              ((assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S') ≫
            hexSTgt R S' (S ⊗ R') ◁ (blockBraidHalfLBackTail R R' S S').hom) ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) := by
        rw [whisker_exchange (blockBraidFrontHalfLHead R R' S S').hom
          ((hexS R S' (S ⊗ R')).hom ▷
            ((assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫ assocInv (S ⊗ R') R S'))]
        bicategory
    -- the tail cell passes the hexagon (disjoint factors)
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (blockBraidFrontUnit R R' S S').hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        ((blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R')) ◁
            ((assocInv R S' (S ⊗ R') ≫ braid (R ⊗ S') (S ⊗ R')) ◁
              (𝟙 (assocInv (S ⊗ R') R S') ⊗≫ (blockBraidBackUnit R R' S S').hom ▷ assocInv (S ⊗ R') R S' ⊗≫
                𝟙 (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
                  assocInv (S ⊗ R') R S'))) ≫
          (blockBraidFrontHalfLHead R R' S S').hom ▷
            ((assocInv R S' (S ⊗ R') ≫ braid (R ⊗ S') (S ⊗ R')) ≫
              (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
                assocInv (S ⊗ R') R S'))) ⊗≫
        assoc R S' (S ⊗ R') ◁ (hexSSrc R S' (S ⊗ R') ◁ (blockBraidHalfLBackTail R R' S S').hom) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((hexS R S' (S ⊗ R')).hom ▷ 𝟙 (((S ⊗ R') ⊗ R) ⊗ S')) ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) := by
        rw [← whisker_exchange (hexS R S' (S ⊗ R')).hom (blockBraidHalfLBackTail R R' S S').hom]
        bicategory
    -- the head block passes the tail block (disjoint factors, `a• ⊙ f'` between them)
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        ((blockBraidFrontUnit R R' S S').hom ⊗≫
          (blockBraidFrontHalfLHead R R' S S').hom ▷ assocInv R S' (S ⊗ R') ⊗≫
          𝟙 (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R'))) ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ braid (R ⊗ S') (S ⊗ R')) ◁
          (𝟙 (assocInv (S ⊗ R') R S') ⊗≫ (blockBraidBackUnit R R' S S').hom ▷ assocInv (S ⊗ R') R S' ⊗≫
            assocInv (S ⊗ R') R S' ◁ (blockBraidHalfLBackTail R R' S S').hom ⊗≫ 𝟙 (assocInv (S ⊗ R') R S')) ⊗≫
        assoc R S' (S ⊗ R') ◁ ((hexS R S' (S ⊗ R')).hom ▷ 𝟙 (((S ⊗ R') ⊗ R) ⊗ S')) ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) := by
        rw [whisker_exchange (blockBraidFrontHalfLHead R R' S S').hom
          ((assocInv R S' (S ⊗ R') ≫ braid (R ⊗ S') (S ⊗ R')) ◁
            (𝟙 (assocInv (S ⊗ R') R S') ⊗≫ (blockBraidBackUnit R R' S S').hom ▷ assocInv (S ⊗ R') R S' ⊗≫
              𝟙 (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S' ≫ blockBraidBack R S' S R' ≫
                assocInv (S ⊗ R') R S')))]
        bicategory
    -- the two round trips
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (assocUnit R S' (S ⊗ R')).hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assocInv (S ⊗ R') R S') ⊗≫
        (assoc R S' (S ⊗ R') ≫ assocInv R S' (S ⊗ R') ≫ braid (R ⊗ S') (S ⊗ R')) ◁ 𝟙 (assocInv (S ⊗ R') R S') ⊗≫
        assoc R S' (S ⊗ R') ◁ ((hexS R S' (S ⊗ R')).hom ▷ 𝟙 (((S ⊗ R') ⊗ R) ⊗ S')) ⊗≫
        𝟙 (assoc R S' (S ⊗ R') ≫ hexSTgt R S' (S ⊗ R')) := by
        rw [blockBraidFrontHalfLHead_roundtrip, blockBraidHalfLBackTail_roundtrip]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
