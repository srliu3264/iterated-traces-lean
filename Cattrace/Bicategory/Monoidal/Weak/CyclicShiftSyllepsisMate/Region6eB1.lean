import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6e2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump

/-!
# Region 6e, brick B1 of the lower mate identity: KitL's opening of `f'` is node F's `blockBraidFramedToHalfR`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.1 brick B1, §7.4.3 step 6e₂ right half).
Letters: `Z = R ⊗ S'`, `W = S ⊗ R'`, `f' = b_{Z,W}`, `a = a_{S,R',Z}`, `Front = blockBraidFront R S' S R'`, `Back = blockBraidBack R S' S R'`
(Region5a). The brick compares the two openings of the block braiding `f'` into the hexagon `R_{Z,S,R'}`:

* KitL's (Region4a/6b, named `cyclicShiftOpenF R R' S S' : f' ⊙ a ≅ a•_{Z,S,R'} ⊙ hexRTgt Z S R'` in Region6e2): `ε⁻¹_{Z,S,R'}` inserted in front
  of `f'`, then `R_{Z,S,R'}` on `a_{Z,S,R'} ⊙ f' ⊙ a`;
* node F's (`Weak/BlockBraidingTwoOpenings`): `blockBraidFramedIso R S' S R'` (six unit insertions, Region5a) then
  `Front ◁ blockBraidFramedToHalfR R S' S R' ▷ Back` (`pentVar₂ S R' R S'`⁻¹, `pentVar₁ R S' S R'`⁻¹, then `R_{Z,S,R'}`), landing in
  `Front ⊙ (a•_{R,S',S} ⊗ R') ⊙ hexRTgt Z S R' ⊙ (S ⊗ a•_{R',R,S'}) ⊙ Back`.

The two differ by two FRAME CELLS, which are mates of the pentagon cells along the associator adjunctions (not "pentagon cells up to units"):

* `blockBraidFrontUnit R R' S S'` (`u`) and `blockBraidBackUnit R R' S S'` (`v`): the head and tail halves of `blockBraidFramedIso`
  (`blockBraidFramedIso_eq_units`);
* `blockBraidFrontHalfRHead R R' S S' : Front ⊙ (a•_{R,S',S} ⊗ R') ≅ a•_{Z,S,R'}` — the (V3) mate `varSrcLast η_{Z,S,R'}` of
  `Front ◁ pentVar₁ R S' S R' ≪≫ u⁻¹`: insert `η_{Z,S,R'}`, `pentVar₁` on `(a•_{R,S',S} ⊗ R') ⊙ a_{Z,S,R'}`, then the cancellations
  `ε_{R,S'⊗S,R'}`, `R ⊗ ε_{S',S,R'}`, `η⁻¹_{R,S',S⊗R'}`;
* `blockBraidHalfRBackTail R R' S S' : (S ⊗ a•_{R',R,S'}) ⊙ Back ⊙ a ≅ 𝟙` — the (V1) mate `varSrcFirst ε_{S,R',Z}` of
  `pentVar₂ S R' R S' ▷ Back ≪≫ v⁻¹`, whiskered by `a` and closed by `ε_{S,R',Z}`: insert `ε⁻¹_{S,R',Z}`, `pentVar₂` on
  `a ⊙ (S ⊗ a•_{R',R,S'})`, the cancellations `η⁻¹_{S,R'⊗R,S'}`, `η⁻¹_{S,R',R} ⊗ S'`, `ε_{S⊗R',R,S'}`, then `ε_{S,R',Z}`. (By Region5r's L1,
  `pentVar₂ S R' R S' = (cyclicShiftPentR3 R R' S S').symm`, which is how M₃/M₅ spell this cell.)

The round trips `blockBraidFrontHalfRHead_roundtrip` (`u ; Front ◁ pentVar₁⁻¹ ; h ▷ a_{Z,S,R'} = ε⁻¹_{Z,S,R'}`) and
`blockBraidHalfRBackTail_roundtrip` (`v ▷ a ; pentVar₂⁻¹ ▷ (Back ⊙ a) ; a ◁ t = 𝟙_a`) are instances of Jump.lean's
`varSrcLast_whiskerRight_cancel` / `varSrcFirst_whiskerLeft_cancel` (the latter with the left triangle `assocUnit_assocCounit_left` turning
`a ◁ ε` into `η⁻¹ ▷ a`). Then

* `cyclicShiftOpenF_eq_blockBraidFramedToHalfR` (B1): `cyclicShiftOpenF R R' S S' = (blockBraidFramedIso ≪≫ Front ◁ blockBraidFramedToHalfR ▷ Back) ▷ a
  ≪⊗≫ h ▷ _ ≪⊗≫ (a•_{Z,S,R'} ⊙ hexRTgt) ◁ t` — THREE interchanges (`h` past `R_{Z,S,R'}`, `t` past `R_{Z,S,R'}`, the head block past
  the tail block across `f'`) and the two round trips. The frame cells sit on F's side so that CS's 6e₂ right half rewrites
  `cyclicShiftOpenF` in place.

**What §7.4.1 had differently.** The frame cells are mates, not pentagon cells conjugated by units: the head cell contains `η_{Z,S,R'}` while
`cyclicShiftOpenF` contains `ε⁻¹_{Z,S,R'}`, and the round trip (one triangle identity, inside Jump's lemma) is what identifies them; the budget is
three interchanges (not one), each pinned.

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eB1.lean`).** Atom map as in 6a–6e₂; `cyclicShiftOpenF ↦` the S-opening of
`f'ᵐ` (6e₂'s dictionary); `blockBraidFramedToHalfR ↦` F's left-first opening at the mirror letters; `varSrcLast η ↦ varSrcFirst ε` and
`varSrcFirst ε ↦ varSrcLast η` (the head becomes a (V1) mate, the tail a (V3) mate), so the two round trips swap their Jump lemmas; the
left triangle stays `assocUnit_assocCounit_left` (it is the triangle of `a ⊣ a•`, not a mirror). BB's caveat of 6e₂ applies: the mirror of F's cell
carries Stay's `pentVar₂` while `cyclicShiftMirrorPentR3` is built from `pentRev`; the bridge `pentVar₂_eq_pentVar₂Mirror_bridge` is BB's.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `u`: the three head insertions of `blockBraidFramedIso R S' S R'` — `η_{R,S',S⊗R'}`, `R ⊗ ε⁻¹_{S',S,R'}`, `ε⁻¹_{R,S'⊗S,R'}` —
`𝟙 ≅ Front ⊙ a_{R,S'⊗S,R'} ⊙ (R ⊗ a_{S',S,R'}) ⊙ a•_{R,S',S⊗R'}`. -/
def blockBraidFrontUnit (R R' S S' : B) :
    𝟙 ((R ⊗ S') ⊗ (S ⊗ R')) ≅
      blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') :=
  assocUnit R S' (S ⊗ R') ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R'))
      (whiskerRightIso (whiskerLeftEquivCounit R (assocCounit S' S R')).symm (assocInv R S' (S ⊗ R'))) ≪⊗≫
    whiskerLeftIso (assoc R S' (S ⊗ R') ≫ (𝟙 R ⊗ₘ assocInv S' S R'))
      (whiskerRightIso (assocCounit R (S' ⊗ S) R').symm ((𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- `v`: the three tail insertions of `blockBraidFramedIso R S' S R'` — `ε⁻¹_{S⊗R',R,S'}`, `η_{S,R',R} ⊗ S'`, `η_{S,R'⊗R,S'}` —
`𝟙 ≅ a•_{S⊗R',R,S'} ⊙ (a_{S,R',R} ⊗ S') ⊙ a_{S,R'⊗R,S'} ⊙ Back`. -/
def blockBraidBackUnit (R R' S S' : B) :
    𝟙 ((S ⊗ R') ⊗ (R ⊗ S')) ≅
      (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S') ≫ assoc S (R' ⊗ R) S') ≫ blockBraidBack R S' S R' :=
  (assocCounit (S ⊗ R') R S').symm ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') R S')
      (whiskerRightIso (whiskerRightEquivCounit (assocUnit S R' R).symm S').symm (assoc (S ⊗ R') R S')) ≪⊗≫
    whiskerLeftIso (assocInv (S ⊗ R') R S' ≫ (assoc S R' R ⊗ₘ 𝟙 S'))
      (whiskerRightIso (assocUnit S (R' ⊗ R) S') ((assocInv S R' R ⊗ₘ 𝟙 S') ≫ assoc (S ⊗ R') R S')) ≪⊗≫
    Iso.refl _

/-- `blockBraidFramedIso R S' S R' = (u ▷ f') ; ((Front ⊙ … ⊙ f') ◁ v)` (coherence: the same six cells in the same order). -/
theorem blockBraidFramedIso_eq_units (R R' S S' : B) :
    blockBraidFramedIso R S' S R' =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (blockBraidFrontUnit R R' S S') (braid (R ⊗ S') (S ⊗ R')) ≪⊗≫
        whiskerLeftIso (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫
            assocInv R S' (S ⊗ R') ≫ braid (R ⊗ S') (S ⊗ R'))
          (blockBraidBackUnit R R' S S') ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [blockBraidFramedIso, blockBraidFrontUnit, blockBraidBackUnit, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom]
  bicategory

/-- The head frame cell `h : Front ⊙ (a•_{R,S',S} ⊗ R') ≅ a•_{Z,S,R'}`: the (V3) mate along `a_{Z,S,R'} ⊣ a•_{Z,S,R'}` of
`Front ◁ pentVar₁ R S' S R' ≪≫ u⁻¹` — insert `η_{Z,S,R'}`, `pentVar₁` on `(a•_{R,S',S} ⊗ R') ⊙ a_{Z,S,R'}`, cancel `ε_{R,S'⊗S,R'}`,
`R ⊗ ε_{S',S,R'}`, `η⁻¹_{R,S',S⊗R'}`. -/
def blockBraidFrontHalfRHead (R R' S S' : B) :
    blockBraidFront R S' S R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R') ≅ assocInv (R ⊗ S') S R' :=
  varSrcLast (assocUnit (R ⊗ S') S R')
    (α_ _ _ _ ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (pentVar₁ R S' S R') ≪≫
      (blockBraidFrontUnit R R' S S').symm) ≪≫
    λ_ _

/-- The tail frame cell `t : (S ⊗ a•_{R',R,S'}) ⊙ Back ⊙ a_{S,R',Z} ≅ 𝟙`: the (V1) mate along `a_{S,R',Z} ⊣ a•_{S,R',Z}` of
`pentVar₂ S R' R S' ▷ Back ≪≫ v⁻¹`, whiskered by `a_{S,R',Z}` and closed by `ε_{S,R',Z}` — insert `ε⁻¹_{S,R',Z}`, `pentVar₂` on
`a_{S,R',Z} ⊙ (S ⊗ a•_{R',R,S'})`, cancel `η⁻¹_{S,R'⊗R,S'}`, `η⁻¹_{S,R',R} ⊗ S'`, `ε_{S⊗R',R,S'}`, then `ε_{S,R',Z}`.
`pentVar₂ S R' R S' = (cyclicShiftPentR3 R R' S S').symm` (Region5r, L1). -/
def blockBraidHalfRBackTail (R R' S S' : B) :
    (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S') ≅ 𝟙 (S ⊗ (R' ⊗ (R ⊗ S'))) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (varSrcFirst (assocCounit S R' (R ⊗ S'))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S R' R S') (blockBraidBack R S' S R') ≪≫
          (blockBraidBackUnit R R' S S').symm) ≪≫ ρ_ _)
      (assoc S R' (R ⊗ S')) ≪⊗≫
    assocCounit S R' (R ⊗ S')

/-- Head round trip: `u ; Front ◁ pentVar₁⁻¹ ; h ▷ a_{Z,S,R'} = ε⁻¹_{Z,S,R'}` (Jump's `varSrcLast_whiskerRight_cancel`, then the pentagon
cell and `u` cancel). -/
theorem blockBraidFrontHalfRHead_roundtrip (R R' S S' : B) :
    (blockBraidFrontUnit R R' S S').hom ⊗≫
      blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').inv ⊗≫
      (blockBraidFrontHalfRHead R R' S S').hom ▷ assoc (R ⊗ S') S R' ⊗≫
      𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R') =
    (assocCounit (R ⊗ S') S R').inv := by
  have hr := varSrcLast_whiskerRight_cancel (assocUnit (R ⊗ S') S R') (assocCounit (R ⊗ S') S R')
    (assocUnit_assocCounit_left (R ⊗ S') S R')
    (α_ _ _ _ ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (pentVar₁ R S' S R') ≪≫
      (blockBraidFrontUnit R R' S S').symm)
  have hv : (varSrcLast (assocUnit (R ⊗ S') S R')
      (α_ _ _ _ ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (pentVar₁ R S' S R') ≪≫
        (blockBraidFrontUnit R R' S S').symm)).hom ▷ assoc (R ⊗ S') S R' =
      (α_ _ _ _ ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (pentVar₁ R S' S R') ≪≫
        (blockBraidFrontUnit R R' S S').symm).hom ≫ (ρ_ _).inv ≫
        𝟙 _ ◁ (assocCounit (R ⊗ S') S R').inv ≫ (α_ _ _ _).inv := by
    rw [← hr]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = (blockBraidFrontUnit R R' S S').hom ⊗≫
        blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').inv ⊗≫
        (varSrcLast (assocUnit (R ⊗ S') S R')
          (α_ _ _ _ ≪≫ whiskerLeftIso (blockBraidFront R S' S R') (pentVar₁ R S' S R') ≪≫
            (blockBraidFrontUnit R R' S S').symm)).hom ▷ assoc (R ⊗ S') S R' ⊗≫
        𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R') := by
        simp only [blockBraidFrontHalfRHead, Iso.trans_hom, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ (blockBraidFrontUnit R R' S S').hom ⊗≫
        (blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').inv ≫
          blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').hom) ⊗≫
        (blockBraidFrontUnit R R' S S').inv ⊗≫ (assocCounit (R ⊗ S') S R').inv ⊗≫ 𝟙 _ := by
        rw [hv]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((blockBraidFrontUnit R R' S S').hom ≫ (blockBraidFrontUnit R R' S S').inv) ⊗≫
        (assocCounit (R ⊗ S') S R').inv ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_inv_hom]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- Tail round trip: `v ▷ a ; pentVar₂⁻¹ ▷ (Back ⊙ a) ; a ◁ t = 𝟙_a` (the left triangle turns `a ◁ ε_{S,R',Z}` into `η⁻¹ ▷ a`, Jump's
`varSrcFirst_whiskerLeft_cancel` gives back `pentVar₂ ▷ Back ; v⁻¹`, then the pentagon cell and `v` cancel). -/
theorem blockBraidHalfRBackTail_roundtrip (R R' S S' : B) :
    𝟙 (assoc S R' (R ⊗ S')) ⊗≫
      (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
      (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
      assoc S R' (R ⊗ S') ◁ (blockBraidHalfRBackTail R R' S S').hom ⊗≫ 𝟙 (assoc S R' (R ⊗ S')) =
    𝟙 (assoc S R' (R ⊗ S')) := by
  have hr := varSrcFirst_whiskerLeft_cancel (assocUnit S R' (R ⊗ S')) (assocCounit S R' (R ⊗ S'))
    (assocUnit_assocCounit_left S R' (R ⊗ S'))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S R' R S') (blockBraidBack R S' S R') ≪≫
      (blockBraidBackUnit R R' S S').symm)
  have hε : assoc S R' (R ⊗ S') ◁ (assocCounit S R' (R ⊗ S')).hom =
      (α_ _ _ _).inv ≫ (assocUnit S R' (R ⊗ S')).inv ▷ assoc S R' (R ⊗ S') ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    have h1 := whiskerLeft_counit_inv_of_triangle (assocUnit S R' (R ⊗ S')) (assocCounit S R' (R ⊗ S'))
      (assocUnit_assocCounit_left S R' (R ⊗ S'))
    rw [← cancel_epi (assoc S R' (R ⊗ S') ◁ (assocCounit S R' (R ⊗ S')).inv), whiskerLeft_inv_hom, h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  calc _ = 𝟙 (assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
        (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
        (assoc S R' (R ⊗ S') ◁ (varSrcFirst (assocCounit S R' (R ⊗ S'))
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S R' R S') (blockBraidBack R S' S R') ≪≫
            (blockBraidBackUnit R R' S S').symm)).hom) ▷ assoc S R' (R ⊗ S') ⊗≫
        assoc S R' (R ⊗ S') ◁ (assocCounit S R' (R ⊗ S')).hom ⊗≫ 𝟙 (assoc S R' (R ⊗ S')) := by
        simp only [blockBraidHalfRBackTail, bicategoricalIsoComp, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom,
        comp_whiskerRight, whiskerLeft_comp]
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
        (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
        (assoc S R' (R ⊗ S') ◁ (varSrcFirst (assocCounit S R' (R ⊗ S'))
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S R' R S') (blockBraidBack R S' S R') ≪≫
            (blockBraidBackUnit R R' S S').symm)).hom ≫ (α_ _ _ _).inv ≫
          (assocUnit S R' (R ⊗ S')).inv ▷ 𝟙 _ ≫ (λ_ _).hom) ▷ assoc S R' (R ⊗ S') ⊗≫
        𝟙 (assoc S R' (R ⊗ S')) := by
        rw [hε]
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
        (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S R' R S') (blockBraidBack R S' S R') ≪≫
            (blockBraidBackUnit R R' S S').symm).hom ▷ assoc S R' (R ⊗ S') ⊗≫
        𝟙 (assoc S R' (R ⊗ S')) := by
        rw [hr]
    _ = 𝟙 (assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
        ((pentVar₂ S R' R S').inv ▷ blockBraidBack R S' S R' ≫
          (pentVar₂ S R' R S').hom ▷ blockBraidBack R S' S R') ▷ assoc S R' (R ⊗ S') ⊗≫
        (blockBraidBackUnit R R' S S').inv ▷ assoc S R' (R ⊗ S') ⊗≫ 𝟙 (assoc S R' (R ⊗ S')) := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight]
        bicategory
    _ = 𝟙 (assoc S R' (R ⊗ S')) ⊗≫
        ((blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ≫
          (blockBraidBackUnit R R' S S').inv ▷ assoc S R' (R ⊗ S')) ⊗≫ 𝟙 (assoc S R' (R ⊗ S')) := by
        rw [inv_hom_whiskerRight]
        bicategory
    _ = _ := by
        rw [hom_inv_whiskerRight]
        bicategory

/-- **Brick B1.** KitL's opening `cyclicShiftOpenF R R' S S'` is node F's `blockBraidFramedIso R S' S R' ≪≫ Front ◁ blockBraidFramedToHalfR R S' S R' ▷ Back`,
whiskered by `a_{S,R',Z}`, followed by the head frame cell on `Front ⊙ (a•_{R,S',S} ⊗ R')` and the tail frame cell on
`(S ⊗ a•_{R',R,S'}) ⊙ Back ⊙ a_{S,R',Z}`. Three interchanges and the two round trips. -/
theorem cyclicShiftOpenF_eq_blockBraidFramedToHalfR (R R' S S' : B) :
    cyclicShiftOpenF R R' S S' =
      whiskerRightIso (blockBraidFramedIso R S' S R' ≪≫
          whiskerLeftIso (blockBraidFront R S' S R')
            (whiskerRightIso (blockBraidFramedToHalfR R S' S R') (blockBraidBack R S' S R')))
        (assoc S R' (R ⊗ S')) ≪⊗≫
      whiskerRightIso (blockBraidFrontHalfRHead R R' S S')
        (hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≪⊗≫
      whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') (blockBraidHalfRBackTail R R' S S') ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftOpenF, blockBraidFramedIso_eq_units, blockBraidFramedToHalfR, bicategoricalIsoComp,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom]
  symm
  calc _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFrontUnit R R' S S').hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫
            braid (R ⊗ S') (S ⊗ R')) ◁
          ((blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫
            braid (R ⊗ S') (S ⊗ R')) ◁
          ((pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ⊗≫
        blockBraidFront R S' S R' ◁
          ((pentVar₁ R S' S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S') ≫
            (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ⊗≫
        ((blockBraidFront R S' S R' ≫ (assocInv R S' S ⊗ₘ 𝟙 R')) ◁
            ((hexR (R ⊗ S') S R').hom ▷
              ((𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ≫
          (blockBraidFrontHalfRHead R R' S S').hom ▷
            (hexRTgt (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') ◁ (blockBraidHalfRBackTail R R' S S').hom ⊗≫
        𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') := by
        bicategory
    -- the head cell `h` passes the hexagon `R_{Z,S,R'}` (disjoint factors)
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFrontUnit R R' S S').hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫
            braid (R ⊗ S') (S ⊗ R')) ◁
          ((blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R') ≫
            braid (R ⊗ S') (S ⊗ R')) ◁
          ((pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ⊗≫
        blockBraidFront R S' S R' ◁
          ((pentVar₁ R S' S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S') ≫
            (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ⊗≫
        (blockBraidFrontHalfRHead R R' S S').hom ▷
          (hexRSrc (R ⊗ S') S R' ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
        assocInv (R ⊗ S') S R' ◁
          ((hexR (R ⊗ S') S R').hom ▷ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ≫
            hexRTgt (R ⊗ S') S R' ◁ (blockBraidHalfRBackTail R R' S S').hom) ⊗≫
        𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') := by
        rw [whisker_exchange (blockBraidFrontHalfRHead R R' S S').hom
        ((hexR (R ⊗ S') S R').hom ▷ ((𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')))]
        bicategory
    -- the tail cell `t` passes the hexagon (disjoint factors)
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (blockBraidFrontUnit R R' S S').hom ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        ((blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R')) ◁
            (braid (R ⊗ S') (S ⊗ R') ◁
              (𝟙 (assoc S R' (R ⊗ S')) ⊗≫ (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
                (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
                𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')))) ≫
          (𝟙 (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R')) ⊗≫
            blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').inv ⊗≫
            (blockBraidFrontHalfRHead R R' S S').hom ▷ assoc (R ⊗ S') S R' ⊗≫
            𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R')) ▷
            (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S') ≫
              (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))) ⊗≫
        assocInv (R ⊗ S') S R' ◁ (hexRSrc (R ⊗ S') S R' ◁ (blockBraidHalfRBackTail R R' S S').hom) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((hexR (R ⊗ S') S R').hom ▷ 𝟙 (S ⊗ (R' ⊗ (R ⊗ S')))) ⊗≫
        𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') := by
        rw [← whisker_exchange (hexR (R ⊗ S') S R').hom (blockBraidHalfRBackTail R R' S S').hom]
        bicategory
    -- the head block passes the tail block (disjoint factors, `f'` between them)
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        ((blockBraidFrontUnit R R' S S').hom ⊗≫
          blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').inv ⊗≫
          (blockBraidFrontHalfRHead R R' S S').hom ▷ assoc (R ⊗ S') S R' ⊗≫
          𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R')) ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ braid (R ⊗ S') (S ⊗ R')) ◁
          (𝟙 (assoc S R' (R ⊗ S')) ⊗≫ (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
            (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
            assoc S R' (R ⊗ S') ◁ (blockBraidHalfRBackTail R R' S S').hom ⊗≫ 𝟙 (assoc S R' (R ⊗ S'))) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((hexR (R ⊗ S') S R').hom ▷ 𝟙 (S ⊗ (R' ⊗ (R ⊗ S')))) ⊗≫
        𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') := by
        rw [whisker_exchange
        (𝟙 (blockBraidFront R S' S R' ≫ assoc R (S' ⊗ S) R' ≫ (𝟙 R ⊗ₘ assoc S' S R') ≫ assocInv R S' (S ⊗ R')) ⊗≫
          blockBraidFront R S' S R' ◁ (pentVar₁ R S' S R').inv ⊗≫
          (blockBraidFrontHalfRHead R R' S S').hom ▷ assoc (R ⊗ S') S R' ⊗≫
          𝟙 (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R'))
        (braid (R ⊗ S') (S ⊗ R') ◁
          (𝟙 (assoc S R' (R ⊗ S')) ⊗≫ (blockBraidBackUnit R R' S S').hom ▷ assoc S R' (R ⊗ S') ⊗≫
            (pentVar₂ S R' R S').inv ▷ (blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S')) ⊗≫
            𝟙 (assoc S R' (R ⊗ S') ≫ (𝟙 S ⊗ₘ assocInv R' R S') ≫ blockBraidBack R S' S R' ≫ assoc S R' (R ⊗ S'))))]
        bicategory
    -- the two round trips
    _ = 𝟙 (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (assocCounit (R ⊗ S') S R').inv ▷ (braid (R ⊗ S') (S ⊗ R') ≫ assoc S R' (R ⊗ S')) ⊗≫
        (assocInv (R ⊗ S') S R' ≫ assoc (R ⊗ S') S R' ≫ braid (R ⊗ S') (S ⊗ R')) ◁ 𝟙 (assoc S R' (R ⊗ S')) ⊗≫
        assocInv (R ⊗ S') S R' ◁ ((hexR (R ⊗ S') S R').hom ▷ 𝟙 (S ⊗ (R' ⊗ (R ⊗ S')))) ⊗≫
        𝟙 (assocInv (R ⊗ S') S R' ≫ hexRTgt (R ⊗ S') S R') := by
        rw [blockBraidFrontHalfRHead_roundtrip, blockBraidHalfRBackTail_roundtrip]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
