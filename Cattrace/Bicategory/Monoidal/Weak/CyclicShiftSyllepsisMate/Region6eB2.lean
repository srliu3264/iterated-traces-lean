import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6eB1

/-!
# Region 6e, brick B2 of the lower mate identity: the opening of `g'` behind KitR¹'s closing is node F's `blockBraidFramedToHalfR R' R S' S`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CR, 2026-11-18; CS's DESIGN57.md §7.4.1 brick B2, §7.4.3 step 6e₃).
Letters: `W = R' ⊗ R`, `V = S' ⊗ S`, `g' = b_{W,V}`, `Front' = blockBraidFront R' R S' S`, `Back' = blockBraidBack R' R S' S` (Region5a). KitR¹ CLOSES `g'`
(Region6a `cyclicShiftBraidRTailSlide`): `R⁻¹_{W,S',S}` forming `a_{W,S',S} ⊙ g' ⊙ a_{S',S,W}` from `hexRTgt W S' S`, then `η⁻¹_{S',S,W}` against the
`a•_{S',S,W}` that follows. Read backwards this is an opening, `cyclicShiftOpenG R R' S S' : a_{W,S',S} ⊙ g' ≅ hexRTgt W S' S ⊙ a•_{S',S,W}`
(`cyclicShiftOpenG_symm` gives the chain's closing form back). Node F's opening of `g'` is `blockBraidFramedIso R' R S' S` then
`Front' ◁ blockBraidFramedToHalfR R' R S' S ▷ Back'` (`pentVar₂ S' S R' R`⁻¹, `pentVar₁ R' R S' S`⁻¹, `R_{W,S',S}`), landing in
`Front' ⊙ (a•_{R',R,S'} ⊗ S) ⊙ hexRTgt W S' S ⊙ (S' ⊗ a•_{S,R',R}) ⊙ Back'`. The two differ by two frame cells, mates of the pentagon cells along
`a ⊣ a•` exactly as in B1 (`Region6eB1`), with the roles of head and tail swapped (`g'` carries the associator on its LEFT):

* `blockBraidAssocFrontHalfRHead R R' S S' : a_{W,S',S} ⊙ Front' ⊙ (a•_{R',R,S'} ⊗ S) ≅ 𝟙` — B1's head cell `blockBraidFrontHalfRHead R' S S' R`
  (the (V3) mate of `Front' ◁ pentVar₁ R' R S' S ≪≫ u'⁻¹`, `u' = blockBraidFrontUnit R' S S' R`) whiskered by `a_{W,S',S}` and closed by `η⁻¹_{W,S',S}`;
* `blockBraidHalfRBackTailMate R R' S S' : (S' ⊗ a•_{S,R',R}) ⊙ Back' ≅ a•_{S',S,W}` — the (V1) mate `varSrcFirst ε_{S',S,W}` of
  `pentVar₂ S' S R' R ▷ Back' ≪≫ v'⁻¹` (`v' = blockBraidBackUnit R' S S' R`): insert `ε⁻¹_{S',S,W}`, `pentVar₂` on `a_{S',S,W} ⊙ (S' ⊗ a•_{S,R',R})`,
  cancel `η⁻¹_{S',S⊗R',R}`, `η⁻¹_{S',S,R'} ⊗ R`, `ε_{V,R',R}`.

Round trips: `blockBraidAssocFrontHalfRHead_roundtrip` (`a ◁ u' ; a ◁ (Front' ◁ pentVar₁⁻¹) ; h₂ ▷ a = 𝟙_a`: B1's head round trip at `(R', S, S', R)`
gives `a ◁ ε⁻¹_{W,S',S}`, then the right zigzag of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_right_id`) and `blockBraidHalfRBackTailMate_roundtrip`
(`v' ; pentVar₂⁻¹ ▷ Back' ; a ◁ t₂ = η_{S',S,W}`: Jump's `varSrcFirst_whiskerLeft_cancel`, then the pentagon cell and `v'` cancel). Then

* `cyclicShiftOpenG_eq_blockBraidFramedToHalfR` (B2): `cyclicShiftOpenG R R' S S' = a_{W,S',S} ◁ (blockBraidFramedIso ≪≫ Front' ◁ blockBraidFramedToHalfR ▷ Back')
  ≪⊗≫ h₂ ▷ _ ≪⊗≫ hexRTgt ◁ t₂` — THREE interchanges (`h₂` past `R_{W,S',S}`, `t₂` past `R_{W,S',S}`, the head block past the tail block across `g'`)
  and the two round trips. For 6e₃ (g' in HalfR form at the END of M): the chain's two closing cells are `(cyclicShiftOpenG R R' S S').symm`
  (`cyclicShiftOpenG_symm`), and B2 rewrites `cyclicShiftOpenG` in place.

**What §7.4.1 had differently.** As in B1: the frame cells are mates along `a ⊣ a•` (the head is closed by `η⁻¹_{W,S',S}` where the chain has
`η⁻¹_{S',S,W}` on the other side; the round trips and one zigzag identify them), and the budget is three interchanges, not 1–2. The pentagon
cells are F's own `pentVar₁ R' R S' S`, `pentVar₂ S' S R' R` (no `cyclicShiftPentR3` here; the M side's `L1`-type bridge is not needed for `g'`).

**Mirror dictionary for BB (`…/CyclicShiftMirrorSyllepsisMate/Region6eB2.lean`).** Atom map as in 6a–6e₂ and `Region6eB1`; `cyclicShiftOpenG ↦` the
S-side opening of `g'ᵐ` (`ε⁻¹`-type insertion in front, `hexS`); `blockBraidFramedToHalfR ↦` F's left-first opening at the mirror letters;
`varSrcLast η ↔ varSrcFirst ε`; the zigzag `assocCounit_inv_assocUnit_inv_right_id ↦ assocCounit_inv_assocUnit_inv_left_id`. BB's `pentVar₂`-vs-`pentRev`
caveat applies to the mirror of F's `pentVar₂ S' S R' R`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- KitR¹'s closing of `g'` (Region6a `cyclicShiftBraidRTailSlide`: `R⁻¹_{W,S',S}` then `η⁻¹_{S',S,W}`) read backwards:
`a_{W,S',S} ⊙ g' ≅ hexRTgt W S' S ⊙ a•_{S',S,W}` — `η_{S',S,W}` inserted after `g'`, then `R_{W,S',S}` on `a_{W,S',S} ⊙ g' ⊙ a_{S',S,W}`
(`W = R' ⊗ R`). -/
def cyclicShiftOpenG (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S) ≅ hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) (assocUnit S' S (R' ⊗ R)) ≪⊗≫
    whiskerRightIso (hexR (R' ⊗ R) S' S) (assocInv S' S (R' ⊗ R)) ≪⊗≫
    Iso.refl _

/-- `cyclicShiftOpenG⁻¹` is the closing as the chain writes it: `R⁻¹_{W,S',S} ▷ a•_{S',S,W}` then `(a_{W,S',S} ⊙ g') ◁ η⁻¹_{S',S,W}`. -/
theorem cyclicShiftOpenG_symm (R R' S S' : B) :
    (cyclicShiftOpenG R R' S S').symm =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (hexR (R' ⊗ R) S' S).symm (assocInv S' S (R' ⊗ R)) ≪⊗≫
        whiskerLeftIso (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [cyclicShiftOpenG, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The head frame cell of B2: `a_{W,S',S} ⊙ Front' ⊙ (a•_{R',R,S'} ⊗ S) ≅ 𝟙` — B1's head cell at the letters `(R', S, S', R)`
(`Front' ⊙ (a•_{R',R,S'} ⊗ S) ≅ a•_{W,S',S}`, the (V3) mate of `Front' ◁ pentVar₁ R' R S' S`), whiskered by `a_{W,S',S}` and closed by `η⁻¹_{W,S',S}`. -/
def blockBraidAssocFrontHalfRHead (R R' S S' : B) :
    assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S) ≅ 𝟙 (((R' ⊗ R) ⊗ S') ⊗ S) :=
  whiskerLeftIso (assoc (R' ⊗ R) S' S) (blockBraidFrontHalfRHead R' S S' R) ≪≫ (assocUnit (R' ⊗ R) S' S).symm

/-- The tail frame cell of B2: `(S' ⊗ a•_{S,R',R}) ⊙ Back' ≅ a•_{S',S,W}` — the (V1) mate along `a_{S',S,W} ⊣ a•_{S',S,W}` of
`pentVar₂ S' S R' R ▷ Back' ≪≫ v'⁻¹` (`v' = blockBraidBackUnit R' S S' R`): insert `ε⁻¹_{S',S,W}`, `pentVar₂` on `a_{S',S,W} ⊙ (S' ⊗ a•_{S,R',R})`,
cancel `η⁻¹_{S',S⊗R',R}`, `η⁻¹_{S',S,R'} ⊗ R`, `ε_{V,R',R}`. -/
def blockBraidHalfRBackTailMate (R R' S S' : B) :
    (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S ≅ assocInv S' S (R' ⊗ R) :=
  varSrcFirst (assocCounit S' S (R' ⊗ R))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S' S R' R) (blockBraidBack R' R S' S) ≪≫
      (blockBraidBackUnit R' S S' R).symm) ≪≫
    ρ_ _

/-- Head round trip: `a ◁ u' ; a ◁ (Front' ◁ pentVar₁⁻¹) ; h₂ ▷ a = 𝟙_a` (B1's head round trip at `(R', S, S', R)` gives `a ◁ ε⁻¹_{W,S',S}`,
then the right zigzag of `a• ⊣ a`, `assocCounit_inv_assocUnit_inv_right_id`). -/
theorem blockBraidAssocFrontHalfRHead_roundtrip (R R' S S' : B) :
    𝟙 (assoc (R' ⊗ R) S' S) ⊗≫
      assoc (R' ⊗ R) S' S ◁ (blockBraidFrontUnit R' S S' R).hom ⊗≫
      assoc (R' ⊗ R) S' S ◁ (blockBraidFront R' R S' S ◁ (pentVar₁ R' R S' S).inv) ⊗≫
      (blockBraidAssocFrontHalfRHead R R' S S').hom ▷ assoc (R' ⊗ R) S' S ⊗≫ 𝟙 (assoc (R' ⊗ R) S' S) =
    𝟙 (assoc (R' ⊗ R) S' S) := by
  calc _ = 𝟙 (assoc (R' ⊗ R) S' S) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          ((blockBraidFrontUnit R' S S' R).hom ⊗≫
            blockBraidFront R' R S' S ◁ (pentVar₁ R' R S' S).inv ⊗≫
            (blockBraidFrontHalfRHead R' S S' R).hom ▷ assoc (R' ⊗ R) S' S ⊗≫
            𝟙 (assocInv (R' ⊗ R) S' S ≫ assoc (R' ⊗ R) S' S)) ⊗≫
        (assocUnit (R' ⊗ R) S' S).inv ▷ assoc (R' ⊗ R) S' S ⊗≫ 𝟙 (assoc (R' ⊗ R) S' S) := by
        simp only [blockBraidAssocFrontHalfRHead, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, comp_whiskerRight]
        bicategory
    _ = (ρ_ (assoc (R' ⊗ R) S' S)).inv ≫ assoc (R' ⊗ R) S' S ◁ (assocCounit (R' ⊗ R) S' S).inv ≫
        (α_ (assoc (R' ⊗ R) S' S) (assocInv (R' ⊗ R) S' S) (assoc (R' ⊗ R) S' S)).inv ≫
        (assocUnit (R' ⊗ R) S' S).inv ▷ assoc (R' ⊗ R) S' S ≫ (λ_ (assoc (R' ⊗ R) S' S)).hom := by
        rw [blockBraidFrontHalfRHead_roundtrip]
        bicategory
    _ = _ := assocCounit_inv_assocUnit_inv_right_id (R' ⊗ R) S' S

/-- Tail round trip: `v' ; pentVar₂⁻¹ ▷ Back' ; a ◁ t₂ = η_{S',S,W}` (Jump's `varSrcFirst_whiskerLeft_cancel`, then the pentagon cell and `v'` cancel). -/
theorem blockBraidHalfRBackTailMate_roundtrip (R R' S S' : B) :
    (blockBraidBackUnit R' S S' R).hom ⊗≫
      (pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S ⊗≫
      assoc S' S (R' ⊗ R) ◁ (blockBraidHalfRBackTailMate R R' S S').hom ⊗≫
      𝟙 (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R)) =
    (assocUnit S' S (R' ⊗ R)).hom := by
  have hr := varSrcFirst_whiskerLeft_cancel (assocUnit S' S (R' ⊗ R)) (assocCounit S' S (R' ⊗ R))
    (assocUnit_assocCounit_left S' S (R' ⊗ R))
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S' S R' R) (blockBraidBack R' R S' S) ≪≫
      (blockBraidBackUnit R' S S' R).symm)
  have hv : assoc S' S (R' ⊗ R) ◁ (varSrcFirst (assocCounit S' S (R' ⊗ R))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S' S R' R) (blockBraidBack R' R S' S) ≪≫
        (blockBraidBackUnit R' S S' R).symm)).hom =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S' S R' R) (blockBraidBack R' R S' S) ≪≫
        (blockBraidBackUnit R' S S' R).symm).hom ≫ (λ_ _).inv ≫ (assocUnit S' S (R' ⊗ R)).hom ▷ 𝟙 _ ≫
        (α_ _ _ _).hom := by
    rw [← hr]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = (blockBraidBackUnit R' S S' R).hom ⊗≫
        (pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S ⊗≫
        assoc S' S (R' ⊗ R) ◁ (varSrcFirst (assocCounit S' S (R' ⊗ R))
          ((α_ _ _ _).symm ≪≫ whiskerRightIso (pentVar₂ S' S R' R) (blockBraidBack R' R S' S) ≪≫
            (blockBraidBackUnit R' S S' R).symm)).hom ⊗≫
        𝟙 (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R)) := by
        simp only [blockBraidHalfRBackTailMate, Iso.trans_hom, whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (blockBraidBackUnit R' S S' R).hom ⊗≫
        ((pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S ≫ (pentVar₂ S' S R' R).hom ▷ blockBraidBack R' R S' S) ⊗≫
        (blockBraidBackUnit R' S S' R).inv ⊗≫ (assocUnit S' S (R' ⊗ R)).hom ⊗≫ 𝟙 _ := by
        rw [hv]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((blockBraidBackUnit R' S S' R).hom ≫ (blockBraidBackUnit R' S S' R).inv) ⊗≫
        (assocUnit S' S (R' ⊗ R)).hom ⊗≫ 𝟙 _ := by
        rw [inv_hom_whiskerRight]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

/-- **Brick B2.** The opening of `g'` behind KitR¹'s closing, `cyclicShiftOpenG R R' S S'`, is node F's
`blockBraidFramedIso R' R S' S ≪≫ Front' ◁ blockBraidFramedToHalfR R' R S' S ▷ Back'` whiskered by `a_{W,S',S}` on the left, followed by the
head frame cell on `a_{W,S',S} ⊙ Front' ⊙ (a•_{R',R,S'} ⊗ S)` and the tail frame cell on `(S' ⊗ a•_{S,R',R}) ⊙ Back'`. Three interchanges and
the two round trips. -/
theorem cyclicShiftOpenG_eq_blockBraidFramedToHalfR (R R' S S' : B) :
    cyclicShiftOpenG R R' S S' =
      whiskerLeftIso (assoc (R' ⊗ R) S' S)
        (blockBraidFramedIso R' R S' S ≪≫
          whiskerLeftIso (blockBraidFront R' R S' S)
            (whiskerRightIso (blockBraidFramedToHalfR R' R S' S) (blockBraidBack R' R S' S))) ≪⊗≫
      whiskerRightIso (blockBraidAssocFrontHalfRHead R R' S S')
        (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) ≪⊗≫
      whiskerLeftIso (hexRTgt (R' ⊗ R) S' S) (blockBraidHalfRBackTailMate R R' S S') ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [cyclicShiftOpenG, blockBraidFramedIso_eq_units, blockBraidFramedToHalfR, bicategoricalIsoComp,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom]
  symm
  calc _ = 𝟙 (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁ ((blockBraidFrontUnit R' S S' R).hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫
              braid (R' ⊗ R) (S' ⊗ S)) ◁ (blockBraidBackUnit R' S S' R).hom) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫
              braid (R' ⊗ R) (S' ⊗ S)) ◁ ((pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          (blockBraidFront R' R S' S ◁
            ((pentVar₁ R' R S' S).inv ▷ (braid (R' ⊗ R) (S' ⊗ S) ≫ assoc S' S (R' ⊗ R) ≫
              (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S))) ⊗≫
        ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ (assocInv R' R S' ⊗ₘ 𝟙 S)) ◁
            ((hexR (R' ⊗ R) S' S).hom ▷ ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ≫
          (blockBraidAssocFrontHalfRHead R R' S S').hom ▷
            (hexRTgt (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)) ⊗≫
        hexRTgt (R' ⊗ R) S' S ◁ (blockBraidHalfRBackTailMate R R' S S').hom ⊗≫
        𝟙 (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) := by
        bicategory
    -- the head cell passes the hexagon `R_{W,S',S}` (disjoint factors)
    _ = 𝟙 (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁ ((blockBraidFrontUnit R' S S' R).hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫
              braid (R' ⊗ R) (S' ⊗ S)) ◁ (blockBraidBackUnit R' S S' R).hom) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          ((blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫ assocInv R' R (S' ⊗ S) ≫
              braid (R' ⊗ R) (S' ⊗ S)) ◁ ((pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁
          (blockBraidFront R' R S' S ◁
            ((pentVar₁ R' R S' S).inv ▷ (braid (R' ⊗ R) (S' ⊗ S) ≫ assoc S' S (R' ⊗ R) ≫
              (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S))) ⊗≫
        (blockBraidAssocFrontHalfRHead R R' S S').hom ▷
          (hexRSrc (R' ⊗ R) S' S ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) ⊗≫
        ((hexR (R' ⊗ R) S' S).hom ▷ ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S) ≫
          hexRTgt (R' ⊗ R) S' S ◁ (blockBraidHalfRBackTailMate R R' S S').hom) ⊗≫
        𝟙 (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) := by
        rw [whisker_exchange (blockBraidAssocFrontHalfRHead R R' S S').hom
          ((hexR (R' ⊗ R) S' S).hom ▷ ((𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S))]
        bicategory
    -- the tail cell passes the hexagon (disjoint factors)
    _ = 𝟙 (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        assoc (R' ⊗ R) S' S ◁ ((blockBraidFrontUnit R' S S' R).hom ▷ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        ((assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫
              assocInv R' R (S' ⊗ S)) ◁
            (braid (R' ⊗ R) (S' ⊗ S) ◁
              ((blockBraidBackUnit R' S S' R).hom ⊗≫ (pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S ⊗≫
                𝟙 (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S))) ≫
          (𝟙 (assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫
                assocInv R' R (S' ⊗ S)) ⊗≫
              assoc (R' ⊗ R) S' S ◁ (blockBraidFront R' R S' S ◁ (pentVar₁ R' R S' S).inv) ⊗≫
              (blockBraidAssocFrontHalfRHead R R' S S').hom ▷ assoc (R' ⊗ R) S' S ⊗≫
              𝟙 (assoc (R' ⊗ R) S' S)) ▷
            (braid (R' ⊗ R) (S' ⊗ S) ≫ (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S))) ⊗≫
        hexRSrc (R' ⊗ R) S' S ◁ (blockBraidHalfRBackTailMate R R' S S').hom ⊗≫
        (hexR (R' ⊗ R) S' S).hom ▷ assocInv S' S (R' ⊗ R) ⊗≫
        𝟙 (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) := by
        rw [← whisker_exchange (hexR (R' ⊗ R) S' S).hom (blockBraidHalfRBackTailMate R R' S S').hom]
        bicategory
    -- the head block passes the tail block (disjoint factors, `g'` between them)
    _ = 𝟙 (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        (𝟙 (assoc (R' ⊗ R) S' S) ⊗≫
          assoc (R' ⊗ R) S' S ◁ (blockBraidFrontUnit R' S S' R).hom ⊗≫
          assoc (R' ⊗ R) S' S ◁ (blockBraidFront R' R S' S ◁ (pentVar₁ R' R S' S).inv) ⊗≫
          (blockBraidAssocFrontHalfRHead R R' S S').hom ▷ assoc (R' ⊗ R) S' S ⊗≫ 𝟙 (assoc (R' ⊗ R) S' S)) ▷
          braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁
          ((blockBraidBackUnit R' S S' R).hom ⊗≫
            (pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S ⊗≫
            assoc S' S (R' ⊗ R) ◁ (blockBraidHalfRBackTailMate R R' S S').hom ⊗≫
            𝟙 (assoc S' S (R' ⊗ R) ≫ assocInv S' S (R' ⊗ R))) ⊗≫
        (hexR (R' ⊗ R) S' S).hom ▷ assocInv S' S (R' ⊗ R) ⊗≫
        𝟙 (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) := by
        rw [whisker_exchange
          (𝟙 (assoc (R' ⊗ R) S' S ≫ blockBraidFront R' R S' S ≫ assoc R' (R ⊗ S') S ≫ (𝟙 R' ⊗ₘ assoc R S' S) ≫
                assocInv R' R (S' ⊗ S)) ⊗≫
              assoc (R' ⊗ R) S' S ◁ (blockBraidFront R' R S' S ◁ (pentVar₁ R' R S' S).inv) ⊗≫
              (blockBraidAssocFrontHalfRHead R R' S S').hom ▷ assoc (R' ⊗ R) S' S ⊗≫
              𝟙 (assoc (R' ⊗ R) S' S))
          (braid (R' ⊗ R) (S' ⊗ S) ◁
            ((blockBraidBackUnit R' S S' R).hom ⊗≫ (pentVar₂ S' S R' R).inv ▷ blockBraidBack R' R S' S ⊗≫
              𝟙 (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ blockBraidBack R' R S' S)))]
        bicategory
    -- the two round trips
    _ = 𝟙 (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ⊗≫
        𝟙 (assoc (R' ⊗ R) S' S) ▷ braid (R' ⊗ R) (S' ⊗ S) ⊗≫
        (assoc (R' ⊗ R) S' S ≫ braid (R' ⊗ R) (S' ⊗ S)) ◁ (assocUnit S' S (R' ⊗ R)).hom ⊗≫
        (hexR (R' ⊗ R) S' S).hom ▷ assocInv S' S (R' ⊗ R) ⊗≫
        𝟙 (hexRTgt (R' ⊗ R) S' S ≫ assocInv S' S (R' ⊗ R)) := by
        rw [blockBraidAssocFrontHalfRHead_roundtrip, blockBraidHalfRBackTailMate_roundtrip]
    _ = _ := by
        bicategory

end BraidedMonoidalBicategory
end Cattrace
