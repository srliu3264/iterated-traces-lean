import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex

/-!
# Carrying a source event across a block crossing: the generic cells

The future library part `Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross` (G3; written for the side-B source
bricks `g1eBSrc*Across*` of `lem_3_fold_twisting_gamma1_eq_slot`, which G4 generates and G3 proves).

* `srcAtR`, `srcRegroupR`, `srcRegroupRInv` (namespace `MonoidalBicategory`): the right insertion `R•_W ⊙ (U_W ⊗ S)` of a
  source `S : I ⟶ z₁ ⊗ z₂` after a strand `W`, and its regrouping law, the twin of `srcRegroup` / `srcRegroupInv`: the
  source at the bottom of the rest `T` under the strand `W`, `U_W ⊗ (L•_T ⊙ (S ⊗ U_T) ⊙ a)`, is the right insertion on
  `W` tensored with `U_T` and re-nested by `Φ = a ⊙ (U_W ⊗ a)` (`srcNest W z₁ z₂ T`); with `Φ•` (`srcNestInv`) and the
  counit `srcNestCounit` the regrouping is read in the direction of the generated words.
* `srcAcrossCore`, `srcAcrossCoreBare` (namespace `BraidedMonoidalBicategory`): the transport of an event across the
  generated block crossing `⟦Z ▷ W⟧` with the rest `T` (`a•_{Z,W,T}`, `b_{Z,W} ⊗ U_T`, `a_{W,Z,T}`, between the nesting
  letters `E`, `E'` of the strands), given the two end cells: letters 2-4 are the naturality squares of `a•`, `b ⊗ U`,
  `a` at `(evZ, evW, U_T)` (`assocInvNat`, `braidNat`, `assocNat`), pasted by `compNat`. In G4's form
  `core(cross) ⊙ event-after ≅ event-before ⊙ core(cross')`. The bare form is the crossing without nesting letters.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- The source `S : I ⟶ z₁ ⊗ z₂` inserted after the strand `W` (the right insertion, the twin of `srcAt`):
`R•_W ⊙ (U_W ⊗ S) : W ⟶ W ⊗ (z₁ ⊗ z₂)`. -/
abbrev srcAtR {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) : W ⟶ W ⊗ (z₁ ⊗ z₂) :=
  runitInv W ≫ (𝟙 W ⊗ₘ S)

/-- A source on `(z₁, z₂)` at the bottom of the rest `T` under the strand `W` regrouped onto `W` as a right insertion
(the twin of `srcRegroup`): `U_W ⊗ (L•_T ⊙ (S ⊗ U_T) ⊙ a) ≅ ((R•_W ⊙ (U_W ⊗ S)) ⊗ U_T) ⊙ a ⊙ (U_W ⊗ a)` (Stay's `μ` for
the inverses, `middleTwoUnitorRev'`; the naturality of `a` at `(U_W, S, U_T)`; the tensorator). The first three letters
of `jumpUnderStrand`'s proof, stated on their own. -/
def srcRegroupR {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W T : B) :
    𝟙 W ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T) ≅
      ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 T) ≫ (assoc W (z₁ ⊗ z₂) T ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ T)) :=
  (tensorLeftComp₃ W (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)).symm ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' W T) ((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 T)) ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerLeftIso (runitInv W ⊗ₘ 𝟙 T)
      (whiskerRightIso (assocNat (𝟙 W) S (𝟙 T)).symm (𝟙 W ⊗ₘ assoc z₁ z₂ T)) ≪⊗≫
    whiskerRightIso (tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) T)
      (assoc W (z₁ ⊗ z₂) T ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ T))

/-- The right-insertion regrouping in the direction of the generated words (the twin of `srcRegroupInv`): the right
insertion on `W` tensored with `U_T` is the source at the bottom of `T` under `W` followed by the re-nesting `Φ•`
(`srcRegroupR` and the counit `srcNestCounit` of `Φ`). -/
def srcRegroupRInv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W T : B) :
    srcAtR S W ⊗ₘ 𝟙 T ≅ (𝟙 W ⊗ₘ srcAt S T) ≫ srcNestInv W z₁ z₂ T :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (srcAtR S W ⊗ₘ 𝟙 T) (srcNestCounit W z₁ z₂ T).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcRegroupR S W T).symm (srcNestInv W z₁ z₂ T)

end

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

noncomputable section

/-- **The transport of an event across a generated block crossing.** The crossing `⟦Z ▷ W⟧` with the rest `T` is
`E ⊙ a•_{Z,W,T} ⊙ (b_{Z,W} ⊗ U_T) ⊙ a_{W,Z,T} ⊙ E'` with the nesting letters `E`, `E'` of the strands; the event changes
`Z` to `Z'` by `evZ` and `W` to `W'` by `evW` (`ev₀`, `ev₁` its forms before and after the crossing, `F`, `F'` the
nesting letters of the grown strands). Given the end cells `h₁` (the event before the crossing carried across `F` onto
the strands) and `h₇` (carried across `F'` to its form after the crossing), the transport is the pasting of `h₁`, the
naturality squares of `a•`, `b ⊗ U_T`, `a` at `(evZ, evW, U_T)`, and `h₇`. In G4's form `core(cross) ⊙ event-after ≅
event-before ⊙ core(cross')`. -/
def srcAcrossCore {Z Z' W W' T Zn Zn' Zm Zm' : B} {E : Zn ⟶ Z ⊗ (W ⊗ T)} {E' : W ⊗ (Z ⊗ T) ⟶ Zn'}
    {F : Zm ⟶ Z' ⊗ (W' ⊗ T)} {F' : W' ⊗ (Z' ⊗ T) ⟶ Zm'}
    {ev₀ : Zn ⟶ Zm} {evZ : Z ⟶ Z'} {evW : W ⟶ W'} {ev₁ : Zn' ⟶ Zm'}
    (h₁ : ev₀ ≫ F ≅ E ≫ (evZ ⊗ₘ (evW ⊗ₘ 𝟙 T)))
    (h₇ : (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T)) ≫ F' ≅ E' ≫ ev₁) :
    (((E ≫ assocInv Z W T) ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ (assoc W Z T ≫ E')) ≫ ev₁ ≅
      ev₀ ≫ (((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F')) :=
  (compNat (compNat (compNat h₁ (assocInvNat evZ evW (𝟙 T))) (whiskerNatRight (braidNat evZ evW) (𝟙 T)))
    (compNat (assocNat evW evZ (𝟙 T)) h₇)).symm

/-- `srcAcrossCore` for a bare crossing (single strands `Z`, `W`, no nesting letters before or after): the end cells
carry the event onto the strands (`h₁`) and back (`h₇`) with nothing beside them. -/
def srcAcrossCoreBare {Z Z' W W' T Zm Zm' : B} {F : Zm ⟶ Z' ⊗ (W' ⊗ T)} {F' : W' ⊗ (Z' ⊗ T) ⟶ Zm'}
    {ev₀ : Z ⊗ (W ⊗ T) ⟶ Zm} {evZ : Z ⟶ Z'} {evW : W ⟶ W'} {ev₁ : W ⊗ (Z ⊗ T) ⟶ Zm'}
    (h₁ : ev₀ ≫ F ≅ evZ ⊗ₘ (evW ⊗ₘ 𝟙 T))
    (h₇ : (evW ⊗ₘ (evZ ⊗ₘ 𝟙 T)) ≫ F' ≅ ev₁) :
    ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T) ≫ ev₁ ≅
      ev₀ ≫ (((F ≫ assocInv Z' W' T) ≫ (braid Z' W' ⊗ₘ 𝟙 T)) ≫ (assoc W' Z' T ≫ F')) :=
  whiskerRightIso
      (whiskerRightIso (whiskerRightIso (λ_ (assocInv Z W T)).symm (braid Z W ⊗ₘ 𝟙 T)) (assoc W Z T) ≪≫
        whiskerLeftIso _ (ρ_ (assoc W Z T)).symm) ev₁ ≪≫
    (compNat (compNat (compNat (h₁ ≪≫ (λ_ _).symm) (assocInvNat evZ evW (𝟙 T)))
        (whiskerNatRight (braidNat evZ evW) (𝟙 T)))
      (compNat (assocNat evW evZ (𝟙 T)) (h₇ ≪≫ (λ_ _).symm))).symm

end

end BraidedMonoidalBicategory

end Cattrace

#print axioms Cattrace.MonoidalBicategory.srcRegroupR
#print axioms Cattrace.MonoidalBicategory.srcRegroupRInv
#print axioms Cattrace.BraidedMonoidalBicategory.srcAcrossCore
#print axioms Cattrace.BraidedMonoidalBicategory.srcAcrossCoreBare
