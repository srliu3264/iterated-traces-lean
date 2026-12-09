import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The two openings of a block of three past a strand, `b_{X⊗(Y⊗Z),W}`, agree (Stay's axiom (3,1) as a statement about openings)

DAG node `lem_block_strand_two_openings_weak` (region 5 of the direct route for `lem_cyclic_shift_braiding_syllepsis_compat` and its
mirror; the (3,1) twin of `lem_strand_block_two_openings_weak`; G1 hand CS, 2026-11-17). Over a braided monoidal bicategory in the FULLY WEAK
sense (`Cattrace.BraidedMonoidalBicategoryWeak`, `def_braided_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`,
the axiom (3,1) "shuffling one object D into three objects A, B, C", l. 1338-1507; the field `shuffle_3_1`,
`Cattrace.Bicategory.Monoidal.Weak.Braided`), for 0-cells `X, Y, Z, W` the braiding of the block `X ⊗ (Y ⊗ Z)` past the strand `W`,
framed as the axiom's source

  `blockStrandFramed = (X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ b_{X⊗(Y⊗Z),W} ⊙ a•_{W,X,Y⊗Z} ⊙ a•_{W⊗X,Y,Z}`,

has two full openings into the three single braidings `b_{Z,W}, b_{Y,W}, b_{X,W}`, both ending at the fully opened word
`blockStrandWord = (X ⊗ (Y ⊗ b_{Z,W})) ⊙ (X ⊗ a•_{Y,W,Z}) ⊙ a•_{X,Y⊗W,Z} ⊙ ((X ⊗ b_{Y,W}) ⊗ Z) ⊙ (a•_{X,W,Y} ⊗ Z) ⊙ ((b_{X,W} ⊗ Y) ⊗ Z)`:

* `blockStrandOpenNested` (the axiom's R1-R5): the hexagon `S_{X,Y⊗Z,W}` (`Y ⊗ Z` past `W`, then `X` past `W`), the unit constraint and the
  naturality of `a•` at `(b_{X,W}, U_Y, U_Z)`, `π•⁻¹_{X,W,Y,Z}`, then `X ⊗ S_{Y,Z,W}` (`Z` past `W`, then `Y`) and the naturality of `a•` at
  `(U_X, b_{Y,W}, U_Z)`;
* `blockStrandOpenAssoc` (the axiom's L1-L6 followed by R6 inverted): `π•⁻¹_{W,X,Y,Z}`, the naturality of `b` at `(a•_{X,Y,Z}, U_W)` (the
  braiding carried along the associator to `b_{(X⊗Y)⊗Z,W}`), `π•_{X,Y,Z,W}`, the hexagon `S_{X⊗Y,Z,W}` (`Z` past `W`, then `X ⊗ Y` past `W`),
  the unit constraint and the inverse naturality of `a•` at `(U_X, U_Y, b_{Z,W})`, `π•⁻¹_{X,Y,W,Z}`, then `S_{X,Y,W} ⊗ Z` (`Y` past `W`, then `X`).

CLAIM `blockStrand_openNested_eq_openAssoc`: `blockStrandOpenNested = blockStrandOpenAssoc` — Stay's axiom (3,1) rearranged, as the (1,3)
twin (`shuffle_3_1 X Y Z W` postcomposed with `R6⁻¹`). Region 5 applies it at `(R, S', S, R')` to `P_{R,S}`'s block crossing
`b_{(R⊗S')⊗S,R'}` (opened by `S_{R⊗S',S,R'}` in `Θ_L`'s L2 — one side — and by `S_{R,S'⊗S,R'}` in `Θ_R'`'s R2 after its pentagonators — the
other) and at `(S, R', R, S')` to `P_{S,R}`'s; the mirror uses the (1,3) twin. The 1-cell words are the axiom's own (`Weak/Braided.lean`
l. 321-355). Conventions as in `Cattrace.Bicategory.Monoidal.Weak.Braided`; `a• = assocInv`, `π• = pentRev`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Openings

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The framed block-past-strand braiding `(X ⊗ a•_{Y,Z,W}) ⊙ a•_{X,Y⊗Z,W} ⊙ b_{X⊗(Y⊗Z),W} ⊙ a•_{W,X,Y⊗Z} ⊙ a•_{W⊗X,Y,Z}`
`: X ⊗ (Y ⊗ (Z ⊗ W)) → ((W ⊗ X) ⊗ Y) ⊗ Z`, the axiom's source `P'`. -/
abbrev blockStrandFramed (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((W ⊗ X) ⊗ Y) ⊗ Z :=
  (𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫ assocInv W X (Y ⊗ Z) ≫
    assocInv (W ⊗ X) Y Z

/-- The axiom's target `Q' = (X ⊗ (Y ⊗ b_{Z,W})) ⊙ (X ⊗ a•_{Y,W,Z}) ⊙ a•_{X,Y⊗W,Z} ⊙ (a•_{X,Y,W} ⊗ Z) ⊙ (b_{X⊗Y,W} ⊗ Z) ⊙ (a•_{W,X,Y} ⊗ Z)`
(`Z` past `W`, then the block `X ⊗ Y` past `W`). -/
abbrev blockStrandHalf (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((W ⊗ X) ⊗ Y) ⊗ Z :=
  (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
    (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)

/-- The fully opened word `(X ⊗ (Y ⊗ b_{Z,W})) ⊙ (X ⊗ a•_{Y,W,Z}) ⊙ a•_{X,Y⊗W,Z} ⊙ ((X ⊗ b_{Y,W}) ⊗ Z) ⊙ (a•_{X,W,Y} ⊗ Z) ⊙ ((b_{X,W} ⊗ Y) ⊗ Z)`:
`Z`, then `Y`, then `X` past `W` (the axiom's word before R6). -/
abbrev blockStrandWord (X Y Z W : B) : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ ((W ⊗ X) ⊗ Y) ⊗ Z :=
  (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
    ((𝟙 X ⊗ₘ braid Y W) ⊗ₘ 𝟙 Z) ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)

/-- NESTED: the axiom's R1-R5 — `S_{X,Y⊗Z,W}`, the unit constraint and the naturality of `a•` at `(b_{X,W}, U_Y, U_Z)`, `π•⁻¹_{X,W,Y,Z}`,
`X ⊗ S_{Y,Z,W}`, the naturality of `a•` at `(U_X, b_{Y,W}, U_Z)`. -/
def blockStrandOpenNested (X Y Z W : B) : blockStrandFramed X Y Z W ≅ blockStrandWord X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- R1
    whiskerLeftIso (𝟙 X ⊗ₘ assocInv Y Z W)
      (whiskerRightIso (hexS X (Y ⊗ Z) W) (assocInv (W ⊗ X) Y Z)) ≪⊗≫
    -- R2
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ≫ assocInv X W (Y ⊗ Z))
      (whiskerRightIso (tensorIdRight (braid X W) Y Z).symm (assocInv (W ⊗ X) Y Z) ≪≫
        assocInvNat (braid X W) (𝟙 Y) (𝟙 Z)) ≪⊗≫
    -- R3
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W))
      (whiskerRightIso (pentRev X W Y Z).symm ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- R4
    whiskerRightIso (tensorLeftIso₃₃ X (hexS Y Z W))
      (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- R5
    whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z))
      (whiskerRightIso (assocInvNat (𝟙 X) (braid Y W) (𝟙 Z))
        ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z))) ≪⊗≫
    Iso.refl _

/-- The axiom's L1-L6: from the framed braiding to `Q'` — `π•⁻¹_{W,X,Y,Z}`, the naturality of `b` at `(a•_{X,Y,Z}, U_W)` (inverse),
`π•_{X,Y,Z,W}`, `S_{X⊗Y,Z,W}`, the unit constraint and the inverse naturality of `a•` at `(U_X, U_Y, b_{Z,W})`, `π•⁻¹_{X,Y,W,Z}`. -/
def blockStrandFramedToHalf (X Y Z W : B) : blockStrandFramed X Y Z W ≅ blockStrandHalf X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W)
      (pentRev W X Y Z).symm ≪⊗≫
    -- L2
    whiskerLeftIso ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W)
      (whiskerRightIso (braidNat (assocInv X Y Z) (𝟙 W)).symm
        (assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    -- L3
    whiskerRightIso (pentRev X Y Z W)
      (braid ((X ⊗ Y) ⊗ Z) W ≫ assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- L4
    whiskerLeftIso (assocInv X Y (Z ⊗ W))
      (whiskerRightIso (hexS (X ⊗ Y) Z W) (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- L5
    whiskerRightIso
      (whiskerLeftIso (assocInv X Y (Z ⊗ W)) (tensorIdLeft X Y (braid Z W)).symm ≪≫
        (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).symm)
      (assocInv (X ⊗ Y) W Z ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ≪⊗≫
    -- L6
    whiskerLeftIso (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W))
      (whiskerRightIso (pentRev X Y W Z).symm
        ((braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ≪⊗≫
    Iso.refl _

/-- ASSOC: the axiom's L1-L6 followed by R6 inverted — the braiding carried along `a•_{X,Y,Z}`, opened by `S_{X⊗Y,Z,W}` and then by
`S_{X,Y,W} ⊗ Z` (`tensorRightIso₃₃`), with the reversed pentagonators and unit constraints the words require. -/
def blockStrandOpenAssoc (X Y Z W : B) : blockStrandFramed X Y Z W ≅ blockStrandWord X Y Z W :=
  blockStrandFramedToHalf X Y Z W ≪≫
    (Iso.refl _ ≪⊗≫
      whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z)
        (tensorRightIso₃₃ (hexS X Y W) Z) ≪⊗≫
      Iso.refl _)

end Openings

section Theorem

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- DAG node `lem_block_strand_two_openings_weak`, the CLAIM: the nested opening and the opening along the associator of the framed
`b_{X⊗(Y⊗Z),W}` agree, `blockStrandOpenNested = blockStrandOpenAssoc`.

**Proof (the node's steps; carried out below).** Stay's axiom (3,1), the field `shuffle_3_1 X Y Z W` (`Weak/Braided.lean` l. 321), is the
equation `L1 ⊗≫ … ⊗≫ L6 = R1 ⊗≫ … ⊗≫ R6` of 2-cells `blockStrandFramed ⇒ blockStrandHalf`, with `blockStrandFramedToHalf = L1 ⊗≫ … ⊗≫ L6`,
`blockStrandOpenNested = R1 ⊗≫ … ⊗≫ R5` and `R6 = (tensorRightIso₃₃ (hexS X Y W) Z).inv` whiskered. Postcompose with `R6⁻¹`
(`Iso.ext`, unfold, `rw [shuffle_3_1]`, `bicategory`). The mirror, cell for cell, of `strandBlock_openNested_eq_openAssoc`. -/
theorem blockStrand_openNested_eq_openAssoc (X Y Z W : B) :
    blockStrandOpenNested X Y Z W = blockStrandOpenAssoc X Y Z W := by
  have h := BraidedMonoidalBicategoryWeak.shuffle_3_1 X Y Z W
  have hL : (blockStrandFramedToHalf X Y Z W).hom =
      𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫
          assocInv W X (Y ⊗ Z) ≫ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ assocInv X (Y ⊗ Z) W ◁ braid (X ⊗ (Y ⊗ Z)) W ◁
        (pentRev W X Y Z).inv ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ assocInv X (Y ⊗ Z) W ◁
        ((braidNat (assocInv X Y Z) (𝟙 W)).inv ▷
          (assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ⊗≫
      (pentRev X Y Z W).hom ▷
        (braid ((X ⊗ Y) ⊗ Z) W ≫ assocInv W (X ⊗ Y) Z ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      assocInv X Y (Z ⊗ W) ◁ ((hexS (X ⊗ Y) Z W).hom ▷ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      (assocInv X Y (Z ⊗ W) ◁ (tensorIdLeft X Y (braid Z W)).inv ≫
          (assocInvNat (𝟙 X) (𝟙 Y) (braid Z W)).inv) ▷
        (assocInv (X ⊗ Y) W Z ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁
        ((pentRev X Y W Z).inv ▷ ((braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z))) ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
          (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) := by
    simp only [blockStrandFramedToHalf, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  have hR : (blockStrandOpenNested X Y Z W).hom ≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁ assocInv X (Y ⊗ W) Z ◁
        (tensorRightIso₃₃ (hexS X Y W) Z).inv =
      𝟙 ((𝟙 X ⊗ₘ assocInv Y Z W) ≫ assocInv X (Y ⊗ Z) W ≫ braid (X ⊗ (Y ⊗ Z)) W ≫
          assocInv W X (Y ⊗ Z) ≫ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ ((hexS X (Y ⊗ Z) W).hom ▷ assocInv (W ⊗ X) Y Z) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ◁ assocInv X W (Y ⊗ Z) ◁
        ((tensorIdRight (braid X W) Y Z).inv ▷ assocInv (W ⊗ X) Y Z ≫
          (assocInvNat (braid X W) (𝟙 Y) (𝟙 Z)).hom) ⊗≫
      (𝟙 X ⊗ₘ assocInv Y Z W) ◁ (𝟙 X ⊗ₘ braid (Y ⊗ Z) W) ◁
        ((pentRev X W Y Z).inv ▷ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ⊗≫
      (tensorLeftIso₃₃ X (hexS Y Z W)).hom ▷
        (assocInv X (W ⊗ Y) Z ≫ (assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z)) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁
        ((assocInvNat (𝟙 X) (braid Y W) (𝟙 Z)).hom ▷
          ((assocInv X W Y ⊗ₘ 𝟙 Z) ≫ ((braid X W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z))) ⊗≫
      (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁ assocInv X (Y ⊗ W) Z ◁
        (tensorRightIso₃₃ (hexS X Y W) Z).inv ⊗≫
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z ≫
          (assocInv X Y W ⊗ₘ 𝟙 Z) ≫ (braid (X ⊗ Y) W ⊗ₘ 𝟙 Z) ≫ (assocInv W X Y ⊗ₘ 𝟙 Z)) := by
    simp only [blockStrandOpenNested, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  ext
  rw [← cancel_mono ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ◁ (𝟙 X ⊗ₘ assocInv Y W Z) ◁ assocInv X (Y ⊗ W) Z ◁
    (tensorRightIso₃₃ (hexS X Y W) Z).inv), hR, ← h, ← hL]
  rw [show (blockStrandOpenAssoc X Y Z W).hom = (blockStrandFramedToHalf X Y Z W).hom ≫
      (Iso.refl _ ≪⊗≫ whiskerLeftIso ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z)
        (tensorRightIso₃₃ (hexS X Y W) Z) ≪⊗≫ Iso.refl _).hom from rfl, Category.assoc]
  conv_lhs => rw [← Category.comp_id (blockStrandFramedToHalf X Y Z W).hom]
  congr 1
  calc 𝟙 _ = 𝟙 _ ⊗≫ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ braid Z W)) ≫ (𝟙 X ⊗ₘ assocInv Y W Z) ≫ assocInv X (Y ⊗ W) Z) ◁
          ((tensorRightIso₃₃ (hexS X Y W) Z).hom ≫ (tensorRightIso₃₃ (hexS X Y W) Z).inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]; bicategory

end Theorem

end BraidedMonoidalBicategory

end Cattrace
