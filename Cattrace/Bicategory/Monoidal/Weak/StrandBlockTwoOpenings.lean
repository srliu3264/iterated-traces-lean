import Cattrace.Bicategory.Monoidal.Weak.Braided

/-!
# The two openings of a strand past a block of three, `b_{X,(Y⊗Z)⊗W}`, agree (Stay's axiom (1,3) as a statement about openings)

DAG node `lem_strand_block_two_openings_weak` (region 5 of the direct route for `lem_cyclic_shift_braiding_syllepsis_compat` and its
mirror; G1 hand CS, 2026-11-17). Over a braided monoidal bicategory in the FULLY WEAK sense (`Cattrace.BraidedMonoidalBicategoryWeak`,
`def_braided_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the axiom (1,3) "shuffling one
object A into three objects B, C, D", l. 1182-1337; the field `shuffle_1_3`, `Cattrace.Bicategory.Monoidal.Weak.Braided`), for 0-cells
`X, Y, Z, W` the braiding of the strand `X` past the block `(Y ⊗ Z) ⊗ W`, framed as the axiom's source

  `strandBlockFramed = (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ b_{X,(Y⊗Z)⊗W} ⊙ a_{Y⊗Z,W,X} ⊙ a_{Y,Z,W⊗X}`,

has two full openings into the three single braidings `b_{X,Y}, b_{X,Z}, b_{X,W}`, both ending at the fully opened word
`strandBlockWord = ((b_{X,Y} ⊗ Z) ⊗ W) ⊙ (a_{Y,X,Z} ⊗ W) ⊙ a_{Y,X⊗Z,W} ⊙ (Y ⊗ (b_{X,Z} ⊗ W)) ⊙ (Y ⊗ a_{Z,X,W}) ⊙ (Y ⊗ (Z ⊗ b_{X,W}))`:

* `strandBlockOpenNested` (the axiom's R1-R5): the hexagon `R_{X,Y⊗Z,W}` (`X` past `Y ⊗ Z`, then past `W`), the unit constraint and the
  naturality of `a` at `(U_Y, U_Z, b_{X,W})`, `π⁻¹_{Y,Z,X,W}`, then `R_{X,Y,Z} ⊗ W` (`X` past `Y`, then `Z`) and the naturality of `a` at
  `(U_Y, b_{X,Z}, U_W)`;
* `strandBlockOpenAssoc` (the axiom's L1-L6 followed by R6 inverted): `π⁻¹_{Y,Z,W,X}`, the naturality of `b` at `(U_X, a_{Y,Z,W})` (the
  braiding carried along the associator to `b_{X,Y⊗(Z⊗W)}`), `π_{X,Y,Z,W}`, the hexagon `R_{X,Y,Z⊗W}` (`X` past `Y`, then past `Z ⊗ W`), the
  unit constraint and the inverse naturality of `a` at `(b_{X,Y}, U_Z, U_W)`, `π⁻¹_{Y,X,Z,W}`, then `Y ⊗ R_{X,Z,W}` (`X` past `Z`, then `W`).

CLAIM `strandBlock_openNested_eq_openAssoc`: `strandBlockOpenNested = strandBlockOpenAssoc`. It is Stay's axiom (1,3) rearranged:
`shuffle_1_3 X Y Z W` says `L1 ; … ; L6 = R1 ; … ; R6` as 2-cells `P ⇒ Q`; postcomposing with `R6⁻¹` (`Y ⊗ R_{X,Z,W}` re-opened) gives the
claim (every face invertible; the `⊗≫`-glue re-associated by `bicategory`). Nothing else is used.
Region 5 of the cyclic-shift nodes applies it at `(S, R', R, S')` to `Mid`'s block crossing `b_{S,R'⊗(R⊗S')}` (merged by `R_{S,R⊗S',R'}` in
`Θ_L`'s L3 — the nested side after `braidNat (𝟙 S) (assocInv R' R S')` — against `R_{S,S',R'⊗R}` in `Θ_R`'s R5) and at `(R, S', S, R')` to
`Mid'`; the mirror uses the (3,1) twin `lem_block_strand_two_openings_weak`. The 1-cell words are the axiom's own (`Weak/Braided.lean`
l. 274-307), so that the proof is a rearrangement.

Conventions as in `Cattrace.Bicategory.Monoidal.Weak.Braided`: composition diagrammatic, `X ⊗ f := 𝟙 X ⊗ₘ f`; `≪⊗≫` inserts the
associators and unitors of `B`. Edge checks: `Y = Z = W` keeps two different composites; one-object case: identities; quasistrict: casts.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Openings

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The framed strand-past-block braiding `(a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ⊙ b_{X,(Y⊗Z)⊗W} ⊙ a_{Y⊗Z,W,X} ⊙ a_{Y,Z,W⊗X}`
`: ((X ⊗ Y) ⊗ Z) ⊗ W → Y ⊗ (Z ⊗ (W ⊗ X))`, the axiom's source `P`. -/
abbrev strandBlockFramed (X Y Z W : B) : ((X ⊗ Y) ⊗ Z) ⊗ W ⟶ Y ⊗ (Z ⊗ (W ⊗ X)) :=
  (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
    assoc Y Z (W ⊗ X)

/-- The axiom's target `Q = ((b_{X,Y} ⊗ Z) ⊗ W) ⊙ (a_{Y,X,Z} ⊗ W) ⊙ a_{Y,X⊗Z,W} ⊙ (Y ⊗ a_{X,Z,W}) ⊙ (Y ⊗ b_{X,Z⊗W}) ⊙ (Y ⊗ a_{Z,W,X})`
(`X` past `Y`, then past the block `Z ⊗ W`). -/
abbrev strandBlockHalf (X Y Z W : B) : ((X ⊗ Y) ⊗ Z) ⊗ W ⟶ Y ⊗ (Z ⊗ (W ⊗ X)) :=
  ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫ (𝟙 Y ⊗ₘ assoc X Z W) ≫
    (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)

/-- The fully opened word `((b_{X,Y} ⊗ Z) ⊗ W) ⊙ (a_{Y,X,Z} ⊗ W) ⊙ a_{Y,X⊗Z,W} ⊙ (Y ⊗ (b_{X,Z} ⊗ W)) ⊙ (Y ⊗ a_{Z,X,W}) ⊙ (Y ⊗ (Z ⊗ b_{X,W}))`:
`X` past `Y`, past `Z`, past `W` (the axiom's word before R6). -/
abbrev strandBlockWord (X Y Z W : B) : ((X ⊗ Y) ⊗ Z) ⊗ W ⟶ Y ⊗ (Z ⊗ (W ⊗ X)) :=
  ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
    (𝟙 Y ⊗ₘ (braid X Z ⊗ₘ 𝟙 W)) ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))

/-- NESTED: the axiom's R1-R5 — `R_{X,Y⊗Z,W}`, the unit constraint and the naturality of `a` at `(U_Y, U_Z, b_{X,W})`, `π⁻¹_{Y,Z,X,W}`,
`R_{X,Y,Z} ⊗ W`, the naturality of `a` at `(U_Y, b_{X,Z}, U_W)`. -/
def strandBlockOpenNested (X Y Z W : B) : strandBlockFramed X Y Z W ≅ strandBlockWord X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- R1
    whiskerLeftIso (assoc X Y Z ⊗ₘ 𝟙 W)
      (whiskerRightIso (hexR X (Y ⊗ Z) W) (assoc Y Z (W ⊗ X))) ≪⊗≫
    -- R2
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ≫ assoc (Y ⊗ Z) X W)
      (whiskerRightIso (tensorIdLeft Y Z (braid X W)).symm (assoc Y Z (W ⊗ X)) ≪≫
        assocNat (𝟙 Y) (𝟙 Z) (braid X W)) ≪⊗≫
    -- R3
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W))
      (whiskerRightIso (pentagonator Y Z X W).symm (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    -- R4
    whiskerRightIso (tensorRightIso₃₃ (hexR X Y Z) W)
      (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ≪⊗≫
    -- R5
    whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W))
      (whiskerRightIso (assocNat (𝟙 Y) (braid X Z) (𝟙 W))
        ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ≪⊗≫
    Iso.refl _

/-- The axiom's L1-L6: from the framed braiding to `Q` — `π⁻¹_{Y,Z,W,X}`, the naturality of `b` at `(U_X, a_{Y,Z,W})` (inverse),
`π_{X,Y,Z,W}`, `R_{X,Y,Z⊗W}`, the unit constraint and the inverse naturality of `a` at `(b_{X,Y}, U_Z, U_W)`, `π⁻¹_{Y,X,Z,W}`. -/
def strandBlockFramedToHalf (X Y Z W : B) : strandBlockFramed X Y Z W ≅ strandBlockHalf X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W))
      (pentagonator Y Z W X).symm ≪⊗≫
    -- L2
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
      (whiskerRightIso (braidNat (𝟙 X) (assoc Y Z W)).symm
        (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
    -- L3
    whiskerRightIso (pentagonator X Y Z W)
      (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc (X ⊗ Y) Z W)
      (whiskerRightIso (hexR X Y (Z ⊗ W)) (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    -- L5
    whiskerRightIso
      (whiskerLeftIso (assoc (X ⊗ Y) Z W) (tensorIdRight (braid X Y) Z W).symm ≪≫
        (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).symm)
      (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    -- L6
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)
      (whiskerRightIso (pentagonator Y X Z W).symm
        ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
    Iso.refl _

/-- ASSOC: the axiom's L1-L6 followed by R6 inverted — the braiding carried along `a_{Y,Z,W}`, opened by `R_{X,Y,Z⊗W}` and then by
`Y ⊗ R_{X,Z,W}` (`tensorLeftIso₃₃`), with the pentagonators and unit constraints the words require. -/
def strandBlockOpenAssoc (X Y Z W : B) : strandBlockFramed X Y Z W ≅ strandBlockWord X Y Z W :=
  strandBlockFramedToHalf X Y Z W ≪≫
    (Iso.refl _ ≪⊗≫
      whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W)
        (tensorLeftIso₃₃ Y (hexR X Z W)) ≪⊗≫
      Iso.refl _)

end Openings

section Theorem

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- DAG node `lem_strand_block_two_openings_weak`, the CLAIM: the nested opening and the opening along the associator of the framed
`b_{X,(Y⊗Z)⊗W}` agree, `strandBlockOpenNested = strandBlockOpenAssoc`.

**Proof (the node's steps; carried out below).** Stay's axiom (1,3), the field `shuffle_1_3 X Y Z W` (`Weak/Braided.lean` l. 274), is the
equation `L1 ⊗≫ … ⊗≫ L6 = R1 ⊗≫ … ⊗≫ R6` of 2-cells `strandBlockFramed ⇒ strandBlockHalf`, where `strandBlockFramedToHalf = L1 ⊗≫ … ⊗≫ L6`,
`strandBlockOpenNested = R1 ⊗≫ … ⊗≫ R5` and `R6 = (tensorLeftIso₃₃ Y (hexR X Z W)).inv` whiskered. Postcompose the axiom with `R6⁻¹`:
`strandBlockFramedToHalf ≪≫ R6⁻¹ = strandBlockOpenAssoc` on the left and `R1 ⊗≫ … ⊗≫ R5 ⊗≫ R6 ⊗≫ R6⁻¹ = strandBlockOpenNested` on the right;
the `⊗≫`-glue differs by associators of `B` only (`Iso.ext`, unfold, `rw [shuffle_1_3]`, `bicategory`). No other axiom. -/
theorem strandBlock_openNested_eq_openAssoc (X Y Z W : B) :
    strandBlockOpenNested X Y Z W = strandBlockOpenAssoc X Y Z W := by
  have h := BraidedMonoidalBicategoryWeak.shuffle_1_3 X Y Z W
  -- the axiom's left side is `strandBlockFramedToHalf` up to glue
  have hL : (strandBlockFramedToHalf X Y Z W).hom =
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
          assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁ braid X ((Y ⊗ Z) ⊗ W) ◁
        (pentagonator Y Z W X).inv ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ assoc X (Y ⊗ Z) W ◁
        ((braidNat (𝟙 X) (assoc Y Z W)).inv ▷ (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
      (pentagonator X Y Z W).hom ▷
        (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      assoc (X ⊗ Y) Z W ◁ ((hexR X Y (Z ⊗ W)).hom ▷ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      (assoc (X ⊗ Y) Z W ◁ (tensorIdRight (braid X Y) Z W).inv ≫
          (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).inv) ▷
        (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁
        ((pentagonator Y X Z W).inv ▷ ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ⊗≫
      𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
          (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
    simp only [strandBlockFramedToHalf, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  -- the axiom's right side is `strandBlockOpenNested` followed by R6
  have hR : (strandBlockOpenNested X Y Z W).hom ≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁
        (tensorLeftIso₃₃ Y (hexR X Z W)).inv =
      𝟙 ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W) ≫ assoc (Y ⊗ Z) W X ≫
          assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR X (Y ⊗ Z) W).hom ▷ assoc Y Z (W ⊗ X)) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁ assoc (Y ⊗ Z) X W ◁
        ((tensorIdLeft Y Z (braid X W)).inv ▷ assoc Y Z (W ⊗ X) ≫
          (assocNat (𝟙 Y) (𝟙 Z) (braid X W)).hom) ⊗≫
      (assoc X Y Z ⊗ₘ 𝟙 W) ◁ (braid X (Y ⊗ Z) ⊗ₘ 𝟙 W) ◁
        ((pentagonator Y Z X W).inv ▷ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
      (tensorRightIso₃₃ (hexR X Y Z) W).hom ▷
        (assoc Y (Z ⊗ X) W ≫ (𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W))) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁
        ((assocNat (𝟙 Y) (braid X Z) (𝟙 W)).hom ▷
          ((𝟙 Y ⊗ₘ assoc Z X W) ≫ (𝟙 Y ⊗ₘ (𝟙 Z ⊗ₘ braid X W)))) ⊗≫
      ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁
        (tensorLeftIso₃₃ Y (hexR X Z W)).inv ⊗≫
      𝟙 (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W ≫
          (𝟙 Y ⊗ₘ assoc X Z W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) := by
    simp only [strandBlockOpenNested, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  ext
  rw [← cancel_mono (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ◁ (assoc Y X Z ⊗ₘ 𝟙 W) ◁ assoc Y (X ⊗ Z) W ◁
    (tensorLeftIso₃₃ Y (hexR X Z W)).inv), hR, ← h, ← hL]
  rw [show (strandBlockOpenAssoc X Y Z W).hom = (strandBlockFramedToHalf X Y Z W).hom ≫
      (Iso.refl _ ≪⊗≫ whiskerLeftIso (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W)
        (tensorLeftIso₃₃ Y (hexR X Z W)) ≪⊗≫ Iso.refl _).hom from rfl, Category.assoc]
  conv_lhs => rw [← Category.comp_id (strandBlockFramedToHalf X Y Z W).hom]
  congr 1
  calc 𝟙 _ = 𝟙 _ ⊗≫ (((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W) ≫ (assoc Y X Z ⊗ₘ 𝟙 W) ≫ assoc Y (X ⊗ Z) W) ◁
          ((tensorLeftIso₃₃ Y (hexR X Z W)).hom ≫ (tensorLeftIso₃₃ Y (hexR X Z W)).inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by
        simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom]; bicategory

end Theorem

end BraidedMonoidalBicategory

end Cattrace
