import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands

/-!
# Region R1 of the residue (O): the braid bookkeeping cancels (`lem_three_block_openings_residue_braid_cancel`)

Part of `lem_three_block_cyclic_shift_compat_weak`'s instance (O) = `threeBlockOpeningsResidue_weak` (`Weak/ThreeBlockCanonical/OpeningsResidue`),
proved DIRECTLY from Stay's axioms region by region (the maintainer's re-ruling of 2026-11-17; su's `RESIDUE_O_PLAN.md` §1(b), §2 R1). G2 hand cb.

The right side of (O), `skeletonLink ≪≫ botAssembly ≪≫ cyclicShiftThreeFirstIso`, is `topTailShift⁻¹` followed by
`closingLink ≪≫ botTailShift ≪≫ botAssembly ≪≫ cyclicShiftThreeFirstIso : closingSkeletonTop ≅ cyclicShiftThree`. Both words
share the PREFIX `(U_Bx ⊗ a•_{By,Z,X'}) ⊙ a•_{Bx,W,X'} ⊙ b_{Bx⊗W,X'}` (`openingsResiduePrefix`) and differ in the TAIL after the
braiding (`openingsResidueTailTop`, `openingsResidueTailShift`). `closingLink` ends with `(braidNat ρ U_X')⁻¹ ; rebracketPre⁻¹`
and `cyclicShiftThreeFirstIso` begins with `rebracketPre ; braidNat ρ U_X'` (the same `ρ = openRebracket`); between them
`botTailShift ≫ botAssembly` act on the tail only. By `whisker_exchange` the tail cells slide past both bookkeeping cells, the two
`rebracketPre` and the two `braidNat` meet and cancel, and the right side becomes `prefix ◁ openingsResidueRightTail`, where
`openingsResidueRightTail : TAIL_top ≅ TAIL_cST` is the composite of the remaining cells read with `U_X' ⊗ ρ` AFTER the braiding
(the `⋆` reading). Letters: `Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `W = By ⊗ Z`, `V = Bx ⊗ Y`, `Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`, `Ez = Z' ⊗ Z`,
`φ = a•_{X',Bx,Y} ⊙ (a•_{X',X,Y'} ⊗ U_Y) ⊙ a_{Ex,Y',Y}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

section Sandwich

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The sandwich cancellation** (generic): a 2-cell `θ` acting on the segment after an invertible bookkeeping cell `η : u ≅ v` is
carried across it unchanged — `η⁻¹ ▷ h ; u ◁ θ ; η ▷ h' = v ◁ θ` (`whisker_exchange`, then `η⁻¹ ; η = 𝟙`). -/
theorem whisker_sandwich_cancel {P Q R : C} {u v : P ⟶ Q} (η : u ≅ v) {h h' : Q ⟶ R} (θ : h ⟶ h') :
    η.inv ▷ h ≫ u ◁ θ ≫ η.hom ▷ h' = v ◁ θ := by
  rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

end Sandwich

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **`braidNat_sandwich_cancel`** (the (w5)-type identification pattern of every ω-transport): a cell `θ` on the segment after the braiding
`b_{A',Y}` is read, through the pseudonaturality `braidNat f (𝟙 Y)` of `b` at `f` and the identity of `Y`, as the same cell after
`b_{A,Y} ⊙ (U_Y ⊗ f)`: `(braidNat f U_Y)⁻¹ ▷ h ; ((f ⊗ U_Y) ⊙ b_{A',Y}) ◁ θ ; (braidNat f U_Y) ▷ h' = (b_{A,Y} ⊙ (U_Y ⊗ f)) ◁ θ`. -/
theorem braidNat_sandwich_cancel {A A' Y R : B} (f : A ⟶ A') {h h' : Y ⊗ A' ⟶ R} (θ : h ⟶ h') :
    (braidNat f (𝟙 Y)).inv ▷ h ≫ ((f ⊗ₘ 𝟙 Y) ≫ braid A' Y) ◁ θ ≫ (braidNat f (𝟙 Y)).hom ▷ h' =
      (braid A Y ≫ (𝟙 Y ⊗ₘ f)) ◁ θ :=
  whisker_sandwich_cancel (braidNat f (𝟙 Y)) θ

section Regions

variable (X X' Y Y' Z Z' : B)

/-- The common prefix of `closingSkeletonTop` and `cyclicShiftThree`: `(U_Bx ⊗ a•_{By,Z,X'}) ⊙ a•_{Bx,W,X'} ⊙ b_{Bx⊗W,X'}`. -/
abbrev openingsResiduePrefix :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ X' ⊗ ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) :=
  (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X' ≫
    braid ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) X'

/-- `TAIL_top`: the tail of `closingSkeletonTop` after the braiding — the top route's closing a-parts, unassembled:
`(U_X' ⊗ a_{X,Y',W}) ⊙ (U_X' ⊗ (U_X ⊗ (U_Y' ⊗ a_{Y,Z',Z}))) ⊙ (U_X' ⊗ (U_X ⊗ a•_{Y',Y,Ez})) ⊙ a•_{X',X,Ey⊗Ez}`. -/
abbrev openingsResidueTailTop :
    X' ⊗ ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 X' ⊗ₘ assoc X Y' ((Y ⊗ Z') ⊗ Z)) ≫ (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z))) ≫
    (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))

/-- `TAIL_cST`: the tail of `cyclicShiftThree` after the braiding — the rest of the two-block shift and the (w5) rebracketing:
`a•_{X',Bx,W} ⊙ (a•_{X',X,Y'} ⊗ U_W) ⊙ a_{Ex,Y',W} ⊙ (U_Ex ⊗ rebr)`. -/
abbrev openingsResidueTailShift :
    X' ⊗ ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫
    assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
    (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))

/-! `closingSkeletonTop` and `cyclicShiftThree` are `prefix ⊙ TAIL_top` and `prefix ⊙ TAIL_cST` up to associators only (the class is
weak: 1-cell composition is associative up to `α_`, so these are coherence isomorphisms, the `⊗≫` glue of the statements below, not
equalities). -/

/-- The a•-prefix of the bottom skeleton before its braiding: `a•_{Bx,By,Z⊗X'} ⊙ (a•_{Bx,Y,Z'} ⊗ U) ⊙ a•_{(V⊗Z'),Z,X'}`. -/
abbrev openingsResidueBotPrefix :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) ⊗ X' :=
  assocInv (X ⊗ Y') (Y ⊗ Z') (Z ⊗ X') ≫ (assocInv (X ⊗ Y') Y Z' ⊗ₘ 𝟙 (Z ⊗ X')) ≫
    assocInv (((X ⊗ Y') ⊗ Y) ⊗ Z') Z X'

/-- The tail of `closingSkeletonBot` after its braiding (the bottom route's closing a-parts, split). -/
abbrev openingsResidueBotTail :
    X' ⊗ ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 X' ⊗ₘ assoc ((X ⊗ Y') ⊗ Y) Z' Z) ≫ (𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫
    (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))

/-- The tail of `cyclicShiftThreeFirst` after its braiding: `a•_{X',V⊗Z',Z} ⊙ (a•_{X',V,Z'} ⊗ U) ⊙ a_{X'⊗V,Z',Z} ⊙ (φ ⊗ U_Ez) ⊙ a_{Ex,Ey,Ez}`. -/
abbrev openingsResidueFirstTail :
    X' ⊗ ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
    assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
    ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
    assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z)

/-- **The bookkeeping cell** `Φ` of the two routes' braidings: `(braidNat ρ U_X')⁻¹` then `rebracketPre⁻¹`, read on the prefix words,
`P ⊙ (U_X' ⊗ ρ) ≅ [bottom a•-prefix] ⊙ b_{(V⊗Z')⊗Z,X'}` (`closingLink`'s last two factors; `cyclicShiftThreeFirstIso`'s first two are `Φ⁻¹`). -/
def openingsResidueBookkeeping :
    openingsResiduePrefix X X' Y Y' Z Z' ≫ (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') ≅
      openingsResidueBotPrefix X X' Y Y' Z Z' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ assocInv (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) X')
      (braidNat (openRebracket X Y Y' Z Z') (𝟙 X')).symm ≪⊗≫
    whiskerRightIso (rebracketPre (X ⊗ Y') Y Z' Z X').symm (braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') ≪⊗≫
    Iso.refl _

/-- **The bottom tail slot**: the cells of `botTailShift` and `botAssembly` read after the bottom braiding (their common left whisker
`[bottom a•-prefix] ⊙ b_{(V⊗Z')⊗Z,X'}` removed): the bottom route's closing a-parts assembled to the first-block tail. -/
def openingsResidueBotTailSlot : openingsResidueBotTail X X' Y Y' Z Z' ≅ openingsResidueFirstTail X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- (4a) botTailShift: k15 at the closing a-part of the pair `Z`
    whiskerRightIso (pentagonInvPair X' ((X ⊗ Y') ⊗ Y) Z' Z)
      ((𝟙 X' ⊗ₘ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
        assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    -- (4b) `a_{X',V,Ez}` past the inner closing a-part
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)
      (whiskerRightIso (assocNat (𝟙 X') (assoc X Y' Y) (𝟙 (Z' ⊗ Z))).symm
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- (4c) `(a•_{X',X,Ey} ⊗ U) ⊙ (a_{X',X,Ey} ⊗ U)` inserted
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso
        (((tensorFun B).mapId (X' ⊗ (X ⊗ (Y' ⊗ Y)), Z' ⊗ Z)).symm ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocCounit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' X (Y' ⊗ Y)) (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        (assoc X' (X ⊗ (Y' ⊗ Y)) (Z' ⊗ Z) ≫ (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫
          assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- (4d) `pentShiftRight` at `(X', X, Ey, Ez)`
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso (pentShiftRight X' X (Y' ⊗ Y) (Z' ⊗ Z))
        ((𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≫ assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- (4e) `(U ⊗ a•) ⊙ (U ⊗ a)` cancelled
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z) ≫ assoc X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorLeftComp X' (assocInv X (Y' ⊗ Y) (Z' ⊗ Z)) (assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (assocCounit X (Y' ⊗ Y) (Z' ⊗ Z))) ≪≫
          (tensorFun B).mapId (X', X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))))
        (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) ≪⊗≫
    -- (4f) the unit of `a` at `(X', X, Ey ⊗ Ez)`
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫ ((𝟙 X' ⊗ₘ assoc X Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫
        (assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))
      (assocUnit X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))).symm ≪⊗≫
    -- (5a) botAssembly: the pentagonator of `closeOpen` at the pair `Y`, under `− ⊗ U_Ez`
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z)
      (whiskerRightIso
        ((tensorFun B).map₂Iso (Iso.prod (closePhi X X' Y Y') (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorRightComp (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)
            (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm)
        ((assocInv X' X (Y' ⊗ Y) ⊗ₘ 𝟙 (Z' ⊗ Z)) ≫ assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    -- (5b) `(a_{X',X,Ey} ⊗ U) ⊙ (a•_{X',X,Ey} ⊗ U)` cancelled
    whiskerLeftIso (assocInv X' (((X ⊗ Y') ⊗ Y) ⊗ Z') Z ≫ (assocInv X' ((X ⊗ Y') ⊗ Y) Z' ⊗ₘ 𝟙 Z) ≫
        assoc (X' ⊗ ((X ⊗ Y') ⊗ Y)) Z' Z ≫
        ((assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y) ⊗ₘ 𝟙 (Z' ⊗ Z)))
      (whiskerRightIso
        (tensorRightComp (assoc X' X (Y' ⊗ Y)) (assocInv X' X (Y' ⊗ Y)) (Z' ⊗ Z) ≪≫
          (tensorFun B).map₂Iso (Iso.prod (assocUnit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
          (tensorFun B).mapId ((X' ⊗ X) ⊗ (Y' ⊗ Y), Z' ⊗ Z))
        (assoc (X' ⊗ X) (Y' ⊗ Y) (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- **The closing-link slot**: the middle cells of `closingLink` (merge, `U_X' ⊗ fiveStrand⁻¹`, split) read after the top braiding:
`TAIL_top ≅ (U_X' ⊗ ρ) ⊙ [bottom tail]`. -/
def openingsResidueLinkSlot :
    openingsResidueTailTop X X' Y Y' Z Z' ≅ (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') ≫ openingsResidueBotTail X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫
    -- (1) the top closing a-parts merged on `X'`
    whiskerRightIso
      (whiskerRightIso
        (tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z)) (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
        (𝟙 X' ⊗ₘ (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z))) ≪≫
        tensorLeftComp X' (assoc X Y' ((Y ⊗ Z') ⊗ Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)))
          (𝟙 X ⊗ₘ assocInv Y' Y (Z' ⊗ Z)))
      (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    -- (2) the five-strand identity, then the bottom closing a-parts split
    whiskerRightIso
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (fiveStrand X Y Y' Z Z').symm) ≪≫
        (tensorLeftComp X' (openRebracket X Y Y' Z Z') (openTailBot X Y Y' Z Z')).symm ≪≫
        whiskerLeftIso (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z')
          ((tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z ≫ (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z)))
              (assoc X (Y' ⊗ Y) (Z' ⊗ Z))).symm ≪≫
            whiskerRightIso
              (tensorLeftComp X' (assoc ((X ⊗ Y') ⊗ Y) Z' Z) (assoc X Y' Y ⊗ₘ 𝟙 (Z' ⊗ Z))).symm
              (𝟙 X' ⊗ₘ assoc X (Y' ⊗ Y) (Z' ⊗ Z))))
      (assocInv X' X ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))) ≪⊗≫
    Iso.refl _

/-- **The right tail of (O)** (`⋆` reading): the cells of `closingLink` (without its two bookkeeping cells), `botTailShift`, `botAssembly`
and `cyclicShiftThreeFirstIso` (without its two bookkeeping cells), read in the tail slot after `b_{Bx⊗W,X'}` with `U_X' ⊗ ρ` in place of
`[a•-prefix of the bottom skeleton] ⊙ b_{(V⊗Z')⊗Z,X'}`. -/
def openingsResidueRightTail : openingsResidueTailTop X X' Y Y' Z Z' ≅ openingsResidueTailShift X X' Y Y' Z Z' :=
  openingsResidueLinkSlot X X' Y Y' Z Z' ≪⊗≫
    whiskerLeftIso (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z') (openingsResidueBotTailSlot X X' Y Y' Z Z') ≪⊗≫
    (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z) ≪⊗≫
    Iso.refl _

/-- `closingLink` factored: the link slot under the prefix, then the bookkeeping cell `Φ` before the bottom tail. -/
theorem closingLink_hom_factor :
    (closingLink X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ openingsResiduePrefix X X' Y Y' Z Z' ◁ (openingsResidueLinkSlot X X' Y Y' Z Z').hom ⊗≫
        (openingsResidueBookkeeping X X' Y Y' Z Z').hom ▷ openingsResidueBotTail X X' Y Y' Z Z' ⊗≫ 𝟙 _ := by
  simp only [closingLink, openingsResidueLinkSlot, openingsResidueBookkeeping, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

/-- `botTailShift ≪≫ botAssembly` factored: the bottom tail slot under the bottom prefix and braiding. -/
theorem botTailShift_botAssembly_hom_factor :
    (botTailShift X X' Y Y' Z Z').hom ≫ (botAssembly X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (openingsResidueBotPrefix X X' Y Y' Z Z' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') ◁
        (openingsResidueBotTailSlot X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  simp only [botTailShift, botAssembly, openingsResidueBotTailSlot, bicategoricalIsoComp, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
  bicategory

/-- `cyclicShiftThreeFirstIso` factored: `Φ⁻¹` before the first-block tail, then the (w5) associators under the prefix. -/
theorem cyclicShiftThreeFirstIso_hom_factor :
    (cyclicShiftThreeFirstIso X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ (openingsResidueBookkeeping X X' Y Y' Z Z').inv ▷ openingsResidueFirstTail X X' Y Y' Z Z' ⊗≫
        openingsResiduePrefix X X' Y Y' Z Z' ◁ (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z).hom ⊗≫ 𝟙 _ := by
  simp only [cyclicShiftThreeFirstIso, openingsResidueBookkeeping, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom,
    Iso.refl_inv]
  bicategory

/-- **R1 (`openingsResidue_braid_cancel`)**: the right side of (O) after `topTailShift⁻¹` is the prefix whiskered on the right tail.
PROOF: unfold the `≪⊗≫` glue of the four factors; the cells of `botTailShift`, `botAssembly` and the middle of `closingLink` act after
the braiding, `rebracketPre⁻¹` (`closingLink`) and `rebracketPre` (`cyclicShiftThreeFirstIso`) before it, `(braidNat ρ U_X')⁻¹` and
`braidNat ρ U_X'` at it: `whisker_exchange` moves the tail cells past the bookkeeping cells (`braidNat_sandwich_cancel`), the two
`rebracketPre` and the two `braidNat` meet and cancel (`Iso.inv_hom_id`), `bicategory` closes the associator glue. -/
theorem openingsResidue_braid_cancel :
    (closingLink X X' Y Y' Z Z' ≪≫ botTailShift X X' Y Y' Z Z' ≪≫ botAssembly X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeFirstIso X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ openingsResiduePrefix X X' Y Y' Z Z' ◁ (openingsResidueRightTail X X' Y Y' Z Z').hom ⊗≫ 𝟙 _ := by
  have hs := whisker_sandwich_cancel (openingsResidueBookkeeping X X' Y Y' Z Z').symm
    (openingsResidueBotTailSlot X X' Y Y' Z Z').hom
  simp only [Iso.symm_hom, Iso.symm_inv] at hs
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, closingLink_hom_factor, cyclicShiftThreeFirstIso_hom_factor,
    ← Category.assoc (botTailShift X X' Y Y' Z Z').hom, botTailShift_botAssembly_hom_factor]
  calc _ = 𝟙 _ ⊗≫ openingsResiduePrefix X X' Y Y' Z Z' ◁ (openingsResidueLinkSlot X X' Y Y' Z Z').hom ⊗≫
          ((openingsResidueBookkeeping X X' Y Y' Z Z').hom ▷ openingsResidueBotTail X X' Y Y' Z Z' ≫
            (openingsResidueBotPrefix X X' Y Y' Z Z' ≫ braid ((((X ⊗ Y') ⊗ Y) ⊗ Z') ⊗ Z) X') ◁
              (openingsResidueBotTailSlot X X' Y Y' Z Z').hom ≫
            (openingsResidueBookkeeping X X' Y Y' Z Z').inv ▷ openingsResidueFirstTail X X' Y Y' Z Z') ⊗≫
          openingsResiduePrefix X X' Y Y' Z Z' ◁ (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z).hom ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ openingsResiduePrefix X X' Y Y' Z Z' ◁ (openingsResidueLinkSlot X X' Y Y' Z Z').hom ⊗≫
          (openingsResiduePrefix X X' Y Y' Z Z' ≫ (𝟙 X' ⊗ₘ openRebracket X Y Y' Z Z')) ◁
            (openingsResidueBotTailSlot X X' Y Y' Z Z').hom ⊗≫
          openingsResiduePrefix X X' Y Y' Z Z' ◁ (rebracketPostA X' X Y' Y Z' Z ≪≫ rebracketPostB X' X Y' Y Z' Z).hom ⊗≫ 𝟙 _ := by
        rw [hs]
    _ = _ := by
        simp only [openingsResidueRightTail, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom,
          Bicategory.whiskerLeft_comp]
        bicategory

end Regions

end Cattrace.BraidedMonoidalBicategory
