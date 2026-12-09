import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.BraidCancel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.OpeningsResidue.PentagonNormalFormsRows2Left
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2bBotA
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TailPentagonLoop
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.TailPentagonRightUnmated
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.SlotMateKit2
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.VerticalMate

/-!
# R4b `openingsResidue_tail_pentagon_pair_z` — the F3 = K5(Ex, Y', Y, Z', Z) face of the residue (O) (G1 hand RB, 2026-11-17)

Part R4b of DAG node `lem_three_block_openings_residue_tail_pentagon` (G2 hand su's `RESIDUE_O_PLAN.md` v1.3 (β): R4 cut by faces; su's
"fits" 19:4xZ). This module owns the cut word `openingsResidueTailMid` (LA's `TailPentagonPairY` imports it) and the generic face
`pentK5_closeRebracket`, which is SW's F3 entry (stated once here, cited at its letters). The face, generic in five letters `X Y Z W V` (here `X = Ex = X' ⊗ X`, `Y = Y'`, `Z = Y`, `W = Z'`, `V = Z`), is the K5 axiom solved for
the edge `U_X ⊗ a_{Y,Z,W}`: LEFT = the pair-Z cells of `openingsResidueLeftTail` (topAssembly's merge and `closeRebracket` under `U_Ex ⊗ −`);
RIGHT = the other five pentagons of `associahedron X Y Z W V`, in R3's normal-form letters (su's route of 21:15Z): the right tail's own cells
`(pentagonator X (Y ⊗ Z) W V).symm` (rebracketPostA's), `pentShiftRight X Y Z W` under `− ⊗ U_V` (chiSimp's; row
`pentShiftRight_tensorRight_hom`), `(pentVar₂ X Y (Z ⊗ W) V).symm` (rebracketPostB's; row `pentVar₂_inv_normal`), the three naturality
squares of `a` (rebracketPostB's at `a•_{Y,Z,W}`), and the two VIRTUAL pentagons `π(X,Y,Z,W⊗V)`, `π(X⊗Y,Z,W,V)` (in no cell of the right
tail; cancelled against R4a's) written as `π⁻¹` with its counit/unit (the letters of `pentVar₂_hom`) and as `pentagonInvPair (X⊗Y) Z W V`
with the unit of `a` (the letters of `pentagonInvPair_hom_eq_pentagonator`). Proof route: `pentagonInvPair_associahedron X Y Z W V` (or
`associahedron X Y Z W V`) plus hom-category glue — the rows above, the row of `closeRebracket` under `U_X ⊗ −` (G4 B6's ClosingSlotNormal,
G2 rightB's X-slot twins of Rows2), the zigzags of `a` (`AssocEquivTriangles(Inv)`), `whisker_exchange`; no modification axiom, no cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

open SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section GenericFace

/-- The two edges `(U_X ⊗ (U_Y ⊗ a_{Z,W,V})) ⊙ (U_X ⊗ a•_{Y,Z,W⊗V})` (the pair-Z letters of the intermediate word, under `U_X ⊗ −`). -/
abbrev pentK5Src (X Y Z W V : B) : X ⊗ (Y ⊗ ((Z ⊗ W) ⊗ V)) ⟶ X ⊗ ((Y ⊗ Z) ⊗ (W ⊗ V)) :=
  (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))

/-- `U_X ⊗ rebr` with `rebr = a•_{Y,Z⊗W,V} ⊙ (a•_{Y,Z,W} ⊗ U_V) ⊙ a_{Y⊗Z,W,V}` (the pair-Z letter of `TAIL_cST`). -/
abbrev pentK5Tgt (X Y Z W V : B) : X ⊗ (Y ⊗ ((Z ⊗ W) ⊗ V)) ⟶ X ⊗ ((Y ⊗ Z) ⊗ (W ⊗ V)) :=
  𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)

/-- LEFT of the face: the two letters merged (`tensorLeftComp`), then `closeRebracket` under `U_X ⊗ −` (topAssembly (a1), (a2)). -/
def pentK5Left (X Y Z W V : B) : pentK5Src X Y Z W V ≅ pentK5Tgt X Y Z W V :=
  tensorLeftComp X (𝟙 Y ⊗ₘ assoc Z W V) (assocInv Y Z (W ⊗ V)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (closeRebracket Z Y V W))

/-- RIGHT of the face: the other five pentagons of `associahedron X Y Z W V` in the landed bricks, read from the same source to the
same target, in the NORMAL-FORM letters of R3 (su's route, 21:15Z): the cells of the right tail (rebracketPostA/B, chiSimp) keep their letters
(their rows are landed: `pentVar₂_inv_normal`, `pentShiftRight_tensorRight_hom`, `pentagonInvPair_hom_eq_pentagonator`); the two VIRTUAL
pentagons of the face (in no cell of the right tail) are written as `π` / `pentagonInvPair` with the explicit units and counits of `a`.
Steps: (1) the square `assocNat (U_X) (U_Y) a_{Z,W,V}` with the counit of `a` at `(X, Y, (Z⊗W)⊗V)` inserted; (2) [virtual] `π⁻¹(X,Y,Z,W⊗V)` with
`ε^a_{X⊗Y,Z,W⊗V}` in front and the unit of `U_X ⊗ a_{Y,Z,W⊗V}` behind (the letters of `pentVar₂_hom`; slot `π(X,Y,Z,W⊗V)`); (3) [virtual]
`pentagonInvPair (X⊗Y) Z W V ▷ a•_{X⊗Y,Z,W⊗V}` closed by `η^a_{X⊗Y,Z,W⊗V}` inverted (slot `π(X⊗Y,Z,W,V)`); (4) the square `assocNat a_{X,Y,Z} U_W U_V` with `tensorIdRight`;
(5) `(pentagonator X (Y⊗Z) W V).symm` (slot `π(X,Y⊗Z,W,V)`); (6) `pentShiftRight X Y Z W` under `− ⊗ U_V` with the counit at `(X⊗Y, Z, W)`
(slot `π(X,Y,Z,W) ⊗ V`); (7) the square `assocNat U_X a•_{Y,Z,W} U_V`; (8) `(pentVar₂ X Y (Z⊗W) V).symm` with the counit at `(X, Y, (Z⊗W)⊗V)`
(slot `π(X,Y,Z⊗W,V)`); (9) the three letters merged (`tensorLeftComp₃`). -/
def pentK5Right (X Y Z W V : B) : pentK5Src X Y Z W V ≅ pentK5Tgt X Y Z W V :=
  Iso.refl _ ≪⊗≫
    -- (1) insert a•a at (X, Y, (Z⊗W)⊗V) and move a_{Z,W,V} through a_{X,Y,·}
    whiskerRightIso (assocCounit X Y ((Z ⊗ W) ⊗ V)).symm
      ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≪⊗≫
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V))
      (whiskerRightIso (assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).symm (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≪⊗≫
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V))
      (whiskerRightIso (whiskerRightIso (tensorIdLeft X Y (assoc Z W V)) (assoc X Y (Z ⊗ (W ⊗ V))))
        (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≪⊗≫
    -- (2) π(X, Y, Z, W⊗V) [virtual: in no cell of the right tail] in normal-form letters: π⁻¹ with the counit ε^a_{X⊗Y,Z,W⊗V} in front
    --     (V1, `varSrcFirst`) and the unit of `U_X ⊗ a_{Y,Z,W⊗V}` behind (V4, `varTgtLast`) — the letters of `pentVar₂_hom`
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V))
      (varTgtLast (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V)))
        (varSrcFirst (assocCounit (X ⊗ Y) Z (W ⊗ V)) (pentagonator X Y Z (W ⊗ V)).symm ≪⊗≫
          Iso.refl ((assocInv (X ⊗ Y) Z (W ⊗ V) ≫ (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ assoc X (Y ⊗ Z) (W ⊗ V)) ≫
            (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))))) ≪⊗≫
    -- (3) π(X⊗Y, Z, W, V) [virtual] in `pentagonInvPair` letters: `pentagonInvPair (X⊗Y) Z W V ▷ a•_{X⊗Y,Z,W⊗V}`, then the unit
    --     η^a_{X⊗Y,Z,W⊗V} inverted closes `a ⊙ a•` (the letters of `pentagonInvPair_hom_eq_pentagonator`)
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V))
      (whiskerRightIso
        (whiskerRightIso (pentagonInvPair (X ⊗ Y) Z W V) (assocInv (X ⊗ Y) Z (W ⊗ V)) ≪⊗≫
          whiskerLeftIso (assocInv (X ⊗ Y) (Z ⊗ W) V ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V)
            (assocUnit (X ⊗ Y) Z (W ⊗ V)).symm ≪⊗≫
          Iso.refl (assocInv (X ⊗ Y) (Z ⊗ W) V ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ assoc ((X ⊗ Y) ⊗ Z) W V))
        ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ assoc X (Y ⊗ Z) (W ⊗ V))) ≪⊗≫
    -- (4) a_{X,Y,Z} ⊗ U_{W⊗V} past a_{·,W,V}
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ assocInv (X ⊗ Y) (Z ⊗ W) V ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V))
      (whiskerRightIso
        (whiskerLeftIso (assoc ((X ⊗ Y) ⊗ Z) W V) (tensorIdRight (assoc X Y Z) W V).symm ≪≫
          (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).symm)
        (assoc X (Y ⊗ Z) (W ⊗ V))) ≪⊗≫
    -- (5) π(X, Y⊗Z, W, V) backwards
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ assocInv (X ⊗ Y) (Z ⊗ W) V ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫
        ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V))
      (pentagonator X (Y ⊗ Z) W V).symm ≪⊗≫
    -- (6) π(X, Y, Z, W) ⊗ V as pentShiftRight, the counit at (X⊗Y, Z, W)
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ assocInv (X ⊗ Y) (Z ⊗ W) V)
      (whiskerRightIso
        (tensorRightComp₃ (assocInv (X ⊗ Y) Z W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V ≪≫
          (tensorFun B).map₂Iso (Iso.prod
            (whiskerLeftIso (assocInv (X ⊗ Y) Z W) (pentShiftRight X Y Z W) ≪⊗≫
              whiskerRightIso (assocCounit (X ⊗ Y) Z W) (assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W)) ≪⊗≫
              Iso.refl _)
            (Iso.refl (𝟙 V))) ≪≫
          (tensorRightComp (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W) V).symm)
        (assoc X ((Y ⊗ Z) ⊗ W) V ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))) ≪⊗≫
    -- (7) a•_{Y,Z,W} past a_{X,·,V}
    whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V) ≫ assocInv (X ⊗ Y) (Z ⊗ W) V ≫ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V))
      (whiskerRightIso (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≪⊗≫
    -- (8) π(X, Y, Z⊗W, V) backwards as pentVar₂, the counit at (X, Y, (Z⊗W)⊗V)
    whiskerRightIso
      (whiskerLeftIso (assocInv X Y ((Z ⊗ W) ⊗ V)) (pentVar₂ X Y (Z ⊗ W) V).symm ≪⊗≫
        whiskerRightIso (assocCounit X Y ((Z ⊗ W) ⊗ V)) (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≪⊗≫
        Iso.refl (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V))
      ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≪⊗≫
    -- (9) the three letters merged
    tensorLeftComp₃ X (assocInv Y (Z ⊗ W) V) (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V) ≪⊗≫
    Iso.refl _

/-- The hom of `pentK5Right`, with step (2) folded to `pentVar₂ X Y Z (W ⊗ V)` and step (6)'s inner cell to `(pentVar₂ X Y Z W).inv`
(`pentShiftRight_counit_iso_eq`), the `⊗≫` glue made explicit: the left side of `rightTail_unmated`. -/
private theorem pentK5Right_hom_eq (X Y Z W V : B) : (pentK5Right X Y Z W V).hom =
    (λ_ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))).inv ≫ (assocCounit X Y ((Z ⊗ W) ⊗ V)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≫ (α_ (assocInv X Y ((Z ⊗ W) ⊗ V)) (assoc X Y ((Z ⊗ W) ⊗ V)) ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))).hom ≫ (assocInv X Y ((Z ⊗ W) ⊗ V)) ◁ ((α_ (assoc X Y ((Z ⊗ W) ⊗ V)) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).inv ≫ ((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ (assoc X Y (Z ⊗ (W ⊗ V)))) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ (α_ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) (assoc X Y (Z ⊗ (W ⊗ V))) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).hom ≫ ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ◁ (pentVar₂ X Y Z (W ⊗ V)).hom ≫ (α_ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) (assocInv (X ⊗ Y) Z (W ⊗ V)) ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))).inv ≫ (((pentagonInvPair (X ⊗ Y) Z W V).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc (X ⊗ Y) Z (W ⊗ V))).inv ≫ (α_ (assocInv (X ⊗ Y) (Z ⊗ W) V) ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V))).inv) ▷ (assocInv (X ⊗ Y) Z (W ⊗ V)) ≫ (α_ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) (assoc (X ⊗ Y) Z (W ⊗ V)) (assocInv (X ⊗ Y) Z (W ⊗ V))).hom ≫ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) ◁ (assocUnit (X ⊗ Y) Z (W ⊗ V)).inv ≫ (ρ_ ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V))).hom) ▷ ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))) ≫ (α_ (assocInv (X ⊗ Y) (Z ⊗ W) V) ((assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc ((X ⊗ Y) ⊗ Z) W V)) ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc ((X ⊗ Y) ⊗ Z) W V) ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V)))).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assoc X (Y ⊗ Z) (W ⊗ V))).inv ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (((assoc ((X ⊗ Y) ⊗ Z) W V) ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V))) ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc (X ⊗ (Y ⊗ Z)) W V) (assoc X (Y ⊗ Z) (W ⊗ V))).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (pentagonator X (Y ⊗ Z) W V).inv ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assocInv (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (((tensorRightComp₃ (assocInv (X ⊗ Y) Z W) (assoc X Y Z ⊗ₘ 𝟙 W) (assoc X (Y ⊗ Z) W) V).hom ≫ (tensorFun B).map₂ ((pentVar₂ X Y Z W).inv ×ₘ 𝟙 (𝟙 V)) ≫ (tensorRightComp (assoc X Y (Z ⊗ W)) (𝟙 X ⊗ₘ assocInv Y Z W) V).inv) ▷ ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≫ (α_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ◁ ((α_ ((𝟙 X ⊗ₘ assocInv Y Z W) ⊗ₘ 𝟙 V) (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv ≫ (assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)).hom ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))) ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ◁ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).hom ≫ (assocInv (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ (α_ (assocInv (X ⊗ Y) (Z ⊗ W) V) ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv) ≫ (α_ (assocInv X Y ((Z ⊗ W) ⊗ V)) ((assocInv (X ⊗ Y) (Z ⊗ W) V) ≫ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ ((assocInv X Y ((Z ⊗ W) ⊗ V)) ◁ (pentVar₂ X Y (Z ⊗ W) V).inv ≫ (α_ (assocInv X Y ((Z ⊗ W) ⊗ V)) (assoc X Y ((Z ⊗ W) ⊗ V)) (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V)).inv ≫ (assocCounit X Y ((Z ⊗ W) ⊗ V)).hom ▷ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (λ_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V)).hom) ▷ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≫ (tensorLeftComp₃ X (assocInv Y (Z ⊗ W) V) (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom := by
  conv_lhs => rw [pentK5Right]
  conv_lhs => rw [pentShiftRight_counit_iso_eq, ← pentVar₂.eq_1]
  conv_lhs => simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The K5 face solved for `closeRebracket`** (generic; the content of R4b). PROOF (su's normal-form route, 2026-11-17 21:15Z; the LEFT row is
`pentK5Left_hom_eq` below): (i) LEFT = the three-letter mate of `tensorLeftIso₃₂ X (pentagonator Y Z W V)` outside the X-slot (`pentK5Left_hom_eq`:
the (V1) counits `whiskerLeftEquivCounit X (assocCounit Y (Z⊗W) V)`, `whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)`
in front, the (V4) unit `whiskerLeftEquivUnit X (assocUnit Y Z (W⊗V))` behind, then `tensorLeftComp₃`). (ii) RIGHT in the rows: step (2) is
`pentVar₂ X Y Z (W⊗V)` letter by letter (its hom form `pentVar₂_hom`), step (3) `pentagonInvPair (X⊗Y) Z W V` with `assocUnit` closed
(`ShadowDatum.pentagonInvPair_hom_wrec`), step (6) `pentShiftRight` with the counit `ε^a_{X⊗Y,Z,W}` = `(pentVar₂ X Y Z W).inv` (mate of mate;
`pentVar₂_inv_normal`) under `− ⊗ U_V` (the tensorRight slot lemmas), step (7) `assocNat (𝟙 X) (assocInv Y Z W) (𝟙 V)` = the (V2)/(V3) mate of
`assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)` (`assocNat_assocInv_mid_demate_weak`), step (8) `(pentVar₂ X Y (Z⊗W) V).inv` (`pentVar₂_inv_normal`); steps
(1), (4), (5) are the axiom's own cells `assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)`, `assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)`, `pentagonator X (Y⊗Z) W V`.
(iii) The eight cells of RIGHT are the eight faces f1⁻¹, g1, g2, g3, g4, f5⁻¹, f4⁻¹, f3⁻¹ of `MonoidalBicategoryWeak.associahedron X Y Z W V`
(Weak/Basic l. 77–120), each the mate of its face along the letters it moves (a_{X⊗Y,Z,W⊗V}; a_{X⊗Y,Z,W} ⊗ U_V and a_{X⊗Y,Z⊗W,V};
(U_X ⊗ a_{Y,Z,W}) ⊗ U_V; U_X ⊗ (a_{Y,Z,W} ⊗ U_V); U_X ⊗ a_{Y,Z⊗W,V}; U_X ⊗ a_{Y,Z,W⊗V}; the conjugating a_{X,Y,(Z⊗W)⊗V}): un-mate them pair by
pair with `mate_swap` (SlotMateKit; two faces sharing a letter flip their order when the letter is mated; the (V2)/(V3) twin for the letters moved
the other way), moving the mates' units/counits past the faces they do not touch (`whisker_exchange`, `counit_insert_conj_assoc`, `unit_cancel_conj`),
until the composite is the axiom solved for f2 (`associahedron_solved_f2`, AssociahedronSolvedF2) read at the loop's basepoint; the conjugation by
`a_{X,Y,(Z⊗W)⊗V}` is stripped by the key identity of `whiskerLeft_injective_of_counit` (VerticalMate). (iv) The zigzags that remain pair each
mate's unit with LEFT's counit of the same letter: `AssocEquivTriangles(Inv)` for `a`, `U_X ⊗ a`, `a ⊗ U_V`, and for the doubly whiskered
`U_X ⊗ (a_{Y,Z,W} ⊗ U_V)` the mapped adjunction `(tensorLeft X).mapAdjunction ((tensorRight V).mapAdjunction (assocAdj Y Z W))`. No modification axiom,
no cast; `bicategory` for the glue. -/
theorem pentK5_closeRebracket (X Y Z W V : B) : (pentK5Left X Y Z W V).hom = (pentK5Right X Y Z W V).hom := by
  have hCR :
    (closeRebracket Z Y V W).hom =
        ((pentagonInvPair Y Z W V).hom ≫
            assocInv Y (Z ⊗ W) V ◁ (α_ (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V) (assoc Y Z (W ⊗ V))).inv ≫
            (α_ (assocInv Y (Z ⊗ W) V) ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V) (assoc Y Z (W ⊗ V))).inv) ▷
            assocInv Y Z (W ⊗ V) ≫
          (α_ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V) (assoc Y Z (W ⊗ V))
            (assocInv Y Z (W ⊗ V))).hom ≫
          (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V) ◁ (assocUnit Y Z (W ⊗ V)).inv ≫
          (ρ_ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)).hom := by
    simp only [closeRebracket, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hL :
    (pentK5Left X Y Z W V).hom =
        𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫
          (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷
            ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫
          (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁
            ((whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷
              ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))) ⊗≫
          ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ◁
            ((tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫
          ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ◁
            (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫
          (tensorLeftComp₃ X (assocInv Y (Z ⊗ W) V) (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom := by
    simp only [pentK5Left, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [hCR, tensorLeft_map₂_varTgtLast, tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp,
      ShadowDatum.pentagonInvPair_hom_wrec, tensorLeft_map₂_varSrcFirst, tensorLeft_map₂_varSrcFirst, pentagonator_tensorLeft_hom,
      tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv, tensorLeft_map₂_associator_inv,
      tensorLeftComp_tensorLeftComp₃_inv_assoc, counit_insert_conj_assoc]
    simp only [pentTgt, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
    simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
    calc _ = ((λ_ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).inv ≫ (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).hom ≫ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ ((λ_ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).inv ≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ (((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ (tensorLeftComp X (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom ≫ (tensorLeftComp X (assocInv Y (Z ⊗ W) V) ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)).hom) ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ≫ (ρ_ (𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V))).hom := by
          bicategory
      _ = ((λ_ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).inv ≫ (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).hom ≫ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ ((λ_ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).inv ≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ ((α_ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).hom ≫ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ≫ (ρ_ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ (tensorLeftComp X (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom ≫ (tensorLeftComp X (assocInv Y (Z ⊗ W) V) ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)).hom)) := by
          rw [unit_cancel_conj]
      _ = _ := by
          simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom]
          bicategory
  have hLT₀ : leftZigzag (assocUnit X Y ((Z ⊗ W) ⊗ V)).hom (assocCounit X Y ((Z ⊗ W) ⊗ V)).hom =
      (λ_ (assoc X Y ((Z ⊗ W) ⊗ V))).hom ≫ (ρ_ (assoc X Y ((Z ⊗ W) ⊗ V))).inv := (assocAdj X Y ((Z ⊗ W) ⊗ V)).left_triangle
  have hLT₄ : leftZigzag (assocUnit (X ⊗ Y) (Z ⊗ W) V).hom (assocCounit (X ⊗ Y) (Z ⊗ W) V).hom =
      (λ_ (assoc (X ⊗ Y) (Z ⊗ W) V)).hom ≫ (ρ_ (assoc (X ⊗ Y) (Z ⊗ W) V)).inv := (assocAdj (X ⊗ Y) (Z ⊗ W) V).left_triangle
  have hLT₅ := whiskerRightEquiv_leftZigzag V (assocAdj (X ⊗ Y) Z W) (assocAdj_unit (X ⊗ Y) Z W) (assocAdj_counit (X ⊗ Y) Z W)
  rw [pentK5Right_hom_eq, rightTail_unmated, hL]
  apply whiskerLeft_injective_of_counit (assocCounit X Y ((Z ⊗ W) ⊗ V))
  apply whiskerLeft_injective_of_counit (assocCounit (X ⊗ Y) (Z ⊗ W) V)
  apply whiskerLeft_injective_of_counit (whiskerRightEquivCounit (assocCounit (X ⊗ Y) Z W) V)
  simp only [whiskerLeft_comp]
  rw [whiskerLeft_leftCancel (assocUnit X Y ((Z ⊗ W) ⊗ V)) (assocCounit X Y ((Z ⊗ W) ⊗ V)) hLT₀]
  simp only [whiskerLeft_comp]
  rw [whiskerLeft_leftCancel (assocUnit (X ⊗ Y) (Z ⊗ W) V) (assocCounit (X ⊗ Y) (Z ⊗ W) V) hLT₄]
  simp only [whiskerLeft_comp]
  rw [whiskerLeft_leftCancel (whiskerRightEquivUnit (assocUnit (X ⊗ Y) Z W) V) (whiskerRightEquivCounit (assocCounit (X ⊗ Y) Z W) V) hLT₅]
  calc _ = (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) (Z ⊗ W) V) ◁ (assoc X Y ((Z ⊗ W) ⊗ V)) ◁ (𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫ (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ ((whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ◁ ((tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫ 𝟙 ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)))) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) (Z ⊗ W) V) ◁ (assoc X Y ((Z ⊗ W) ⊗ V)) ◁ (tensorLeftComp₃ X (assocInv Y (Z ⊗ W) V) (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom := by
        bicategory
    _ = (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (assoc X Y ((Z ⊗ W) ⊗ V)) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).inv ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) (Z ⊗ W) V) ◁ (((assocNat (𝟙 X) (𝟙 Y) (assoc Z W V)).inv ≫ (tensorIdLeft X Y (assoc Z W V)).hom ▷ (assoc X Y (Z ⊗ (W ⊗ V)))) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) (Z ⊗ W) V) ◁ (α_ (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) (assoc X Y (Z ⊗ (W ⊗ V))) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).hom ≫ (α_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) (Z ⊗ W) V) ((𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ≫ ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))))).inv ≫ (α_ ((assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ≫ (assoc (X ⊗ Y) (Z ⊗ W) V)) (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V) ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))).inv ≫ ((α_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc (X ⊗ Y) (Z ⊗ W) V) (𝟙 (X ⊗ Y) ⊗ₘ assoc Z W V)).hom ≫ (pentagonator (X ⊗ Y) Z W V).hom) ▷ ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ≫ (α_ (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc (X ⊗ Y) Z (W ⊗ V)) ((assoc X Y (Z ⊗ (W ⊗ V))) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))).hom ≫ ((assoc ((X ⊗ Y) ⊗ Z) W V) ◁ ((α_ (assoc (X ⊗ Y) Z (W ⊗ V)) (assoc X Y (Z ⊗ (W ⊗ V))) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).inv ≫ ((pentagonator X Y Z (W ⊗ V)).inv ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ⊗≫ ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫ 𝟙 ((assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) ≫ (assoc X (Y ⊗ Z) (W ⊗ V))))) ≫ (α_ (assoc ((X ⊗ Y) ⊗ Z) W V) (assoc X Y Z ⊗ₘ 𝟙 (W ⊗ V)) (assoc X (Y ⊗ Z) (W ⊗ V))).inv ≫ ((assoc ((X ⊗ Y) ⊗ Z) W V) ◁ (tensorIdRight (assoc X Y Z) W V).inv ≫ (assocNat (assoc X Y Z) (𝟙 W) (𝟙 V)).inv) ▷ (assoc X (Y ⊗ Z) (W ⊗ V)) ≫ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc (X ⊗ (Y ⊗ Z)) W V) (assoc X (Y ⊗ Z) (W ⊗ V))).hom ≫ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ◁ (pentagonator X (Y ⊗ Z) W V).inv) ≫ (α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((assoc X ((Y ⊗ Z) ⊗ W) V) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ ((((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ◁ (((ρ_ (assoc X ((Y ⊗ Z) ⊗ W) V)).inv ≫ (assoc X ((Y ⊗ Z) ⊗ W) V) ◁ (whiskerLeftEquivUnit X (whiskerRightEquivUnit (assocUnit Y Z W) V)).hom ≫ (α_ (assoc X ((Y ⊗ Z) ⊗ W) V) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))).inv ≫ (assocNat (𝟙 X) (assoc Y Z W) (𝟙 V)).inv ▷ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ▷ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) ≫ (α_ (((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).hom ≫ (α_ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) ◁ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).inv) ≫ (α_ (((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V) (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ ((α_ ((assoc X Y Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ Z) W ⊗ₘ 𝟙 V) ((𝟙 X ⊗ₘ assoc Y Z W) ⊗ₘ 𝟙 V)).hom ≫ (tensorRightIso₃₂ (pentagonator X Y Z W) V).hom) ▷ (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ≫ (α_ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) (((assoc X (Y ⊗ (Z ⊗ W)) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ◁ (α_ (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)).hom) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ ((α_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) ◁ (λ_ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).inv ≫ ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) ◁ ((whiskerLeftEquivUnit X (assocUnit Y (Z ⊗ W) V)).hom ▷ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))) ≫ ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) ◁ (α_ (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ (α_ ((assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) ≫ (assoc X (Y ⊗ (Z ⊗ W)) V)) (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)))).inv ≫ ((α_ (assoc X Y (Z ⊗ W) ⊗ₘ 𝟙 V) (assoc X (Y ⊗ (Z ⊗ W)) V) (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V)).hom ≫ (pentagonator X Y (Z ⊗ W) V).hom) ▷ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))) ≫ (α_ (assoc (X ⊗ Y) (Z ⊗ W) V) (assoc X Y ((Z ⊗ W) ⊗ V)) ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)))).hom)) ≫ (assoc (X ⊗ Y) Z W ⊗ₘ 𝟙 V) ◁ (assoc (X ⊗ Y) (Z ⊗ W) V) ◁ (assoc X Y ((Z ⊗ W) ⊗ V)) ◁ (tensorLeftComp₃ X (assocInv Y (Z ⊗ W) V) (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom := by
        rw [pairZ_loop]; simp only [Category.assoc]
    _ = _ := by
        bicategory

/-! ### The LEFT side's row: `closeRebracket` under `U_X ⊗ −` as the three-letter mate of `tensorLeftIso₃₂ X π` -/

section LeftRow

/-- `closeRebracket` is the (V4) mate along `a_{Y',Y,Z'⊗Z}` (unit `η^a`) of `pentagonInvPair Y' Y Z' Z` rebracketed. -/
theorem closeRebracket_hom_varTgtLast (Y Y' Z Z' : B) :
    (closeRebracket Y Y' Z Z').hom =
      ((pentagonInvPair Y' Y Z' Z).hom ≫
          assocInv Y' (Y ⊗ Z') Z ◁ (α_ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) (assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv ≫
          (α_ (assocInv Y' (Y ⊗ Z') Z) ((assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))).inv) ▷
          assocInv Y' Y (Z' ⊗ Z) ≫
        (α_ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) (assoc Y' Y (Z' ⊗ Z))
          (assocInv Y' Y (Z' ⊗ Z))).hom ≫
        (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z) ◁ (assocUnit Y' Y (Z' ⊗ Z)).inv ≫
        (ρ_ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z)).hom := by
  simp only [closeRebracket, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory


variable (X Y Z W V : B)

/-- (B₀) LEFT = the three-letter mate of `tensorLeftIso₃₂ X π_(Y,Z,W,V)` taken OUTSIDE the X-slot (`whiskerLeftEquivCounit/Unit X`), merged. -/
theorem pentK5Left_hom_eq :
    (pentK5Left X Y Z W V).hom =
      𝟙 ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫
        (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷
          ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫
        (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁
          ((whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷
            ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V))) ◁
          ((tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))) ⊗≫
        ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ◁
          (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ⊗≫
        (tensorLeftComp₃ X (assocInv Y (Z ⊗ W) V) (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom := by
  simp only [pentK5Left, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [closeRebracket_hom_varTgtLast, tensorLeft_map₂_varTgtLast, tensorLeft_map₂_id_comp, tensorLeft_map₂_id_comp,
    ShadowDatum.pentagonInvPair_hom_wrec, tensorLeft_map₂_varSrcFirst, tensorLeft_map₂_varSrcFirst, pentagonator_tensorLeft_hom,
    tensorLeft_map₂_whiskerLeft_weak, tensorLeft_map₂_associator_inv, tensorLeft_map₂_associator_inv,
    tensorLeftComp_tensorLeftComp₃_inv_assoc, counit_insert_conj_assoc]
  simp only [pentTgt, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
  calc _ = ((λ_ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).inv ≫ (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).hom ≫ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ ((λ_ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).inv ≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ (((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ (tensorLeftComp X (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom ≫ (tensorLeftComp X (assocInv Y (Z ⊗ W) V) ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)).hom) ▷ (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ≫ (ρ_ (𝟙 X ⊗ₘ (assocInv Y (Z ⊗ W) V ≫ (assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V))).hom := by
        bicategory
    _ = ((λ_ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).inv ≫ (whiskerLeftEquivCounit X (assocCounit Y (Z ⊗ W) V)).inv ▷ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) (𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))).hom ≫ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ ((λ_ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).inv ≫ (whiskerLeftEquivCounit X (whiskerRightEquivCounit (assocCounit Y Z W) V)).inv ▷ ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V))) ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ (assoc Y Z W ⊗ₘ 𝟙 V)) ((𝟙 X ⊗ₘ assoc Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ assoc Z W V)))).hom ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ◁ (tensorLeftIso₃₂ X (pentagonator Y Z W V)).hom ≫ (α_ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ≫ (α_ (𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ((𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V))).inv) ▷ (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V)) ≫ ((α_ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) (𝟙 X ⊗ₘ assoc Y Z (W ⊗ V)) (𝟙 X ⊗ₘ assocInv Y Z (W ⊗ V))).hom ≫ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V)) ◁ (whiskerLeftEquivUnit X (assocUnit Y Z (W ⊗ V))).inv ≫ (ρ_ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ≫ (𝟙 X ⊗ₘ (assocInv Y Z W ⊗ₘ 𝟙 V)) ≫ (𝟙 X ⊗ₘ assoc (Y ⊗ Z) W V))).hom ≫ ((𝟙 X ⊗ₘ assocInv Y (Z ⊗ W) V) ◁ (tensorLeftComp X (assocInv Y Z W ⊗ₘ 𝟙 V) (assoc (Y ⊗ Z) W V)).hom ≫ (tensorLeftComp X (assocInv Y (Z ⊗ W) V) ((assocInv Y Z W ⊗ₘ 𝟙 V) ≫ assoc (Y ⊗ Z) W V)).hom)) := by
        rw [unit_cancel_conj]
    _ = _ := by
        simp only [tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory

end LeftRow


end GenericFace

section Regions

variable (X X' Y Y' Z Z' : B)

/-- The pair-Y/pair-Z cut word (the word after `topTailShift`, before `topAssembly`'s merge, read in the tail slot):
`a•_{X',Bx,W} ⊙ (a•_{X',X,Y'} ⊗ U_W) ⊙ a_{Ex,Y',W} ⊙ (U_Ex ⊗ (U_Y' ⊗ a_{Y,Z',Z})) ⊙ (U_Ex ⊗ a•_{Y',Y,Ez})`. -/
abbrev openingsResidueTailMid :
    X' ⊗ ((X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫
    assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z) ≫
    (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ assoc Y Z' Z)) ≫ (𝟙 (X' ⊗ X) ⊗ₘ assocInv Y' Y (Z' ⊗ Z))

/-- The pair-Z cells of `openingsResidueLeftTail` ((a1) topAssembly's merge, (a2) `closeRebracket` under `U_Ex ⊗ −`), from the cut word. -/
def openingsResiduePairZLeft : openingsResidueTailMid X X' Y Y' Z Z' ≅ openingsResidueTailShift X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫
      assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
    (pentK5Left (X' ⊗ X) Y' Y Z' Z) ≪⊗≫ Iso.refl _

/-- The F3 face's other side at the letters `(Ex, Y', Y, Z', Z)` under the same prefix (the pair-Z part of the right tail in the face form). -/
def openingsResiduePairZRight : openingsResidueTailMid X X' Y Y' Z Z' ≅ openingsResidueTailShift X X' Y Y' Z Z' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv X' (X ⊗ Y') ((Y ⊗ Z') ⊗ Z) ≫ (assocInv X' X Y' ⊗ₘ 𝟙 ((Y ⊗ Z') ⊗ Z)) ≫
      assoc (X' ⊗ X) Y' ((Y ⊗ Z') ⊗ Z))
    (pentK5Right (X' ⊗ X) Y' Y Z' Z) ≪⊗≫ Iso.refl _

/-- **R4b (`openingsResidue_tail_pentagon_pair_z`)**: the F3 = K5(Ex, Y', Y, Z', Z) face of the residue (O) — `closeRebracket` under `U_Ex ⊗ −`
equals the other five pentagons of `associahedron (X' ⊗ X) Y' Y Z' Z` in the landed bricks. A DIRECT instance: `pentK5_closeRebracket`
whiskered by the Ex-prefix. -/
theorem openingsResidue_tail_pentagon_pair_z :
    (openingsResiduePairZLeft X X' Y Y' Z Z').hom = (openingsResiduePairZRight X X' Y Y' Z Z').hom := by
  simp only [openingsResiduePairZLeft, openingsResiduePairZRight, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.refl_hom, pentK5_closeRebracket]

end Regions

end Cattrace.BraidedMonoidalBicategory
