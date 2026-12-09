import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2CutDefs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairAssociahedron
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordCell
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.EvalLinkAssocK2bCore3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.ClosingSlotNormal

/-!
# The evaluation link, (K2b) cut: the two normal forms of `κ_bot` and `κ_mid ▷ a`, the slot bridge (hand MS)

For `lem_three_block_openings_eval_link_post_assoc_k2b` (EvalLinkAssocK2Cut, md5 4b8da97b: `post_link_assoc_k2b : postLinkKappaBot = postLinkKappaMidLetter`).
Both sides are 2-cells `X_T⁺ ⟶ X_B⁺` (hom level). This module FREEZES two normal forms, as explicit `⊗≫`-chains ascribed at both ends, and cuts the
identity into parts (one named sorry each), provable in parallel:
* `NF_bot` = `κ_slot` followed by the ten cells of `κ_transport` (N1's pieces 6, 7, 9, 11, 12, 15, 18, 21, 22, 25, as in `postLinkKappaTransport`),
  the hom chain of `postLinkKappaBot` with its `≪⊗≫` glue read as `⊗≫` — `k2b_bot_normal` (C2) is the unfolding.
* `NF_mid` = the SLOT PART as one `splitCellL dR.dual wT wMid Σ` (rightB's word calculus, `WordCell`: `(splitLeft wT)⁻¹ ; U_{R'} ⊗ Σ ; splitLeft wMid`,
  the two splits at the ends carrying all the `U_{R'} ⊗ (−)`-level tensorators), where `Σ` is the R-level chain of DS's `closing_slot_normal`
  (ClosingSlotNormal, its RHS letter for letter at `(X, Y, Y', Z, Z') := (R, P, P', S, S')`): the 4-merge, `U_R ⊗ pIP(P',P,S',S)⁻¹`, `k16Gen R P' a_{P,S',S}`,
  `pIP(R⊗P',P,S',S)`, and the K₅ face `π_{R,P',P,S'⊗S}⁻¹` (which re-emits the window's a-letter); `wT` = `X_T⁺`'s letters, `wMid` =
  `openRebracket ⊙ openTailBot ⊙ (U_R ⊗ a_{P',P,S'⊗S})` with `openTailBot`'s three letters split (its own bracketing). Then the counit insertion
  `a•_{R',R,(P'P)(S'S)} ⊙ a_{R',R,(P'P)(S'S)}` (κ_top's, moved behind the slot), `botTailShiftAfter` and `botAssemblyAfter` under `U_{R'} ⊗ ρ`, whiskered by
  `a_{R',R,(P'P)(S'S)} ⊙ (U⊗(U⊗a_{P',P,S'⊗S}))` — `k2b_mid_normal` (C1 = C1a `closing_slot_normal` inside the slot + C1b the `U_{R'} ⊗ (−)` transport of
  κ_top's 3-merge/2-split/merges/splits into the two `splitLeft`s: `splitLeft_two/three/four_hom/inv`, `splitCellL_comp` at explicit words, `bicategory`).
* `k2b_slot_bridge` (the bridge): `κ_slot` itself is `splitCellL dR.dual wT wY Σ_bot`, `Σ_bot` = `Σ` without its last face (κ_slot's three slot cells with
  their R-level 4-merge), `wY` = `Y⁺`'s letters: UE's spelling (4-merge `tensorLeftComp`s, `whiskerNatLeft (𝟙 R') k16Gen`, `map₂ (𝟙 ×ₘ θ₂)` with the 4-split)
  against the word calculus — the `U_{R'} ⊗ (−)`-level bookkeeping of the κ_slot side, by the same lemmas as C1b.
* `k2b_forms_eq` (C3): `NF_bot = NF_mid` — `Σ = Σ_bot ≫ (face)` (`bicategory`), `splitCellL_comp`, the bridge, and `cancel_epi` on the common `κ_slot`;
  then the ten transport cells against `U⊗π⁻¹ ; ρ-merge ; counit insertion ; bTSA ; bAA`: ONE use of the associahedron at `(R', R, P', P, S'⊗S)`
  (the faces: transport's `π(R',R⊗P',P,V)` = f3, `assocNatFirst (a•_{R',R,P'}) P V⁻¹` = f4 in the a•-form (its mate), `pIP(R',R,P',P⊗V)` = f5,
  `π(R'⊗R,P',P,V)⁻¹` = g4⁻¹, `k16Gen R' R a_{P',P,V}⁻¹` = g3⁻¹; `U⊗π(R,P',P,V)⁻¹` = f2⁻¹, bTSA's `assocNat (𝟙 R') (assoc R P' P) (𝟙 V)⁻¹` = f1⁻¹,
  `closePhi ⊗ U_V` = g1, bTSA's `pentShiftRight R' R (P'⊗P) V` = g2), the unit/counit zigzags of `a` (the transport's `whiskerRightEquivCounit
  (assocCounit R' (R⊗P') P) V⁻¹` and `assocUnit R' (R⊗P') (P⊗V)⁻¹`, bTSA's and bAA's counits/units, the counit insertion — `AssocEquivTriangles`,
  `AssocEquivTrianglesInv`), MF's `pentShiftRight_hom`/`pentVar₂_hom`/`pentagonInvPair_inv_eq`, DS's `pentagonInvPair_hom_eq_pentagonator`,
  `whisker_exchange`, and `bicategory` for the glue. The pair `pIP(R',V,S',S)` (transport's piece 7 ↔ bTSA's first cell) and the
  `tensorRightComp₃`/`tensorRightComp` merges are the bookkeeping.
`post_link_assoc_k2b` then follows by `Iso.ext` from `k2b_bot_normal`, `k2b_forms_eq`, `k2b_mid_normal` (the proofs-only re-land of EvalLinkAssocK2Cut).
Statement texts generated from the definitions and from DS's statement (scratch/gen_forms2.py); they elaborate against both sides (this module's compile).
Over `[SymmetricMonoidalBicategoryWeak B]`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

set_option maxHeartbeats 3200000 in
/-- **(C2) `κ_bot`'s normal form**: `κ_slot` then the ten transport cells (`postLinkKappaTransport`'s pieces with `⊗≫` glue). Proof (natural language):
unfold `postLinkKappaBot`, `postLinkKappaTransport`, `bicategoricalIsoComp`/`bicategoricalComp` and the coherence isos: the two sides are then the same chain. -/
theorem k2b_bot_normal :
    (postLinkKappaBot dR dS dP).hom =
    ((postLinkKappaSlot dR dS dP).hom ⊗≫
      ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) ◁ ((pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((whiskerRightIso (whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).symm ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ (((pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)).hom) ▷ (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).symm ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).symm ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).symm ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ (((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom) ▷ ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S)))).inv ⊗≫ 𝟙 _ :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  simp only [postLinkKappaBot, postLinkKappaTransport, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc, Category.id_comp, Category.comp_id,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, whiskerLeft_comp, id_whiskerRight]

set_option maxHeartbeats 3200000 in
/-- **(the bridge) `κ_slot` is the `splitCellL` of its slot content**: `postLinkKappaSlot`'s spelling (the 4-merge `tensorLeftComp`s under
`U⊗a_{R,P',−}`, `U⊗(U⊗pIP(P',P,S',S)⁻¹)`, `whiskerNatLeft (𝟙 R') (k16Gen R P' a_{P,S',S})`, `map₂ (𝟙 ×ₘ pIP(R⊗P',P,S',S))` with its 4-split,
`≪⊗≫` glue) equals `(splitLeft wT)⁻¹ ; U_{R'} ⊗ Σ_bot ; splitLeft wY` with `Σ_bot` the same three cells at the R level (`closing_slot_normal`'s RHS
without its last face). Proof (natural language): `splitCellL_comp` at the explicit intermediate words, `splitCellL_whiskerLeft`/`_whiskerRight`,
`splitCellL_of_right`/`_two`, `splitLeft_two/three/four_hom/inv` (the splits are the `tensorLeftComp`s), `whiskerNatLeft` unfolded (`tensorLeftComp`
sandwich of `map₂`), `bicategory` for the glue. -/
theorem k2b_slot_bridge :
    (postLinkKappaSlot dR dS dP).hom =
    (splitCellL dR.dual
        (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))))
        (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.comp (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))))))
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
                  assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) ≫
      𝟙 ((𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) := by
  -- (1) `Σ_bot` cut into its six cells and the three associators of the final re-bracketing, at the intermediate words
  have hSig :
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫
                  assoc (R ⊗ dP.dual) P (dS.dual ⊗ S) ≫ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))) =
      assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁ (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ≫
      assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ≫
      assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ≫
      assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ≫
      (k16Gen R dP.dual (assoc P dS.dual S)).hom ≫
      (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ≫
      (α_ (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ (α_ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom ≫
      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S) ◁ (α_ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)) (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))).hom) := by
    bicategory
  rw [hSig]
  erw [Category.comp_id]
  -- (2) `splitCellL_comp` at the eight intermediate words
  erw [splitCellL_comp _ _ (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (𝟙 R ⊗ₘ (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))))))) _]
  erw [splitCellL_comp _ _ (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.of (𝟙 R ⊗ₘ ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S)))))) _]
  erw [splitCellL_comp _ _ (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))))) _]
  erw [splitCellL_comp _ _ (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)))) _]
  erw [splitCellL_comp _ _ (.comp (.of (𝟙 (R ⊗ dP.dual) ⊗ₘ assoc P dS.dual S)) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) _]
  erw [splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))))) _]
  erw [splitCellL_comp _ _ (.comp (.of (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S)) (.comp (.of (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) (.of (assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))))) _]
  -- (3) each piece on the split words: whiskerings, the merges `tensorLeftComp` (two_of/two), `U_{R'} ⊗ (−)` (of), the 4-split (of_left + four_hom)
  repeat erw [splitCellL_whiskerLeft]
  erw [splitCellL_two_of, splitCellL_two_of, splitCellL_two_of, splitCellL_of, splitCellL_two,
    splitCellL_whiskerRight, splitCellL_of_left, splitLeft_four_hom, splitCellL_assoc, splitCellL_assoc, splitCellL_assoc]
  -- (4) `κ_slot` unfolded (`≪⊗≫`, `whiskerNatLeft (𝟙 R')` as the tensorator sandwich); glue by `bicategory`
  simp only [postLinkKappaSlot, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerNatLeft_id_hom, wordL_of, wordL_comp, Category.assoc, Category.id_comp, Category.comp_id,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  bicategory

set_option maxHeartbeats 3200000 in
/-- **(C1) `κ_mid ▷ a_{P',P,S'⊗S}`'s normal form**: the slot part as one `splitCellL dR.dual wT wMid Σ` (`Σ` = `closing_slot_normal`'s RHS at
`(R, P, P', S, S')`), the counit insertion, `botTailShiftAfter`, `botAssemblyAfter` — see the module docstring (C1a + C1b). -/
theorem k2b_mid_normal :
    (postLinkKappaMidLetter dR dS dP).hom =
    ((splitCellL dR.dual
        (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))))
        (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫
              (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ≫
      𝟙 ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (((𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botAssemblyAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  -- (0) C1a: `Σ` is `closing_slot_normal`'s LHS at `(R, P, P', S, S')`, cut into its cells and the associators of the re-bracketings
  have hSig :
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫
              (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) =
      assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ (α_ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv) ≫
      assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (α_ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv ≫
      (α_ (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)) ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).inv ≫
      (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorLeftComp₃ R (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S)).hom) ▷ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫
      (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (closeRebracket P dP.dual S dS.dual).inv)) ▷ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫
      (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorLeftComp R (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).inv) ▷ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫
      (α_ (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)) (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)) (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))).inv ▷ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫
      (fiveStrand R P dP.dual S dS.dual).inv ▷ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫
      (α_ (openRebracket R P dP.dual S dS.dual) ((assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)) (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))).hom :=
    (closing_slot_normal R P dP.dual S dS.dual).symm.trans (by bicategory)
  rw [hSig]
  -- (1) `splitCellL_comp` at the eight intermediate words
  erw [splitCellL_comp _ _ (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))) _]
  erw [splitCellL_comp _ _ (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S))))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ (assocInv dP.dual (P ⊗ dS.dual) S ≫ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S)))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ ((𝟙 dP.dual ⊗ₘ assoc P dS.dual S) ≫ assocInv dP.dual P (dS.dual ⊗ S))))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (.of (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)))) (.of (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) _]
  erw [splitCellL_comp _ _ (.comp (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) _]
  -- (2) each piece on the split words
  repeat erw [splitCellL_whiskerRight]
  repeat erw [splitCellL_whiskerLeft]
  erw [splitCellL_assoc_inv, splitCellL_assoc_inv, splitCellL_assoc_inv, splitCellL_assoc_inv, splitCellL_assoc]
  erw [splitCellL_of, splitCellL_of_right, splitLeft_three_inv, splitCellL_of_left, splitLeft_two_hom]
  rw [show splitCellL dR.dual (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)))) (.of (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)))) (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))))) (fiveStrand R P dP.dual S dS.dual).inv =
      (splitLeft dR.dual (.comp (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.of (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)))) (.of (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (fiveStrand R P dP.dual S dS.dual).inv) ≫
        (splitLeft dR.dual (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)))))).hom from rfl]
  simp only [splitLeft_comp_inv, splitLeft_comp_hom, splitLeft_of, Iso.refl_hom, Iso.refl_inv, wordL_of, wordL_comp, Word.eval_of,
    Word.eval_comp, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  -- (3) `κ_top` with the counit insertion exchanged past `closingLinkAfter`'s slot content `K`
  generalize hK : (whiskerRightIso (tensorLeftComp dR.dual (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)) (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (𝟙 dR.dual ⊗ₘ 𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)) ≪≫ tensorLeftComp dR.dual (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S)) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (fiveStrand R P dP.dual S dS.dual).symm) ≪≫
        (tensorLeftComp dR.dual (openRebracket R P dP.dual S dS.dual) (openTailBot R P dP.dual S dS.dual)).symm ≪≫
        whiskerLeftIso (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ((tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S ≫ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))).symm ≪≫
          whiskerRightIso (tensorLeftComp dR.dual (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))).symm (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)))) = K
  have hA : (postLinkKappaTop dR dS dP).hom =
      (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)) (tensorLeftComp₃ dR.dual (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp₃ R (assocInv dP.dual (P ⊗ dS.dual) S) (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S))) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) (closeRebracket P dP.dual S dS.dual).symm))) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (tensorLeftComp R (𝟙 dP.dual ⊗ₘ assoc P dS.dual S) (assocInv dP.dual P (dS.dual ⊗ S))).symm) ≪≫
        (tensorLeftComp dR.dual (𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S)) (𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))).symm)).hom ⊗≫
      ((((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 R ⊗ₘ (𝟙 dP.dual ⊗ₘ assoc P dS.dual S))) ≫ (𝟙 dR.dual ⊗ₘ 𝟙 R ⊗ₘ assocInv dP.dual P (dS.dual ⊗ S))) ◁ (assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ≫ K.hom ▷ (assocInv dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom) ▷ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ⊗≫ 𝟙 _ := by
    rw [← hK]
    simp only [postLinkKappaTop, closingLinkAfter, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right'_iso,
      whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
    bicategory
  rw [whisker_exchange K.hom (assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv, ← hK] at hA
  -- (4) unfold and close
  simp only [postLinkKappaMidLetter, postLinkKappaMid, hA, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight]
  bicategory

set_option maxHeartbeats 3200000 in
/-- **(C3) the two normal forms agree**: the slot part split at `wY` (`Σ = Σ_bot ≫ face`, `splitCellL_comp`, the bridge), `cancel_epi` on the
common `κ_slot`, then one associahedron at `(R', R, P', P, S'⊗S)` with the unit/counit zigzags of `a` and `bicategory` (module docstring). -/
theorem k2b_forms_eq :
        ((postLinkKappaSlot dR dS dP).hom ⊗≫
      ((tensorLeftComp dR.dual (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) S) (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 S)).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ (((pentagonInvPair dR.dual ((R ⊗ dP.dual) ⊗ P) dS.dual S).hom) ▷ ((𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R dP.dual (P ⊗ (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S)))) ◁ ((pentagonInvPair dR.dual R dP.dual (P ⊗ (dS.dual ⊗ S))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ ((whiskerRightIso (whiskerRightEquivCounit (assocCounit dR.dual (R ⊗ dP.dual) P) (dS.dual ⊗ S)).symm ((assoc dR.dual ((R ⊗ dP.dual) ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc (R ⊗ dP.dual) P (dS.dual ⊗ S))) ≫ assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ (((pentagonator dR.dual (R ⊗ dP.dual) P (dS.dual ⊗ S)).hom) ▷ (assocInv dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S)) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ (R ⊗ dP.dual)) P (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocUnit dR.dual (R ⊗ dP.dual) (P ⊗ (dS.dual ⊗ S))).symm ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 (P ⊗ (dS.dual ⊗ S))) ≫ (assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (assocNatFirst (assocInv dR.dual R dP.dual) P (dS.dual ⊗ S)).symm ((assoc (dR.dual ⊗ R) dP.dual (P ⊗ (dS.dual ⊗ S))) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ◁ ((whiskerRightIso (pentagonator (dR.dual ⊗ R) dP.dual P (dS.dual ⊗ S)).symm ((assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))).hom) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual) ◁ (((tensorRightComp₃ (assocInv dR.dual (R ⊗ dP.dual) P) (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) (assoc (dR.dual ⊗ R) dP.dual P) (dS.dual ⊗ S)).hom) ▷ ((assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ≫ (assoc dR.dual R (dP.dual ⊗ (P ⊗ (dS.dual ⊗ S)))))) ⊗≫
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S)) (k16Gen dR.dual R (assoc dP.dual P (dS.dual ⊗ S)))).inv ⊗≫ 𝟙 _ :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) =
    ((splitCellL dR.dual
        (.comp (.of (assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) (.comp (.of (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) (.comp (.of (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) (.comp (.of (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))))
        (.comp (.of (openRebracket R P dP.dual S dS.dual)) (.comp (.comp (.comp (.of (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) (.of (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) (.of (assoc R (dP.dual ⊗ P) (dS.dual ⊗ S)))) (.of (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))))
            (𝟙 _ ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁ ((𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ◁
                (tensorLeftComp R (assoc (dP.dual ⊗ P) dS.dual S) (assoc dP.dual P (dS.dual ⊗ S))).hom)) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ ((𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ◁
                (tensorLeftComp R (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) (assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom) ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁
                (tensorLeftComp R (assocInv dP.dual (P ⊗ dS.dual) S) ((assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫ assoc (dP.dual ⊗ P) dS.dual S ≫ assoc dP.dual P (dS.dual ⊗ S))).hom ⊗≫
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (pentagonInvPair dP.dual P dS.dual S).inv) ⊗≫
              (k16Gen R dP.dual (assoc P dS.dual S)).hom ⊗≫
              (pentagonInvPair (R ⊗ dP.dual) P dS.dual S).hom ▷ assoc R dP.dual (P ⊗ (dS.dual ⊗ S)) ⊗≫
              (openRebracket R P dP.dual S dS.dual ≫ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ◁ (pentagonator R dP.dual P (dS.dual ⊗ S)).inv ⊗≫ 𝟙 _ :
              assoc R dP.dual ((P ⊗ dS.dual) ⊗ S) ≫ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S) ≫ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S)) ≫
                  (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S) ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)) ⟶
                openRebracket R P dP.dual S dS.dual ≫ openTailBot R P dP.dual S dS.dual ≫ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ≫
      𝟙 ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (((𝟙 dR.dual ⊗ₘ assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      ((𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ (𝟙 dR.dual ⊗ₘ (assoc ((R ⊗ dP.dual) ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (assoc R dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assoc R (dP.dual ⊗ P) (dS.dual ⊗ S))) ◁ ((assocCounit dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S))).inv ▷ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botTailShiftAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ◁ ((botAssemblyAfter R dR.dual P dP.dual S dS.dual).hom ▷ (assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))))) ⊗≫ 𝟙 _ :
      ((𝟙 dR.dual ⊗ₘ assoc R dP.dual ((P ⊗ dS.dual) ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assocInv dP.dual (P ⊗ dS.dual) S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc (dP.dual ⊗ P) dS.dual S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S))) ⟶
      (𝟙 dR.dual ⊗ₘ openRebracket R P dP.dual S dS.dual) ≫ shiftTailBot R dR.dual P dP.dual S dS.dual ≫ (((assocInv dR.dual (R ⊗ dP.dual) P) ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ (assoc (dR.dual ⊗ R) dP.dual P)) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc (dR.dual ⊗ R) (dP.dual ⊗ P) (dS.dual ⊗ S) ≫ assoc dR.dual R ((dP.dual ⊗ P) ⊗ (dS.dual ⊗ S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ assoc dP.dual P (dS.dual ⊗ S)))) := by
  rw [botNF_core dR dS dP, midNF_core dR dS dP (by have h := k2b_slot_bridge dR dS dP; erw [Category.comp_id] at h; exact h),
    bot_core_split, mid_core_split, bot3_normal, mid3_normal]

end Cattrace.ShadowDatum
