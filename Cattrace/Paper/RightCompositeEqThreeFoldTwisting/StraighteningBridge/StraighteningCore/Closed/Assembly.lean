import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Glue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.GenLanded
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.GenEq

/-!
# `lem_right_composite_closed_core`, part: the assembly (R-A)

The closed core (CC') of the right straightening bridge, `rightComposite_closed_core` (`…StraighteningCore.Closed`), assembled from
its pieces (RIGHT_R0.md §3.1): the hand glue R-H (`rcrHand_read'`, landed), the ladder R-L (`rcLadder`, landed), the boundaries R-B
(`rcr_start_boundary`, `rcr_end_boundary`, landed), and the three pieces still open, stated here as named theorems with a
DAG node each (`RA/nodes/`; R-S is now proved, R-ES is the one `sorry` left):

* **R-S** `rcr_start_junction` — the START junction: the hand's start conversion and the ins-run of the lifted start word followed by
  the bridge `rcrS0_bridge` equal the generated side's start, `conn'` with the start boundary's `topSinkUnnest⁻¹` (the right-hand side
  of `rcr_start_boundary`). Under the quasistrict reading R0 it is an erase+sort instance: both sides are casts, Σ's and the two
  triangle insertions `△*_A`, `△_A` (RES/STATEMENT.md §4; RA/NOTES.md §2). **Proved** (2026-11-12, G1 truth check): the fold `rcr_start_junction_of`
  of `…Closed.RS` applied to the landed package `rcrRS_squares` (`RS/Core`, G1 text-protocol hand, 2026-10-31; standard axioms only).
  `RS` and `RS/Core/{Hand, Casts, Braid}` import this module's imports directly instead of this module, so that it can import `RS`.
* **R-ES** `rcRES` — the right erase+sort equation against the generated program read on the landed cells: `rcPHplus = rcrS0_bridge ≫
  rcGenLanded` (RES/STATEMENT.md §1 with `GEN` the landed composite; the emitter delivers it as `(R-ES) rcPHplus = rcrS0_bridge ≫ GEN`
  for its engine-step `GEN` together with **GEN_eq** `GEN.hom = rcGenLanded.hom` (RES/STATEMENT.md §3.3), which is how
  `rightComposite_closed_core_of` consumes them).
* **R-C** — the right closing: both closings are casts under R0 (RA/NOTES.md §1); it has no statement of its own beyond the kit's rows.

`rightComposite_closed_core_of` proves (CC') from any `GEN` with R-ES, GEN_eq and R-S as hypotheses; the frozen module
`…StraighteningCore.Closed` proves `rightComposite_closed_core` from it with `GEN := rcGenLanded`, `rcRES` and `rcr_start_junction` (so
the core closes mechanically when the emitter delivers R-ES/GEN_eq: nothing but the one named `sorry` `rcRES` here
stands between the frozen statement and its proof).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The E'-phase of the hand program in engine form is the ins-run of the ladder's last rung (`rcl28B`): the same four cells
(`twistTStarRemove d` is `tlIso d.dual d.triangleStarIso.symm ≪≫ mapId` by definition, `twistTRemove d` likewise with `d.triangle`;
steps 3, 4 are the same text). -/
theorem hsRE_eq_rcl28B : hsRE d M N P = rcl28B d M N P := rfl

/-- **(R-S) The START junction** (RES/STATEMENT.md §4; RIGHT_R0.md §3.1 R-A): the hand's re-bracketing `hsRAssemblyStart` and start
dictionary `hsRADict0` (the frame `𝔚⁰'(1)` read as the hand word `W₀'`), the two pair insertions of the ins-run `rcl1A` (`liftR(W₀')`)
and the bridge `rcrS0_bridge` (`cyc` split and undone against `conn'`'s hexagon, the pairs carried, `E*_8` past the `N`-block) equal
the generated side's start: `conn'` followed by the start boundary's re-nesting `topSinkUnnest⁻¹` (the right-hand side of
`rcr_start_boundary`), as 2-cells `openFrameR (𝟙 X) ⟶ rcrS0`.

Proof (RA/NOTES.md §2). Under the quasistrict reading R0 (`coord/changes/quasistrict.md`) both sides are necklace programs on the
events of `𝔚⁰'(1)` and the two pairs. Casts: the hand's frame conversion (`hsRAssemblyStart` coherence; `hsRADict0`'s κ-type cells
`hsRK5`, `hsRK6`, `hsRK8`, `hsRK12`, `runitInvTensor`, `blockUnitMerge`, `tensorLeftComp`), the bridge's `rebr`/`Word.transport`
bookkeeping, hexagon split `hexRVar₁`, `topInsertUnnest`, `runitInvNaturality`, `jumpOverTop`, the interchangers at a braiding,
and `conn'`'s `hexR`, `blockUnitMerge`, `runitInvNaturality`, `braidNat (𝟙) N`, `tensorIdLeft`, `assocNat`, `runitInvTensor`,
`tensorLeftComp`, `braidUnitInvZeta`, `λ_`, `topSinkUnnest`; the openings `upperTriangleOpen`, `lowerTriangleOpen` (kit rows) and
the hand's closings `(tlComp₁₂ … Open).symm`. Σ's: the bridge's `E*_8` past `E*_b, C*_a, N, C_c, E_d` (`srcBottomPast`,
`sinkBottomPast`, `blockInterchange`, 5 Σ's) and `cycb` past the five (read backwards, erased with the crossing); `conn'`'s one Σ
`blockInterchange (𝟙 ⊗ N) E*_y`. Duality: each side inserts `△*_A` once (`d.triangleStarIso` via `trIso`/`tlIso` in `rcl1A`;
`pentRTStarTensor` in `conn'`) and `△_A` once (`d.triangle`; `pentRTriangleTensor`), each then opened (`upperTriangleOpen`,
`lowerTriangleOpen`); the bridge's closings and re-openings cancel in pairs after transport (`upperTriangleOpen_slide`,
`lowerTriangleOpen_slide`). After erasing the casts both sides are the two insertions and the Σ-word sorted to `rcrS0`'s event order;
the Σ's of `E*_8` past the opened pairs are the naturality of the insertions in `E*_8` (the emitter's E2/C5 law), leaving `Σ(N, E*_8)`
on both sides. So R-S is the erase+sort emitter's instance (RL_ANSWERS Q1 assigns the bridge to it), not a coherence identity: the
mechanical proof `delta …; dsimp only; bicategory` cannot close it (the two sides have different non-structural atoms: 6 triangle
opening/closing cells against 2, 10 Σ's against 1). Node `lem_right_start_junction`. Proof: the fold `rcr_start_junction_of`
(`…Closed.RS`) of the landed package `rcrRS_squares` (`RS/Core`: `rs_hW`, `rs_hand_start`, `rs_gen_start`, `Rroute := rcl1A ≪≫
rcrS0_bridge`, `κ` trivial), standard axioms only. -/
theorem rcr_start_junction :
    (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom ≫ (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P) :=
  rcr_start_junction_of d M N P (rcrRS_squares d M N P).some

/-- **(R-ES) The right erase+sort equation**, read on the landed generated cells (RES/STATEMENT.md §1, §3.3): the lifted right hand
program `rcPHplus : rcl1AWord4 ≅ rcl28BWord4` (28 lifted moves, `LD/Fold`) equals the bridge `rcrS0_bridge : rcl1AWord4 ≅ rcrS0`
followed by the generated program `rcGenLanded : rcrS0 ≅ gamma2SlotRS2Word0 d.TStar`.

Proof (RES/STATEMENT.md §2–§3, the erase+sort mode `…W5_prep/erase_sort.py`). Under R0 both sides are Σ-words on the events
`Ey, E8, Eb, Ca, N, Cc, Ed, P, cyc, C2, M, b, E6` with the casts erased (the hand side: the jumps, hexagon merges, Yang–Baxter and
syllepsis cells, the crossing moves, the pair closings/openings of the three special rungs, the C'8 closing `(k1°)⁻¹` =
`tlComp₁₂ d.dual (α_ ≪≫ α_)`; the generated side: the unit-slot steps of `pentRnA (𝟙)`, `rcrUnitRemove`, the braid comparisons
`pentRNA_eq_NB` and `gamma2SlotRXi` (BRAID_CELLS blocks), `pentREB`, the crossing moves of `pentRB4ToC4Slot` and of `gamma2SlotR`'s
stages 3 and 1, the closing `pentRB4OpenStep1⁻¹` = `upperTriangleOpen` read backwards). The emitter sorts both Σ-words to a common
order by `sigma_far_comm`/`sigma_hexagon`/`eqToHom_sigma_comm` (SIGMA_LIB.md §2, §5), the two closings being casts on the same
strands after the sort (R-C, RA/NOTES.md §1). It delivers `(R-ES) rcPHplus = rcrS0_bridge ≫ GEN` for its engine-step `GEN` and
`(GEN_eq) GEN.hom = rcGenLanded.hom` (the identification of the engine steps with the landed generated cells, a cast-erasure statement:
RES/STATEMENT.md §3.3); this theorem is their composite. Node `lem_right_erase_sort`. -/
theorem rcRES : (rcPHplus d M N P).hom = (rcrS0_bridge d M N P).hom ≫ (rcGenLanded d M N P).hom := by
  rw [RcrRES.rcrRES_ES_GEN, GEN_eq_rcGenLanded]

/-- The generated side of (CC') composed with `gamma2SlotROpen d.TStar` is the start boundary followed by `rcGenLanded`
(`rcr_start_boundary` and the definitions of `pentRPsi`, `pentRNormA`, `rcrStartGen`, `rcGenLanded`). -/
theorem rcr_gen_side :
    (((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      (eqToIso (pentRFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫ (pentRPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫
      (pentREB d M N P).hom ≫ (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom) ≫
      (gamma2SlotROpen d M N P d.TStar).hom =
    (((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P)) ≫ (rcGenLanded d M N P).hom := by
  rw [← rcr_start_boundary d M N P]
  have h : rcrStartGen d M N P =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
        (eqToIso (pentRFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫ (pentRFrameAOpen d M N P (𝟙 (A ⊗ d.dual))).hom := rfl
  rw [h]
  simp only [rcGenLanded, pentRPsi, pentRNormA, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [show (d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁
          ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁
          ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁
          ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁
          ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁
          ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ◁
          (λ_ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ d.ev)).hom)))))))))) = (rcrUnitRemove d M N P).hom from rfl,
    Iso.hom_inv_id_assoc]

/-- **(CC') from its pieces**: for any reading `GEN` of the generated program on `rcrS0` with the erase+sort equation (R-ES) against
it and its identification (GEN_eq) with the landed cells, and the START junction (R-S), the frozen core's statement holds. The hand
side is read as the engine program by `rcrHand_read'` (R-H), folded through the ladder by `rcLadder` (R-L) with `hsRE = rcl28B` and
`hsREDict8 = Iso.refl`, then (R-ES) and (R-S); the generated side is `rcr_gen_side`; both sides are compared after
`gamma2SlotROpen d.TStar` (an isomorphism, cancelled). -/
theorem rightComposite_closed_core_of (GEN : rcrS0 d M N P ≅ gamma2SlotRS2Word0 d M N P d.TStar)
    (hES : (rcPHplus d M N P).hom = (rcrS0_bridge d M N P).hom ≫ GEN.hom)
    (hGEN : GEN.hom = (rcGenLanded d M N P).hom)
    (hRS : (hsRAssemblyStart d M N P).hom ≫ (hsRADict0 d M N P).hom ≫ (rcl1A d M N P).hom ≫ (rcrS0_bridge d M N P).hom =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (rcrWplusPre d N P ◁ ((topSinkUnnest A d.dual d.coevDual).inv ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (rcrS0 d M N P)) :
    rcrHand d M N P ≫ (pentREshT d M N P).hom =
      ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫
        (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      (eqToIso (pentRFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫ (pentRPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫
      (pentREB d M N P).hom ≫ (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom := by
  rw [← cancel_mono (gamma2SlotROpen d M N P d.TStar).hom, rcr_gen_side, Category.assoc, rcrHand_read']
  have hLad : (rcPH d M N P).hom ≫ (hsRE d M N P).hom = (rcl1A d M N P).hom ≫ (rcPHplus d M N P).hom := by
    rw [hsRE_eq_rcl28B]; exact rcLadder d M N P
  have hL : (hsRA d M N P ≪≫ hsRB d M N P ≪≫ hsRC d M N P ≪≫ hsRD d M N P ≪≫ hsRE d M N P).hom =
      (rcl1A d M N P).hom ≫ (rcPHplus d M N P).hom := by
    rw [← hLad]; simp only [rcPH, Iso.trans_hom, Category.assoc]
  rw [hL, hES, hGEN]
  simp only [hsREDict8, Iso.refl_inv, Category.comp_id]
  rw [← hRS]
  simp only [Category.assoc]

end TwoDualizableData

end Cattrace
