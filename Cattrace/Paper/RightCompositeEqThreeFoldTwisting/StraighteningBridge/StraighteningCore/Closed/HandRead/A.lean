import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.A.Defs
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGeneric
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrame
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AGlue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs7
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs8
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs9
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs10
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AFrameEqs11
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ACores1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ACores2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASteps
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ARungs1
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ARungs2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ARungs3
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ARungs4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ARungs5
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ARungs6
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ABoxes
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AS2
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.ASrc
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Support.AS1

/-!
# Part H' (phase RA, `lem_right_composite_closed_core`): the rungs of block A' (the definitions are in HandRead.A.Defs)

Scratch of the G4 worker (hand_read_right.py). RIGHT_HAND.md §1.1 rows 0a, 0b (the frame conversion at the unit slot), A' (`rcrSigmaPre`: `s1Mirror`, `s2Mirror`, `cyclicShiftMirrorBraid`'s L1-L5 and R8⁻¹…R0⁻¹) made Lean on the word `openFrameR (𝟙 X)`, the dictionaries to the engine words of `HandStage.A` and the reading lemmas `hsR_A*`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- Rows 0a, 0b (`(runitNat (𝟙 X))⁻¹`, `unitBlockMerge (𝟙 X) C*_2`: the frame conversion at the unit slot, RIGHT_HAND.md §1.1): bookkeeping, no engine move. Proof: `hsRADict0` is defined as these two rows followed by `hsRADict2`; unfold and cancel (`Iso.hom_inv_id_assoc`). -/
theorem hsR_A0 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep1 d M N P ≪≫ hsRAHandStep2 d M N P).hom ≫ (hsRADict2 d M N P).hom =
      (hsRADict0 d M N P).hom := by
  simp only [hsRADict0, Iso.trans_hom, Category.assoc]

/-- Rows s1a, s1b (`s1Mirror`: `b_{I,I}` inserted after `R•_I` by the braiding–unit law, then the two sources `E*_y ⊗ E*_8` across it, `(braidNat E* E*)⁻¹`) read as the engine's `E8` jumping under `eyA` and under `eyA*` (`jumpUnderTop`, `jumpUnderStrand`) and the hexagon merge `'r'` into `⟦(e8A* pA) ▷ (eyA* eyA)⟧` (`hsRAStep1`-`hsRAStep3`). Proof (the mirror of the left's `hsL_B1ab`): both sides are the pseudonaturality of `b` at the pair of sources, with the unit strand's crossing `b_{I,I}` removed by `braidUnitRunitInvIso`; after unfolding the dictionaries (tensorators `unitBlockMerge`, `blockUnitMerge`, `k5°`, `k6°`, `k4°`, the unitor naturalities) the two sides differ by coherence cells of the braided structure (`rebr` uniqueness, `Cell.eval_unique`), closed by `bicategory`. -/
theorem hsR_As1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep3 d M N P ≪≫ hsRAHandStep4 d M N P).hom ≫ (hsRADict4 d M N P).hom =
      (hsRADict2 d M N P).hom ≫ (hsRAStep1 d M N P ≪≫ hsRAStep2 d M N P ≪≫ hsRAStep3 d M N P).hom := by
  have hH := hsRAs1_hand d M N P
  have hE := hsRAs1_eng d M N P
  have G := hsRGen_srcPair d.dual A d.dual A d.evDual d.evDual
  have fr := hsRGen_rung_of_sufFrame (hsRAs1Kp d M N P) (hsRAs1Suf d M N P) (hsRGenSrcHand d.dual A d.dual A d.evDual d.evDual).hom (hsRGenSrcDict1 d.dual A d.dual A d.evDual d.evDual) (hsRGenSrcGlue d.dual A d.dual A d.evDual d.evDual) (hsRGenSrcDict0 d.dual A d.dual A d.evDual d.evDual) (d.evDual ◁ (hsGenJumpStep1 d.dual A d.dual A d.evDual ≪≫ hsGenJumpStep2 d.dual A d.dual A d.evDual ≪≫ hsGenJumpStep3 d.dual A d.dual A d.evDual).hom) G
  rw [hsRAs1Dict2_eq, hsRAs1Dict4_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hH hE fr ⊢
  rw [reassoc_of% hH, reassoc_of% fr, hE]

/-- Row s2 (`s2Mirror = (braidNat (U ⊗ P) (U ⊗ N))⁻¹`: the two boxes across the block crossing at once) read as the engine's `N` across `bs` and `P` across `bs` (`Word.transport` each, `hsRAStep4`, `hsRAStep5`). Proof: the pseudonaturality of `b` at a tensor of two 1-cells is the composite of its pseudonaturalities at each (the interchange law and `braidNat` on `(f ⊗ 𝟙) ≫ (𝟙 ⊗ g)`), the mirror of the left's `hsL_B2`; the dictionaries' `k8°`, `k12°`, `unitBlockMerge` pieces are the same tensorators on both sides. -/
theorem hsR_As2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep5 d M N P).hom ≫ (hsRADict5 d M N P).hom =
      (hsRADict4 d M N P).hom ≫ (hsRAStep4 d M N P ≪≫ hsRAStep5 d M N P).hom := by
  have hH := hsRAs2_hand d M N P
  have hE := hsRAs2_eng d M N P
  have G := hsRGen_braidNatTensorBoxesSnd d.dual A d.dual A P N
  have fr := hsRGen_rung_of_frame (hsRAs2PreIso d M N P) (hsRAs2SufIso d M N P) (hsRGenBoxesHand d.dual A d.dual A P N).hom (hsRGenBoxesDict0 d.dual A d.dual A P N) (hsRGenBoxesDict1 d.dual A d.dual A P N) (assoc d.dual A (d.dual ⊗ A) ◁ (hsRGenBoxesStep1 d.dual A d.dual A P N ≪≫ hsRGenBoxesStep2 d.dual A d.dual A P N).hom) G
  rw [hsRAs2Dict4_eq, hsRAs2Dict5_eq']
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hH hE fr ⊢
  rw [reassoc_of% hH, reassoc_of% fr, hE]

/-- Row L1: L1 of `cyclicShiftMirrorBraidL` (`varSrcFirst (assocCounit Z^m R' S) (hexR Z^m R' S)`) read as the engine's hexagon split (HR) of `bs` (`hsRAStep6`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AL1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep6 d M N P).hom ≫ (hsRADict6 d M N P).hom =
      (hsRADict5 d M N P).hom ≫ (hsRAStep6 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL1_eta d ▷ hsRAaW d) ≫ (hsRACoh6 d ≪≫ hsRARebr6 d M N P).hom = (hsRACoh5 d ≪≫ hsRARebr5 d M N P).hom ≫ hsRAcL1_kappa d M N P :=
    congrArg Iso.hom (hsRAcL1_core d rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcL1_eta d) (hsRACoh5 d ≪≫ hsRARebr5 d M N P) (hsRACoh6 d ≪≫ hsRARebr6 d M N P) (hsRAcL1_kappa d M N P) core
  have hH := hsRArL1_hand d M N P
  have hE := hsRArL1_eng d M N P
  rw [hsRADict5_eq, hsRADict6_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row L2: L2 (`hexR R' S Z^m` by (V1)) read as the engine's hexagon split (HR) of `cyc` (`hsRAStep7`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AL2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep7 d M N P).hom ≫ (hsRADict7 d M N P).hom =
      (hsRADict6 d M N P).hom ≫ (hsRAStep7 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL2_eta d ▷ hsRAaW d) ≫ (hsRACoh7 d ≪≫ hsRARebr7 d M N P).hom = (hsRACoh6 d ≪≫ hsRARebr6 d M N P).hom ≫ hsRAcL2_kappa d M N P :=
    congrArg Iso.hom (hsRAcL2_core d rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcL2_eta d) (hsRACoh6 d ≪≫ hsRARebr6 d M N P) (hsRACoh7 d ≪≫ hsRARebr7 d M N P) (hsRAcL2_kappa d M N P) core
  have hH := hsRArL2_hand d M N P
  have hE := hsRArL2_eng d M N P
  rw [hsRADict6_eq, hsRADict7_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row L3: L3 (`(hexS R' Z^m S)⁻¹`) read as the engine's hexagon merge (HSm) of `bsb`, `cyca` (`hsRAStep8`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AL3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep8 d M N P).hom ≫ (hsRADict8 d M N P).hom =
      (hsRADict7 d M N P).hom ≫ (hsRAStep8 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL3_eta d ▷ hsRAaW d) ≫ (hsRACoh8 d ≪≫ hsRARebr8 d M N P).hom = (hsRACoh7 d ≪≫ hsRARebr7 d M N P).hom ≫ hsRAcL3_kappa d M N P :=
    congrArg Iso.hom (hsRAcL3_core d rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcL3_eta d) (hsRACoh7 d ≪≫ hsRARebr7 d M N P) (hsRACoh8 d ≪≫ hsRARebr8 d M N P) (hsRAcL3_kappa d M N P) core
  have hH := hsRArL3_hand d M N P
  have hE := hsRArL3_eng d M N P
  rw [hsRADict7_eq, hsRADict8_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row L4: L4 (`(braidNat (braid R' Z^m) (𝟙 S))⁻¹`, the inverse pseudonaturality of `b` at `(b_{R',Z^m}, U_S)`) read as the engine's Yang–Baxter NBl⁻¹ of `mid`, `cycb` (`hsRAStep9`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AL4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep11 d M N P).hom ≫ (hsRADict11 d M N P).hom =
      (hsRADict10 d M N P).hom ≫ (hsRAStep9 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL4_eta d ▷ hsRAaW d) ≫ (hsRACoh11 d ≪≫ hsRARebr11 d M N P).hom = (hsRACoh10 d ≪≫ hsRARebr10 d M N P).hom ≫ hsRAcL4_kappa d M N P :=
    congrArg Iso.hom (hsRAcL4_core d rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcL4_eta d) (hsRACoh10 d ≪≫ hsRARebr10 d M N P) (hsRACoh11 d ≪≫ hsRARebr11 d M N P) (hsRAcL4_kappa d M N P) core
  have hH := hsRArL4_hand d M N P
  have hE := hsRArL4_eng d M N P
  rw [hsRADict10_eq, hsRADict11_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row L5: L5 (the full twist cancelled by the syllepsis `ν_{Z^m,R'}`, `whiskerRightEquivCounit`) read as the engine's syllepsis cancellation (NU) of `bsa`, `cycb` (`hsRAStep10`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AL5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep12 d M N P).hom ≫ (hsRADict12 d M N P).hom =
      (hsRADict11 d M N P).hom ≫ (hsRAStep10 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL5_eta d ▷ hsRAaW d) ≫ (hsRACoh12 d ≪≫ hsRARebr12 d M N P).hom = (hsRACoh11 d ≪≫ hsRARebr11 d M N P).hom ≫ hsRAcL5_kappa d M N P :=
    congrArg Iso.hom (hsRAcL5_core d rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcL5_eta d) (hsRACoh11 d ≪≫ hsRARebr11 d M N P) (hsRACoh12 d ≪≫ hsRARebr12 d M N P) (hsRAcL5_kappa d M N P) core
  have hH := hsRArL5_hand d M N P
  have hE := hsRArL5_eng d M N P
  rw [hsRADict11_eq, hsRADict12_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row R7: R7⁻¹ (the syllepsis `ν_{S',W^m}` inserted) read as the engine's NU⁻¹ inserting `sya`, `syb` before `mid` (`hsRAStep11`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AR7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep14 d M N P).hom ≫ (hsRADict14 d M N P).hom =
      (hsRADict13 d M N P).hom ≫ (hsRAStep11 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR7i_eta d ▷ hsRAaW d) ≫ (hsRACoh14 d ≪≫ hsRARebr14 d M N P).hom = (hsRACoh13 d ≪≫ hsRARebr13 d M N P).hom ≫ hsRAcR7i_kappa d M N P :=
    congrArg Iso.hom (hsRAcR7i_core d rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcR7i_eta d) (hsRACoh13 d ≪≫ hsRARebr13 d M N P) (hsRACoh14 d ≪≫ hsRARebr14 d M N P) (hsRAcR7i_kappa d M N P) core
  have hH := hsRArR7i_hand d M N P
  have hE := hsRArR7i_eng d M N P
  rw [hsRADict13_eq, hsRADict14_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row R6: R6⁻¹ (`braidNat (braid W^m S') (𝟙 S)`) read as the engine's Yang–Baxter NBl of `syb`, `mid` (`hsRAStep12`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AR6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep15 d M N P).hom ≫ (hsRADict15 d M N P).hom =
      (hsRADict14 d M N P).hom ≫ (hsRAStep12 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR6i_eta d ▷ hsRAaW d) ≫ (hsRACoh15 d ≪≫ hsRARebr15 d M N P).hom = (hsRACoh14 d ≪≫ hsRARebr14 d M N P).hom ≫ hsRAcR6i_kappa d M N P :=
    congrArg Iso.hom (hsRAcR6i_core d rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcR6i_eta d) (hsRACoh14 d ≪≫ hsRARebr14 d M N P) (hsRACoh15 d ≪≫ hsRARebr15 d M N P) (hsRAcR6i_kappa d M N P) core
  have hH := hsRArR6i_hand d M N P
  have hE := hsRArR6i_eng d M N P
  rw [hsRADict14_eq, hsRADict15_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row R5: R5⁻¹ (`hexS W^m S' S`) read as the engine's hexagon split (HS) of `mid` (`hsRAStep13`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AR5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep18 d M N P).hom ≫ (hsRADict18 d M N P).hom =
      (hsRADict17 d M N P).hom ≫ (hsRAStep13 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR5i_eta d ▷ hsRAaW d) ≫ (hsRACoh18 d ≪≫ hsRARebr18 d M N P).hom = (hsRACoh17 d ≪≫ hsRARebr17 d M N P).hom ≫ hsRAcR5i_kappa d M N P :=
    congrArg Iso.hom (hsRAcR5i_core d rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcR5i_eta d) (hsRACoh17 d ≪≫ hsRARebr17 d M N P) (hsRACoh18 d ≪≫ hsRARebr18 d M N P) (hsRAcR5i_kappa d M N P) core
  have hH := hsRArR5i_hand d M N P
  have hE := hsRArR5i_eng d M N P
  rw [hsRADict17_eq, hsRADict18_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row R4: R4⁻¹ (`(cyclicShiftMirrorHexR4)⁻¹`: the hexagon `R_{W^m,S,S'}` varied by (V1), (V3)) read as the engine's hexagon merge (HRm) of `midb`, `syb` (`hsRAStep14`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AR4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep19 d M N P).hom ≫ (hsRADict19 d M N P).hom =
      (hsRADict18 d M N P).hom ≫ (hsRAStep14 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR4i_eta d ▷ hsRAaW d) ≫ (hsRACoh19 d ≪≫ hsRARebr19 d M N P).hom = (hsRACoh18 d ≪≫ hsRARebr18 d M N P).hom ≫ hsRAcR4i_kappa d M N P :=
    congrArg Iso.hom (hsRAcR4i_core d rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcR4i_eta d) (hsRACoh18 d ≪≫ hsRARebr18 d M N P) (hsRACoh19 d ≪≫ hsRARebr19 d M N P) (hsRAcR4i_kappa d M N P) core
  have hH := hsRArR4i_hand d M N P
  have hE := hsRArR4i_eng d M N P
  rw [hsRADict18_eq, hsRADict19_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row R2: R2⁻¹ (`(varSrcFirst (assocCounit S' W^m S) (hexR S' W^m S))⁻¹`) read as the engine's hexagon merge (HRm) of `sya`, `mida` (`hsRAStep15`). Proof: the rung reduces by the dictionaries (whose braid parts are `rebr`s) to the rule cell on the braid segment: the hand's hexagon/Yang–Baxter/syllepsis cell and the engine's brick are the same component of the same modification, conjugated by coherence words (the engine's `rebr` ; brick ; `rebr` at depth 0) — the mirror of the left's `hsGen_*` core for this rule kind; the prefix (sources, boxes) and the suffix (sink, `M`, `b`, `E6`) are untouched (whiskering). -/
theorem hsR_AR2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep21 d M N P).hom ≫ (hsRADict21 d M N P).hom =
      (hsRADict20 d M N P).hom ≫ (hsRAStep15 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR2i_eta d ▷ hsRAaW d) ≫ (hsRACoh21 d ≪≫ hsRARebr21 d M N P).hom = (hsRACoh20 d ≪≫ hsRARebr20 d M N P).hom ≫ hsRAcR2i_kappa d M N P :=
    congrArg Iso.hom (hsRAcR2i_core d rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have step := hsRA_rung_of_core d M N P (hsRAcR2i_eta d) (hsRACoh20 d ≪≫ hsRARebr20 d M N P) (hsRACoh21 d ≪≫ hsRARebr21 d M N P) (hsRAcR2i_kappa d M N P) core
  have hH := hsRArR2i_hand d M N P
  have hE := hsRArR2i_eng d M N P
  rw [hsRADict20_eq, hsRADict21_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH hE ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  rw [hE]

/-- Row L3a: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AL3a (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep9 d M N P).hom ≫ (hsRADict9 d M N P).hom =
      (hsRADict8 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL3a_eta d ▷ hsRAaW d) ≫ (hsRACoh9 d ≪≫ hsRARebr9 d M N P).hom = (hsRACoh8 d ≪≫ hsRARebr8 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcL3a_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcL3a_eta d) (hsRACoh8 d ≪≫ hsRARebr8 d M N P) (hsRACoh9 d ≪≫ hsRARebr9 d M N P) (𝟙 _) core
  have hH := hsRArL3a_hand d M N P
  rw [hsRADict8_eq, hsRADict9_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row L3b: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AL3b (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep10 d M N P).hom ≫ (hsRADict10 d M N P).hom =
      (hsRADict9 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcL3b_eta d ▷ hsRAaW d) ≫ (hsRACoh10 d ≪≫ hsRARebr10 d M N P).hom = (hsRACoh9 d ≪≫ hsRARebr9 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcL3b_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcL3b_eta d) (hsRACoh9 d ≪≫ hsRARebr9 d M N P) (hsRACoh10 d ≪≫ hsRARebr10 d M N P) (𝟙 _) core
  have hH := hsRArL3b_hand d M N P
  rw [hsRADict9_eq, hsRADict10_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row R8: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AR8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep13 d M N P).hom ≫ (hsRADict13 d M N P).hom =
      (hsRADict12 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR8i_eta d ▷ hsRAaW d) ≫ (hsRACoh13 d ≪≫ hsRARebr13 d M N P).hom = (hsRACoh12 d ≪≫ hsRARebr12 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcR8i_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcR8i_eta d) (hsRACoh12 d ≪≫ hsRARebr12 d M N P) (hsRACoh13 d ≪≫ hsRARebr13 d M N P) (𝟙 _) core
  have hH := hsRArR8i_hand d M N P
  rw [hsRADict12_eq, hsRADict13_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row R5b: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AR5b (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep16 d M N P).hom ≫ (hsRADict16 d M N P).hom =
      (hsRADict15 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR5bi_eta d ▷ hsRAaW d) ≫ (hsRACoh16 d ≪≫ hsRARebr16 d M N P).hom = (hsRACoh15 d ≪≫ hsRARebr15 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcR5bi_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcR5bi_eta d) (hsRACoh15 d ≪≫ hsRARebr15 d M N P) (hsRACoh16 d ≪≫ hsRARebr16 d M N P) (𝟙 _) core
  have hH := hsRArR5bi_hand d M N P
  rw [hsRADict15_eq, hsRADict16_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row R5a: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AR5a (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep17 d M N P).hom ≫ (hsRADict17 d M N P).hom =
      (hsRADict16 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR5ai_eta d ▷ hsRAaW d) ≫ (hsRACoh17 d ≪≫ hsRARebr17 d M N P).hom = (hsRACoh16 d ≪≫ hsRARebr16 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcR5ai_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcR5ai_eta d) (hsRACoh16 d ≪≫ hsRARebr16 d M N P) (hsRACoh17 d ≪≫ hsRARebr17 d M N P) (𝟙 _) core
  have hH := hsRArR5ai_hand d M N P
  rw [hsRADict16_eq, hsRADict17_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row R3: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AR3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep20 d M N P).hom ≫ (hsRADict20 d M N P).hom =
      (hsRADict19 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR3i_eta d ▷ hsRAaW d) ≫ (hsRACoh20 d ≪≫ hsRARebr20 d M N P).hom = (hsRACoh19 d ≪≫ hsRARebr19 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcR3i_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcR3i_eta d) (hsRACoh19 d ≪≫ hsRARebr19 d M N P) (hsRACoh20 d ≪≫ hsRARebr20 d M N P) (𝟙 _) core
  have hH := hsRArR3i_hand d M N P
  rw [hsRADict19_eq, hsRADict20_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row R1: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AR1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep22 d M N P).hom ≫ (hsRADict22 d M N P).hom =
      (hsRADict21 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR1i_eta d ▷ hsRAaW d) ≫ (hsRACoh22 d ≪≫ hsRARebr22 d M N P).hom = (hsRACoh21 d ≪≫ hsRARebr21 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcR1i_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcR1i_eta d) (hsRACoh21 d ≪≫ hsRARebr21 d M N P) (hsRACoh22 d ≪≫ hsRARebr22 d M N P) (𝟙 _) core
  have hH := hsRArR1i_hand d M N P
  rw [hsRADict21_eq, hsRADict22_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Row R0: bookkeeping (no engine move): the two dictionaries differ by this coherence cell inside their `rebr` parts. Proof: both sides are coherence 2-cells between the same two words with the same positioned braidings (`Cell.eval_unique` / the uniqueness of `rebr`), after unfolding the common prefix and suffix pieces. -/
theorem hsR_AR0 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep23 d M N P).hom ≫ (hsRADict23 d M N P).hom =
      (hsRADict22 d M N P).hom := by
  have core : hsRAaIX d ◁ (hsRAcR0i_eta d ▷ hsRAaW d) ≫ (hsRACoh23 d ≪≫ hsRARebr23 d M N P).hom = (hsRACoh22 d ≪≫ hsRARebr22 d M N P).hom ≫ 𝟙 _ :=
    by
    rw [Category.comp_id]; exact hsRAcR0i_core d rfl rfl rfl rfl rfl rfl
  have step := hsRA_rung_of_core d M N P (hsRAcR0i_eta d) (hsRACoh22 d ≪≫ hsRARebr22 d M N P) (hsRACoh23 d ≪≫ hsRARebr23 d M N P) (𝟙 _) core
  have hH := hsRArR0i_hand d M N P
  rw [hsRADict22_eq, hsRADict23_eq]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at step hH ⊢
  rw [reassoc_of% hH, reassoc_of% step]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]

/-- Block A' as a whole (rows 0a-R0⁻¹): the hand program's `rcrSigmaPre` (with the frame conversion) equals the engine program `hsRA` through the dictionaries at both ends; from the rungs above by composition. -/
theorem hsR_A (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (hsRAHandStep1 d M N P ≪≫ hsRAHandStep2 d M N P ≪≫ hsRAHandStep3 d M N P ≪≫ hsRAHandStep4 d M N P ≪≫ hsRAHandStep5 d M N P ≪≫ hsRAHandStep6 d M N P ≪≫ hsRAHandStep7 d M N P ≪≫ hsRAHandStep8 d M N P ≪≫ hsRAHandStep9 d M N P ≪≫ hsRAHandStep10 d M N P ≪≫ hsRAHandStep11 d M N P ≪≫ hsRAHandStep12 d M N P ≪≫ hsRAHandStep13 d M N P ≪≫ hsRAHandStep14 d M N P ≪≫ hsRAHandStep15 d M N P ≪≫ hsRAHandStep16 d M N P ≪≫ hsRAHandStep17 d M N P ≪≫ hsRAHandStep18 d M N P ≪≫ hsRAHandStep19 d M N P ≪≫ hsRAHandStep20 d M N P ≪≫ hsRAHandStep21 d M N P ≪≫ hsRAHandStep22 d M N P ≪≫ hsRAHandStep23 d M N P).hom ≫ (hsRADict23 d M N P).hom =
      (hsRADict0 d M N P).hom ≫ (hsRA d M N P).hom := by
  have hAR0 := hsR_AR0 d M N P
  have hAR1 := hsR_AR1 d M N P
  have hAR2 := hsR_AR2 d M N P
  have hAR3 := hsR_AR3 d M N P
  have hAR4 := hsR_AR4 d M N P
  have hAR5 := hsR_AR5 d M N P
  have hAR5a := hsR_AR5a d M N P
  have hAR5b := hsR_AR5b d M N P
  have hAR6 := hsR_AR6 d M N P
  have hAR7 := hsR_AR7 d M N P
  have hAR8 := hsR_AR8 d M N P
  have hAL5 := hsR_AL5 d M N P
  have hAL4 := hsR_AL4 d M N P
  have hAL3b := hsR_AL3b d M N P
  have hAL3a := hsR_AL3a d M N P
  have hAL3 := hsR_AL3 d M N P
  have hAL2 := hsR_AL2 d M N P
  have hAL1 := hsR_AL1 d M N P
  have hAs2 := hsR_As2 d M N P
  have hAs1 := hsR_As1 d M N P
  have hA0 := hsR_A0 d M N P
  simp only [Iso.trans_hom, Category.assoc] at hAR0 hAR1 hAR2 hAR3 hAR4 hAR5 hAR5a hAR5b hAR6 hAR7 hAR8 hAL5 hAL4 hAL3b hAL3a hAL3 hAL2 hAL1 hAs2 hAs1 hA0 ⊢
  simp only [hsRA, Iso.trans_hom, Category.assoc]
  rw [hAR0, hAR1, hAR2, reassoc_of% hAR3, reassoc_of% hAR4, reassoc_of% hAR5, reassoc_of% hAR5a, reassoc_of% hAR5b, reassoc_of% hAR6, reassoc_of% hAR7, reassoc_of% hAR8, reassoc_of% hAL5, reassoc_of% hAL4, reassoc_of% hAL3b, reassoc_of% hAL3a, reassoc_of% hAL3, reassoc_of% hAL2, reassoc_of% hAL1, reassoc_of% hAs2, reassoc_of% hAs1, reassoc_of% hA0]

end

end TwoDualizableData

end Cattrace
