import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenF
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.RhoBOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.FrameOpen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBSteps5
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBSlotSteps7
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeBPentSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjPentLnBSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BetaB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BridgeB
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.XiLeafChainTop
import Cattrace.Paper.CompareThreeShadowsPentagonCells
import Cattrace.Paper.CompareThreeShadowsPentagonWords
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.LeafB.ES.KC.P81
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts4
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SlotHeq
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# rcL_sideB_leaf: the κ-square of the cast step `rcLg1sBOpStep37` (G4 erase+sort emitter, es_castsq.py, κ v4)
κ-runs `kR36` (κ of the word before) and `kR37` (after) from the K modules, their cast facts from the KC modules; the square by `square_of_castConj` with explicit conjugacy terms, head lemmas where the two runs spell a swap differently (EMITTER_SPLIT.md).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcLSideBLeaf

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- Hand aux (G1 hand I). The crossing region of `castSq_rcLg1sBOpStep37_head2` (EQUAL, not disjoint): the slot `Z = b ⊙ (b ⊙ (ev ⊙ evDual) ⊙ b) ⊙ b` on the pair `(d*, A)` with its rest, then the strand `A` crossing over the pair (κ(w)), equals the crossing then the slot with the rest `A ⊗ …` (κ(w′)): the naturality of the braid `b_{A, d* ⊗ A}` at `Z` (`braid_natural_id_fst`), whiskered and compared in the cast normal form. -/
private theorem rcLg1sBOpStep37_aux1 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) =
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) := by
  have e := congrArg (fun z => 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (z ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))) (braid_natural_id_fst (X := A) (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual))
  have e' := congrArg (fun z => eqToHom (show A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) = A ⊗ (d.dual ⊗ ((A ⊗ (d.dual ⊗ A)) ⊗ (d.dual ⊗ (d.dual ⊗ A)))) by simp only [tensorObj_assoc]) ≫ z ≫ eqToHom (show A ⊗ (d.dual ⊗ (((d.dual ⊗ A) ⊗ A) ⊗ (d.dual ⊗ (d.dual ⊗ A)))) = A ⊗ (d.dual ⊗ (d.dual ⊗ (A ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) by simp only [tensorObj_assoc])) e
  simpa only [comp_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, tensorHom_id_id_assoc, id_tensorHom_id_assoc, id_id_tensorHom_eq, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] using e'

/-- Hand aux (G1 hand I). The core of `castSq_rcLg1sBOpStep37_head1` (DEPTH, the slot star): the slot `Z = b ⊙ (b ⊙ (ev ⊙ evDual) ⊙ b) ⊙ b` on the pair `(d*, A)` passing the box `N` on the rest `d* ⊗ (d* ⊗ A)` (`slotPast`, read backwards), under `A, d*, A` and then the strand `A` crossing over the pair (the engine's letter `c`), against the crossing first and the slot passing `N` with `A` absorbed into the rest, under `A, d*`. BraidSlide's `star_core_g` with `g₁ = Z`, `g₂ = Z ⊗ 𝟙 A`, `k = 𝟙 d* ⊗ (𝟙 d* ⊗ N)`, the crossing `b_{A, d* ⊗ A}` (the slide `braid_natural_id_fst` at `Z`, its interchanger a cast), the slot's own rows `heq_slot_src`, `heq_slot_tgt`, `heq_slotPast_inv` (NecklaceSigma.SlotHeq) and the Gray strand law `interchanger_tensorHom_id_id_tensorHom_heq` for the absorbed strand; the letter `c` is `b ⊗ 𝟙 R` up to the casts (`heq_of_eq_conj`). -/
private theorem rcLg1sBOpStep37_aux2 (d : TwoDualizableData A) (N : A ⟶ A) :
    CastConj ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ◁ (tlComp₂₂ A (tlComp₂₂ d.dual (slotPast (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm)).hom)
      ((tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (slotPast (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm))).hom ▷ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) := by
  have hc : IsCastIso (blockInterchange (braid A (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))) := by kit_closure
  have hce : HEq ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (braid A (d.dual ⊗ A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) := by
    refine heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ?_
    simp only [assocInv_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have ha : HEq (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))
      (((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) :=
    (heq_slotLetter (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))).trans (heq_tensorHom_id_id (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) A (d.dual ⊗ (d.dual ⊗ A))).symm
  have hb : HEq (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))) (𝟙 ((d.dual ⊗ A) ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))) :=
    ((heq_id_id_tensorHom (d.dual ⊗ A) A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).trans (heq_id_id_tensorHom d.dual A (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))).symm
  have star := star_core_g [A, d.dual] [A] [] (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 A) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)) (braid A (d.dual ⊗ A)) (braid A (d.dual ⊗ A))
    (by simp only [nestHom]; exact braid_natural_id_fst (X := A) (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual)) hc hc
    (slotPast (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
    (heq_slot_src (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm (heq_slot_tgt (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm (heq_slotPast_inv (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))
    (slotPast (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).symm (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
    (heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ha hb)
    (heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) hb ha)
    ((heq_slotPast_inv (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N)))).trans (interchanger_tensorHom_id_id_tensorHom_heq (braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) A (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))).symm)
    _ hce _ hce
  simp only [nestComp₂₂, nestHom] at star
  exact star.symm

/- The step's IsCastIso is the landed fact `Cattrace.TwoDualizableData.rcL_cG1sB_O37` (Cattrace.Paper.CompareThreeShadowsRearrangementCompat.ConjG1sBCasts4): cited, not restated. -/

/-! ### The end bridge: the crossing moves/creations between the two end words (2 cast steps) -/

/-- A word of the end bridge of `castEnd`. -/
abbrev ceRcLg1sBOpStep37MAWord0 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  kR36Word7 d M N P

/-- A bookkeeping cell of step 1 (`Word.transport`). -/
noncomputable def ceRcLg1sBOpStep37MAAux1 (d : TwoDualizableData A) (M N P : A ⟶ A) : (((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (P ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A)))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≅ (((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((𝟙 d.dual) ⊗ₘ (P ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))))) :=
  Word.transport P (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom (some A)) (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))) (Word.assocInv (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))) (Word.whiskerR (Word.braid (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))))))

/-- The word after step 1: `Cc, C1, Eb, C5, M, N, G1, Z, G2a, P, G2b, Ed, C2, E6, Ca`. -/
abbrev ceRcLg1sBOpStep37MAWord1 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ assoc d.dual A (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 1: the crossing `G2a` before the box `P` (box across crossing, read backwards). -/
noncomputable def ceRcLg1sBOpStep37MAStep1 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sBOpStep37MAWord0 d M N P ≅ ceRcLg1sBOpStep37MAWord1 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (whiskerLeftIso ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))) ≪≫ (ceRcLg1sBOpStep37MAAux1 d M N P).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))).symm ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) _ ≪≫ α_ _ _ _)))))))))).symm

/-- The word after step 2: `Cc, C1, Eb, C5, M, N, G1, G2a, Z, P, G2b, Ed, C2, E6, Ca`. -/
abbrev ceRcLg1sBOpStep37MAWord2 (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫ (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ assoc d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ d.coevDual

/-- Step 2: (B5) the slot `Z` across `G2a` (its pair crossing `mA`). -/
noncomputable def ceRcLg1sBOpStep37MAStep2 (d : TwoDualizableData A) (M N P : A ⟶ A) : ceRcLg1sBOpStep37MAWord1 d M N P ≅ ceRcLg1sBOpStep37MAWord2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual ((Iso.refl _ ≪⊗≫ slotAcrossCrossW A ((braid d.dual A ≫ (braid A d.dual ≫ (d.ev ≫ d.evDual) ≫ braid d.dual A) ≫ braid A d.dual)) (d.dual ⊗ (d.dual ⊗ A)) ≪⊗≫ Iso.refl _)))) _ ≪≫ α_ _ _ _))))))))

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sBOpStep37MAStep1_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sBOpStep37MAStep1 d M N P) := by
  unfold ceRcLg1sBOpStep37MAStep1
  kit_closure

set_option maxHeartbeats 1000000 in
/-- Bridge step is a cast (kit). -/
theorem ceRcLg1sBOpStep37MAStep2_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (ceRcLg1sBOpStep37MAStep2 d M N P) := by
  unfold ceRcLg1sBOpStep37MAStep2
  kit_closure

/-- The end words of the two κ-runs are equal 1-cells: the bridge steps' equations. -/
theorem castEnd_rcLg1sBOpStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) : RcLSideBLeaf.kR36Word7 d M N P = RcLSideBLeaf.kR37Word6 d M N P := by
  have e := (ceRcLg1sBOpStep37MAStep1_isCast d M N P).choose.trans ((ceRcLg1sBOpStep37MAStep2_isCast d M N P).choose)
  simp only [ceRcLg1sBOpStep37MAWord0, ceRcLg1sBOpStep37MAWord1, ceRcLg1sBOpStep37MAWord2, kR36Word7, kR37Word6, Category.assoc, Category.id_comp, Category.comp_id] at e ⊢
  exact e

/-- Σ_1: braid-separated head (DEPTH NONE; the second hand's star: `star_top` where TOP). Data per crossing (BraidSlide.md): G2a: P=[1, 2] Z=[3] W=[4, 5] T=[9, 8, 10] box=None M=None other=Z class=NONE pre₁/mid₁/D₁=None pre₂/mid₂/D₂=None -/
theorem castSq_rcLg1sBOpStep37_head1 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR36Step3 d M N P).hom (RcLSideBLeaf.kR37Step2 d M N P).hom := by
  unfold kR36Step3 kR37Step2
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 6 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact (splice_cross _ _ _ (rcLg1sBOpStep37_aux2 d N)).symm

/-- Σ_2: EQUAL head — the engine could not spell the region transpositions (('not disjoint', 'G2a', 'Z'); two-leg: two-leg bridge impossible either way: ('not disjoint', 'Z', 'G2a'); hex: hex two-leg impossible either way: hex split: the split word differs from A beyond re-as). -/
theorem castSq_rcLg1sBOpStep37_head2 (d : TwoDualizableData A) (M N P : A ⟶ A) : CastConj (RcLSideBLeaf.kR36Step5 d M N P).hom (RcLSideBLeaf.kR37Step5 d M N P).hom := by
  unfold kR36Step5 kR37Step5
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 7 (refine CastConj.whiskerLeft_congr rfl ?_)
  refine CastConj.merge_W (CastConj.merge_θ ?_)
  exact CastConj.whiskerLeft_congr (rcLg1sBOpStep37_aux1 d) (CastConj.refl _)

/-- **κ-square of the cast step `rcLg1sBOpStep37`** (engine kind `None`): the step followed by κ(w') is κ(w) followed by the end cast. -/
@[reassoc]
theorem castSq_rcLg1sBOpStep37 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcLg1sBOpStep37 d M N P).hom ≫ (RcLSideBLeaf.kR37C d M N P).hom = (RcLSideBLeaf.kR36C d M N P).hom ≫ eqToHom (castEnd_rcLg1sBOpStep37 d M N P) := by
  simp only [kR36C, kR37C, Iso.trans_hom]
  refine CastConj.square_of_castConj (W := (kR36C d M N P).hom) ?_ ?_
  · exact CastConj.comp_left (Cattrace.TwoDualizableData.rcL_cG1sB_O37 d M N P) (CastConj.cast_left (kR36Step1_isCast d M N P) (CastConj.cast_left (kR36Step2_isCast d M N P) (CastConj.comp_left (kR37Step1_isCast d M N P) (CastConj.comp (castSq_rcLg1sBOpStep37_head1 d M N P) (CastConj.cast_left (kR36Step4_isCast d M N P) (CastConj.comp_left (kR37Step3_isCast d M N P) (CastConj.comp_left (kR37Step4_isCast d M N P) (CastConj.cast_right (CastConj.comp_right (castSq_rcLg1sBOpStep37_head2 d M N P) (kR37Step6_isCast d M N P)) (IsCast.comp (kR36Step6_isCast d M N P) (kR36Step7_isCast d M N P))))))))))
  · exact CastConj.comp_right (CastConj.refl _) (IsCast.eqToHom _)


end

end RcLSideBLeaf

end TwoDualizableData

end Cattrace
