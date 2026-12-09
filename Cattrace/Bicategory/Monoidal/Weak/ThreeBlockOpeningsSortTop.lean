import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.LowerLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopReorder
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB3
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsB4
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopLevelsC

/-!
# Sorting the top opening: `kappaTop ≪≫ omegaTop = canonicalOpen` (DRAFT, G3 hand MS for G2's claim)

DAG node `lem_three_block_openings_sort_top` (the left route of (O) sorted; design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md`
v3.3 §1 LEFT, §3, §15.3): the composite `κ^{(a)}_1 ; ω^{top}_1` of the landed cells (`kappaTop = kappaLower dR dP F Q` at the composite
box `F = M ⊙ (T_S ⊙ N)`, k1-k20; `omegaTop = omegaTopOpen ≪≫ omegaTopClose`) equals the canonical opening
`canonicalOpen = splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelTop ≪≫ assemblyTop` of `Weak.ThreeBlockCanonical.LowerLevels`, as
isomorphisms `closedForm ≅ necklaceThree`. Over the fully weak class; every cell genuine, none a cast.

Two steps: `lhs_reordered` (`ThreeBlockOpeningsSortTopReorder`, step S1 of the openings twin for the left route: the left route with
its cells in the canonical order — (k1), the P-pair's coevaluation moves, the slot group of `omegaTopOpen`, the `Q`-moves, the
passive-block moves, the evaluation tail, `omegaTopClose`), then `lhs_reordered_eq_levels` (steps S2-S6: each group equals the
corresponding level cells of `LowerLevels`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Cancel

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e e' : B}

/-- An inverse pair under two left whiskers cancels. -/
@[reassoc] private theorem wl₂_inv_hom (p : a ⟶ b) (q : b ⟶ c) {f g : c ⟶ d} (η : f ≅ g) :
    p ◁ (q ◁ η.inv) ≫ p ◁ (q ◁ η.hom) = 𝟙 _ := by
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- An inverse pair under three left whiskers cancels. -/
@[reassoc] private theorem wl₃_inv_hom (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) {f g : d ⟶ e} (η : f ≅ g) :
    p ◁ (q ◁ (r ◁ η.inv)) ≫ p ◁ (q ◁ (r ◁ η.hom)) = 𝟙 _ := by
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- An inverse pair under four left whiskers cancels. -/
@[reassoc] private theorem wl₄_inv_hom (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) {f g : e ⟶ e'} (η : f ≅ g) :
    p ◁ (q ◁ (r ◁ (s ◁ η.inv))) ≫ p ◁ (q ◁ (r ◁ (s ◁ η.hom))) = 𝟙 _ := by
  simp only [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- An inverse pair whiskered right by `t` and left by three 1-cells is the identity (the shape in which the
`tensorLeftComp₃` interface between B3 and B4 is inserted). -/
private theorem whisker₃_inv_hom_whiskerRight (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) {f g : d ⟶ e} (σ : f ≅ g) (t : e ⟶ e') :
    p ◁ (q ◁ (r ◁ (σ.inv ▷ t))) ≫ p ◁ (q ◁ (r ◁ (σ.hom ▷ t))) = 𝟙 (p ≫ q ≫ r ≫ g ≫ t) := by
  simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]

end Cancel

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- Steps S2-S6 of the openings twin for the left route: the re-ordered left route (`lhs_reordered`) equals the canonical opening,
group by group. (B2) The P-pair's coevaluation moves (k2)-(k8) at `F` are `splitIso`'s (w1) and `coevMoveP` (Part A, `prefixSorted` at the
word of `F`: the k2Gen/k3Gen runs last-factor-first, the k8Gen run first-factor-first) followed by the merge of the seven slot factors into
`U ⊗ (F ⊗ 1)`. (B3) The slot group `slotLift` (the merge undone by the slot's (w1), `wordSplitIso_comp_pseudofunctor`) with the two slot
splits of `restMoves` is `coevMoveS`'s seven lifted cells and `boxMoveN`'s five: `innerOpen`'s cells lifted one at a time out of
`C'_P ⊗ (−)` (`compTensorLeftId_natural`, `TensorSlotLift`, `Pseudofunctor.map₂_associator` at the interfaces); bc's S-closing merge/split
pair cancels, its P-closing merge is exchanged past `boxMoveN` to `boxMoveQ`'s split. (B4) `qMoves` and the passive-block moves are
`boxMoveQ`'s `k9Gen`-`k12Gen` at `Q` (LowerCellsComp's bridges), the two `blockInterchange`s and the join. (C) `evalTailLower dR dP` and
`omegaTopClose` are `evalLevelTop ≪≫ assemblyTop`: bc's two `tensorRightComp⁻¹` are `(tensorRightComp₃ …).symm` and cancel `boxMoveQ`'s
P-closing merge, `closeRebracket⁻¹`/`tensorLeftComp⁻¹` cancel `topAssembly`'s two cells. -/
theorem lhs_reordered_eq_levels :
      eqToIso (shadowFunctor_lower_obj dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dP (M ≫ (dS.T ≫ N)) Q) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
      (whiskerLeftIso dR.coev (whiskerRightIso (k2 dR (M ≫ (dS.T ≫ N)))
        (((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dP (M ≫ (dS.T ≫ N)))
        ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
        (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5 dR)
        (assocInv (unitObj B) R dR.dual ≫ ((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
        (whiskerRightIso (k6 dR dP)
          (((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫
            braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dP.coev dR.coev)
        (assocInv (P ⊗ dP.dual) R dR.dual ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (M ≫ (dS.T ≫ N))) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ dR.coev)
        (whiskerRightIso (k8 dR dP (M ≫ (dS.T ≫ N)))
          ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (slotLift dR dS dP M N) (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) (qMoves dR dP Q)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerRightIso (restMoves dR dS dP Q M N) (assocInv (R ⊗ dP.dual) P dR.dual ≫ (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) (whiskerLeftIso (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (whiskerLeftIso ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) (whiskerLeftIso (𝟙 (R ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dP)))))) ≪⊗≫
      omegaTopClose dR dS dP M N Q =
      canonicalOpen dR dS dP M N Q := by
  have hA := congrArg Iso.hom (matchA dR dS dP M N Q)
  have hB3 := congrArg Iso.hom (matchB3 dR dS dP M N Q)
  have hB4i := matchB4 dR dS dP M N Q
  rw [boxMoveQ_splitP_slot] at hB4i
  have hB4 := congrArg Iso.hom hB4i
  have hC := congrArg Iso.hom (matchC dR dS dP M N Q)
  -- the three coherence cells between B3's slot form of `splitP` and B4's `splitP.symm` compose to the identity
  have hK : (BicategoricalCoherence.iso : (lunitInv (unitObj B) ≫ slotW3 dR dS dP M N ≫ tailSplit dR dP Q) ≅ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ tailSplit dR dP Q)).hom ≫
      (BicategoricalCoherence.iso : (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ≫ tailSplit dR dP Q) ≅ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫
              ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)) ≫
                (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).hom ≫
      (BicategoricalCoherence.iso : (lunitInv (unitObj B) ≫ slotW3 dR dS dP M N ≫ tailSplit dR dP Q) ≅ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (blockClose dS P ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dP.dual) P dR.dual ≫
              ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)) ≫
                (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).inv = 𝟙 _ := by
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv, Category.comp_id,
    Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
    bicategory
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Iso.trans_inv, Iso.refl_inv,
    Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso] at hA hB3 hB4 hC hK
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, id_whiskerRight,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, canonicalOpen, splitIso, coevLevel, boxLevel]
  rw [reassoc_of% hA]
  rw [wl₂_inv_hom_assoc]
  rw [← Category.id_comp (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
    ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
      (blockClose dS P ⊗ₘ 𝟙 dR.dual))) ◁ (qMoves dR dP Q).hom))))]
  rw [← whisker₃_inv_hom_whiskerRight (lunitInv (unitObj B)) (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))
    (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) (tensorLeftComp₃ (P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
      (assocInv (P ⊗ dS.dual) S dR.dual) (blockClose dS P ⊗ₘ 𝟙 dR.dual)) (tailSplit dR dP Q)]
  simp only [Category.assoc]
  rw [reassoc_of% hB3, reassoc_of% hB4]
  simp only [wl₃_inv_hom_assoc, wl₄_inv_hom_assoc]
  rw [hC]
  rw [reassoc_of% hK]
  rw [wl₂_inv_hom_assoc (lunitInv (unitObj B)) (slotW3 dR dS dP M N) (tailMergeP dR dP Q)]
  simp only [whiskerLeft_inv_hom_assoc, wl₂_inv_hom_assoc, wl₃_inv_hom_assoc, wl₄_inv_hom_assoc]
  bicategory

/-- The left route of (O) sorted (node `lem_three_block_openings_sort_top`): `κ^{(a)}_1 ; ω^{top}_1 = canonicalOpen`, the composite of
the landed cells `kappaTop` (k1-k20 at `(F, Q)`) and `omegaTop` (`omegaTopOpen`, `omegaTopClose`) equals the canonical opening
`splitIso ≪≫ coevLevel ≪≫ boxLevel ≪≫ evalLevelTop ≪≫ assemblyTop`: the left route re-ordered (`lhs_reordered`, S1) and read level by level
(`lhs_reordered_eq_levels`, S2-S6). -/
theorem kappaTop_omegaTop_eq_canonicalOpen :
    kappaTop dR dS dP M N Q ≪≫ omegaTop dR dS dP M N Q = canonicalOpen dR dS dP M N Q :=
  (lhs_reordered dR dS dP M N Q).trans (lhs_reordered_eq_levels dR dS dP M N Q)

end Cattrace.ShadowDatum
