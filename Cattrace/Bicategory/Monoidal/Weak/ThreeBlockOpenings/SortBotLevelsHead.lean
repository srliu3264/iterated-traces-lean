import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SplitBottom
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopKappa
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpeningsSortTopExchange

/-!
# Sorting the bottom opening, part 1 (head): `splitBottom⁻¹ ≪≫ kappaBot` in groups

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; plan `lean/.sandbox/G2/levels/sortbot_levels/PLAN.md` §3 item 1).
The left side of `kappaBot_omegaBot_eq_levels` begins with `splitBottom⁻¹ ≪≫ kappaBot`; `kappaBot = kappaLower dR dS M G` at the composite
box `G = N ⊙ (T_P ⊙ Q)`, whose chain MS's `kappaLower_assoc` reads in groups. The `eqToIso` and the `k1 dR dS M G` of `splitBottom` cancel
against those of `kappaBot` (`bicat_symm_cancel`, pure `Iso` algebra), so what remains of `splitBottom⁻¹` is the MERGE of the seven
`P`-factors back into `G ⊗ 1` under the seven leading factors of `W1` (`mergeGUnder⁻¹`), followed by the groups of `kappaBot` after (k1):
`coevSAtM` ((k2)–(k8) at `M`; a coherence cell `Iso.refl W1 ≪⊗≫` precedes it, as in `kappaLower_assoc`), `boxGUnder` ((k9)–(k12) at the composite `G`, MS's `qMoves` under three factors), `k13Under`
(`unitBlockMerge (G ⊗ 1_S') (M ⊗ 1_R')`) and `tailUnder` (bc's `evalTailLower dR dS` under three factors, MS's `kappaTail_eq_evalTailLower`).
Every cell is the landed cell, verbatim; the words are those of PLAN.md §1a (B1 … B5).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section IsoAlgebra

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f g g₁ g₂ h h' : a ⟶ b}

/-- `(A ≪⊗≫ X).symm ≪≫ (A ≪⊗≫ Y) = X.symm ≪≫ (c₁.symm ≪≫ (c₂ ≪≫ Y))`: a common head `A` of two `≪⊗≫` chains cancels, leaving the two
coherence cells `c₁ : g ≅ g₁`, `c₂ : g ≅ g₂` the chains inserted after it (pure `Iso` algebra). -/
theorem bicat_symm_cancel (A : f ≅ g) (X : g₁ ≅ h) (Y : g₂ ≅ h') [BicategoricalCoherence g g₁] [BicategoricalCoherence g g₂] :
    (A ≪⊗≫ X).symm ≪≫ (A ≪⊗≫ Y) =
      X.symm ≪≫ ((BicategoricalCoherence.iso : g ≅ g₁).symm ≪≫ ((BicategoricalCoherence.iso : g ≅ g₂) ≪≫ Y)) := by
  simp only [bicategoricalIsoComp, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc]

end IsoAlgebra

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The splitting of `G ⊗ 1_R'` into the seven whiskered factors of the pair `P` (`SplitGenericCells.w1Gen dR.dual dP N Q`) under the seven
leading factors of `W1` — the third cell of `splitBottom`; its inverse is the merge `W1 ≅ B1` that `splitBottom⁻¹` leaves after the
cancellations. -/
def mergeGUnder :=
  whiskerLeftIso dR.coev (whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (lunitInv S ⊗ₘ 𝟙 dR.dual)
      (whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
        (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (runit S ⊗ₘ 𝟙 dR.dual)
          (whiskerRightIso (w1Gen dR.dual dP N Q) (braid R dR.dual ≫ dR.ev))))))))

/-- (k2)–(k8) of `kappaBot = kappaLower dR dS M G`: the coevaluation of `S` to the front past `M`, the composite box `G ⊗ 1` untouched in the
suffix (`kappaLower_assoc`'s second group at `N := G`). `B1 ≅ B2`. -/
def coevSAtM :=
        (whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M)
        (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M)
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
        (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerRightIso (k5 dR)
        (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
        (whiskerRightIso (k6 dR dS)
          (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫
            braid R dR.dual ≫ dR.ev))) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev)
        (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
      whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerRightIso (k8 dR dS M)
          ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit S ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))))

/-- (k9)–(k12) of `kappaBot`: the composite box `G` moved left through the closing word of `S` — MS's `qMoves dR dS G` under
`L•_I ⊙ (C'_S ⊗ C'_R) ⊙ (U ⊗ (M ⊗ 1))` (`qMoves_whisker`). `B2 ≅ B3`. -/
def boxGUnder :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
    (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (qMoves dR dS (N ≫ (dP.T ≫ Q)))))

/-- (k13) of `kappaBot`: `unitBlockMerge (G ⊗ 1_S') (M ⊗ 1_R')` under `L•_I ⊙ (C'_S ⊗ C'_R)`. `B3 ≅ B4`. -/
def k13Under :=
        whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
        (whiskerRightIso (unitBlockMerge ((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
          (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))

/-- (k14)–(k20) of `kappaBot`: `evalTailLower dR dS` under `L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((G ⊗ 1) ⊗ (M ⊗ 1))` (`kappaTail_eq_evalTailLower`).
`B4 ≅ B5 = passengerBot`. -/
def tailUnder :=
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
    (whiskerLeftIso (((N ≫ (dP.T ≫ Q)) ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (evalTailLower dR dS)))

/-- `splitBottom⁻¹ ≪≫ kappaBot = mergeGUnder⁻¹ ; coevSAtM ; boxGUnder ; k13Under ; tailUnder` (the named groups). -/
theorem splitBottom_symm_kappaBot :
    (splitBottom dR dS dP M N Q).symm ≪≫ kappaBot dR dS dP M N Q =
      (mergeGUnder dR dS dP M N Q ≪⊗≫ Iso.refl _).symm ≪≫
      (Iso.refl _ ≪⊗≫ coevSAtM dR dS dP M N Q ≪⊗≫ boxGUnder dR dS dP M N Q ≪⊗≫ k13Under dR dS dP M N Q ≪⊗≫
        tailUnder dR dS dP M N Q ≪⊗≫ Iso.refl _) := by
  rw [show kappaBot dR dS dP M N Q = kappaLower dR dS M (N ≫ (dP.T ≫ Q)) from rfl, kappaLower_assoc,
    qMoves_whisker dR dS M (N ≫ (dP.T ≫ Q)), kappaTail_eq_evalTailLower dR dS M (N ≫ (dP.T ≫ Q))]
  unfold splitBottom mergeGUnder
  rw [bicat_symm_cancel, Iso.symm_self_id_assoc, bicat_symm_cancel]
  congr 1
  ext
  simp only [coevSAtM, boxGUnder, k13Under, tailUnder, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

end Cattrace.ShadowDatum
