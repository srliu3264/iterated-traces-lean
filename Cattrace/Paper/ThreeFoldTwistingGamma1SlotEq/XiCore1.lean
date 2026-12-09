import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiA1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Jump
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundle
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiStretch

/-!
# `g1eAXiCore1` (DAG node `lem_gamma1_slot_eq_xi_core_1`)

The statement of this module is one open square of `lem_3_fold_twisting_gamma1_eq_slot`'s bridge programs, stated here in a module of its own (one module per node); the generated parts import it. Proof (natural language):

1. Both sides are the local 2-cell of L1'' (G3's jumpsUnderSource_eq_srcAcross: for a source S on the pair (z₁ z₂) and a source E on (v₁ v₂) under the strand w₁ with w₄ below, the three jumps of E under w₁, v₁, v₂ followed by the regroup equal E carried across the block crossing crossBlock₂ z₁ z₂ w₁ w₄ by the brick srcAcrossBlock₂ and the merges mergeTop₂/₃/₄) spliced into the word c ≫ (u₁ ≫ (u₂ ≫ rest)) by the head c = C_c and the tail rest: xiCore1_lhs_splice shows the five generated cells gD13, gD14, gD15, gK8, gK9 compose to the splice of L1''s left side xiL, xiCore1_rhs_splice shows the eight cells gJ6 … gJ13 compose to the splice of its right side xiR (both by unfolding the whiskered isos and the coherence of the structural cells, `bicategory`).

2. The emitted cells are these generic cells at (z₁ z₂ w₁ v₁ v₂ w₄) = (A, A*, A, A*, A, A*), S = d.coev, E = d.evDual, c = the head of gamma1JWord5, rest = its tail: each identification g1eAD13x11 = gD13 …, g1eAXi1E2x4 = gK8 … (the brick g1eASrcAcross1 is srcAcrossBlock₂ A A* A A* d.evDual) and gamma1JStep6 = gJ6 … holds by rfl after unfolding the hoisted bookkeeping cells (transport auxes identified by rfl).

3. Hence the statement is xiCore1_generic applied to L1'' (h : xiL … K = xiR …) at that instance; L1'' itself rests on the unit coherence lemmas (the bundle jump's S1 jumpUnderCell_tensor and S2 jumpUnderStrand_tensor, the braiding–unit compatibilities) of G3's SlotUnitForms.Jump/JumpBundle parts.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section


/-- G4's transport brick is JumpBundle's `srcAcrossBlock₂` at the instance (the `≪⊗≫` junctions are coherence cells). -/
theorem g1eASrcAcross1_eq_srcAcrossBlock₂ (d : TwoDualizableData A) (M N P : A ⟶ A) :
    g1eASrcAcross1 d M N P = srcAcrossBlock₂ A d.dual A d.dual d.evDual := by
  ext
  simp only [g1eASrcAcross1, srcAcrossBlock₂, bicategoricalIsoComp, compNat, tlComp₁₂, tlComp₂₁, tlWhisk,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, Category.comp_id, Category.id_comp, Category.assoc]
  bicategory

/-- The XiCore1 body from L1'' at the instance (`hL`). -/
theorem g1eAXiCore1_of (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hL : xiL A d.dual A d.dual d.coev d.evDual (srcAcrossBlock₂ A d.dual A d.dual d.evDual) =
      xiR A d.dual A d.dual d.coev d.evDual) :
    (g1eAD13x11 d M N P).hom ≫ (g1eAD14x11 d M N P).hom ≫ (g1eAD15x11 d M N P).hom ≫ (g1eAXi1E2x4 d M N P).hom ≫
        (g1eAXi1E3x4 d M N P).hom =
      (gamma1JStep6 d M N P).hom ≫ (gamma1JStep7 d M N P).hom ≫ (gamma1JStep8 d M N P).hom ≫
        (gamma1JStep9 d M N P).hom ≫ (gamma1JStep10 d M N P).hom ≫ (gamma1JStep11 d M N P).hom ≫
        (gamma1JStep12 d M N P).hom ≫ (gamma1JStep13 d M N P).hom := by
  have h : xiL A d.dual A d.dual d.coev d.evDual (g1eASrcAcross1 d M N P) = xiR A d.dual A d.dual d.coev d.evDual := by
    rw [g1eASrcAcross1_eq_srcAcrossBlock₂]; exact hL
  exact xiCore1_generic d.coev d.evDual (g1eASrcAcross1 d M N P) d.coev _ h

/-- **The core of the Ξ block (A1)** (G3: L1'' `jumpsUnderSource_eq_srcAcross` at `(A A* A A* A A*)`, `S = d.coev`, `E = d.evDual`, whiskered by the
context): the slot steps 13-15 on `gamma1JWord5`, then `E*_8` across `β1^Z` and past `C_1` (`k8ᵇ`, `k9ᵇ`) = γ₁'s Jumps 6-13. LOCAL ONLY placeholder. -/
theorem g1eAXiCore1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD13x11 d M N P).hom ≫ (g1eAD14x11 d M N P).hom ≫ (g1eAD15x11 d M N P).hom ≫ (g1eAXi1E2x4 d M N P).hom ≫ (g1eAXi1E3x4 d M N P).hom =
      (gamma1JStep6 d M N P).hom ≫ (gamma1JStep7 d M N P).hom ≫ (gamma1JStep8 d M N P).hom ≫ (gamma1JStep9 d M N P).hom ≫ (gamma1JStep10 d M N P).hom ≫ (gamma1JStep11 d M N P).hom ≫ (gamma1JStep12 d M N P).hom ≫ (gamma1JStep13 d M N P).hom := by
  exact g1eAXiCore1_of d M N P (jumpsUnderSource_eq_srcAcross A d.dual A d.dual d.coev d.evDual)

end

end TwoDualizableData

end Cattrace
