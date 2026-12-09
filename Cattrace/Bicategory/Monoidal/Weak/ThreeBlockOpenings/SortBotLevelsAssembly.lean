import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsQhalf
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevEq
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsRenest
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsTail
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxQGen
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBottomCut
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxes

/-!
# Sorting the bottom opening — the assembly's glue (the proof of `kappaBot_omegaBot_eq_levels` lives in `ThreeBlockOpeningsSortBot`)

DAG node `lem_three_block_openings_sort_bot_levels` (G2 hand bc; PLAN.md §7.2 (iv)). The levels lemma `splitBottom⁻¹ ≪≫ kappaBot ≪≫ omegaBot =
coevLevel ≪≫ boxLevel ≪≫ evalLevelBot ≪≫ assemblyBot` follows from the three parts with their own nodes — lv's `nestedCoevLHS_eq` (G1, `SortBotLevelsCoevEq`),
hb's `bottom_eq_cut_qhalf` (H-B, `SortBotLevelsBottomCut`), rj's `boxes_identity` (H-C, `SortBotLevelsBoxes`) — and the landed glue: `splitBottom_symm_kappaBot`,
`head_flat_hom_extract`, `omegaBotOpen_hom` (inside `bottom_eq_cut_qhalf`), `tail_hom` (Tail), the rfl bridges `coevMoveP/S_eq_gen`, `boxMoveN_eq_gen` (Coev),
and here (this module) `evalCloseBot_eq_head` (the canonical `evalCloseBot` grouped as rj's `evalCloseBotHead`, then `omegaBotTail`, then `botAssembly⁻¹`) and `canonicalBot_hom`
(the canonical side flat, `botAssembly⁻¹ ≫ botAssembly` cancelled). No `sorry` of its own: `sorryAx` enters only through the three named parts.
Proof shape: `Iso.ext`; rewrite both sides flat; insert the coherence pair `c_W ≫ c_W⁻¹` so that the Boxes identity's hom form rewrites; `bicategory` for the glue.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Cancel

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e f₁ f₂ : B}

theorem whisker_cancel₄ (p₁ : a ⟶ b) (p₂ : b ⟶ c) (p₃ : c ⟶ d) (p₄ : d ⟶ e) {x y : e ⟶ f₁} (X : x ≅ y) (q : f₁ ⟶ f₂) :
    p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (X.inv ▷ q)))) ≫ p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (X.hom ▷ q)))) = 𝟙 _ := by
  simp [← whiskerLeft_comp, ← comp_whiskerRight]

end Cancel

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `evalCloseBot` = its head, then `omegaBotTail` under two factors, then `botAssembly⁻¹` (grouping; the landed text re-associated). -/
theorem evalCloseBot_eq_head :
    evalCloseBot dR dS dP =
      evalCloseBotHead dR dS dP ≪⊗≫
        whiskerLeftIso (assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))
          (whiskerLeftIso (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) (omegaBotTail dR dS dP)) ≪⊗≫
        whiskerRightIso (botAssembly R dR.dual P dP.dual S dS.dual).symm
          ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≪⊗≫
        Iso.refl _ := by
  ext
  simp only [evalCloseBot, evalCloseBotHead, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, Category.comp_id, Category.assoc]
  bicategory

set_option maxHeartbeats 3200000 in
/-- The canonical side, flat: `coevMoveP, coevMoveS, boxMoveN, boxMoveQ`, `evalCloseBotHead` under the prefix, `omegaBotTail` under six factors,
`cyclicShiftThreeFirstIso` under four — `botAssembly⁻¹ ≪≫ botAssembly` cancelled (`whisker_cancel₄`). -/
theorem canonicalBot_hom :
    (coevLevel dR dS dP M N Q ≪≫ boxLevel dR dS dP M N Q ≪≫ evalLevelBot dR dS dP M N Q ≪≫ assemblyBot dR dS dP M N Q).hom =
      (dR.coevMoveP dS dP M N Q).hom ≫ (dR.coevMoveS dS dP M N Q).hom ≫ (dR.boxMoveN dS dP M N Q).hom ≫ (dR.boxMoveQ dS dP M N Q).hom ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((evalCloseBotHead dR dS dP).hom)))) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))))) := by
  simp only [coevLevel, boxLevel, evalLevelBot, assemblyBot, evalCloseBot_eq_head, Iso.trans_hom, bicategoricalIsoComp, bicategoricalComp,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.comp_id, Category.assoc]
  calc _ = (dR.coevMoveP dS dP M N Q).hom ≫ (dR.coevMoveS dS dP M N Q).hom ≫ (dR.boxMoveN dS dP M N Q).hom ≫ (dR.boxMoveQ dS dP M N Q).hom ≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((evalCloseBotHead dR dS dP).hom)))) ⊗≫ (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫ assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ◁ ((assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁ (omegaBotTail dR dS dP).hom) ⊗≫
        (lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((botAssembly R dR.dual P dP.dual S dS.dual).inv ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))))) ≫ lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((botAssembly R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B))))))) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁ (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((cyclicShiftThreeFirstIso R dR.dual P dP.dual S dS.dual).hom ▷ ((dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)))))) := by
        bicategory
    _ = _ := by
        rw [whisker_cancel₄]
        bicategory

end Cattrace.ShadowDatum
