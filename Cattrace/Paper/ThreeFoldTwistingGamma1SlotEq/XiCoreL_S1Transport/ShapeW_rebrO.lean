import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_rebr_iface

/-! # `XiCoreL_S1Transport.ShapeW_rebrO`: the W shape, piece A — the brick's bookkeeping cells are `rebr`s, rest `T : Obj B`

The three lemmas of `ShapeW_rebr_iface` (G1, a5b5e03) with the station's rest an arbitrary word `T : Obj B` in place of the single
atom `Obj.atom T`, as the statement `xcLS1_t_W_sq` has it (`T.eval` for the 0-cell). The `rebr`s of the two modules are cells
between different words (`Obj.atom T.eval` against `T`), so neither follows from the other without `rebr_subst` (not in piece A's
footprint); the proofs are those of the interface module verbatim, `T.eval` for `T` and `T` for `Obj.atom T`. Footprint: standard
axioms plus the bookkeeping node. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section RebrO
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B)

/-- The block letters `a•(Z₁,Z₂,X T.eval) ⬝ a•((Z₁ Z₂),X,T.eval) ⬝ b((Z₁ Z₂),X) ▷ T.eval ⬝ a(X,(Z₁ Z₂),T.eval)` as a word, for a stacking `X`. -/
abbrev xcLS1_tw_mWordO (X : Obj B) :
    Word ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor (X.tensor T)))
      (X.tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) :=
  Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (X.tensor T))
      (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) X T))
    (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) X) T))
    (Word.assoc X ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)


omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_BK₄_brO :
    (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)))
      (xcLS1_tw_mWordO Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)))).braids =
    (Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
      (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]



/-- **The bookkeeping block is a `rebr`** (with the unit constraint of its far strand). -/
theorem xcLS1_tw_BK₄_rebrO :
    xcLS1_tw_BK₄ Z₁ Z₂ T.eval W ≪≫
      whiskerLeftIso (xcLS1_tw_mL Z₁ Z₂ T.eval (y₁ ⊗ (y₂ ⊗ W)))
        (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T.eval)))) =
    rebr (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)))
        (xcLS1_tw_mWordO Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))))
      (Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
        (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))
      (xcLS1_tw_BK₄_brO y₁ y₂ Z₁ Z₂ W T) := by
  -- the bookkeeping block is the pasting of the four squares (by definition of `Word.transport`)
  show compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T.eval))) (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T.eval))) (assocNat (assocInv y₁ y₂ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T.eval)) ≪≫ _ = _
  -- the three inner squares at `𝟙 (Z₁ ⊗ Z₂)`, conjugated by the unit constraint `φ = mapId (Z₁, Z₂)`
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝟙 Z₁ ⊗ₘ 𝟙 Z₂ ≅ 𝟙 (Z₁ ⊗ Z₂), φ = (tensorFun B).mapId (Z₁, Z₂) := ⟨_, rfl⟩
  have hB : assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T.eval) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)))) (assocInv (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) T.eval) ≪≫ assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T.eval) ≪≫ (whiskerLeftIso (assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T.eval) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W)))) (Iso.refl (𝟙 T.eval))))).symm := by
    have h := assocInvNat_conj₁ φ (assocInv y₁ y₂ W) (𝟙 T.eval)
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hC : whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T.eval) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W)))) (Iso.refl (𝟙 T.eval)))) (braid (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) ⊗ₘ 𝟙 T.eval) ≪≫ whiskerNatRight (braidNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W)) (𝟙 T.eval) ≪≫ (whiskerLeftIso (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T.eval) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) φ)) (Iso.refl (𝟙 T.eval))))).symm := by
    have h := congrArg (fun n => whiskerNatRight n (𝟙 T.eval)) (braidNat_conj₁ φ (assocInv y₁ y₂ W))
    simp only [whiskerNatRight_whiskerRightIso', whiskerNatRight_whiskerLeftIso] at h
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hD : assocNat (assocInv y₁ y₂ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T.eval) = whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) φ)) (Iso.refl (𝟙 T.eval)))) (assoc ((y₁ ⊗ y₂) ⊗ W) (Z₁ ⊗ Z₂) T.eval) ≪≫ assocNat (assocInv y₁ y₂ W) (𝟙 (Z₁ ⊗ Z₂)) (𝟙 T.eval) ≪≫ (whiskerLeftIso (assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T.eval) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 T.eval))))))).symm := by
    have h := assocNat_conj₂ (assocInv y₁ y₂ W) φ (𝟙 T.eval)
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  -- the unit cells at the three inner junctions cancel
  have h₁ : compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T.eval)) =
      compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval))))) (assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T.eval)) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T.eval) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W)))) (Iso.refl (𝟙 T.eval)))).symm := by
    rw [hB, ← compNat_conj_middle, xcLS1_tw_rb_whiskerLeftIso_symm, compNat_conj_last]
  have h₂ : compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T.eval))) (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T.eval)) =
      compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval))))) (assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T.eval))) (whiskerNatRight (braidNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W)) (𝟙 T.eval)) ≪≫
        whiskerLeftIso ((assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T.eval) ≫ (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T.eval)) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) φ)) (Iso.refl (𝟙 T.eval)))).symm := by
    rw [h₁, hC, compNat_conj_middle, ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, whiskerRightIso_refl',
      Iso.refl_trans, xcLS1_tw_rb_whiskerLeftIso_symm, compNat_conj_last]
  have h₃ : compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W) (𝟙 T.eval))) (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (assocInv y₁ y₂ W)) (𝟙 T.eval))) (assocNat (assocInv y₁ y₂ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T.eval)) =
      compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval) ≪≫ whiskerLeftIso (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval))))) (assocInvNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W) (𝟙 T.eval))) (whiskerNatRight (braidNat (𝟙 (Z₁ ⊗ Z₂)) (assocInv y₁ y₂ W)) (𝟙 T.eval))) (assocNat (assocInv y₁ y₂ W) (𝟙 (Z₁ ⊗ Z₂)) (𝟙 T.eval)) ≪≫
        whiskerLeftIso (((assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T.eval) ≫ (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T.eval)) ≫ assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T.eval) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 T.eval)))))).symm := by
    rw [h₂, hD, compNat_conj_middle, ← Iso.trans_assoc, ← whiskerRightIso_trans', Iso.symm_self_id, whiskerRightIso_refl',
      Iso.refl_trans, xcLS1_tw_rb_whiskerLeftIso_symm, compNat_conj_last]
  subst hφ
  -- the far strand: the unit constraint of `(U_Z₁ ⊗ U_Z₂) ⊗ U_T` merges into the cell's `tensorIsoR`
  have hκ : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (Z₁, Z₂)) (Iso.refl (𝟙 T.eval)))))).symm ≪≫ xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T.eval))) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W)) ((tensorFun B).mapId (Z₁ ⊗ Z₂, T.eval)))) := by
    unfold xcLS1_tw_ins xcLS1_tιTens
    rw [xcLS1_tw_rb_map₂Iso_refl_refl, Iso.refl_trans, map₂Iso_refl_prod_trans, ← Iso.trans_assoc, Iso.symm_self_id,
      Iso.refl_trans]
  rw [h₃, Iso.trans_assoc, ← whiskerLeftIso_trans', hκ, rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))) (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T)) (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)))
      (Cell.trans (Cell.compR (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))) (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T)))
      (Cell.trans (Cell.compR (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))) (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T)))
      (Cell.trans (Cell.compR (Cell.assocInvNatR (Obj.atom Z₁) (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T))
      (Cell.trans (Cell.compAssoc (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T))
      (Cell.trans (Cell.compL (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Cell.assocInvNatM ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W) T)) (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T) (Word.whiskerR (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W)) T))))))) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T))
      (Cell.trans (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T)) (Word.whiskerR (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W)) T) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T))
      (Cell.trans (Cell.compL (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T)) (Cell.trans (Cell.whiskerRComp (Word.whiskerL ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W)) (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T)
        (Cell.trans (Cell.whiskerR (Cell.braidNatR ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (xcLS1_tw_a₂Word y₁ y₂ W) rfl) T)
        (Cell.symm (Cell.whiskerRComp (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂))) T))))) (Cell.symm (Cell.compAssoc (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) T) (Word.whiskerR (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂))) T))))))) (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T))
      (Cell.trans (Cell.compAssoc (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) T)) (Word.whiskerR (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂))) T) (Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T))
      (Cell.trans (Cell.compL (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) T)) (Cell.assocNatL (xcLS1_tw_a₂Word y₁ y₂ W) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)) (Cell.symm (Cell.compAssoc (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)) (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T)) (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) T)) (Word.assoc ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))))))), ← compNat_conj_last]
  simp only [compNat, whiskerNatRight_id_eq', Cell.eval, Word.eval, Obj.eval, tensorIsoL, tensorIsoR, trIso, trWhisk]
  rfl

/-- **The pentagon square under the two strands is a `rebr`.** -/
theorem xcLS1_tw_pent_rebrO :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (pentRev y₁ y₂ W T.eval).symm) =
    rebr (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T))))
        (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T))))
      (Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))))
        (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
          (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T)
            (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)))))
      rfl := by
  rw [whiskerNatLeft_id_eq, whiskerNatLeft_id_eq]
  unfold tlComp₂₂
  have hin : tensorLeftComp Z₂ (assocInv y₁ y₂ (W ⊗ T.eval)) (assocInv (y₁ ⊗ y₂) W T.eval) ≪≫
      tlWhisk Z₂ (pentRev y₁ y₂ W T.eval).symm ≪≫
      (tensorLeftComp Z₂ (𝟙 y₁ ⊗ₘ assocInv y₂ W T.eval) (assocInv y₁ (y₂ ⊗ W) T.eval ≫ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval))).symm =
      rebr (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T))) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T))) (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)))) rfl := by
    erw [pentRev_eq_rebr (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W) T, rebr_symm,
      tensorLeftComp_eq_rebr (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T)) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T) rfl, tensorLeftComp_eq_rebr (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T)) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)) rfl, rebr_symm,
      ← tlIso_eq_tlWhisk, ← rebr_whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T)) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T)) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T)) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))) rfl rfl, rebr_trans, rebr_trans]
  rw [hin]
  erw [tensorLeftComp_eq_rebr (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T))) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T)) rfl, tensorLeftComp_eq_rebr (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))) rfl,
    rebr_symm, ← tlIso_eq_tlWhisk, ← rebr_whiskerL (Obj.atom Z₁) (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T))) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T))) (Word.comp (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)))) rfl rfl,
    rebr_trans, rebr_trans]

/-- **The B7 interface's `ψ` is its unit constraint followed by a `rebr`.** -/
theorem xcLS1_tw_ψ_rebrO :
    xcLS1_tw_B7_ψ Z₁ Z₂ W T.eval =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (assocInv y₁ y₂ W))
          (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T.eval))))) _ ≪≫
        rebr (Word.comp (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
            (Word.comp (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
              (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))
          (Word.comp (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
              (Word.whiskerL (Obj.atom y₁) (Word.comp (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
                (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))))
            (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T)))))
          rfl := by
  rw [rebr_eq_cell (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))
      (Cell.trans (Cell.compR (pentVar₁Cell (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))
      (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))
      (Cell.trans (Cell.compL (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Cell.compAssoc (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))) (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))) (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))))
      (Cell.trans (Cell.compL (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))) (Cell.symm (Cell.assocInvNatR (Obj.atom y₁) (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))) (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T))))))
      (Cell.compR (Cell.trans (Cell.compAssoc (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))) (Word.whiskerL (Obj.atom y₁) (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))
        (Cell.compL (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Cell.whiskerLComp (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)) (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T)))))))))))) rfl]
  unfold xcLS1_tw_B7_ψ slotKappaInv tensorIdLeft
  simp only [Cell.eval, pentVar₁Cell_eval, Word.eval, Obj.eval, tensorIsoL]
  rfl

end RebrO

end
end TwoDualizableData
end Cattrace
