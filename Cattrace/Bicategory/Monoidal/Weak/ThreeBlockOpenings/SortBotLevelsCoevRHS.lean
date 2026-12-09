import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevSlotBox
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevExtractEq
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConv

/-!
# The right side of G1 through `pext` at the moved prefix (G1, step (C))

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `coevPGen ⊙ coevSGen ⊙ boxNGen ⊙ Conv` equals `sLevelGen ▷ Ψ`
(the `S`-level cell on the prefix, with the suffix `Ψ = (L•_P ⊗ U) ⊙ ((C'_P ⊗ U_P) ⊗ U) ⊙ closing of P ⊙ tail` behind), then `pext Φ' C'_P`
at the moved prefix `Φ' = sPrefixGen'` (with the closing of `P` and the tail behind), then `slotOutGen` and `Conv`. Proof: `coevPGen` is
`C'_R ◁ boxSplitGen⁻¹ ; coevExtract C'_R C'_P F ; L•_I ◁ (C'_P ⊗ C'_R) ◁ mergeSlotGen⁻¹` (`coevPGen_hom_eq`), `coevExtract` is `pext` at the
composite prefix plus bookkeeping (`coevExtract_eq_pext`), `coevSGen ⊙ boxNGen` is `slotMergeGen ; U ⊗ sLevelGen ; slotOutGen`
(`coevSGen_boxNGen_eq_lift`); `blockUnitMerge C'_P C'_R` passes `mergeSlotGen⁻¹` (`whisker_exchange`) and cancels, the merges in the slot
compose to `U ⊗ (C'_R ◁ boxSplitGen)` (`slot_boxSplit_eq`), and `pext` is natural in the prefix (`pext_natural`) at
`θ = C'_R ◁ boxSplitGen ; sLevelGen`, whose first factor cancels `boxSplitGen⁻¹`.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `⊗.map₂ (𝟙, −)` of a composite in the slot `U_Z ⊗ (−)`: the pseudofunctor law of `tensorLeft Z`, as a rewrite rule. -/
theorem tensorLeft_map₂_id_comp (Z : B) {X Y : B} {f g h : X ⟶ Y} (a : f ⟶ g) (b : g ⟶ h) :
    (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ (a ≫ b) : (𝟙 Z ×ₘ f) ⟶ (𝟙 Z ×ₘ h))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ a : (𝟙 Z ×ₘ f) ⟶ (𝟙 Z ×ₘ g))) ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ b : (𝟙 Z ×ₘ g) ⟶ (𝟙 Z ×ₘ h))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

section RHS

variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- The closing of `P` and the tail, after `a•_{P⊗P',P,R'}`: `pCloseTailGen` without its first factor. -/
abbrev pClosingTailGen : ((P ⊗ P') ⊗ P) ⊗ R' ⟶ V :=
  (assoc P P' P ⊗ₘ 𝟙 R') ≫ ((𝟙 P ⊗ₘ eP) ⊗ₘ 𝟙 R') ≫ (runit P ⊗ₘ 𝟙 R') ≫ tail

/-- **(C) The right side of G1 through `pext` at the moved prefix.** -/
theorem nestedCoevRHS_eq :
    coevPGen cR cS cP eS eP M N tail ≪≫ coevSGen cR cS cP eS eP M N tail ≪≫ boxNGen cR cS cP eS eP M N tail ≪≫
        nestedCoevConv cR cS cP eS eP M N tail =
      Iso.refl _ ≪⊗≫ whiskerRightIso (sLevelGen cR cS eS M N) (pSuffixGen cP eP tail) ≪⊗≫
        whiskerRightIso (pext (sPrefixGen' cR cS eS M N) cP) (pClosingTailGen eP tail) ≪⊗≫
        slotOutGen cR cS cP eS eP M N tail ≪⊗≫ nestedCoevConv cR cS cP eS eP M N tail := by
  ext
  have hB2 := congrArg Iso.hom (coevSGen_boxNGen_eq_lift cR cS cP eS eP M N tail)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at hB2
  simp only [Iso.trans_hom, bicategoricalIsoComp, Iso.refl_hom, whiskerRightIso_hom, Category.id_comp]
  rw [reassoc_of% hB2, coevPGen_hom_eq, coevExtract_eq_pext]
  simp only [slotMergeGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.id_comp, Category.comp_id, Category.assoc]
  have e₁ : cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ≫ cR ◁ ((boxSplitGen cS eS M N).hom ▷ pSuffixGen cP eP tail) =
      𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        (pext (cR ≫ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (P ⊗ P') cR ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')).inv ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁
          (((blockUnitMerge cP cR).hom ▷ ((𝟙 (P ⊗ P') ⊗ₘ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) ≫ pCloseTailGen eP tail) ≫
              (cP ⊗ₘ cR) ◁ ((mergeSlotGen cS eS M N).inv ▷ pCloseTailGen eP tail)) ≫
            (blockUnitMerge cP cR).inv ▷
              (((𝟙 (P ⊗ P') ⊗ₘ (M ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (lunitInv S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((cS ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R')) ≫
                (𝟙 (P ⊗ P') ⊗ₘ (assoc S S' S ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ ((𝟙 S ⊗ₘ eS) ⊗ₘ 𝟙 R')) ≫ (𝟙 (P ⊗ P') ⊗ₘ (runit S ⊗ₘ 𝟙 R')) ≫
                (𝟙 (P ⊗ P') ⊗ₘ (N ⊗ₘ 𝟙 R'))) ≫ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((splitLeftGen cR cS eS M N (P ⊗ P')).inv ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (sLevelGen cR cS eS M N).hom) ▷ pCloseTailGen eP tail)) ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        bicategory
    -- `blockUnitMerge C'_P C'_R` past `mergeSlotGen⁻¹` and cancelled
    _ = 𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        (pext (cR ≫ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorLeftComp (P ⊗ P') cR ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')).inv ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁
          (((cP ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (P ⊗ P') ⊗ₘ cR)) ◁ ((mergeSlotGen cS eS M N).inv ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁ ((splitLeftGen cR cS eS M N (P ⊗ P')).inv ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (sLevelGen cR cS eS M N).hom) ▷ pCloseTailGen eP tail)) ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        rw [← whisker_exchange (blockUnitMerge cP cR).hom]
        simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
    -- the merges in the slot composed
    _ = 𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        (pext (cR ≫ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          (((tensorLeftComp (P ⊗ P') cR ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')).inv ≫
            (𝟙 (P ⊗ P') ⊗ₘ cR) ◁ (mergeSlotGen cS eS M N).inv ≫ (splitLeftGen cR cS eS M N (P ⊗ P')).inv) ▷ pCloseTailGen eP tail)) ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (sLevelGen cR cS eS M N).hom) ▷ pCloseTailGen eP tail)) ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        (pext (cR ≫ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
          (((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (cR ◁ (boxSplitGen cS eS M N).hom)) ≫
            (tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (sLevelGen cR cS eS M N).hom)) ▷ pCloseTailGen eP tail)) ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        rw [slot_boxSplit_eq]
        bicategory
    -- `pext` natural at `θ = C'_R ◁ boxSplitGen ; sLevelGen`
    _ = 𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        ((pext (cR ≫ ((M ≫ (triangleOneCell cS eS ≫ N)) ⊗ₘ 𝟙 R')) cP).hom ≫
          lunitInv (unitObj B) ◁ ((cP ⊗ₘ 𝟙 (unitObj B)) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (P ⊗ P')) ×ₘ (cR ◁ (boxSplitGen cS eS M N).hom ≫ (sLevelGen cR cS eS M N).hom)) ▷
              assocInv (P ⊗ P') P R'))) ▷ pClosingTailGen eP tail ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        rw [tensorLeft_map₂_id_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ⊗≫
        ((cR ◁ (boxSplitGen cS eS M N).hom ≫ (sLevelGen cR cS eS M N).hom) ▷ ((lunitInv P ⊗ₘ 𝟙 R') ≫ ((cP ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 R')) ≫
          (pext (sPrefixGen' cR cS eS M N) cP).hom) ▷ pClosingTailGen eP tail ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        rw [pext_natural]
    _ = 𝟙 _ ⊗≫ (cR ◁ ((boxSplitGen cS eS M N).inv ▷ pSuffixGen cP eP tail) ≫ cR ◁ ((boxSplitGen cS eS M N).hom ▷ pSuffixGen cP eP tail)) ⊗≫
        (sLevelGen cR cS eS M N).hom ▷ pSuffixGen cP eP tail ⊗≫ (pext (sPrefixGen' cR cS eS M N) cP).hom ▷ pClosingTailGen eP tail ⊗≫
        (slotOutGen cR cS cP eS eP M N tail).hom ⊗≫ (nestedCoevConv cR cS cP eS eP M N tail).hom := by
        bicategory
    _ = _ := by rw [e₁]; bicategory

end RHS

end Cattrace.MonoidalBicategory
