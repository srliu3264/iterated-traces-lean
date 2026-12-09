import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Decompose
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# `lem_left_composite_core_reduction`, part (R3): the hand tail is natural in the slot

`lcrTail Λ` as a natural iso of functors of the slot (the Nat layer of `SlotGenericCells`): the (α) blocks as constant
natural isos, the four cells at the slot as `constNatIso` (the prefix `R• ≅ L• ⊙ b_{I,−}`, which does not see the slot),
`lcrBraidNat` (`b_{(C_1,Z)}`, `braidNat_natural`), `lcrUnitBlockMergeNat` (the tensorator `(k7)⁻¹`, `unitBlockMerge_natural_right`),
`lcrLunitInvNat` (`L•_{(Z)}`, the 2-cell naturality of `L•`), the re-bracketings as `assocNatIso`; `lcrTail_eq_nat_app`
identifies the components with `lcrTail`, and `lcrTail_natural` is the node's (R3): for `π : Z ⟶ Z'`,
`Λ ◁ (R• ◁ ((π ⊗ 1) ▷ W⁰)) ; Ψ⁰_{Λ,Z'} = Ψ⁰_{Λ,Z} ; Λ ◁ (π ▷ Pi')`, used at `Λ = W₊`, `π = P_C`. PLAN.md §2.1, §3.1, §7.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section NatCells
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `unitBlockMerge K Z`, natural in the slot `Z`: `(U_W ⊗ Z) ⊙ (K ⊗ U_b) ≅ K ⊗ Z` (`unitBlockMerge_natural_right`). -/
def lcrUnitBlockMergeNat {W W' : B} (K : W ⟶ W') (a b : B) :
    compPairF (tensorLF (𝟙 W) a b) (constF a b (K ⊗ₘ 𝟙 b)) ≅ tensorLF K a b :=
  NatIso.ofComponents (fun Z => unitBlockMerge K Z) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, tensorLF_obj, tensorLF_map, whiskerLeft_id,
      Category.comp_id]
    exact unitBlockMerge_natural_right K π)

/-- `L•_{(Z)}`, natural in the slot: `Z ⊙ L•_b ≅ L•_a ⊙ (U_I ⊗ Z)` (the 2-cell naturality of the pseudonatural `L•`). -/
def lcrLunitInvNat (a b : B) :
    compPairF (𝟭 (a ⟶ b)) (constF a b (lunitInv b)) ≅
      compPairF (constF a b (lunitInv a)) (tensorLF (𝟙 (unitObj B)) a b) :=
  NatIso.ofComponents (fun Z => lunitInvNatIso Z) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, tensorLF_obj, tensorLF_map, Functor.id_obj,
      Functor.id_map, whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp]
    exact (lunitEquiv B).inv.naturality_naturality π)

end NatCells

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section BraidNat
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- `b_{(K,Z)}`, natural in the slot `Z` (the braiding cell at a fixed `K` with the slot in the second factor):
`(K ⊗ Z) ⊙ b_{W',b} ≅ b_{W,a} ⊙ (Z ⊗ K)` (`braidNat_natural`). -/
def lcrBraidNat {W W' : B} (K : W ⟶ W') (a b : B) :
    compPairF (tensorLF K a b) (constF a b (braid W' b)) ≅ compPairF (constF a b (braid W a)) (tensorRF K a b) :=
  NatIso.ofComponents (fun Z => braidNat K Z) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, tensorLF_obj, tensorLF_map, tensorRF_obj,
      tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact braidNat_natural (𝟙 K) π)

end BraidNat

end Cattrace.BraidedMonoidalBicategory

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N : A ⟶ A)

section Nat
variable {X' : B} (Λ : unitObj B ⟶ X')

/-- The frame `𝔚(Z) = Λ ⊙ R•_{X'} ⊙ (Z ⊗ C_1) ⊙ W⁰` as a functor of the slot `Z : X' ⟶ A ⊗ A*`. -/
abbrev lcrFrameWF : (X' ⟶ A ⊗ (lowerDatum d).dual) ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairF (constF X' (A ⊗ (lowerDatum d).dual) (runitInv X'))
      (compPairF (tensorRF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrW0 d M N))))

/-- The frame `𝔙(Z) = Λ ⊙ Z ⊙ Pi'` as a functor of the slot. -/
abbrev lcrFrameVF : (X' ⟶ A ⊗ (lowerDatum d).dual) ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairF (𝟭 (X' ⟶ A ⊗ (lowerDatum d).dual)) (constF X' (A ⊗ (lowerDatum d).dual) (lcrPi d M N)))

/-- **The hand tail as a natural iso of the slot**: `lcrTail Λ` block by block (`lcrTail_eq_nat_app`), the (α) blocks
as constant natural isos, the four cells at the slot as `constNatIso` (the prefix `R• ≅ L• ⊙ b`), `lcrBraidNat`,
`lcrUnitBlockMergeNat`, `lcrLunitInvNat`, the re-bracketings as `assocNatIso`. -/
noncomputable def lcrTailNat : lcrFrameWF d M N Λ ≅ lcrFrameVF d M N Λ :=
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (runitInv X'))
      (compPairNatIsoRight (tensorRF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constNatIso (lcrKappaTail d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoLeft (constNatIso (runitInv_iso_lunitInv_braidUnit X'))
      (compPairF (tensorRF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrNeck d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoLeft (constSplitNatIso (Iso.refl (lunitInv X' ≫ braid (unitObj B) X')))
      (compPairF (tensorRF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrNeck d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (assocNatIso (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (constF X' (A ⊗ (lowerDatum d).dual) (braid (unitObj B) X'))
      (compPairF (tensorRF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrNeck d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (assocNatIso (constF X' (A ⊗ (lowerDatum d).dual) (braid (unitObj B) X'))
        (tensorRF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrNeck d M N))).symm) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (compPairNatIsoLeft (lcrBraidNat (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual)).symm
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrNeck d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (assocNatIso (tensorLF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual)))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrNeck d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (compPairNatIsoRight (tensorLF (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual))
        (constMergeNatIso (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (compPairNatIsoLeft (lcrUnitBlockMergeNat (lowerDatum d).coev X' (A ⊗ (lowerDatum d).dual)).symm
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrW0 d N M)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (assocNatIso (tensorLF (𝟙 (unitObj B)) X' (A ⊗ (lowerDatum d).dual))
        (constF X' (A ⊗ (lowerDatum d).dual) ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)))
        (constF X' (A ⊗ (lowerDatum d).dual) (lcrW0 d N M)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (compPairNatIsoRight (tensorLF (𝟙 (unitObj B)) X' (A ⊗ (lowerDatum d).dual))
        (constMergeNatIso (lcrTailC1 d M N)))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (assocNatIso (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv X'))
      (tensorLF (𝟙 (unitObj B)) X' (A ⊗ (lowerDatum d).dual))
      (constF X' (A ⊗ (lowerDatum d).dual) (lcrRestC d M N))).symm ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoLeft (lcrLunitInvNat X' (A ⊗ (lowerDatum d).dual)).symm
      (constF X' (A ⊗ (lowerDatum d).dual) (lcrRestC d M N))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (assocNatIso (𝟭 (X' ⟶ A ⊗ (lowerDatum d).dual))
      (constF X' (A ⊗ (lowerDatum d).dual) (lunitInv (A ⊗ (lowerDatum d).dual)))
      (constF X' (A ⊗ (lowerDatum d).dual) (lcrRestC d M N))) ≪≫
  compPairNatIsoRight (constF X' (A ⊗ (lowerDatum d).dual) Λ)
    (compPairNatIsoRight (𝟭 (X' ⟶ A ⊗ (lowerDatum d).dual)) (constMergeNatIso (lcrTailC2 d M N)))

/-- `lcrTail Λ Z` is the component at `Z` of `lcrTailNat Λ`. -/
theorem lcrTail_eq_nat_app (Z : X' ⟶ A ⊗ (lowerDatum d).dual) :
    lcrTail d M N Λ Z = (lcrTailNat d M N Λ).hom.app Z := by
  simp only [lcrTailNat, lcrTail, Iso.trans_hom, NatTrans.comp_app, compPairNatIsoRight, compPairNatIsoLeft,
    assocNatIso, constNatIso, constMergeNatIso, constSplitNatIso, lcrBraidNat, lcrUnitBlockMergeNat, lcrLunitInvNat,
    Iso.app_hom, Iso.app_inv, Iso.symm_hom, Iso.symm_inv, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv,
    compPairF_obj, constF_obj, tensorRF_obj, tensorLF_obj, Functor.id_obj, id_whiskerRight, whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  generalize (lcrKappaTail d M N).hom = kA
  generalize (runitInv_iso_lunitInv_braidUnit X').hom = kU
  generalize (braidNat (lowerDatum d).coev Z).inv = kB
  generalize (lcrSigmaTail d M N).hom = kS
  generalize (lcrKappaTail d N M).inv = kA'
  generalize (unitBlockMerge (lowerDatum d).coev Z).inv = kM
  generalize (lcrTailC1 d M N).hom = kC1
  generalize (lunitInvNatIso Z).inv = kL
  generalize (lcrTailC2 d M N).hom = kC2
  bicategory

/-- **(R3) The hand tail is natural in the slot**: for `π : Z ⟶ Z'`,
`Λ ◁ (R• ◁ ((π ⊗ 1) ▷ W⁰)) ; Ψ⁰_{Λ,Z'} = Ψ⁰_{Λ,Z} ; Λ ◁ (π ▷ Pi')`. -/
theorem lcrTail_natural {Z Z' : X' ⟶ A ⊗ (lowerDatum d).dual} (π : Z ⟶ Z') :
    Λ ◁ (runitInv X' ◁ ((tensorFun B).map₂ (π ×ₘ 𝟙 (lowerDatum d).coev) ▷ lcrW0 d M N)) ≫ lcrTail d M N Λ Z' =
      lcrTail d M N Λ Z ≫ Λ ◁ (π ▷ lcrPi d M N) := by
  have h := (lcrTailNat d M N Λ).hom.naturality π
  simp only [lcrFrameWF, lcrFrameVF, compPairF_obj, compPairF_map, constF_obj, constF_map, tensorRF_obj, tensorRF_map,
    Functor.id_obj, Functor.id_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  rw [lcrTail_eq_nat_app, lcrTail_eq_nat_app]
  exact h

end Nat

end TwoDualizableData
end Cattrace
