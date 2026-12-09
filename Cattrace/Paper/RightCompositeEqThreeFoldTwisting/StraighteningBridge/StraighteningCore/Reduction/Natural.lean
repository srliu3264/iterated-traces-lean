import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Natural
import Cattrace.Bicategory.Monoidal.SlotGenericCells

/-!
# `lem_right_composite_core_reduction`, part (R3'): the hand tail is natural in the slot

The Nat layer of the right tail: the frames `𝔚⁰'(Z) = W⁰' ⊙ ((U_X ⊗ C*_2) ⊙ R_X) ⊙ Z ⊙ Λ'` and `𝔙'(Z) = E*_8 ⊙ b' ⊙ X_{P ⊙ T' ⊙ N} ⊙ Z ⊙ Λ'`
as functors of the slot `Z : X ⟶ Y'` (`rcrFrameWF`, `rcrFrameVF`, built from `constF`, `compPairF`, `tensorRF`, `tensorLF`, `𝟭`), and
`rcrTail Z Λ'` block by block as a natural iso `rcrTailNat : 𝔚⁰' ≅ 𝔙'` (the (α) blocks as constant natural isos, the five cells at
the slot as `runitNatNat`, `rcrUnitBlockMergeNatL` (`unitBlockMerge Z C*_2`, `unitBlockMerge_natural_left`), `lcrBraidNat`
(`b_{(C*_2, Z)}`), `rcrBlockUnitMergeNatR` (`blockUnitMerge C*_2 Z`, `blockUnitMerge_natural_right`), `rcrLunitNatNat` (`L_{(Z)}`), the
re-bracketings as `assocNatIso`); `rcrTail_eq_nat_app` identifies the components with `rcrTail`, and `rcrTail_natural` is the node's
(R3'): for `π : Z ⟶ Z'`, `W⁰' ◁ (((U_X ⊗ C*_2) ⊙ R_X) ◁ (π ▷ Λ')) ; Ψ'⁰_{Z'} = Ψ'⁰_{Z} ; E*_8 ◁ (b' ◁ (X ◁ (π ▷ Λ')))`, used at `π = P_C`
(`coevCounit`), `Λ' = Pi'`. The mirror of `Reduction.Natural` on the left. PLAN.md §4, §7.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section NatCellsR
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `unitBlockMerge Z K`, natural in the slot `Z` (the slot in the FIRST factor): `(U_a ⊗ K) ⊙ (Z ⊗ U_{W'}) ≅ Z ⊗ K`
(`unitBlockMerge_natural_left`). -/
def rcrUnitBlockMergeNatL {W W' : B} (K : W ⟶ W') (a b : B) :
    compPairF (constF a b (𝟙 a ⊗ₘ K)) (tensorRF (𝟙 W') a b) ≅ tensorRF K a b :=
  NatIso.ofComponents (fun Z => unitBlockMerge Z K) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, id_whiskerRight,
      Category.id_comp]
    exact unitBlockMerge_natural_left π K)

/-- `blockUnitMerge K Z`, natural in the slot `Z` (the slot in the SECOND factor): `(K ⊗ U_a) ⊙ (U_{W'} ⊗ Z) ≅ K ⊗ Z`
(`blockUnitMerge_natural_right`). -/
def rcrBlockUnitMergeNatR {W W' : B} (K : W ⟶ W') (a b : B) :
    compPairF (constF a b (K ⊗ₘ 𝟙 a)) (tensorLF (𝟙 W') a b) ≅ tensorLF K a b :=
  NatIso.ofComponents (fun Z => blockUnitMerge K Z) (by
    intro Z Z' π
    simp only [compPairF_obj, constF_obj, id_whiskerRight,
      Category.id_comp]
    exact blockUnitMerge_natural_right K π)

/-- The pseudonaturality cell of `L` at the slot, natural in it: `(U_I ⊗ Z) ⊙ L_b ≅ L_a ⊙ Z` (`lunitNat_natural`). -/
def rcrLunitNatNat (a b : B) :
    compPairF (tensorLF (𝟙 (unitObj B)) a b) (constF a b (lunit b)) ≅ compPairF (constF a b (lunit a)) (𝟭 (a ⟶ b)) :=
  NatIso.ofComponents (fun Z => lunitNat Z) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.id_obj, Functor.id_map, tensorLF_obj,
      tensorLF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] using DualPair.lunitNat_natural π)

end NatCellsR

end Cattrace.MonoidalBicategory

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (N P : A ⟶ A)

section Nat
variable {Y' : B} (Λ' : Y' ⟶ unitObj B)

local notation "cF" u => constF (A ⊗ d.upperShadowDatum.dual) Y' u
local notation "Xd" => A ⊗ d.upperShadowDatum.dual
local notation "Ed" => d.upperShadowDatum.ev
local notation "Pre0" => ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P
local notation "Pre1" => ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum P N
local notation "idF" => 𝟭 (A ⊗ d.upperShadowDatum.dual ⟶ Y')

/-- The frame `𝔚⁰'(Z) = W⁰' ⊙ ((U_X ⊗ C*_2) ⊙ R_X) ⊙ Z ⊙ Λ'` as a functor of the slot `Z : X ⟶ Y'`. -/
abbrev rcrFrameWF : (A ⊗ d.upperShadowDatum.dual ⟶ Y') ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (cF Pre0) (compPairF (cF ((𝟙 Xd ⊗ₘ Ed) ≫ runit Xd)) (compPairF idF (cF Λ')))

/-- The frame `𝔙'(Z) = E*_8 ⊙ b' ⊙ X_{P ⊙ T' ⊙ N} ⊙ Z ⊙ Λ'` as a functor of the slot. -/
abbrev rcrFrameVF : (A ⊗ d.upperShadowDatum.dual ⟶ Y') ⥤ (unitObj B ⟶ unitObj B) :=
  compPairF (cF d.upperShadowDatum.coev) (compPairF (cF braid d.upperShadowDatum.dual A)
    (compPairF (cF ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual)) (compPairF idF (cF Λ'))))

/-- **The right hand tail as a natural iso of the slot**: `rcrTail − Λ'` block by block (`rcrTail_eq_nat_app`): the frame conversion
`R_{(Z)}⁻¹` (`runitNatNat`), `unitBlockMerge Z C*_2` (`rcrUnitBlockMergeNatL`), phase A' on the prefix (`constSplitNatIso`),
`b_{(C*_2,Z)}⁻¹` (`lcrBraidNat`), the braiding–unit law `u_{Y'}` (`constMergeNatIso`), `(k19°)⁻¹` (`rcrBlockUnitMergeNatR`), `L_{(Z)}`
(`rcrLunitNatNat`), `(k17°)⁻¹ … (k1°)⁻¹` and `β` on the prefix (`constTripleNatIso`), the re-bracketings as `assocNatIso`. -/
noncomputable def rcrTailNat : rcrFrameWF d N P Λ' ≅ rcrFrameVF d N P Λ' :=
  -- 0a. the constant `(U_X ⊗ C*_2) ⊙ R_X` split and re-bracketed to `(R_X ⊙ Z) ⊙ Λ'`
  compPairNatIsoRight (cF Pre0) (compPairNatIsoLeft (constSplitNatIso (Iso.refl ((𝟙 Xd ⊗ₘ Ed) ≫ runit Xd)))
    (compPairF idF (cF Λ'))) ≪≫
  compPairNatIsoRight (cF Pre0) (assocNatIso (cF (𝟙 Xd ⊗ₘ Ed)) (cF runit Xd) (compPairF idF (cF Λ'))) ≪≫
  compPairNatIsoRight (cF Pre0) (compPairNatIsoRight (cF (𝟙 Xd ⊗ₘ Ed)) (assocNatIso (cF runit Xd) idF (cF Λ')).symm) ≪≫
  -- 0a. `R_{(Z)}⁻¹`
  compPairNatIsoRight (cF Pre0) (compPairNatIsoRight (cF (𝟙 Xd ⊗ₘ Ed))
    (compPairNatIsoLeft (runitNatNat Xd Y').symm (cF Λ'))) ≪≫
  -- 0b. re-bracket and `unitBlockMerge Z C*_2`
  compPairNatIsoRight (cF Pre0) (compPairNatIsoRight (cF (𝟙 Xd ⊗ₘ Ed))
    (assocNatIso (tensorRF (𝟙 (unitObj B)) Xd Y') (cF runit Y') (cF Λ'))) ≪≫
  compPairNatIsoRight (cF Pre0) (assocNatIso (cF (𝟙 Xd ⊗ₘ Ed)) (tensorRF (𝟙 (unitObj B)) Xd Y')
    (compPairF (cF runit Y') (cF Λ'))).symm ≪≫
  compPairNatIsoRight (cF Pre0) (compPairNatIsoLeft (rcrUnitBlockMergeNatL Ed Xd Y') (compPairF (cF runit Y') (cF Λ'))) ≪≫
  -- 1. phase A' on the prefix
  compPairNatIsoLeft (constSplitNatIso (ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P))
    (compPairF (tensorRF Ed Xd Y') (compPairF (cF runit Y') (cF Λ'))) ≪≫
  assocNatIso (cF Pre1) (cF braid Xd Xd) (compPairF (tensorRF Ed Xd Y') (compPairF (cF runit Y') (cF Λ'))) ≪≫
  -- 2. `b_{(C*_2,Z)}⁻¹`
  compPairNatIsoRight (cF Pre1) (assocNatIso (cF braid Xd Xd) (tensorRF Ed Xd Y') (compPairF (cF runit Y') (cF Λ'))).symm ≪≫
  compPairNatIsoRight (cF Pre1) (compPairNatIsoLeft (lcrBraidNat Ed Xd Y').symm (compPairF (cF runit Y') (cF Λ'))) ≪≫
  -- 3. the braiding–unit law `u_{Y'}`
  compPairNatIsoRight (cF Pre1) (assocNatIso (tensorLF Ed Xd Y') (cF braid (unitObj B) Y') (compPairF (cF runit Y') (cF Λ'))) ≪≫
  compPairNatIsoRight (cF Pre1) (compPairNatIsoRight (tensorLF Ed Xd Y')
    (assocNatIso (cF braid (unitObj B) Y') (cF runit Y') (cF Λ')).symm) ≪≫
  compPairNatIsoRight (cF Pre1) (compPairNatIsoRight (tensorLF Ed Xd Y')
    (compPairNatIsoLeft (constMergeNatIso (braidUnitUIso Y')) (cF Λ'))) ≪≫
  -- 4. `(k19°)⁻¹ = blockUnitMerge C*_2 Z`⁻¹
  compPairNatIsoRight (cF Pre1) (compPairNatIsoLeft (rcrBlockUnitMergeNatR Ed Xd Y').symm (compPairF (cF lunit Y') (cF Λ'))) ≪≫
  compPairNatIsoRight (cF Pre1) (assocNatIso (cF (Ed ⊗ₘ 𝟙 Xd)) (tensorLF (𝟙 (unitObj B)) Xd Y')
    (compPairF (cF lunit Y') (cF Λ'))) ≪≫
  -- 5. `L_{(Z)}`
  compPairNatIsoRight (cF Pre1) (compPairNatIsoRight (cF (Ed ⊗ₘ 𝟙 Xd))
    (assocNatIso (tensorLF (𝟙 (unitObj B)) Xd Y') (cF lunit Y') (cF Λ')).symm) ≪≫
  compPairNatIsoRight (cF Pre1) (compPairNatIsoRight (cF (Ed ⊗ₘ 𝟙 Xd))
    (compPairNatIsoLeft (rcrLunitNatNat Xd Y') (cF Λ'))) ≪≫
  compPairNatIsoRight (cF Pre1) (compPairNatIsoRight (cF (Ed ⊗ₘ 𝟙 Xd)) (assocNatIso (cF lunit Xd) idF (cF Λ'))) ≪≫
  -- 6. `(k17°)⁻¹ … (k1°)⁻¹` on the prefix
  compPairNatIsoRight (cF Pre1) (assocNatIso (cF (Ed ⊗ₘ 𝟙 Xd)) (cF lunit Xd) (compPairF idF (cF Λ'))).symm ≪≫
  (assocNatIso (cF Pre1) (compPairF (cF (Ed ⊗ₘ 𝟙 Xd)) (cF lunit Xd)) (compPairF idF (cF Λ'))).symm ≪≫
  compPairNatIsoLeft (constTripleNatIso (ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N).symm)
    (compPairF idF (cF Λ')) ≪≫
  -- 7. `β` on the prefix
  compPairNatIsoLeft (constTripleNatIso (ShadowDatum.rcrBetaPre d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))))
    (compPairF idF (cF Λ')) ≪≫
  assocNatIso (cF d.upperShadowDatum.coev) (compPairF (cF braid d.upperShadowDatum.dual A)
    (cF ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual))) (compPairF idF (cF Λ')) ≪≫
  compPairNatIsoRight (cF d.upperShadowDatum.coev) (assocNatIso (cF braid d.upperShadowDatum.dual A)
    (cF ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual)) (compPairF idF (cF Λ')))

/-- `rcrTail Z Λ'` is the component at `Z` of `rcrTailNat Λ'`. -/
theorem rcrTail_eq_nat_app (Z : A ⊗ d.upperShadowDatum.dual ⟶ Y') :
    rcrTail d N P Z Λ' = (rcrTailNat d N P Λ').hom.app Z := by
  simp only [rcrTailNat, rcrTail, Iso.trans_hom, NatTrans.comp_app, compPairNatIsoRight, compPairNatIsoLeft, assocNatIso,
    constMergeNatIso, constSplitNatIso, constTripleNatIso, lcrBraidNat, rcrUnitBlockMergeNatL,
    rcrBlockUnitMergeNatR, rcrLunitNatNat, runitNatNat, Iso.app_hom, Iso.symm_hom, 
    NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, whiskerLeftIso_hom, whiskerRightIso_hom, 
    Iso.refl_hom, compPairF_obj, constF_obj, Functor.id_obj,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, bicategoricalComp]
  generalize (runitNat Z).inv = c1
  generalize (unitBlockMerge Z d.upperShadowDatum.ev).hom = c2
  generalize (ShadowDatum.rcrSigmaPre d.upperShadowDatum d.upperShadowDatum N P).hom = c3
  generalize (braidNat d.upperShadowDatum.ev Z).inv = c4
  change braid (A ⊗ d.upperShadowDatum.dual) (A ⊗ d.upperShadowDatum.dual) ≫ (Z ⊗ₘ d.upperShadowDatum.ev) ⟶
    (d.upperShadowDatum.ev ⊗ₘ Z) ≫ braid (unitObj B) Y' at c4
  generalize (braidUnitUIso Y').hom = c5
  generalize (blockUnitMerge d.upperShadowDatum.ev Z).inv = c6
  generalize (lunitNat Z).hom = c7
  generalize (ShadowDatum.rcrKappaPre d.upperShadowDatum d.upperShadowDatum P N).inv = c8
  generalize (ShadowDatum.rcrBetaPre d.upperShadowDatum (P ≫ (d.upperShadowDatum.T ≫ N))).hom = c9
  bicategory

/-- **(R3') The right hand tail is natural in the slot**: for `π : Z ⟶ Z'`,
`W⁰' ◁ (((U_X ⊗ C*_2) ⊙ R_X) ◁ (π ▷ Λ')) ; Ψ'⁰_{Z'} = Ψ'⁰_{Z} ; E*_8 ◁ (b' ◁ (X_{P ⊙ T' ⊙ N} ◁ (π ▷ Λ')))`. -/
theorem rcrTail_natural {Z Z' : A ⊗ d.upperShadowDatum.dual ⟶ Y'} (π : Z ⟶ Z') :
    ShadowDatum.rcrNecklacePre d.upperShadowDatum d.upperShadowDatum N P ◁
        (((𝟙 (A ⊗ d.upperShadowDatum.dual) ⊗ₘ d.upperShadowDatum.ev) ≫ runit (A ⊗ d.upperShadowDatum.dual)) ◁ (π ▷ Λ')) ≫
        rcrTail d N P Z' Λ' =
      rcrTail d N P Z Λ' ≫
        d.upperShadowDatum.coev ◁ (braid d.upperShadowDatum.dual A ◁
          (((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.upperShadowDatum.dual) ◁ (π ▷ Λ'))) := by
  have h := (rcrTailNat d N P Λ').hom.naturality π
  simp only [rcrFrameWF, rcrFrameVF, compPairF_obj, constF_obj, Functor.id_obj, Functor.id_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  rw [rcrTail_eq_nat_app, rcrTail_eq_nat_app]
  exact h

end Nat

end TwoDualizableData
end Cattrace
