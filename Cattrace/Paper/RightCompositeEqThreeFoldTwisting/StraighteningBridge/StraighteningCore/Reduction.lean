import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.HeadTail
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.LambdaEsh
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.ConnPass
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Decompose
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Natural

/-!
# `lem_right_composite_core_reduction`

The hand-built side of `lem_right_composite_straightening_core` reduced to the unit slot: `(θ'2 ▷ ⟨M⟩) ; λ_esh ; (Y5' ≅ A6') =
pre⁰' ; 𝔚⁰'(P_C) ; str0' ; [G2]-[G6] ; (Y5' ≅ A6')`, with `str0' ; [G2]-[G6] = rcrHand` (`Reduction.SlotCells`). The mirror of
`lem_left_composite_core_reduction`: parts `HeadTail` (R1'), `SlotCells` (R2a', the cells), `LambdaEsh` (R4'), `ConnPass` (R5', used by
`StraighteningCore`); the decomposition at the composite slot (R2', the SUFFIX-frame twin of `slotGenericCells_decompose`) and the
naturality at `P_C` (R3') are the parts `Decompose` and `Natural`. PLAN.md §4.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- **`lem_right_composite_core_reduction`** (steps 1-2 of `lem_right_composite_straightening_core`): `(θ'2 ▷ ⟨M⟩) ; λ_esh ;
(Y5' ≅ A6') = pre⁰' ; 𝔚⁰'(P_C) ; str0' ; [G2]-[G6] ; (Y5' ≅ A6')` as 2-cells `⟨⟨N ⊙ T' ⊙ P⟩⟩ ⊙ ⟨M⟩ ⟶ C5^{T*}`, where `𝔚⁰'(P_C) =
W⁰' ◁ (((U_X ⊗ C*_2) ⊙ R_X) ◁ (P_C ▷ Pi'))` is G1's frame `openFrameR` applied to the cancellation (the shape of `pentRFrameA.map`)
and `str0' ; [G2]-[G6] = rcrHand` the hand straightening at the unit slot. Proof. (R1') `θ'2 = kappaHeadR ; σ° ; κ°(P, N)⁻¹ ; β`
(`rcr_theta2_hom`). (R2') The original reading is the frame reading at `Z₀ = C*_7 ⊙ C_1`: the tail is the slot-generic composite `Ψ'⁰`
(`rcrTail`) in the SUFFIX sense (the slot's source `X` fixed, its target varying, the variable part of the frame the suffix after the
slot) — its cells on the prefix are of kind (α) (constant, the interchange law), the frame conversion is the pseudonaturality `R_{(Z)}`
(the suffix twin of `SlotCell.ofStrongTrans`) and the tensorator `unitBlockMerge Z C*_2`, `b_{(C*_2, Z)}⁻¹` is the braiding cell at
`(K', Z)` with the slot's target varying, the unit part of `s4°` is the modification `u : b_{I,−} ⊙ R ≅ L` (`braidUnitU_naturality` of
`lem_braiding_unit`; at `I` it is `braidUnitRunitIso ; unitorsAgreeIso⁻¹`, the right cancellation defining `braidUnitBetaIso`),
`(k19°)⁻¹` the tensorator `blockUnitMerge C*_2 Z`, `(k18°)⁻¹` the pseudonaturality `L_{(Z)}`; the suffix-frame twin of
`slotGenericCells_decompose` then gives `(tensored assembly) ; Ψ'⁰_T(Z₀) = Ψ'⁰_T at C*_7 with C_1 in the suffix`, G1's `u' = slotAssemblyR`
is the tensored assembly followed by the frame conversion at `Z₀` (the pseudofunctor axioms of `⊗`, the composition axiom of `R`), and
the original reading is `(σ° ; κ°⁻¹ ; β) ▷ ⟨M⟩` up to `pentRSOpen` and the associators; with `pre⁰' = (κ' ▷ ⟨M⟩) ; S-open ; (W⁰' ◁ (u' ▷
Pi'))` this is `(θ'2 ▷ ⟨M⟩) ; ⊗1 = pre⁰' ; Ψ'⁰_{Z₀, Pi'}`. (R3') `Ψ'⁰` is natural in the slot (the Nat layer: the (α) cells by the
interchange law, `R_{(Z)}`, `L_{(Z)}` by the 2-cell naturality of `R`, `L`, the tensorators by `unitBlockMerge_natural_left`,
`blockUnitMerge_natural_right`, the braiding cell by `braidNat_natural`; `u_{Y'}` does not see `Z`), so `Ψ'⁰_{Z₀, Pi'} ; 𝔙'(P_C) =
𝔚⁰'(P_C) ; str0'`. (R4') `λ_esh = [G1] ; [G2]-[G6]` and `[G1]` is `𝔙'(P_C)` up to the associators (`rcr_lambdaEsh_split`). Composing
(R1')-(R4') and whiskering by `(Y5' ≅ A6')` gives the claim. With `rcr_conn_pass` (R5') and `lem_right_composite_closed_core` it gives
`lem_right_composite_straightening_core`. -/
theorem rightComposite_core_reduction :
    ((pentRTheta2 d N P).hom ▷ d.sh.obj M) ≫ d.lambdaEsh (P ≫ (d.upperShadowDatum.T ≫ N)) M ≫ (pentREshT d M N P).hom =
      pre0R d M N P ≫
        (openW0R d N P ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ◁
          (d.coevCounit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ≫
        rcrHand d M N P ≫ (pentREshT d M N P).hom := by
  have h3 := rcrTail_natural d N P ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) d.coevCounit
  have key : ((pentRTheta2 d N P).hom ▷ d.sh.obj M) ≫ d.lambdaEsh (P ≫ (d.upperShadowDatum.T ≫ N)) M =
      pre0R d M N P ≫
        (openW0R d N P ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ◁
          (d.coevCounit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ≫
        rcrHand d M N P := by
    rw [rcr_theta2_hom]
    erw [comp_whiskerRight, rcr_tailOrig]
    rw [rcr_lambdaEsh_split, rcrHand, rcrStr0]
    erw [← Category.assoc (openW0R d N P ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ◁
        (d.coevCounit ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))), h3,
      Category.assoc (rcrTail d N P (d.coevDual ≫ d.coev) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))),
      ← Category.assoc (pre0R d M N P), rcr_decompose]
    have hs : (pentRSOpen d M N P).hom = 𝟙 (d.sh.obj M) := rfl
    rw [hs]
    simp only [bicategoricalComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, 
      
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, whiskerLeft_comp]
    dsimp only [slotOriginalReadingR, rcrPsiT, ClosedSlotCellR.ofSlotCell, sh_obj, dsh_obj, ShadowDatum.necklaceMirror,
      ShadowDatum.rcrNecklacePre, openW0R, upperShadowDatum_coev, upperShadowDatum_ev, upperShadowDatum_dual]
    simp only [Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_id, id_whiskerRight]
    generalize (kappaHeadR d N P).hom = κ
    generalize (rcrPsiChain d N P).app d.coevDual = ψ1
    change (runitInv (unitObj B) ≫ (d.evDual ⊗ₘ d.evDual) ≫ ((𝟙 d.dual ⊗ₘ N) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫
        cyclicShiftMirror A d.dual A d.dual) ≫ ((d.coevDual ⊗ₘ d.coevDual) ≫ runit (unitObj B)) ⟶
      (d.evDual ≫ (braid d.dual A ≫ ((P ≫ (d.upperShadowDatum.T ≫ N)) ⊗ₘ 𝟙 d.dual))) ≫ d.coevDual at ψ1
    generalize lcrLambdaTail d (P ≫ (d.upperShadowDatum.T ≫ N)) M = τ
    bicategory
  rw [← Category.assoc, key, Category.assoc, Category.assoc]

end TwoDualizableData

end Cattrace
