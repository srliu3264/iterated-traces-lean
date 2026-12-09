import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.HeadTail
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.LambdaEsh
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.ConnPass
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Decompose
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.Natural

/-!
# `lem_left_composite_core_reduction`

The hand-built side of `lem_left_composite_straightening_core` reduced to the unit slot: `(Q₊ ◁ θ2) ; λ_esh ; (Y5 ≅ A6) =
pre⁰ ; 𝔚⁰(P_C) ; str0 ; [G2]-[G6] ; (Y5 ≅ A6)`, with `str0 ; [G2]-[G6] = lcrHand` (`Reduction.SlotCells`). Parts: `HeadTail` (R1),
`SlotCells` (R2a, the cells), `Decompose` (R2, the decomposition at the composite slot), `Natural` (R3, the naturality at `P_C`),
`LambdaEsh` (R4), `ConnPass` (R5, used by `StraighteningCore`). The assembly is `lcr_assembly_generic`, a statement of plain
bicategory coherence in the atoms `kappaHead`, `υ_I`, `Ψ⁰_{C_5}`, `P_C`, `[G2]-[G6]`, instantiated by `exact` (the instantiation
is by definitional unfolding, so no rewriting at the junctions of the `d.`-atoms and the `lowerDatum d`-atoms is needed).
PLAN.md §2.1, §3.1, §7.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

section Generic
variable {C : Type u} [Bicategory.{w, v} C]

/-- **The assembly of (R1)-(R4) as plain coherence.** In a bicategory, with `Q = e ⊙ br ⊙ p ⊙ cd` and `W = e ⊙ br ⊙ p`: the left-hand
side `Q ◁ κ ; Q ◁ (u ▷ t ; ψ) ; (glue) ; e ◁ br ◁ p ◁ (π ▷ q) ; τ` (the shape of `(Q₊ ◁ θ2) ; λ_esh` after `lcr_theta2_hom`,
`lcr_tailOrig`, `lcr_lambdaEsh_split`) equals `Q ◁ κ ; 1 ▷ (s ⊙ t) ; (glue) ; (slotOriginalReading) ; W ◁ (π ▷ q) ; a ; e ◁ a ; τ`
(the shape of `pre⁰ ; 𝔚⁰(P_C) ; lcrHand` after `lcrTail_natural` and `lcr_decompose`): the atoms `κ`, `u`, `ψ`, `π`, `τ` occur in the
same order on both sides and the rest is associators, so `bicategory` proves it. -/
theorem lcr_assembly_generic {I X J a b : C} {h₀ z : I ⟶ I} (e : I ⟶ a) (br : a ⟶ b) (p : b ⟶ X) (cd : X ⟶ I) (c : I ⟶ X)
    (q : X ⟶ I) {s r : I ⟶ J} (t : J ⟶ I) (κ : h₀ ⟶ s ≫ t) (u : s ⟶ r) (ψ : r ≫ t ⟶ c ≫ q) (π : cd ≫ c ⟶ 𝟙 X)
    (τ : e ≫ (br ≫ (p ≫ (𝟙 X ≫ q))) ⟶ z) :
    ((e ≫ (br ≫ (p ≫ cd))) ◁ κ ≫ (e ≫ (br ≫ (p ≫ cd))) ◁ (u ▷ t ≫ ψ)) ≫
        ((𝟙 ((e ≫ (br ≫ (p ≫ cd))) ≫ (c ≫ q)) ⊗≫ e ◁ (br ◁ (p ◁ (π ▷ q)))) ≫ τ) =
      ((e ≫ (br ≫ (p ≫ cd))) ◁ κ ≫
          (𝟙 (e ≫ (br ≫ (p ≫ cd))) ▷ (s ≫ t) ≫
            ((⊗𝟙 : (e ≫ (br ≫ (p ≫ cd))) ≫ (s ≫ t) ≅ (e ≫ br ≫ p) ≫ (cd ≫ (s ≫ t))).hom ≫
              ((e ≫ br ≫ p) ◁ cd ◁ u ▷ t ≫ (α_ (e ≫ br ≫ p) cd (r ≫ t)).inv ≫ ((e ≫ br ≫ p) ≫ cd) ◁ ψ ≫
                (α_ (e ≫ br ≫ p) cd (c ≫ q)).hom ≫ (e ≫ br ≫ p) ◁ (α_ cd c q).inv)))) ≫
        ((e ≫ br ≫ p) ◁ (π ▷ q) ≫ ((α_ e (br ≫ p) (𝟙 X ≫ q)).hom ≫ (e ◁ (α_ br p (𝟙 X ≫ q)).hom ≫ τ))) := by
  bicategory

end Generic


/-- **`lem_left_composite_core_reduction`** (the node's steps 1-2 of `lem_left_composite_straightening_core`): `(Q₊ ◁ θ2) ; λ_esh ;
(Y5 ≅ A6) = pre⁰ ; 𝔚⁰(P_C) ; str0 ; [G2]-[G6] ; (Y5 ≅ A6)` as 2-cells `Q₊ ⊙ ⟨M ⊙ T ⊙ N⟩ ⟶ C5^{T}`, where `𝔚⁰(P_C) = W₊ ◁ (R• ◁
((P_C ⊗ 1_{C_1}) ▷ W⁰))` is the frame `openFrameG1` applied to the cancellation and `str0 ; [G2]-[G6] = lcrHand` the hand straightening
at the unit slot. Proof. (R1) `θ2 = kappaHead ; (k8) … (k20) ; σ ; κ(N, T ⊙ M)⁻¹` (`lcr_theta2_hom`). (R2) The original reading is the
frame reading at `Z₀ = C*_2 ⊙ C_5`: the tail is the slot-generic composite `Ψ⁰` (`lcrTail`) — its cells on the suffix are of kind (α)
(`SlotCell.const`, the interchange law), the unit part of `s1` is a modification between the prefixes `R•` and `L• ⊙ b_{I,−}`
(`SlotCell.ofModification`; its axiom is the modification axiom of `runitInv_iso_lunitInv_braidUnit`, from `braidUnitU_naturality` by
the mates along `L`, `R`), `b_{(Z,C_1)}⁻¹` is the braiding cell at `(Z, K)` (`braidSlotCell`, inverted), `(k7)⁻¹` the tensorator cell
with the slot in the second factor (the twin of `unitBlockMergeSlotCell`), `(k5)⁻¹` the pseudonaturality of `L•` at the slot
(`SlotCell.ofStrongTrans (lunitEquiv B).inv`); `slotGenericCells_decompose Ψ⁰ W₊ C*_2 C_5` then gives `W₊ ◁ u ; Ψ⁰_{W₊, Z₀} =
slotOriginalReading Ψ⁰ W₊ C*_2 C_5`, and the original reading is `Q₊ ◁ (tail of θ2)` up to `lunitInvIsoRunitInv` (which with the unit
part of `s1` at `I` is `braidUnitLunitInvIso⁻¹`) and the associators; with `pre0 = (Q₊ ◁ kappaHead) ; ⊗1 ; (W₊ ◁ u)` this is
`(Q₊ ◁ θ2) ; ⊗1 = pre0 ; Ψ⁰_{W₊, Z₀}`. (R3) `Ψ⁰` is natural in the slot (the Nat layer: the (α) cells by the interchange law, the braiding
cell by `braidNat_natural`, the tensorator by `unitBlockMerge_natural_right`, `L•_{(Z)}` by the 2-cell naturality of `L•`), so
`Ψ⁰_{W₊, Z₀} ; 𝔙(P_C) = 𝔚⁰(P_C) ; str0`. (R4) `λ_esh = [G1] ; [G2]-[G6]` and `[G1]` is `𝔙(P_C)` up to the associators
(`lcr_lambdaEsh_split`). Composing (R1)-(R4) and whiskering by `(Y5 ≅ A6)` gives the claim. With `lcr_conn_pass` (R5) and
`lem_left_composite_closed_core` it gives `lem_left_composite_straightening_core`. -/
theorem leftComposite_core_reduction :
    (pentLQplus d M N P ◁ (pentLTheta2 d M N).hom) ≫ d.lambdaEsh P (N ≫ (d.T ≫ M)) ≫ (pentLEshT d M N P).hom =
      pre0 d M N P ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
          ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ openW0 d M N))) ≫
        lcrHand d M N P ≫ (pentLEshT d M N P).hom := by
  have h3 : (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
        ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ openW0 d M N))) ≫
        lcrTail d M N (pentLWplus d M N P) (𝟙 (A ⊗ d.dual)) =
      lcrTail d M N (pentLWplus d M N P) (d.coevDual ≫ d.coev) ≫
        (pentLWplus d M N P ◁ (d.coevCounit ▷ lcrPi d M N)) :=
    lcrTail_natural d M N (pentLWplus d M N P) d.coevCounit
  have key : (pentLQplus d M N P ◁ (pentLTheta2 d M N).hom) ≫ d.lambdaEsh P (N ≫ (d.T ≫ M)) =
      pre0 d M N P ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
          ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ openW0 d M N))) ≫
        lcrHand d M N P := by
    rw [lcr_theta2_hom]
    erw [whiskerLeft_comp, lcr_tailOrig]
    rw [lcr_lambdaEsh_split d P (N ≫ (d.T ≫ M)), lcrHand, lcrStr0]
    erw [← Category.assoc (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
        ((tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 d.coev) ▷ openW0 d M N))), h3,
      Category.assoc (lcrTail d M N (pentLWplus d M N P) (d.coevDual ≫ d.coev)), ← Category.assoc (pre0 d M N P),
      lcr_decompose]
    exact lcr_assembly_generic d.evDual (braid d.dual A) (P ⊗ₘ 𝟙 d.dual) d.coevDual d.coev (lcrPi d M N)
      ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N) (kappaHead d M N).hom
      (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv).hom ((lcrPsiChain d M N).app d.coev) d.coevCounit
      (lcrLambdaTail d P (N ≫ (d.T ≫ M)))
  rw [← Category.assoc, key, Category.assoc, Category.assoc]

end TwoDualizableData

end Cattrace
