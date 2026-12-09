import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-! # The unit loop `λ_{r,I} / ρ_{I,r}` (part `SlotUnitForms.UnitLoop`, v3)

DAG node `lem_lunit_inv_naturality_runit_inv`. Two coherence statements of a monoidal bicategory at the objects `(I, r, I)`:
the loop **(L0) `leftTwoUnitor_rightTwoUnitor_loop`**, now PROVED from the axioms of `Cattrace.Bicategory.Monoidal.Basic`
(the unit equations `unit_XIZW I r I` and `unit_XYZI I I r`, the modification axioms of the 2-unitors `ρ` at `(U_I, L_r)`,
`(R_I, U_r)` and `μ` at `(U_I, R_r)`, the pseudonaturality of `R`), and the (L-id) letter `lunitInvNaturality_runitInv_eq`
that a0426's (U) `srcBottomPast_runitInv` (`UnitCarry`, side-A block 25) consumes, PROVED in v3 from (L-sink)
`lunitNat_runit_eq` below by the vertical mate along `R` and the horizontal mate along `L` (`VerticalMate` v2).
Also (L-sink) `lunitNat_runit_eq`, the square of `L` at `R_r` through `ρ•_{I,r}` and Stay's `λ` for `a•`, moved here from
`SinkUnitCarry` v1 (it is the loop read under `a_{I,r,I}` and cancelled along the counit of `a`).

**The proof of (L0)** (G3 worker a450e, item (β), 2026-10-26). (1) `tensorLeft_unit_map₂_injective`: `U_I ⊗ −` is faithful on
2-cells (`lunitNat_natural`, `leftCancel_whiskerLeft` along `L`). (2) `WL0_generic` (generic over a bicategory): the loop
whiskered by `U_I ⊗ −` and prefixed by `(a_{I,I,r} ⊗ U_I) ⊙ a_{I,I⊗r,I}` follows from seven hypotheses: the modification
axioms `hA`, `hE` of `ρ`, `hB` of `μ`, the prefixed unit equations `hC` (U2 at `(I, r, I)`), `hD` (U4 at `(I, I, r)`), and the
bookkeeping `hF` (the naturality of `R` at `μ_{I,r}`: `WL0_hF`), `hG` (the unit swaps against the unit constraints: `WL0_hG`).
Both unit equations contain the pentagonator `π_{I,I,r,I}`, which the two sides share; solving the hypotheses for the letters
and comparing normal forms (`bicategory`, four interchanges) proves the prefixed loop. (3) `WL0_setup`: the two prefixes are
cancelled along the counits of `a` (`whiskerLeft_injective_of_counit`). (4) `L0_composite`: from the whiskered loop by
`whiskerNatLeft_id_hom`, the naturality of the tensorator `tensorLeftComp` in both factors, its associativity (`tLC_assoc_inv`,
from `(tensorLeft Z).map₂_associator`) and the faithfulness of (1). (5) The loop. Namespace `Cattrace.MonoidalBicategory`,
`[MonoidalBicategory B]`, `I := unitObj B`; axioms `propext, Classical.choice, Quot.sound` throughout.

**The proof of (L-id) (v3).** The clean-typed unit data `lunitCounit`, `runitCounit`, `runitUnit` of `UnitMates` (with the library's
`lunitUnitIso'`); the squares of the inverse transformations as vertical mates: `lunitInvNaturality_symm_eq_vmate`,
`runitInvNaturality_symm_eq_vmate` (horizontal mates along `L`, `R`: `lunitUnit_isModif`, `runitUnit_isModif`,
`eq_vmate_of_whiskerLeft`), `lunitNat_runitInv_eq`, `runitNat_lunitInv_eq` (the squares of `L`, `R` at `R•_r`, `L•_r`:
`lunitNat_natural`, `runitNat_natural` at the counits, `eq_vmate_of_whiskerRight`), `runitInvNaturality_lunitInv_eq` (P2, the
square of `R•` at `L•_r`: `runitInvNaturality_natural/_comp/_id_unit`); (L-sink) as a pasting `lunitNat_runit_eq'`; **Step R**
`lunitNat_runitInv_eq'` (the square of `L` at `R•_r` as the pasting of `runitInvAssocInvSq r`, the vertical mate of `ρ•⁻¹`, with
`(runitInvNaturality (lunit r))⁻¹`; `vmate_compNat`); **Step L** `lunitNat_runitInv_symm_eq` (its inverse as a `squarePaste`);
the composite left triangle `assocInvLunitTensor_left_triangle` of `a• ⊙ (L_r ⊗ U_I)`; the generic `vmate_squarePaste` (the
vertical mate of a `squarePaste` along composite equivalences is the `squarePaste` of the vertical mates; here and not in
`VerticalMate` because `squarePaste` lives in `SlotRemovalSteps`); the letters as iterated mates (`rfl` forms with the cells
typed on the component 1-cells: `runitInvTensor_eq`, `runitAssoc_eq`, `whiskerLeftEquivUnit_hom_comp`,
`lunitInvTensor'_symm_eq`, `lunitInvTensor_eq`, `lunitAssocInv_eq_comp`, `lunitAssocInv_eq`, `leftTwoUnitorAssocInv_eq`;
`vmate_rightTwoUnitor_eq_runitInvTensor`, `vmate_rightTwoUnitor_symm_eq`); and the two letter identifications **(P3)**
`vmate_runitInvAssocInvSq_symm` (`VerticalMate.vmate_vmate_vmate_symm`) and **(P1)** `fullMate_leftTwoUnitorAssocInv`
(`VerticalMate.fullMate_compCounit₂_eq_varTgtLast`), both resting on Eckmann–Hilton
(`whiskerLeft_eq_whiskerRight_of_iso_id`). -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `U_I ⊗ −` is faithful on 2-cells: through the pseudonaturality of `L` and the cancellation of the equivalence `L_X`. -/
theorem tensorLeft_unit_map₂_injective {X Y : B} {f g : X ⟶ Y} {θ₁ θ₂ : f ⟶ g}
    (h : (tensorFun B).map₂ (a := (unitObj B, X)) (b := (unitObj B, Y)) (𝟙 (𝟙 (unitObj B)) ×ₘ θ₁) =
      (tensorFun B).map₂ (a := (unitObj B, X)) (b := (unitObj B, Y)) (𝟙 (𝟙 (unitObj B)) ×ₘ θ₂)) :
    θ₁ = θ₂ := by
  have e : lunit X ◁ θ₁ = lunit X ◁ θ₂ := by
    rw [← cancel_epi (lunitNat f).hom, ← DualPair.lunitNat_natural, ← DualPair.lunitNat_natural, h]
  exact whiskerLeft_injective_of_counit
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X : lunitInv X ≫ lunit X ≅ 𝟙 X) e

section GenericL0

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

set_option maxHeartbeats 4000000 in
/-- **The prefixed, `U_I`-whiskered loop (L0), generic over a bicategory.** The 1-cells `A1 = a_{I,I,r} ⊗ U_I`, `A2 = a_{I,I⊗r,I}`
(the prefix), `ta = U_I ⊗ a_{I,r,I}`, `u = U_I ⊗ (L_r ⊗ U_I)`, `tL' = U_I ⊗ L_{r⊗I}`, `w = U_I ⊗ (U_I ⊗ R_r)`, `tl = U_I ⊗ L_r`,
`v = U_I ⊗ R_r`, `m = U_I ⊗ R_{I⊗r}`, `m₀ = R_{I⊗r}`, `m₁ = R_{I⊗(I⊗r)}`, `m₂ = R_{(I⊗I)⊗r}`, `a = a_{I,r,I}`, `a' = a_{I⊗I,r,I}`,
`a'' = a_{I,I,r⊗I}`, `aIIr = a_{I,I,r}`, `b = (U_I ⊗ L_r) ⊗ U_I`, `q = (R_I ⊗ U_r) ⊗ U_I`, `q' = R_I ⊗ (U_r ⊗ U_I)`,
`Rt = R_I ⊗ U_{r⊗I}`, `Rr = R_I ⊗ U_r`, `w'' = (U_I ⊗ U_I) ⊗ R_r`, `w' = U_{I⊗I} ⊗ R_r`; the 2-cells `NR`, `NL` (`U_I ⊗ −` of the
`R`-square at `L_r` and of the `L`-square at `R_r`), `TΡ`, `TΛ` (`U_I ⊗ −` of `ρ_{I,r}`, `λ_{r,I}`), `ρ₀ ρ₁ ρ₂` (`ρ_{I,r}`,
`ρ_{I,I⊗r}`, `ρ_{I⊗I,r}`), `μ₀ μ₁` (`μ_{I,r}`, `μ_{I,r⊗I}`), `aN₁ aN₂ aN₃` (the naturality of `a` at `(U_I, L_r, U_I)`,
`(U_I, U_I, R_r)`, `(R_I, U_r, U_I)`), `pi` (`π_{I,I,r,I}`), `R₁ R₂ R₃` (the `R`-squares at `U_I ⊗ L_r`, `a_{I,I,r}`,
`R_I ⊗ U_r`), `wNR`, `wNL` (the unit swaps), `tRI tIR tIL` (the tensorator and unit constraints). Hypotheses: `hA`, `hE` the
modification axiom of `ρ` at `(U_I, L_r)` and `(R_I, U_r)`, `hB` that of `μ` at `(U_I, R_r)`, `hC` the unit equation
`unit_XIZW I r I`, `hD` the unit equation `unit_XYZI I I r` (both prefixed), `hF` the naturality of `R` at `μ_{I,r}`, `hG` the
two unit swaps against the unit constraints. Proof: the hypotheses solved for `NR`, `NL`, `TΡ`, `TΛ`; the middle identity
`hZ` (`hF`, two interchanges, `hE`, one interchange, `hG`); both sides brought to one normal form by `bicategory`. -/
theorem WL0_generic {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ : C}
    {A1 : O₁ ⟶ O₂} {A2 : O₂ ⟶ O₃} {a' : O₁ ⟶ O₉} {a'' : O₉ ⟶ O₆} {aIIr : O₁₀ ⟶ O₇} {ta : O₃ ⟶ O₆} {a : O₈ ⟶ O₄}
    {b : O₂ ⟶ O₈} {u : O₃ ⟶ O₄} {tL' : O₆ ⟶ O₄} {tl : O₇ ⟶ O₅} {w : O₆ ⟶ O₇} {w'' : O₉ ⟶ O₁₀} {w' : O₉ ⟶ O₁₀}
    {m : O₃ ⟶ O₇} {v : O₄ ⟶ O₅} {m₁ : O₂ ⟶ O₇} {m₂ : O₁ ⟶ O₁₀} {m₀ : O₈ ⟶ O₅} {q' : O₉ ⟶ O₄} {q : O₁ ⟶ O₈}
    {Rt : O₉ ⟶ O₄} {Rr : O₁₀ ⟶ O₅}
    (NR : u ≫ v ≅ m ≫ tl) (NL : w ≫ tl ≅ tL' ≫ v) (TΡ : m ≅ ta ≫ w) (TΛ : u ≅ ta ≫ tL')
    (ρ₀ : m₀ ≅ a ≫ v) (ρ₁ : m₁ ≅ A2 ≫ m) (ρ₂ : m₂ ≅ a' ≫ w') (μ₀ : Rr ≅ aIIr ≫ tl) (μ₁ : Rt ≅ a'' ≫ tL')
    (aN₁ : b ≫ a ≅ A2 ≫ u) (aN₂ : w'' ≫ aIIr ≅ a'' ≫ w) (aN₃ : q ≫ a ≅ a' ≫ q') (pi : A1 ≫ A2 ≫ ta ≅ a' ≫ a'')
    (R₁ : b ≫ m₀ ≅ m₁ ≫ tl) (R₂ : A1 ≫ m₁ ≅ m₂ ≫ aIIr) (R₃ : q ≫ m₀ ≅ m₂ ≫ Rr) (wNR : w'' ≫ Rr ≅ Rt ≫ v)
    (wNL : q' ≫ v ≅ w' ≫ Rr) (tRI : q ≅ A1 ≫ b) (tIR : q' ≅ Rt) (tIL : w'' ≅ w')
    (hA :
      (b) ◁ ρ₀.hom ≫ (α_ (b) (a) (v)).inv ≫ aN₁.hom ▷ (v) ≫ (α_ (A2) (u) (v)).hom ≫ A2 ◁ NR.hom ≫
        (α_ (A2) (m) (tl)).inv =
        R₁.hom ≫ ρ₁.hom ▷ (tl))
    (hB :
      (w'') ◁ μ₀.hom ≫ (α_ (w'') (aIIr) (tl)).inv ≫ aN₂.hom ▷ (tl) ≫ (α_ (a'') (w) (tl)).hom ≫ a'' ◁ NL.hom ≫
        (α_ (a'') (tL') (v)).inv =
        wNR.hom ≫ μ₁.hom ▷ (v))
    (hC :
      (A1) ◁ A2 ◁ TΛ.hom ≫ (A1) ◁ (α_ (A2) (ta) (tL')).inv ≫ (α_ (A1) (A2 ≫ (ta)) (tL')).inv ≫ pi.hom ▷ (tL') ≫
        (α_ (a') (a'') (tL')).hom ≫ a' ◁ μ₁.inv =
        (A1) ◁ aN₁.inv ≫ (α_ (A1) (b) (a)).inv ≫ tRI.inv ▷ a ≫ aN₃.hom ≫ a' ◁ tIR.hom)
    (hD :
      (A1) ◁ ρ₁.hom ≫ (A1) ◁ A2 ◁ TΡ.hom ≫ (A1) ◁ (α_ (A2) (ta) (w)).inv ≫ (α_ (A1) (A2 ≫ (ta)) (w)).inv ≫
        pi.hom ▷ (w) ≫ (α_ (a') (a'') (w)).hom =
        R₂.hom ≫ ρ₂.hom ▷ aIIr ≫ (α_ (a') (w') (aIIr)).hom ≫ a' ◁ tIL.inv ▷ aIIr ≫ a' ◁ aN₂.hom)
    (hE :
      (q) ◁ ρ₀.hom ≫ (α_ (q) (a) (v)).inv ≫ aN₃.hom ▷ (v) ≫ (α_ (a') (q') (v)).hom ≫ a' ◁ wNL.hom ≫
        (α_ (a') (w') (Rr)).inv =
        R₃.hom ≫ ρ₂.hom ▷ (Rr))
    (hF : tRI.hom ▷ m₀ ≫ (α_ A1 b m₀).hom ≫ A1 ◁ R₁.hom ≫ (α_ A1 m₁ tl).inv ≫ R₂.hom ▷ tl ≫ (α_ m₂ aIIr tl).hom =
      R₃.hom ≫ m₂ ◁ μ₀.hom)
    (hG : wNL.hom ≫ tIL.inv ▷ Rr ≫ wNR.hom = tIR.hom ▷ v)
    :
    (A1) ◁ A2 ◁ NR.hom ≫ (A1) ◁ A2 ◁ TΡ.hom ▷ (tl) ≫ (A1) ◁ A2 ◁ (α_ (ta) (w) (tl)).hom =
      (A1) ◁ A2 ◁ TΛ.hom ▷ (v) ≫ (A1) ◁ A2 ◁ (α_ (ta) (tL') (v)).hom ≫ (A1) ◁ A2 ◁ (ta) ◁ NL.inv := by
  have hA' : A2 ◁ NR.hom = (α_ A2 u v).inv ≫ aN₁.inv ▷ v ≫ (α_ b a v).hom ≫ b ◁ ρ₀.inv ≫ R₁.hom ≫ ρ₁.hom ▷ tl ≫
      (α_ A2 m tl).hom := by
    rw [← cancel_epi (b ◁ ρ₀.hom ≫ (α_ b a v).inv ≫ aN₁.hom ▷ v ≫ (α_ A2 u v).hom), ← cancel_mono (α_ A2 m tl).inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
    exact hA
  have hD' : A1 ◁ ρ₁.hom ≫ A1 ◁ A2 ◁ TΡ.hom ≫ A1 ◁ (α_ A2 ta w).inv ≫ (α_ A1 (A2 ≫ ta) w).inv =
      R₂.hom ≫ ρ₂.hom ▷ aIIr ≫ (α_ a' w' aIIr).hom ≫ a' ◁ tIL.inv ▷ aIIr ≫ a' ◁ aN₂.hom ≫ (α_ a' a'' w).inv ≫
        pi.inv ▷ w := by
    rw [← cancel_mono (pi.hom ▷ w ≫ (α_ a' a'' w).hom)]
    simp only [Category.assoc, 
      inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
    exact hD
  have hC' : A1 ◁ A2 ◁ TΛ.hom ≫ A1 ◁ (α_ A2 ta tL').inv ≫ (α_ A1 (A2 ≫ ta) tL').inv =
      A1 ◁ aN₁.inv ≫ (α_ A1 b a).inv ≫ tRI.inv ▷ a ≫ aN₃.hom ≫ a' ◁ tIR.hom ≫ a' ◁ μ₁.hom ≫ (α_ a' a'' tL').inv ≫
        pi.inv ▷ tL' := by
    rw [← cancel_mono (pi.hom ▷ tL' ≫ (α_ a' a'' tL').hom ≫ a' ◁ μ₁.inv)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, 
      inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv,
      Category.comp_id]
    exact hC
  have hB'' : a'' ◁ NL.hom = (α_ a'' w tl).inv ≫ aN₂.inv ▷ tl ≫ (α_ w'' aIIr tl).hom ≫ w'' ◁ μ₀.inv ≫ wNR.hom ≫
      μ₁.hom ▷ v ≫ (α_ a'' tL' v).hom := by
    rw [← cancel_epi (w'' ◁ μ₀.hom ≫ (α_ w'' aIIr tl).inv ≫ aN₂.hom ▷ tl ≫ (α_ a'' w tl).hom),
      ← cancel_mono (α_ a'' tL' v).inv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
    exact hB
  have hB' : a'' ◁ NL.inv = (α_ a'' tL' v).inv ≫ μ₁.inv ▷ v ≫ wNR.inv ≫ w'' ◁ μ₀.hom ≫ (α_ w'' aIIr tl).inv ≫
      aN₂.hom ▷ tl ≫ (α_ a'' w tl).hom := by
    rw [← cancel_epi (a'' ◁ NL.hom), whiskerLeft_hom_inv, hB'']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]
  have hE' : q ◁ ρ₀.inv ≫ R₃.hom ≫ ρ₂.hom ▷ Rr =
      (α_ q a v).inv ≫ aN₃.hom ▷ v ≫ (α_ a' q' v).hom ≫ a' ◁ wNL.hom ≫ (α_ a' w' Rr).inv := by
    rw [← cancel_epi (q ◁ ρ₀.hom), whiskerLeft_hom_inv_assoc]
    exact hE.symm
  have hF' : A1 ◁ R₁.hom ≫ (α_ A1 m₁ tl).inv ≫ R₂.hom ▷ tl =
      (α_ A1 b m₀).inv ≫ tRI.inv ▷ m₀ ≫ R₃.hom ≫ m₂ ◁ μ₀.hom ≫ (α_ m₂ aIIr tl).inv := by
    rw [← cancel_epi (tRI.hom ▷ m₀ ≫ (α_ A1 b m₀).hom), ← cancel_mono (α_ m₂ aIIr tl).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact hF
  have hG' : wNL.hom ≫ tIL.inv ▷ Rr = tIR.hom ▷ v ≫ wNR.inv := by
    rw [← cancel_mono wNR.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hG
  -- the middle identity (Z)
  have hZ : 𝟙 (A1 ≫ b ≫ a ≫ v) ⊗≫ A1 ◁ (b ◁ ρ₀.inv) ⊗≫ A1 ◁ R₁.hom ⊗≫ R₂.hom ▷ tl ⊗≫ (ρ₂.hom ▷ aIIr) ▷ tl ⊗≫
        (a' ◁ (tIL.inv ▷ aIIr)) ▷ tl ⊗≫ 𝟙 (a' ≫ w'' ≫ aIIr ≫ tl) =
      𝟙 (A1 ≫ b ≫ a ≫ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫ a' ◁ wNR.inv ⊗≫
        a' ◁ (w'' ◁ μ₀.hom) ⊗≫ 𝟙 (a' ≫ w'' ≫ aIIr ≫ tl) := by
    calc
      _ = 𝟙 _ ⊗≫ A1 ◁ (b ◁ ρ₀.inv) ⊗≫ (A1 ◁ R₁.hom ≫ (α_ A1 m₁ tl).inv ≫ R₂.hom ▷ tl) ⊗≫ (ρ₂.hom ▷ aIIr) ▷ tl ⊗≫
            (a' ◁ (tIL.inv ▷ aIIr)) ▷ tl ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ A1 ◁ (b ◁ ρ₀.inv) ⊗≫
            ((α_ A1 b m₀).inv ≫ tRI.inv ▷ m₀ ≫ R₃.hom ≫ m₂ ◁ μ₀.hom ≫ (α_ m₂ aIIr tl).inv) ⊗≫
            (ρ₂.hom ▷ aIIr) ▷ tl ⊗≫ (a' ◁ (tIL.inv ▷ aIIr)) ▷ tl ⊗≫ 𝟙 _ := by
          rw [hF']
      _ = 𝟙 _ ⊗≫ ((A1 ≫ b) ◁ ρ₀.inv ≫ tRI.inv ▷ m₀) ⊗≫ R₃.hom ⊗≫ (m₂ ◁ μ₀.hom ≫ ρ₂.hom ▷ (aIIr ≫ tl)) ⊗≫
            (a' ◁ (tIL.inv ▷ aIIr)) ▷ tl ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (tRI.inv ▷ (a ≫ v) ≫ q ◁ ρ₀.inv) ⊗≫ R₃.hom ⊗≫ (ρ₂.hom ▷ Rr ≫ (a' ≫ w') ◁ μ₀.hom) ⊗≫
            (a' ◁ (tIL.inv ▷ aIIr)) ▷ tl ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]
      _ = 𝟙 _ ⊗≫ tRI.inv ▷ (a ≫ v) ⊗≫ (q ◁ ρ₀.inv ≫ R₃.hom ≫ ρ₂.hom ▷ Rr) ⊗≫
            ((a' ≫ w') ◁ μ₀.hom ≫ (a' ◁ tIL.inv) ▷ (aIIr ≫ tl)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ tRI.inv ▷ (a ≫ v) ⊗≫
            ((α_ q a v).inv ≫ aN₃.hom ▷ v ≫ (α_ a' q' v).hom ≫ a' ◁ wNL.hom ≫ (α_ a' w' Rr).inv) ⊗≫
            ((a' ◁ tIL.inv) ▷ Rr ≫ (a' ≫ w'') ◁ μ₀.hom) ⊗≫ 𝟙 _ := by
          rw [hE', whisker_exchange]
      _ = 𝟙 _ ⊗≫ tRI.inv ▷ (a ≫ v) ⊗≫ aN₃.hom ▷ v ⊗≫ a' ◁ (wNL.hom ≫ tIL.inv ▷ Rr) ⊗≫ a' ◁ (w'' ◁ μ₀.hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ tRI.inv ▷ (a ≫ v) ⊗≫ aN₃.hom ▷ v ⊗≫ a' ◁ (tIR.hom ▷ v ≫ wNR.inv) ⊗≫ a' ◁ (w'' ◁ μ₀.hom) ⊗≫ 𝟙 _ := by
          rw [hG']
      _ = _ := by
          bicategory
  -- the two sides
  trans (𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫
      (𝟙 (A1 ≫ b ≫ a ≫ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫ a' ◁ wNR.inv ⊗≫
        a' ◁ (w'' ◁ μ₀.hom) ⊗≫ 𝟙 (a' ≫ w'' ≫ aIIr ≫ tl)) ⊗≫
      (a' ◁ aN₂.hom) ▷ tl ⊗≫ (pi.inv ▷ w) ▷ tl ⊗≫ 𝟙 _)
  · calc
      _ = A1 ◁ ((α_ A2 u v).inv ≫ aN₁.inv ▷ v ≫ (α_ b a v).hom ≫ b ◁ ρ₀.inv ≫ R₁.hom ≫ ρ₁.hom ▷ tl ≫
            (α_ A2 m tl).hom) ≫ A1 ◁ A2 ◁ TΡ.hom ▷ tl ≫ A1 ◁ A2 ◁ (α_ ta w tl).hom := by
          rw [hA']
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ A1 ◁ (b ◁ ρ₀.inv) ⊗≫ A1 ◁ R₁.hom ⊗≫
            (A1 ◁ ρ₁.hom ≫ A1 ◁ A2 ◁ TΡ.hom ≫ A1 ◁ (α_ A2 ta w).inv ≫ (α_ A1 (A2 ≫ ta) w).inv) ▷ tl ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ A1 ◁ (b ◁ ρ₀.inv) ⊗≫ A1 ◁ R₁.hom ⊗≫
            (R₂.hom ≫ ρ₂.hom ▷ aIIr ≫ (α_ a' w' aIIr).hom ≫ a' ◁ tIL.inv ▷ aIIr ≫ a' ◁ aN₂.hom ≫ (α_ a' a'' w).inv ≫
              pi.inv ▷ w) ▷ tl ⊗≫ 𝟙 _ := by
          rw [hD']
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫
            (𝟙 (A1 ≫ b ≫ a ≫ v) ⊗≫ A1 ◁ (b ◁ ρ₀.inv) ⊗≫ A1 ◁ R₁.hom ⊗≫ R₂.hom ▷ tl ⊗≫ (ρ₂.hom ▷ aIIr) ▷ tl ⊗≫
              (a' ◁ (tIL.inv ▷ aIIr)) ▷ tl ⊗≫ 𝟙 (a' ≫ w'' ≫ aIIr ≫ tl)) ⊗≫
            (a' ◁ aN₂.hom) ▷ tl ⊗≫ (pi.inv ▷ w) ▷ tl ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [hZ]
  · symm
    calc
      _ = 𝟙 _ ⊗≫ (A1 ◁ A2 ◁ TΛ.hom ≫ A1 ◁ (α_ A2 ta tL').inv ≫ (α_ A1 (A2 ≫ ta) tL').inv) ▷ v ⊗≫
            (A1 ≫ A2 ≫ ta) ◁ NL.inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (A1 ◁ aN₁.inv ≫ (α_ A1 b a).inv ≫ tRI.inv ▷ a ≫ aN₃.hom ≫ a' ◁ tIR.hom ≫ a' ◁ μ₁.hom ≫
            (α_ a' a'' tL').inv ≫ pi.inv ▷ tL') ▷ v ⊗≫ (A1 ≫ A2 ≫ ta) ◁ NL.inv ⊗≫ 𝟙 _ := by
          rw [hC']
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫
            (a' ◁ μ₁.hom) ▷ v ⊗≫ (pi.inv ▷ (tL' ≫ v) ≫ (A1 ≫ A2 ≫ ta) ◁ NL.inv) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫
            (a' ◁ μ₁.hom) ▷ v ⊗≫ ((a' ≫ a'') ◁ NL.inv ≫ pi.inv ▷ (w ≫ tl)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫
            (a' ◁ μ₁.hom) ▷ v ⊗≫ a' ◁ (a'' ◁ NL.inv) ⊗≫ (pi.inv ▷ w) ▷ tl ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫
            (a' ◁ μ₁.hom) ▷ v ⊗≫ a' ◁ ((α_ a'' tL' v).inv ≫ μ₁.inv ▷ v ≫ wNR.inv ≫ w'' ◁ μ₀.hom ≫
              (α_ w'' aIIr tl).inv ≫ aN₂.hom ▷ tl ≫ (α_ a'' w tl).hom) ⊗≫ (pi.inv ▷ w) ▷ tl ⊗≫ 𝟙 _ := by
          rw [hB']
      _ = 𝟙 _ ⊗≫ A1 ◁ (aN₁.inv ▷ v) ⊗≫ (tRI.inv ▷ a) ▷ v ⊗≫ aN₃.hom ▷ v ⊗≫ (a' ◁ tIR.hom) ▷ v ⊗≫
            (a' ◁ (μ₁.hom ▷ v) ≫ a' ◁ (μ₁.inv ▷ v)) ⊗≫ a' ◁ wNR.inv ⊗≫ a' ◁ (w'' ◁ μ₀.hom) ⊗≫
            (a' ◁ aN₂.hom) ▷ tl ⊗≫ (pi.inv ▷ w) ▷ tl ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by
          rw [← whiskerLeft_comp, hom_inv_whiskerRight, whiskerLeft_id]
          bicategory

end GenericL0

/-- The bookkeeping hypothesis hF of `WL0_generic`: the naturality of `R` at `μ_{I,r}` (`runitNat_natural`, `runitNat_comp`). -/
theorem WL0_hF (r : B) :
    (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) r) (unitObj B)).hom ▷ runit (unitObj B ⊗ r) ≫ (α_ _ _ _).hom ≫
      (assoc (unitObj B) (unitObj B) r ⊗ₘ 𝟙 (unitObj B)) ◁ (runitNat (𝟙 (unitObj B) ⊗ₘ lunit r)).hom ≫ (α_ _ _ _).inv ≫
      (runitNat (assoc (unitObj B) (unitObj B) r)).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit r) ≫ (α_ _ _ _).hom =
    (runitNat (runit (unitObj B) ⊗ₘ 𝟙 r)).hom ≫
      runit ((unitObj B ⊗ unitObj B) ⊗ r) ◁ (middleTwoUnitor (unitObj B) r).hom := by
  have h := runitNat_natural (middleTwoUnitor (unitObj B) r).hom
  rw [runitNat_comp] at h
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom] at h
  simp only [tensorRightIso₁₂, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom,
    comp_whiskerRight, Category.assoc]
  exact h

/-- The bookkeeping hypothesis hG of `WL0_generic`: the two unit swaps against the unit constraints
(`whiskerNatLeft_runitNat_id`, `whiskerNatRight_runitNat_id`). -/
theorem WL0_hG (r : B) :
    (whiskerNatLeft (runit (unitObj B)) (runitNat (𝟙 r))).hom ≫
      (tensorIdLeft (unitObj B) (unitObj B) (runit r)).inv ▷ (runit (unitObj B) ⊗ₘ 𝟙 r) ≫
      (whiskerNatRight (runitNat (𝟙 (unitObj B))) (runit r)).hom =
    (tensorIdRight (runit (unitObj B)) r (unitObj B)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit r) := by
  rw [whiskerNatLeft_runitNat_id, whiskerNatRight_runitNat_id]
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 1000000 in
/-- **(WL0)**: the loop (L0) under `U_I ⊗ −`, from the unit equations: prefixed by `(a_{I,I,r} ⊗ U_I) ⊙ a_{I,I⊗r,I}` (two
cancellations along the counits of `a`), it is `WL0_generic` at `unit_XIZW I r I`, `unit_XYZI I I r`, the modification
axioms of `ρ` at `(U_I, L_r)`, `(R_I, U_r)` and of `μ` at `(U_I, R_r)`, and the bookkeeping `WL0_hF`, `WL0_hG`. -/
theorem WL0_setup (r : B) :
    (whiskerNatLeft (𝟙 (unitObj B)) (runitNat (lunit r))).hom ≫
        (tensorLeftIso₁₂ (unitObj B) (rightTwoUnitor (unitObj B) r)).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit r) ≫ (α_ _ _ _).hom =
      (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor r (unitObj B))).hom ▷ (𝟙 (unitObj B) ⊗ₘ runit r) ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) r (unitObj B)) ◁ (whiskerNatLeft (𝟙 (unitObj B)) (lunitNat (runit r))).inv := by
  apply whiskerLeft_injective_of_counit (assocCounit (unitObj B) (unitObj B ⊗ r) (unitObj B))
  apply whiskerLeft_injective_of_counit (whiskerRightEquivCounit (assocCounit (unitObj B) (unitObj B) r) (unitObj B))
  have hC := MonoidalBicategory.unit_XIZW (B := B) (unitObj B) r (unitObj B)
  have hD := MonoidalBicategory.unit_XYZI (B := B) (unitObj B) (unitObj B) r
  have hA := (rightTwoUnitor_isModif (𝟙 (unitObj B)) (lunit r)).eq
  have hB := (middleTwoUnitor_isModif (𝟙 (unitObj B)) (runit r)).eq
  have hE := (rightTwoUnitor_isModif (runit (unitObj B)) (𝟙 r)).eq
  simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, id_whiskerRight,
    rightTwoUnitorSrcNat, rightTwoUnitorTgtNat, middleTwoUnitorSrcNat, middleTwoUnitorTgtNat, compNat_hom] at hC hD hA hB hE
  simp only [whiskerLeft_comp]
  exact WL0_generic (whiskerNatLeft (𝟙 (unitObj B)) (runitNat (lunit r)))
    (whiskerNatLeft (𝟙 (unitObj B)) (lunitNat (runit r)))
    (tensorLeftIso₁₂ (unitObj B) (rightTwoUnitor (unitObj B) r))
    (tensorLeftIso₁₂ (unitObj B) (leftTwoUnitor r (unitObj B)))
    (rightTwoUnitor (unitObj B) r) (rightTwoUnitor (unitObj B) (unitObj B ⊗ r))
    (rightTwoUnitor (unitObj B ⊗ unitObj B) r) (middleTwoUnitor (unitObj B) r)
    (middleTwoUnitor (unitObj B) (r ⊗ unitObj B))
    (assocNat (𝟙 (unitObj B)) (lunit r) (𝟙 (unitObj B))) (assocNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) (runit r))
    (assocNat (runit (unitObj B)) (𝟙 r) (𝟙 (unitObj B))) (pentagonator (unitObj B) (unitObj B) r (unitObj B))
    (runitNat (𝟙 (unitObj B) ⊗ₘ lunit r)) (runitNat (assoc (unitObj B) (unitObj B) r))
    (runitNat (runit (unitObj B) ⊗ₘ 𝟙 r))
    (whiskerNatRight (runitNat (𝟙 (unitObj B))) (runit r)) (whiskerNatLeft (runit (unitObj B)) (runitNat (𝟙 r)))
    (tensorRightIso₁₂ (middleTwoUnitor (unitObj B) r) (unitObj B)) (tensorIdRight (runit (unitObj B)) r (unitObj B))
    (tensorIdLeft (unitObj B) (unitObj B) (runit r)) hA hB hC hD hE (WL0_hF r) (WL0_hG r)


/-- The inverse form of `tensorLeftComp_assoc`: the associator between the three tensored factors, through the inverse
tensorators. -/
theorem tLC_assoc_inv (Z : B) {P Q R S : B} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) :
    (tensorLeftComp Z (a ≫ b) c).inv ≫ (tensorLeftComp Z a b).inv ▷ (𝟙 Z ⊗ₘ c) ≫ (α_ _ _ _).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (α_ a b c).hom) ≫ (tensorLeftComp Z a (b ≫ c)).inv ≫
        (𝟙 Z ⊗ₘ a) ◁ (tensorLeftComp Z b c).inv := by
  have h := (tensorLeft Z).map₂_associator a b c
  have e : ∀ {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X''),
      ((tensorLeft Z).mapComp f g).hom = (tensorLeftComp Z f g).inv := fun f g => by
    rw [tensorLeft_mapComp_eq]; rfl
  rw [e, e, tensorLeft_mapComp_inv_eq, tensorLeft_mapComp_inv_eq] at h
  simp only [tensorLeft_map, tensorLeft_map₂] at h
  rw [← cancel_mono ((𝟙 Z ⊗ₘ a) ◁ (tensorLeftComp Z b c).hom ≫ (tensorLeftComp Z a (b ≫ c)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.symm

/-- **(L0), composite form**: `R_{L_r} ; (ρ_{I,r} ▷ L_r) ; a° ; (a ◁ L_{R_r}) = (λ_{r,I} ▷ R_r) ; a°` — the loop (L0) from
(WL0) by the faithfulness of `U_I ⊗ −` on 2-cells (`whiskerNatLeft_id_hom`, the naturality of the tensorator
`tensorLeftComp` in both factors, `tLC_assoc_inv`, `tensorLeft_unit_map₂_injective`). -/
theorem L0_composite (r : B) :
    (runitNat (lunit r)).hom ≫ (rightTwoUnitor (unitObj B) r).hom ▷ lunit r ≫ (α_ _ _ _).hom ≫
      assoc (unitObj B) r (unitObj B) ◁ (lunitNat (runit r)).hom =
    (leftTwoUnitor r (unitObj B)).hom ▷ runit r ≫ (α_ _ _ _).hom := by
  apply tensorLeft_unit_map₂_injective
  have h := WL0_setup r
  rw [← cancel_mono ((𝟙 (unitObj B) ⊗ₘ assoc (unitObj B) r (unitObj B)) ◁
    (whiskerNatLeft (𝟙 (unitObj B)) (lunitNat (runit r))).hom)] at h
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at h
  rw [whiskerNatLeft_id_hom, whiskerNatLeft_id_hom] at h
  simp only [tensorLeftIso₁₂, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc] at h
  rw [← reassoc_of% (DualPair.tensorLeftComp_inv_natural_left (unitObj B) (rightTwoUnitor (unitObj B) r).hom (lunit r)),
    reassoc_of% (tLC_assoc_inv (unitObj B) (assoc (unitObj B) r (unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit r) (lunit r))] at h
  simp only [whiskerLeft_inv_hom_assoc] at h
  rw [← reassoc_of% (tensorLeftComp_inv_natural_right (unitObj B) (assoc (unitObj B) r (unitObj B))
    (lunitNat (runit r)).hom)] at h
  have e : (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ (leftTwoUnitor r (unitObj B)).hom) ▷ (𝟙 (unitObj B) ⊗ₘ runit r) =
      (tensorLeftComp (unitObj B) (lunit r ⊗ₘ 𝟙 (unitObj B)) (runit r)).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ((leftTwoUnitor r (unitObj B)).hom ▷ runit r)) ≫
        (tensorLeftComp (unitObj B) (assoc (unitObj B) r (unitObj B) ≫ lunit (r ⊗ unitObj B)) (runit r)).inv := by
    rw [← reassoc_of% (DualPair.tensorLeftComp_natural_left (unitObj B) (leftTwoUnitor r (unitObj B)).hom (runit r))]
    simp only [Iso.hom_inv_id, Category.comp_id]
  rw [e] at h
  simp only [Category.assoc] at h
  rw [tLC_assoc_inv (unitObj B) (assoc (unitObj B) r (unitObj B)) (lunit (r ⊗ unitObj B)) (runit r)] at h
  simp only [← Category.assoc] at h
  rw [cancel_mono, cancel_mono] at h
  simp only [Category.assoc] at h
  rw [cancel_epi] at h
  rw [← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp, ← map₂_id_mkHom_comp]
  exact h

/-- **(L0) The unit loop at `(I, r, I)`.** On the 1-cell `a_{I,r,I} ⊙ L_{r⊗I} ⊙ R_r : (I ⊗ r) ⊗ I → r`, the loop
`λ_{r,I}⁻¹ ▷ R_r ; R_{L_r} ; ρ_{I,r} ▷ L_r ; a° ; a_{I,r,I} ◁ L_{R_r} ; a°⁻¹` is the identity, where
`λ_{r,I} = leftTwoUnitor r I : L_r ⊗ U_I ≅ a_{I,r,I} ⊙ L_{r⊗I}`, `ρ_{I,r} = rightTwoUnitor I r : R_{I⊗r} ≅ a_{I,r,I} ⊙ (U_I ⊗ R_r)`,
`R_{L_r} = runitNat (lunit r) : (L_r ⊗ U_I) ⊙ R_r ≅ R_{I⊗r} ⊙ L_r` and `L_{R_r} = lunitNat (runit r) : (U_I ⊗ R_r) ⊙ L_r ≅
L_{r⊗I} ⊙ R_r` are the pseudonaturality 2-cells of `R` at `L_r` and of `L` at `R_r`. In words: the two 2-cells
`a_{I,r,I} ⊙ L_{r⊗I} ⊙ R_r ⇒ R_{I⊗r} ⊙ L_r`, "`λ_{r,I}⁻¹` then the naturality of `R`" and "the naturality of `L` then
`ρ_{I,r}⁻¹`", agree (the 1-categorical shadow is the equation `ρ_r ∘ (λ_r ⊗ 1) = λ_r ∘ ρ_{I⊗r}` on `(I ⊗ r) ⊗ I → r`, which is
automatic there).

**Source.** No document states it; it is an instance of coherence for monoidal bicategories: Gurski, *Loop spaces, and
coherence for monoidal and braided monoidal bicategories*, `literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex`
lines 1332-1365 (Coherence for monoidal bicategories I: `FX → F_Gr X` is a monoidal biequivalence; II: the free monoidal
bicategory on one object has contractible hom-categories), after Gordon–Power–Street, *Coherence for tricategories*, and
Gurski, *An algebraic theory of tricategories*.

**Proof (complete, by coherence).** Let `F` be the free monoidal bicategory on one object `r` and `E : F → B` the strict
monoidal functor with `E r = r`; `E` preserves `⊗`, `I`, `a`, `L`, `R`, their adjoint inverses, units and counits, the
pseudonaturality 2-cells at constraint 1-cells, the 2-unitors `λ`, `μ`, `ρ`, the pentagonator, the constraint cells of `⊗`,
and the operations `⊙`, `;`, whiskering, inverses, `a°`, `l°`, `r°`. Form the loop in `F` at the generator; it is a 2-cell
`θ^F : a ⊙ L ⊙ R ⇒ a ⊙ L ⊙ R` between parallel 1-cells `(I ⊗ r) ⊗ I → r` of `F`. The hom-categories of `F` are contractible
(Coherence II), so `θ^F = 𝟙`. Apply `E`: the loop in `B` is `E θ^F = 𝟙`. ∎

**Proof (from the axioms, item (β)).** `L0_composite r` is the loop solved for `λ_{r,I} ▷ R_r ; a°`:
`R_{L_r} ; (ρ_{I,r} ▷ L_r) ; a° ; (a ◁ L_{R_r}) = (λ_{r,I} ▷ R_r) ; a°`; it comes from the `U_I ⊗ −`-whiskered loop
`WL0_setup r` (the unit equations `unit_XIZW I r I`, `unit_XYZI I I r` with their common pentagonator `π_{I,I,r,I}`, the
modification axioms of `ρ` at `(U_I, L_r)`, `(R_I, U_r)` and of `μ` at `(U_I, R_r)`, and the naturality of `R` at `μ_{I,r}`, all
under the prefix `(a_{I,I,r} ⊗ U_I) ⊙ a_{I,I⊗r,I}`, which is cancelled along the counits of `a`) by the faithfulness of
`U_I ⊗ −` on 2-cells. See the module docstring. -/
theorem leftTwoUnitor_rightTwoUnitor_loop (r : B) :
    (leftTwoUnitor r (unitObj B)).inv ▷ runit r ≫ (runitNat (lunit r)).hom ≫
      (rightTwoUnitor (unitObj B) r).hom ▷ lunit r ≫ (α_ _ _ _).hom ≫
      assoc (unitObj B) r (unitObj B) ◁ (lunitNat (runit r)).hom ≫ (α_ _ _ _).inv =
    𝟙 _ := by
  rw [reassoc_of% (L0_composite r)]
  simp

/-! ### (L-sink): the square of `L` at `R_r` (moved from `SinkUnitCarry` v1) -/

/-- **(L-sink) The `L`-letter of the unit-rest coherence of the sink**: the square of `L` at `R_r`,
`lunitNat (runit r) : (U_I ⊗ R_r) ⊙ L_r ≅ L_{r⊗I} ⊙ R_r`, is the pasting of the inverse `ρ•_{I,r} = rightTwoUnitorAssocInv I r :
a•_{I,r,I} ⊙ R_{I⊗r} ≅ U_I ⊗ R_r`, the inverse square `(runitNat (lunit r))⁻¹` of `R` at `L_r`, and Stay's `λ` for `a•`,
`leftTwoUnitorAssocInv r I : a•_{I,r,I} ⊙ (L_r ⊗ U_I) ≅ L_{r⊗I}` (with the associators `a°` of `B`). It is
`leftTwoUnitor_rightTwoUnitor_loop r` (L0, proved above) read under `a_{I,r,I}` and cancelled along the counit of `a`: the loop solved for `a ◁ lunitNat (runit r)` is the right-hand
side whiskered by `a`, since `ρ•` and `λ•` are `ρ`, `λ` conjugated by the counit. -/
theorem lunitNat_runit_eq (r : B) :
    lunitNat (runit r) =
      whiskerRightIso (rightTwoUnitorAssocInv (unitObj B) r).symm (lunit r) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv (unitObj B) r (unitObj B)) (runitNat (lunit r)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (leftTwoUnitorAssocInv r (unitObj B)) (runit r) := by
  have hL := leftTwoUnitor_rightTwoUnitor_loop r
  have hL' : assoc (unitObj B) r (unitObj B) ◁ (lunitNat (runit r)).hom =
      (α_ _ _ _).inv ≫ (rightTwoUnitor (unitObj B) r).inv ▷ lunit r ≫ (runitNat (lunit r)).inv ≫
        (leftTwoUnitor r (unitObj B)).hom ▷ runit r ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi (α_ _ _ _).hom, ← cancel_epi ((rightTwoUnitor (unitObj B) r).hom ▷ lunit r),
      ← cancel_epi (runitNat (lunit r)).hom, ← cancel_epi ((leftTwoUnitor r (unitObj B)).inv ▷ runit r),
      ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [hL]
    simp
  have key : (rightTwoUnitorAssocInv (unitObj B) r).inv ▷ lunit r ≫ (α_ _ _ _).hom ≫
      assocInv (unitObj B) r (unitObj B) ◁ (runitNat (lunit r)).inv ≫ (α_ _ _ _).inv ≫
      (leftTwoUnitorAssocInv r (unitObj B)).hom ▷ runit r =
    Bicategory.leftCancel (assocCounit (unitObj B) r (unitObj B))
      ((α_ _ _ _).inv ≫ (rightTwoUnitor (unitObj B) r).inv ▷ lunit r ≫ (runitNat (lunit r)).inv ≫
        (leftTwoUnitor r (unitObj B)).hom ▷ runit r ≫ (α_ _ _ _).hom) := by
    simp only [Bicategory.leftCancel, rightTwoUnitorAssocInv, varTgtFirst, leftTwoUnitorAssocInv, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
    bicategory
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [key, ← hL', Bicategory.leftCancel_whiskerLeft]

/-- **(R-sink) The square of `R` at `L_r`** — the mirror of `lunitNat_runit_eq` (l. 414); moved here from Weak/UnitLoopWeakRight at the merge-back of the in-place set (2026-11-15): `runitNat (lunit r)` is the pasting of the inverse `(leftTwoUnitor r I)⁻¹` (the mirror of `rightTwoUnitorAssocInv I r`), the inverse square `(lunitNat (runit r))⁻¹` of `L` at `R_r`, and Stay's `ρ` read as `(rightTwoUnitor I r)⁻¹` (the mirror of `leftTwoUnitorAssocInv r I`), with the associators of `B`: the loop (L0) read under `a•_{I,r,I}` and cancelled along the unit of `a`. -/
theorem runitNat_lunit_eq (r : B) :
    runitNat (lunit r) = whiskerRightIso (leftTwoUnitor r (unitObj B)) (runit r) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (assoc (unitObj B) r (unitObj B)) (lunitNat (runit r)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (rightTwoUnitor (unitObj B) r).symm (lunit r) := by
  have h := L0_composite r
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_mono ((rightTwoUnitor (unitObj B) r).hom ▷ lunit r ≫ (α_ _ _ _).hom ≫
    assoc (unitObj B) r (unitObj B) ◁ (lunitNat (runit r)).hom)]
  simp only [Category.assoc]
  rw [h]
  simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

section GenericMates

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- (G7) The vertical mate of a horizontal pasting along composite equivalences is the pasting of the vertical mates:
for `σ : a ≫ w' ≅ w ≫ c`, `τ : b ≫ w'' ≅ w' ≫ d`, `vmate (compCounit₂ εa εb) (compUnit₂ ηc ηd) (squarePaste σ τ) =
squarePaste (vmate εb ηd τ) (vmate εa ηc σ)` (no triangle identity). -/
theorem vmate_squarePaste {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {a' : X' ⟶ X} {b : X' ⟶ X''} {b' : X'' ⟶ X'}
    (εa : a' ≫ a ≅ 𝟙 X') (εb : b' ≫ b ≅ 𝟙 X'') {c : Y ⟶ Y'} {c' : Y' ⟶ Y} {d : Y' ⟶ Y''} {d' : Y'' ⟶ Y'}
    (ηc : 𝟙 Y ≅ c ≫ c') (ηd : 𝟙 Y' ≅ d ≫ d') {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''}
    (σ : a ≫ w' ≅ w ≫ c) (τ : b ≫ w'' ≅ w' ≫ d) :
    vmate (compCounit₂ εa εb) (compUnit₂ ηc ηd) (squarePaste σ τ) = squarePaste (vmate εb ηd τ) (vmate εa ηc σ) := by
  ext
  simp only [vmate_hom, squarePaste, compCounit₂, compUnit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (b' ≫ a') ◁ (w ◁ ηc.hom) ⊗≫
          (b' ≫ a') ◁ ((w ≫ c) ◁ (ηd.hom ▷ c') ≫ σ.inv ▷ ((d ≫ d') ≫ c')) ⊗≫
          (b' ≫ a') ◁ (a ◁ (τ.inv ▷ (d' ≫ c'))) ⊗≫ b' ◁ (εa.hom ▷ (b ≫ w'' ≫ d' ≫ c')) ⊗≫
          εb.hom ▷ (w'' ≫ d' ≫ c') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (b' ≫ a') ◁ (w ◁ ηc.hom) ⊗≫
          (b' ≫ a') ◁ (σ.inv ▷ (𝟙 Y' ≫ c') ≫ (a ≫ w') ◁ (ηd.hom ▷ c')) ⊗≫
          (b' ≫ a') ◁ (a ◁ (τ.inv ▷ (d' ≫ c'))) ⊗≫ b' ◁ (εa.hom ▷ (b ≫ w'' ≫ d' ≫ c')) ⊗≫
          εb.hom ▷ (w'' ≫ d' ≫ c') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (b' ≫ a') ◁ (w ◁ ηc.hom) ⊗≫ (b' ≫ a') ◁ (σ.inv ▷ c') ⊗≫
          (b' ≫ a') ◁ (a ◁ (w' ◁ (ηd.hom ▷ c'))) ⊗≫
          b' ◁ ((a' ≫ a) ◁ (τ.inv ▷ (d' ≫ c')) ≫ εa.hom ▷ ((b ≫ w'') ≫ (d' ≫ c'))) ⊗≫
          εb.hom ▷ (w'' ≫ d' ≫ c') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (b' ≫ a') ◁ (w ◁ ηc.hom) ⊗≫ (b' ≫ a') ◁ (σ.inv ▷ c') ⊗≫
          (b' ≫ a') ◁ (a ◁ (w' ◁ (ηd.hom ▷ c'))) ⊗≫
          b' ◁ (εa.hom ▷ ((w' ≫ d) ≫ (d' ≫ c')) ≫ 𝟙 X' ◁ (τ.inv ▷ (d' ≫ c'))) ⊗≫
          εb.hom ▷ (w'' ≫ d' ≫ c') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (b' ≫ a') ◁ (w ◁ ηc.hom) ⊗≫ (b' ≫ a') ◁ (σ.inv ▷ c') ⊗≫
          b' ◁ ((a' ≫ a) ◁ (w' ◁ (ηd.hom ▷ c')) ≫ εa.hom ▷ (w' ≫ ((d ≫ d') ≫ c'))) ⊗≫
          b' ◁ (𝟙 X' ◁ (τ.inv ▷ (d' ≫ c'))) ⊗≫ εb.hom ▷ (w'' ≫ d' ≫ c') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (b' ≫ a') ◁ (w ◁ ηc.hom) ⊗≫ (b' ≫ a') ◁ (σ.inv ▷ c') ⊗≫
          b' ◁ (εa.hom ▷ (w' ≫ (𝟙 Y' ≫ c')) ≫ 𝟙 X' ◁ (w' ◁ (ηd.hom ▷ c'))) ⊗≫
          b' ◁ (𝟙 X' ◁ (τ.inv ▷ (d' ≫ c'))) ⊗≫ εb.hom ▷ (w'' ≫ d' ≫ c') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end GenericMates

/-- **(A) The naturality of `L•` is the horizontal mate of the naturality of `L`**: `(L•)_g` read backwards is the vertical
mate of `(L_g)⁻¹` along `L_A ⊣ L•_A` (counit) and `L_{A'} ⊣ L•_{A'}` (unit) (`lunitUnit_isModif`, the left triangle of `L`). -/
theorem lunitInvNaturality_symm_eq_vmate {A A' : B} (g : A ⟶ A') :
    (lunitInvNaturality g).symm =
      vmate (lunitCounit A) (lunitUnitIso' A')
        (lunitNat g).symm := by
  have hT : (lunitUnitIso' A).hom ▷ lunit A ⊗≫
      lunit A ◁ (lunitCounit A).hom =
      (λ_ (lunit A)).hom ≫ (ρ_ (lunit A)).inv :=
    ((lunitEquiv B).app A).left_triangle_hom
  apply eq_vmate_of_whiskerLeft _ (lunitUnitIso' A) hT
  have hk0 : IsModif (idNat (𝟙 (unitObj B) ⊗ₘ g)) (compNat (lunitNat g) (lunitInvNaturality g)) (lunitUnitIso' A').hom
      (lunitUnitIso' A).hom := lunitUnit_isModif g
  have hk := hk0.eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hk
  have hk' : lunit A ◁ (lunitInvNaturality g).hom =
      (α_ _ _ _).inv ≫ (lunitNat g).inv ▷ lunitInv A' ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ g) ◁ (lunitUnitIso' A').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (lunitUnitIso' A).hom ▷ (𝟙 (unitObj B) ⊗ₘ g) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((𝟙 (unitObj B) ⊗ₘ g) ◁ (lunitUnitIso' A').hom ≫ (α_ _ _ _).inv ≫
      (lunitNat g).hom ▷ lunitInv A' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [hk]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.symm_hom, Iso.symm_inv]
  rw [← cancel_epi (lunit A ◁ (lunitInvNaturality g).hom), whiskerLeft_hom_inv, hk']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

/-- **(B) The naturality of `R•` is the horizontal mate of the naturality of `R`** (`runitUnit_isModif`, the left triangle). -/
theorem runitInvNaturality_symm_eq_vmate {A A' : B} (g : A ⟶ A') :
    (runitInvNaturality g).symm =
      vmate (runitCounit A) (runitUnit A')
        (runitNat g).symm := by
  have hT : (runitUnit A).hom ▷ runit A ⊗≫
      runit A ◁ (runitCounit A).hom =
      (λ_ (runit A)).hom ≫ (ρ_ (runit A)).inv :=
    ((runitEquiv B).app A).left_triangle_hom
  apply eq_vmate_of_whiskerLeft _ (runitUnit A) hT
  have hk0 : IsModif (idNat (g ⊗ₘ 𝟙 (unitObj B))) (compNat (runitNat g) (runitInvNaturality g)) (runitUnit A').hom
      (runitUnit A).hom := runitUnit_isModif g
  have hk := hk0.eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at hk
  have hk' : runit A ◁ (runitInvNaturality g).hom =
      (α_ _ _ _).inv ≫ (runitNat g).inv ▷ runitInv A' ≫ (α_ _ _ _).hom ≫
        (g ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit A').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (runitUnit A).hom ▷ (g ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((g ⊗ₘ 𝟙 (unitObj B)) ◁ (runitUnit A').hom ≫ (α_ _ _ _).inv ≫
      (runitNat g).hom ▷ runitInv A' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [hk]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.symm_hom, Iso.symm_inv]
  rw [← cancel_epi (runit A ◁ (runitInvNaturality g).hom), whiskerLeft_hom_inv, hk']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id]

/-- **(C) The naturality of `L` at `R•_r` is the vertical mate of its naturality at `R_r`** (along `U_I ⊗ R_r ⊣ U_I ⊗ R•_r`
and `R_r ⊣ R•_r`: `lunitNat_natural` at the counit of `R`, `lunitNat_comp`, `lunitNat_id`, the right triangle of `R`). -/
theorem lunitNat_runitInv_eq (r : B) :
    lunitNat (runitInv r) =
      vmate (whiskerLeftEquivCounit (unitObj B) (runitCounit r))
        (runitUnit r) (lunitNat (runit r)) := by
  have hn := DualPair.lunitNat_natural (runitCounit r).hom
  rw [lunitNat_comp, lunitNat_id] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom, unitSwapIso_hom, Iso.refl_inv,
    whiskerLeft_id, Category.comp_id, Category.assoc] at hn
  have hT : runitInv r ◁ (runitUnit r).hom ⊗≫
      (runitCounit r).hom ▷ runitInv r =
      (ρ_ (runitInv r)).hom ≫ (λ_ (runitInv r)).inv :=
    ((runitEquiv B).app r).right_triangle_hom
  apply eq_vmate_of_whiskerRight _ _ (runitCounit r) hT
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

/-- **(D) The naturality of `R` at `L•_r` is the vertical mate of its naturality at `L_r`** (along `L_r ⊗ U_I ⊣ L•_r ⊗ U_I`
and `L_r ⊣ L•_r`: `runitNat_natural` at the counit of `L`, `runitNat_comp`, `runitNat_id`, the right triangle of `L`). -/
theorem runitNat_lunitInv_eq (r : B) :
    runitNat (lunitInv r) =
      vmate (whiskerRightEquivCounit (lunitCounit r) (unitObj B))
        (lunitUnitIso' r) (runitNat (lunit r)) := by
  have hn := runitNat_natural (lunitCounit r).hom
  rw [runitNat_comp, runitNat_id] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, squarePaste_hom, unitSwapIso_hom, Iso.refl_inv,
    whiskerLeft_id, Category.comp_id, Category.assoc] at hn
  have hT : lunitInv r ◁ (lunitUnitIso' r).hom ⊗≫
      (lunitCounit r).hom ▷ lunitInv r =
      (ρ_ (lunitInv r)).hom ≫ (λ_ (lunitInv r)).inv :=
    ((lunitEquiv B).app r).right_triangle_hom
  apply eq_vmate_of_whiskerRight _ _ (lunitCounit r) hT
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

/-- (L-sink) rewritten as a pasting: `whiskerLeftIso x λ⁻¹ ≪≫ compNat (ρ_ x ≪≫ ρ•⁻¹) R_{L_r}⁻¹ ≪≫ whiskerRightIso λ• R_r`. -/
theorem lunitNat_runit_eq' (r : B) :
    lunitNat (runit r) =
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runit r) (λ_ (lunit r)).symm ≪≫
        compNat (ρ_ (𝟙 (unitObj B) ⊗ₘ runit r) ≪≫ (rightTwoUnitorAssocInv (unitObj B) r).symm)
          (runitNat (lunit r)).symm ≪≫
        whiskerRightIso (leftTwoUnitorAssocInv r (unitObj B)) (runit r) := by
  rw [lunitNat_runit_eq]
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, compNat_hom, Category.assoc,
    comp_whiskerRight]
  bicategory

/-- The vertical mate of `ρ_ x ≪≫ ρ•⁻¹ : (U_I ⊗ R_r) ⊙ U ≅ a• ⊙ R_{I⊗r}` along `R_r` and `R_{I⊗r}`:
`(U_I ⊗ R•_r) ⊙ a• ≅ U ⊙ R•_{I⊗r}`. -/
def runitInvAssocInvSq (r : B) :
    (𝟙 (unitObj B) ⊗ₘ runitInv r) ≫ assocInv (unitObj B) r (unitObj B) ≅
      𝟙 (unitObj B ⊗ r) ≫ runitInv (unitObj B ⊗ r) :=
  vmate (whiskerLeftEquivCounit (unitObj B) (runitCounit r)) (runitUnit (unitObj B ⊗ r))
    (ρ_ (𝟙 (unitObj B) ⊗ₘ runit r) ≪≫ (rightTwoUnitorAssocInv (unitObj B) r).symm)

/-- **Step R**: the naturality of `L` at `R•_r` as a pasting. -/
theorem lunitNat_runitInv_eq' (r : B) :
    lunitNat (runitInv r) =
      whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv r) (leftTwoUnitorAssocInv r (unitObj B)).symm ≪≫
        compNat (runitInvAssocInvSq r) (runitInvNaturality (lunit r)).symm ≪≫
        whiskerRightIso (λ_ (lunit r)) (runitInv r) := by
  have hT : (runitUnit (unitObj B ⊗ r)).hom ▷ runit (unitObj B ⊗ r) ⊗≫
      runit (unitObj B ⊗ r) ◁ (runitCounit (unitObj B ⊗ r)).hom =
      (λ_ (runit (unitObj B ⊗ r))).hom ≫ (ρ_ (runit (unitObj B ⊗ r))).inv :=
    ((runitEquiv B).app (unitObj B ⊗ r)).left_triangle_hom
  rw [lunitNat_runitInv_eq, lunitNat_runit_eq', vmate_whiskerLeftIso_trans, vmate_trans_whiskerRightIso,
    vmate_compNat _ _ (runitUnit (unitObj B ⊗ r)) (runitCounit (unitObj B ⊗ r)) hT,
    ← runitInvNaturality_symm_eq_vmate, Iso.symm_symm_eq]
  simp only [Iso.trans_assoc]
  rfl

/-- **Step L, the square**: the inverse of `lunitNat R•_r` as a `squarePaste`. -/
theorem lunitNat_runitInv_symm_eq (r : B) :
    (lunitNat (runitInv r)).symm =
      whiskerRightIso (λ_ (lunit r)).symm (runitInv r) ≪≫
        squarePaste (runitInvAssocInvSq r).symm (runitInvNaturality (lunit r)) ≪≫
        whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ runitInv r) (leftTwoUnitorAssocInv r (unitObj B)) := by
  have h := compNat_symm_symm (runitInvAssocInvSq r).symm (runitInvNaturality (lunit r))
  simp only [Iso.symm_symm_eq] at h
  rw [lunitNat_runitInv_eq', h]
  ext
  simp

/-- The left triangle of the composite adjoint equivalence `a• ⊙ (L_r ⊗ U_I) ⊣ (L•_r ⊗ U_I) ⊙ a` with `compUnit₂`/`compCounit₂`
(the inverted right triangle of `a` and the whiskered left triangle of `L_r`). -/
theorem assocInvLunitTensor_left_triangle (r : B) :
    (compUnit₂ (assocCounit (unitObj B) r (unitObj B)).symm
          (whiskerRightEquivUnit (lunitUnitIso' r) (unitObj B))).hom ▷
        (assocInv (unitObj B) r (unitObj B) ≫ (lunit r ⊗ₘ 𝟙 (unitObj B))) ≫ (α_ _ _ _).hom ≫
      (assocInv (unitObj B) r (unitObj B) ≫ (lunit r ⊗ₘ 𝟙 (unitObj B))) ◁
        (compCounit₂ (assocUnit (unitObj B) r (unitObj B)).symm
          (whiskerRightEquivCounit (lunitCounit r) (unitObj B))).hom =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have tri₁ : (assocCounit (unitObj B) r (unitObj B)).symm.hom ▷ assocInv (unitObj B) r (unitObj B) ≫
      (α_ _ _ _).hom ≫ assocInv (unitObj B) r (unitObj B) ◁ (assocUnit (unitObj B) r (unitObj B)).symm.hom =
      (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (unitObj B, r, unitObj B)).right_triangle_inv
  exact compUnit₂_left_triangle _ _ _ _ tri₁ (whiskerRightEquiv_left_triangle (lunitUnitIso' r) (lunitCounit r)
    ((lunitEquiv B).app r).adj.left_triangle_explicit (unitObj B))

/-- **(P2) The naturality of `R•` at `L•_r` is the vertical mate of its naturality at `L_r`** (along `L_r ⊣ L•_r` and the
whiskered `L_r ⊗ U_I ⊣ L•_r ⊗ U_I`: `runitInvNaturality_natural` at the unit of `L_r`, `runitInvNaturality_comp`,
`runitInvNaturality_id_unit`, the left triangle of `L_r`). -/
theorem runitInvNaturality_lunitInv_eq (r : B) :
    runitInvNaturality (lunitInv r) =
      vmate (lunitCounit r) (whiskerRightEquivUnit (lunitUnitIso' r) (unitObj B))
        (runitInvNaturality (lunit r)) := by
  have hn := runitInvNaturality_natural (lunitUnitIso' r).hom
  rw [runitInvNaturality_comp, runitInvNaturality_id_unit] at hn
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom, unitSwapIso_hom, Iso.refl_hom, id_whiskerRight,
    Category.id_comp, Category.assoc] at hn
  have hT : (lunitUnitIso' r).hom ▷ lunit r ⊗≫ lunit r ◁ (lunitCounit r).hom =
      (λ_ (lunit r)).hom ≫ (ρ_ (lunit r)).inv :=
    ((lunitEquiv B).app r).left_triangle_hom
  apply eq_vmate_of_whiskerLeft _ (lunitUnitIso' r) hT
  simp only [whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    whiskerLeft_comp, Category.assoc]
  calc lunit r ◁ (runitInvNaturality (lunitInv r)).hom
      = (α_ _ _ _).inv ≫ (lunitUnitIso' r).inv ▷ runitInv (unitObj B ⊗ r) ≫
          ((lunitUnitIso' r).hom ▷ runitInv (unitObj B ⊗ r) ≫ (α_ _ _ _).hom ≫
            lunit r ◁ (runitInvNaturality (lunitInv r)).hom ≫ (α_ _ _ _).inv ≫
            (runitInvNaturality (lunit r)).hom ▷ (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom ≫
            runitInv (unitObj B ⊗ r) ◁ (tensorRightComp (lunit r) (lunitInv r) (unitObj B)).hom) ≫
          runitInv (unitObj B ⊗ r) ◁ (tensorRightComp (lunit r) (lunitInv r) (unitObj B)).inv ≫ (α_ _ _ _).inv ≫
          (runitInvNaturality (lunit r)).inv ▷ (lunitInv r ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
          inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc,
          Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
        rw [hn]
        simp only [tensorIdIso, Category.assoc]

/-- `runitInvTensor` with its cells typed on the component 1-cells (`rfl`). -/
theorem runitInvTensor_eq (X Y : B) :
    runitInvTensor X Y =
      (λ_ (𝟙 X ⊗ₘ runitInv Y)).symm ≪≫ whiskerRightIso (runitCounit (X ⊗ Y)).symm (𝟙 X ⊗ₘ runitInv Y) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (runitInv (X ⊗ Y)) (Swallowtail.runitAssoc X Y) := rfl

/-- `Swallowtail.runitAssoc` with its cells typed on the component 1-cells (`rfl`). -/
theorem runitAssoc_eq (X Y : B) :
    Swallowtail.runitAssoc X Y =
      whiskerRightIso (rightTwoUnitor X Y) (𝟙 X ⊗ₘ runitInv Y) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (assoc X Y (unitObj B)) (tensorLeftComp X (runit Y) (runitInv Y)) ≪≫
        whiskerLeftIso (assoc X Y (unitObj B))
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) (runitUnit Y).symm)) ≪≫
        whiskerLeftIso (assoc X Y (unitObj B)) ((tensorFun B).mapId (X, Y ⊗ unitObj B)) ≪≫
        ρ_ (assoc X Y (unitObj B)) := rfl

/-- The whiskered unit on `hom`, through `tensorFun` (`rfl`). -/
theorem whiskerLeftEquivUnit_hom_comp (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') :
    (whiskerLeftEquivUnit X η).hom =
      ((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ η.hom) ≫ (tensorLeftComp X s s').inv := rfl

/-- (P3a) Stay's `ρ` for `R•` is the vertical mate of `ρ_{X,Y}` along `R_{X⊗Y}` and the whiskered `U_X ⊗ R_Y` (coherence). -/
theorem vmate_rightTwoUnitor_eq_runitInvTensor (X Y : B) :
    vmate (runitCounit (X ⊗ Y)) (whiskerLeftEquivUnit X (runitUnit Y)) (ρ_ (runit (X ⊗ Y)) ≪≫ rightTwoUnitor X Y) =
      (runitInvTensor X Y).symm ≪≫ (λ_ (𝟙 X ⊗ₘ runitInv Y)).symm := by
  rw [runitInvTensor_eq, runitAssoc_eq]
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    whiskerLeftEquivUnit_hom_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- (P3b) `rightTwoUnitorAssocInv` is the horizontal mate of `ρ_{X,Y}` along `a` (coherence). -/
theorem vmate_rightTwoUnitor_symm_eq (X Y : B) :
    vmate (assocCounit X Y (unitObj B)) (λ_ (𝟙 (X ⊗ Y))).symm
        ((rightTwoUnitor X Y).symm ≪≫ (ρ_ (runit (X ⊗ Y))).symm) =
      rightTwoUnitorAssocInv X Y ≪≫ (ρ_ (𝟙 X ⊗ₘ runit Y)).symm := by
  ext
  simp only [vmate_hom, rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- (P3) The horizontal mate along `a` of `runitInvAssocInvSq` is Stay's `ρ` for `R•` (`runitInvTensor`): mates commute
(`vmate_vmate_vmate_symm`) with the triangles of `R_{I⊗r}` and of the whiskered `U_I ⊗ R_r`. -/
theorem vmate_runitInvAssocInvSq_symm (r : B) :
    vmate (λ_ (𝟙 (unitObj B ⊗ r))) (assocCounit (unitObj B) r (unitObj B)).symm (runitInvAssocInvSq r).symm =
      λ_ (𝟙 (unitObj B) ⊗ₘ runitInv r) ≪≫ runitInvTensor (unitObj B) r := by
  have hTe : (runitUnit (unitObj B ⊗ r)).hom ▷ runit (unitObj B ⊗ r) ⊗≫
      runit (unitObj B ⊗ r) ◁ (runitCounit (unitObj B ⊗ r)).hom =
      (λ_ (runit (unitObj B ⊗ r))).hom ≫ (ρ_ (runit (unitObj B ⊗ r))).inv :=
    ((runitEquiv B).app (unitObj B ⊗ r)).left_triangle_hom
  have hTy : (𝟙 (unitObj B) ⊗ₘ runitInv r) ◁ (whiskerLeftEquivUnit (unitObj B) (runitUnit r)).hom ⊗≫
      (whiskerLeftEquivCounit (unitObj B) (runitCounit r)).hom ▷ (𝟙 (unitObj B) ⊗ₘ runitInv r) =
      (ρ_ _).hom ≫ (λ_ _).inv :=
    right_triangle_of_left_triangle _ _ (left_triangle_comp_of_explicit _ _
      (whiskerLeftEquiv_left_triangle (unitObj B) (runitUnit r) (runitCounit r)
        ((runitEquiv B).app r).adj.left_triangle_explicit))
  have h := vmate_vmate_vmate_symm (runitCounit (unitObj B ⊗ r)) (runitUnit (unitObj B ⊗ r)) hTe
    (whiskerLeftEquivUnit (unitObj B) (runitUnit r)) (whiskerLeftEquivCounit (unitObj B) (runitCounit r)) hTy
    (assocCounit (unitObj B) r (unitObj B)) (ρ_ (runit (unitObj B ⊗ r)) ≪≫ rightTwoUnitor (unitObj B) r)
  rw [Iso.trans_symm, vmate_rightTwoUnitor_symm_eq, Iso.trans_symm, Iso.symm_symm_eq,
    vmate_rightTwoUnitor_eq_runitInvTensor, Iso.trans_symm, Iso.symm_symm_eq, Iso.symm_symm_eq] at h
  exact h

/-- `(lunitInvTensor' X Y)⁻¹` is Stay's `λ` for `L•` varied along `a` (`rfl`). -/
theorem lunitInvTensor'_symm_eq (X Y : B) :
    (lunitInvTensor' X Y).symm = varTgtLast (assocCounit (unitObj B) X Y).symm (lunitInvTensor X Y) := rfl

/-- `lunitInvTensor` is `Swallowtail.lunitAssocInv` varied along `L_{X⊗Y}` (`rfl`). -/
theorem lunitInvTensor_eq (X Y : B) :
    lunitInvTensor X Y = varSrcFirst (lunitCounit (X ⊗ Y)) (Swallowtail.lunitAssocInv X Y) := rfl

/-- `Swallowtail.lunitAssocInv` with its cells typed on the component 1-cells (`rfl`). -/
theorem lunitAssocInv_eq_comp (X Y : B) :
    Swallowtail.lunitAssocInv X Y =
      whiskerRightIso (λ_ (lunit (X ⊗ Y))).symm (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        whiskerRightIso (whiskerRightIso (assocCounit (unitObj B) X Y).symm (lunit (X ⊗ Y))) (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        whiskerRightIso (α_ _ _ _) (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        whiskerRightIso (whiskerLeftIso (assocInv (unitObj B) X Y) (leftTwoUnitor X Y).symm) (lunitInv X ⊗ₘ 𝟙 Y) ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv (unitObj B) X Y) (tensorRightComp (lunit X) (lunitInv X) Y) ≪≫
        whiskerLeftIso (assocInv (unitObj B) X Y)
          ((tensorFun B).map₂Iso (Iso.prod (lunitUnitIso' X).symm (Iso.refl (𝟙 Y)))) ≪≫
        whiskerLeftIso (assocInv (unitObj B) X Y) ((tensorFun B).mapId (unitObj B ⊗ X, Y)) ≪≫
        ρ_ (assocInv (unitObj B) X Y) := rfl

/-- `Swallowtail.lunitAssocInv` as an iterated mate of `λ_{X,Y}`: along `a` (source first) and along `L_X ⊗ U_Y` (target
last, with the whiskered unit of `L_X`). -/
theorem lunitAssocInv_eq (X Y : B) :
    Swallowtail.lunitAssocInv X Y =
      varTgtLast (whiskerRightEquivUnit (lunitUnitIso' X) Y)
        (varSrcFirst (assocCounit (unitObj B) X Y) (leftTwoUnitor X Y).symm) := by
  rw [lunitAssocInv_eq_comp]
  ext
  simp only [varTgtLast, varSrcFirst, whiskerRightEquivUnit, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]

/-- `leftTwoUnitorAssocInv` is `λ_{X,Y}` varied along `a` (`rfl`). -/
theorem leftTwoUnitorAssocInv_eq (X Y : B) :
    leftTwoUnitorAssocInv X Y = varTgtFirst (assocCounit (unitObj B) X Y) (leftTwoUnitor X Y) := rfl

/-- (P1) The full reversal of `leftTwoUnitorAssocInv r I` along `a• ⊙ (L_r ⊗ U_I) ⊣ (L•_r ⊗ U_I) ⊙ a` and `L_{r⊗I}` is Stay's
`λ` for `L•` read from the other side (`lunitInvTensor'`): `fullMate_compCounit₂_eq_varTgtLast` with the composite left triangle
and the right triangle of `L_{r⊗I}`, then the letters' definitions. -/
theorem fullMate_leftTwoUnitorAssocInv (r : B) :
    fullMate (compCounit₂ (assocUnit (unitObj B) r (unitObj B)).symm (whiskerRightEquivCounit (lunitCounit r) (unitObj B)))
        (lunitUnitIso' (r ⊗ unitObj B)) (leftTwoUnitorAssocInv r (unitObj B)) =
      (lunitInvTensor' r (unitObj B)).symm := by
  have hTg : lunitInv (r ⊗ unitObj B) ◁ (lunitUnitIso' (r ⊗ unitObj B)).hom ⊗≫
      (lunitCounit (r ⊗ unitObj B)).hom ▷ lunitInv (r ⊗ unitObj B) =
      (ρ_ (lunitInv (r ⊗ unitObj B))).hom ≫ (λ_ (lunitInv (r ⊗ unitObj B))).inv :=
    ((lunitEquiv B).app (r ⊗ unitObj B)).right_triangle_hom
  rw [fullMate_compCounit₂_eq_varTgtLast (assocCounit (unitObj B) r (unitObj B)).symm
      (assocUnit (unitObj B) r (unitObj B)).symm (whiskerRightEquivUnit (lunitUnitIso' r) (unitObj B))
      (whiskerRightEquivCounit (lunitCounit r) (unitObj B))
      (assocInvLunitTensor_left_triangle r) (lunitUnitIso' (r ⊗ unitObj B))
      (lunitCounit (r ⊗ unitObj B)) hTg,
    lunitInvTensor'_symm_eq, lunitInvTensor_eq, lunitAssocInv_eq, leftTwoUnitorAssocInv_eq, varTgtFirst_symm]

/-- **(L-id) The `L•`-letter of the unit-rest coherence (U).** The square of `L•` at `R•_r`,
`lunitInvNaturality (runitInv r) : R•_r ⊙ L•_{r⊗I} ≅ L•_r ⊙ (U_I ⊗ R•_r)`, is the pasting of the mate `λ•'_{r,I} =
lunitInvTensor' r I : L•_{r⊗I} ≅ (L•_r ⊗ U_I) ⊙ a_{I,r,I}` of `λ_{r,I}`, the inverse square `(runitInvNaturality (lunitInv r))⁻¹ :
R•_r ⊙ (L•_r ⊗ U_I) ≅ L•_r ⊙ R•_{I⊗r}` of `R•` at `L•_r`, and the inverse mate `(runitInvTensor I r)⁻¹ : R•_{I⊗r} ⊙ a_{I,r,I} ≅
U_I ⊗ R•_r` of `ρ_{I,r}` (with the associators `a°` of `B`). Same shape as `blockInterchange_runitInv_eq` (S-id) and
`slotKappa_runitInv_eq` (a-id) of `UnitCarry`: the letter's `L•`-square at `R•_r` is the `λ•`-cell, the `R•`-square at the
letter and the `ρ•`-cell.

**Proof: from (L-sink) `lunitNat_runit_eq` by mates.** By `lunitInvNaturality_symm_eq_vmate`, the inverse of the left side
is the vertical mate along `L_r ⊣ L•_r` (counit `lunitCounit r`), `L_{r⊗I} ⊣ L•_{r⊗I}` (unit `lunitUnitIso' (r ⊗ I)`) of
`(lunitNat (runitInv r))⁻¹`, which **Step L** `lunitNat_runitInv_symm_eq` writes as `(λ_ L_r)⁻¹ ▷ R•_r ≪≫ squarePaste
(runitInvAssocInvSq r)⁻¹ (runitInvNaturality (lunit r)) ≪≫ (U_I ⊗ R•_r) ◁ λ•_{r,I}`. The mate of this pasting is computed by
the `VerticalMate` v2 lemmas: `vmate_trans_whiskerLeftIso` along the composite `a• ⊙ (L_r ⊗ U_I) ⊣ (L•_r ⊗ U_I) ⊙ a`
(`assocInvLunitTensor_left_triangle`), `vmate_whiskerRightIso_trans` with `fullMate_compCounit₂_leftUnitor` for `λ_ L_r`, and
`vmate_squarePaste`; its two squares are `runitInvNaturality (lunitInv r)` (`runitInvNaturality_lunitInv_eq`, P2) and the
horizontal mate along `a` of `(runitInvAssocInvSq r)⁻¹`, which is `λ_ (U_I ⊗ R•_r) ≪≫ runitInvTensor I r` (P3,
`vmate_runitInvAssocInvSq_symm`), and the mate of `λ•_{r,I}` is the full reversal `fullMate (compCounit₂ (assocUnit I r I)⁻¹
(whiskerRightEquivCounit (lunitCounit r) I)) (lunitUnitIso' (r ⊗ I)) (leftTwoUnitorAssocInv r I) = (lunitInvTensor' r I)⁻¹`
(P1, `fullMate_leftTwoUnitorAssocInv`). Then `ext`, `squarePaste`, `bicategory`. -/
theorem lunitInvNaturality_runitInv_eq (r : B) :
    lunitInvNaturality (runitInv r) =
      whiskerLeftIso (runitInv r) (lunitInvTensor' r (unitObj B)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitInvNaturality (lunitInv r)).symm (assoc (unitObj B) r (unitObj B)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (lunitInv r) (runitInvTensor (unitObj B) r).symm := by
  have hTL : (lunitUnitIso' r).hom ▷ lunit r ⊗≫ lunit r ◁ (lunitCounit r).hom =
      (λ_ (lunit r)).hom ≫ (ρ_ (lunit r)).inv :=
    ((lunitEquiv B).app r).left_triangle_hom
  have hTL' : lunitInv r ◁ (lunitUnitIso' r).hom ⊗≫ (lunitCounit r).hom ▷ lunitInv r =
      (ρ_ (lunitInv r)).hom ≫ (λ_ (lunitInv r)).inv :=
    ((lunitEquiv B).app r).right_triangle_hom
  have h := lunitInvNaturality_symm_eq_vmate (runitInv r)
  rw [lunitNat_runitInv_symm_eq, ← Iso.trans_assoc,
    vmate_trans_whiskerLeftIso _ _ (compUnit₂ (assocCounit (unitObj B) r (unitObj B)).symm
      (whiskerRightEquivUnit (lunitUnitIso' r) (unitObj B)))
      (compCounit₂ (assocUnit (unitObj B) r (unitObj B)).symm (whiskerRightEquivCounit (lunitCounit r) (unitObj B)))
      (left_triangle_comp_of_explicit _ _ (assocInvLunitTensor_left_triangle r)),
    vmate_whiskerRightIso_trans _ (compCounit₂ (λ_ (𝟙 (unitObj B ⊗ r))) (lunitCounit r)) (lunitUnitIso' r) hTL,
    Iso.symm_symm_eq, fullMate_compCounit₂_leftUnitor _ _ hTL', vmate_squarePaste, ← runitInvNaturality_lunitInv_eq,
    vmate_runitInvAssocInvSq_symm, fullMate_leftTwoUnitorAssocInv] at h
  rw [← Iso.symm_symm_eq (lunitInvNaturality (runitInv r)), h]
  ext
  simp only [squarePaste, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_inv, Category.assoc, whiskerLeft_comp]
  bicategory

end Cattrace.MonoidalBicategory
