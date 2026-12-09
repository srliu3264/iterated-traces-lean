import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks

/-!
# Region A of the direct proof of `lem_braiding_unit_2cells_agree_weak`: the bridge `Ω_I` and the reduction to (W)

DAG node `lem_braiding_unit_agree_weak_bridge` (G3; region A of the direct route planned in
`lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §3 after the human closed the coherence route, `SETUP.md` direction 4). Let `B` be a
braided monoidal bicategory in the fully weak sense (`def_braided_monoidal_bicategory_weak`; everything here needs only the hexagon
structure `Cattrace.BraidedMonoidalBicategoryHexStructWeak`, which the weak class extends), `I` its unit, `b := b_{I,I}`,
`a := a_{I,I,I}`, and `u_I = L_{I⊗I} \ Ψ_I` (`braidUnitU`, `lem_braiding_unit`), `ζ_I = R_{I⊗I} \ Ψ'_I` (`braidUnitZeta`,
`lem_braiding_unit_modifications`), `υ_I = R_{I⊗I} \ θ₃` with `θ₁ : U_I ⊗ L_I ≅ L_{I⊗I}`, `θ₃ : R_{I⊗I} ⊙ L_I ≅ R_{I⊗I} ⊙ R_I`
(`unitorsAgree`, `unitorsAgreeStep₁`, `unitorsAgreeStep₃`, `lem_unit_equivalences_agree`).

* `omegaI`: the invertible 2-cell `Ω_I : R_{I⊗I} ≅ a ⊙ L_{I⊗I}` := `ρ_{I,I} ; (a ◁ (U_I ⊗ υ_I⁻¹)) ; (a ◁ θ₁)` — the bridge between the two
  cancellation worlds (`u_I` is cancelled along `L_{I⊗I}`, `ζ_I` and `υ_I` along `R_{I⊗I}`). It is the `Z = I` relative of SU2's `Ω_Z`
  and the same cell as SY2's `ω_I` (`lean/.sandbox/G4/sy2_plan/PLAN.md` F2; module-local here, PLAN.md §9.1).
* `braidUnitAgreeW`: the equation (W) of `B((I⊗I)⊗I, I⊗I)`, in which `u_I`, `ζ_I`, `υ_I` no longer occur:
  `(Ω_I ▷ (b ⊙ R_I)) ; (a ◁ Ψ_I) ; (Ω_I⁻¹ ▷ L_I) ; θ₃ = (R_b⁻¹ ▷ R_I) ; ((b ⊗ U_I) ◁ θ₃⁻¹) ; (R_b ▷ L_I) ; Ψ'_I`, with
  `R_b = runitNat b : (b ⊗ U_I) ⊙ R_{I⊗I} ≅ R_{I⊗I} ⊙ b` the pseudonaturality 2-cell of `R` at `b` and the associators of `⊙` written out.
* The four "moreover" identities of the node: `R_{I⊗I} ◁ u_I = (Ω_I ▷ _) ; (a ◁ Ψ_I) ; (Ω_I⁻¹ ▷ L_I)` (`runit_whiskerLeft_braidUnitU_unit`),
  `R_{I⊗I} ◁ υ_I⁻¹ = θ₃⁻¹` (`runit_whiskerLeft_unitorsAgreeInv`), `(R_{I⊗I} ⊙ b) ◁ υ_I⁻¹ = (R_b⁻¹ ▷ R_I) ; ((b ⊗ U_I) ◁ θ₃⁻¹) ; (R_b ▷ L_I)`
  (`runit_braid_whiskerLeft_unitorsAgreeInv`); `R_{I⊗I} ◁ υ_I = θ₃` is landed (`MonoidalBicategory.runit_whiskerLeft_unitorsAgree`,
  `Weak/ThreeBlockCells/EvalGenTensorEvaluator.lean`) and `R_{I⊗I} ◁ ζ_I = Ψ'_I` is `runit_whiskerLeft_braidUnitZeta` (S15).
* `braidUnitZeta_agree_weak_of_W`: (W) implies the claim `u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I` of `lem_braiding_unit_2cells_agree_weak`, by the
  injectivity of `R_{I⊗I} ◁ −` (`lem_whisker_cancel_equivalence_section`) and the four identities.

Source: no document states it (Stay `ccb.tex` l. 837-840 for `R_f`, 841-875 for `ρ`); the region is the whiskering of the claim by the
equivalence `R_{I⊗I}`. Nothing of the closed coherence route, no fold engine, no cast calculus: `whisker_exchange`, the section identities of
the cancellations and the landed cells only.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section UnitorInverse

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `R_{I⊗I} ◁ υ_I⁻¹ = θ₃⁻¹` (DAG node `lem_braiding_unit_agree_weak_bridge`, step 2, inverse form): `υ_I⁻¹` is the left cancellation of
`θ₃⁻¹` along the adjoint equivalence `R_{I⊗I}` (`unitorsAgreeIso`, `Bicategory.leftCancelIso`), and whiskering by `R_{I⊗I}` undoes the
cancellation (`Bicategory.whiskerLeft_leftCancel` with the triangle identity of `runitEquiv` at `I⊗I`,
`lem_whisker_cancel_equivalence_section` (b)). The direct form `R_{I⊗I} ◁ υ_I = θ₃` is `MonoidalBicategory.runit_whiskerLeft_unitorsAgree`. -/
theorem runit_whiskerLeft_unitorsAgreeInv :
    runit (unitObj B ⊗ unitObj B) ◁ unitorsAgreeInv = (unitorsAgreeStep₃ (B := B)).inv :=
  Bicategory.whiskerLeft_leftCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B ⊗ unitObj B))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B))
    ((runitEquiv B).app (unitObj B ⊗ unitObj B)).left_triangle_hom unitorsAgreeStep₃.inv

end UnitorInverse

section Bridge

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- **`Ω_I : R_{I⊗I} ≅ a_{I,I,I} ⊙ L_{I⊗I}`** (DAG node `lem_braiding_unit_agree_weak_bridge`, step 3): the bridge between the
cancellation world of `u_I` (along `L_{I⊗I}`) and that of `ζ_I`, `υ_I` (along `R_{I⊗I}`), `ρ_{I,I} ; (a ◁ (U_I ⊗ υ_I⁻¹)) ; (a ◁ θ₁)`:
Stay's 2-unitor `ρ_{I,I} : R_{I⊗I} ≅ a ⊙ (U_I ⊗ R_I)` (`rightTwoUnitor I I`), then `υ_I⁻¹ : R_I ≅ L_I` under `I ⊗ −`
(`tensorLeftIso₁₁ I unitorsAgreeIso.symm`), then `θ₁ : U_I ⊗ L_I ≅ L_{I⊗I}` (`unitorsAgreeStep₁`). Invertible as a composite of
invertible 2-cells. The same cell as SY2's `ω_I` (G4, `lean/.sandbox/G4/sy2_plan/PLAN.md` F2) and the `Z = I` relative of SU2's `Ω_Z`
(`braidUnitOmegaIso`, which bridges along `L_{I⊗Z} ⊙ b_{I,Z}` instead). -/
def omegaI :
    runit (unitObj B ⊗ unitObj B) ≅
      assoc (unitObj B) (unitObj B) (unitObj B) ≫ lunit (unitObj B ⊗ unitObj B) :=
  rightTwoUnitor (unitObj B) (unitObj B) ≪≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
      (tensorLeftIso₁₁ (unitObj B) unitorsAgreeIso.symm) ≪≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) unitorsAgreeStep₁

variable (B) in
/-- **(W)** (DAG node `lem_braiding_unit_agree_weak_bridge`): the equation of 2-cells `R_{I⊗I} ⊙ b ⊙ R_I ⇒ R_{I⊗I} ⊙ R_I` of
`B((I⊗I)⊗I, I⊗I)` to which region A reduces the claim of `lem_braiding_unit_2cells_agree_weak`,

`(Ω_I ▷ (b ⊙ R_I)) ; (a ◁ Ψ_I) ; (Ω_I⁻¹ ▷ L_I) ; θ₃ = (R_b⁻¹ ▷ R_I) ; ((b ⊗ U_I) ◁ θ₃⁻¹) ; (R_b ▷ L_I) ; Ψ'_I`,

with `Ψ_I = braidUnitUPsi I`, `Ψ'_I = braidUnitZetaPsi I`, `θ₃ = unitorsAgreeStep₃`, `R_b = runitNat b` and the associators of `⊙`
written out (the node leaves them implicit). In (W) only the landed constraint cells occur (`Φ_I` with `S⁻¹_{I,I,I}`, `Φ'_I` with
`R⁻¹_{I,I,I}`, the compositors `χ`, `χ'`, the pseudonaturality cells of `L`, `R`, `θ₁`, `θ₂`, `ρ_{I,I}`, `U_I ⊗ υ_I⁻¹`), no `u_I`, `ζ_I`, `υ_I`:
regions B, C, D of PLAN.md §3 prove it from Stay's axiom (5) at `(I,I,I,I)` and the unit identities. -/
def braidUnitAgreeW : Prop :=
  (omegaI (B := B)).hom ▷ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≫
      (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
        (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).hom ≫
      assoc (unitObj B) (unitObj B) (unitObj B) ◁ braidUnitUPsi (unitObj B) ≫
      (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).inv ≫
      (omegaI (B := B)).inv ▷ lunit (unitObj B) ≫
      (unitorsAgreeStep₃ (B := B)).hom =
    (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).inv ≫
      (runitNat (braid (unitObj B) (unitObj B))).inv ▷ runit (unitObj B) ≫
      (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (runit (unitObj B))).hom ≫
      (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeStep₃ (B := B)).inv ≫
      (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).inv ≫
      (runitNat (braid (unitObj B) (unitObj B))).hom ▷ lunit (unitObj B) ≫
      (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom ≫
      braidUnitZetaPsi (unitObj B)

/-- `R_{I⊗I} ◁ u_I = (Ω_I ▷ (b ⊙ R_I)) ; a° ; (a ◁ Ψ_I) ; a°⁻¹ ; (Ω_I⁻¹ ▷ L_I)` (DAG node `lem_braiding_unit_agree_weak_bridge`, step 3):
the interchange law moves `Ω_I` past the whiskered `u_I`, `R_{I⊗I} ◁ u_I = (Ω_I ▷ _) ; ((a ⊙ L_{I⊗I}) ◁ u_I) ; (Ω_I⁻¹ ▷ L_I)`, and
`L_{I⊗I} ◁ u_I = Ψ_I` (`lunit_whiskerLeft_braidUnitU I`). In Lean: cancel `Ω_I ▷ L_I` on the right (`cancel_mono`), `whisker_exchange`,
`comp_whiskerLeft`. -/
theorem runit_whiskerLeft_braidUnitU_unit :
    runit (unitObj B ⊗ unitObj B) ◁ braidUnitU (unitObj B) =
      (omegaI (B := B)).hom ▷ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≫
        (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
          (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁ braidUnitUPsi (unitObj B) ≫
        (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).inv ≫
        (omegaI (B := B)).inv ▷ lunit (unitObj B) := by
  rw [← lunit_whiskerLeft_braidUnitU, ← cancel_mono ((omegaI (B := B)).hom ▷ lunit (unitObj B))]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [whisker_exchange, comp_whiskerLeft]

/-- `(R_{I⊗I} ⊙ b) ◁ υ_I⁻¹ = (R_b⁻¹ ▷ R_I) ; ((b ⊗ U_I) ◁ θ₃⁻¹) ; (R_b ▷ L_I)` with the associators of `⊙` (DAG node
`lem_braiding_unit_agree_weak_bridge`, step 4): the pseudonaturality 2-cell `R_b = runitNat b : (b ⊗ U_I) ⊙ R_{I⊗I} ≅ R_{I⊗I} ⊙ b` of
`R` at `b` and the interchange law give `(R_{I⊗I} ⊙ b) ◁ υ_I⁻¹ = (R_b⁻¹ ▷ R_I) ; (((b ⊗ U_I) ⊙ R_{I⊗I}) ◁ υ_I⁻¹) ; (R_b ▷ L_I)`, and
`R_{I⊗I} ◁ υ_I⁻¹ = θ₃⁻¹` (`runit_whiskerLeft_unitorsAgreeInv`). -/
theorem runit_braid_whiskerLeft_unitorsAgreeInv :
    runit (unitObj B ⊗ unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv) =
      (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).inv ≫
        (runitNat (braid (unitObj B) (unitObj B))).inv ▷ runit (unitObj B) ≫
        (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (runit (unitObj B))).hom ≫
        (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeStep₃ (B := B)).inv ≫
        (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).inv ≫
        (runitNat (braid (unitObj B) (unitObj B))).hom ▷ lunit (unitObj B) ≫
        (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom := by
  have e1 : (runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ unitorsAgreeInv =
      (runitNat (braid (unitObj B) (unitObj B))).inv ▷ runit (unitObj B) ≫
        ((braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B)) ◁ unitorsAgreeInv ≫
        (runitNat (braid (unitObj B) (unitObj B))).hom ▷ lunit (unitObj B) := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  calc runit (unitObj B ⊗ unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv)
      = (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).inv ≫
          (runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B)) ◁ unitorsAgreeInv ≫
          (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom := by
        rw [comp_whiskerLeft]; simp
    _ = _ := by
        rw [e1, comp_whiskerLeft, runit_whiskerLeft_unitorsAgreeInv]
        simp only [Category.assoc]

/-- **Region A** (DAG node `lem_braiding_unit_agree_weak_bridge`): (W) implies the claim `u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I` of
`lem_braiding_unit_2cells_agree_weak`. **Proof.** `R_{I⊗I} : (I⊗I)⊗I → I⊗I` is an adjoint equivalence (`runitEquiv` at `I⊗I`), so
`R_{I⊗I} ◁ −` is injective on 2-cells (`Bicategory.leftCancel_whiskerLeft`, `lem_whisker_cancel_equivalence_section` (d)): it suffices to
prove the claim whiskered by `R_{I⊗I}`. There `R_{I⊗I} ◁ u_I = (Ω_I ▷ _) ; a° ; (a ◁ Ψ_I) ; a°⁻¹ ; (Ω_I⁻¹ ▷ L_I)`
(`runit_whiskerLeft_braidUnitU_unit`), `R_{I⊗I} ◁ υ_I = θ₃` (the section identity `e ◁ (e \ θ) = θ`,
`Bicategory.whiskerLeft_leftCancel`; landed as `MonoidalBicategory.runit_whiskerLeft_unitorsAgree`), `R_{I⊗I} ◁ (b ◁ υ_I⁻¹) = a°⁻¹ ;
(R_b⁻¹ ▷ R_I) ; a° ; ((b ⊗ U_I) ◁ θ₃⁻¹) ; a°⁻¹ ; (R_b ▷ L_I) ; a°` (`runit_braid_whiskerLeft_unitorsAgreeInv`) and `R_{I⊗I} ◁ ζ_I = Ψ'_I`
(`runit_whiskerLeft_braidUnitZeta I`); after `whiskerLeft_comp` the whiskered claim is (W) verbatim. ∎ -/
theorem braidUnitZeta_agree_weak_of_W (h : braidUnitAgreeW B) :
    braidUnitU (unitObj B) ≫ unitorsAgree =
      braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) := by
  have hυ : runit (unitObj B ⊗ unitObj B) ◁ unitorsAgree = (unitorsAgreeStep₃ (B := B)).hom :=
    Bicategory.whiskerLeft_leftCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B ⊗ unitObj B))
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B))
      ((runitEquiv B).app (unitObj B ⊗ unitObj B)).left_triangle_hom unitorsAgreeStep₃.hom
  have key : runit (unitObj B ⊗ unitObj B) ◁ (braidUnitU (unitObj B) ≫ unitorsAgree) =
      runit (unitObj B ⊗ unitObj B) ◁
        (braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B)) := by
    rw [whiskerLeft_comp, whiskerLeft_comp, runit_whiskerLeft_braidUnitU_unit, hυ,
      runit_braid_whiskerLeft_unitorsAgreeInv, runit_whiskerLeft_braidUnitZeta]
    simp only [Category.assoc]
    exact h
  exact (Bicategory.leftCancel_whiskerLeft
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B)) _).symm.trans
    ((congrArg (fun t => Bicategory.leftCancel
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B)) t) key).trans
    (Bicategory.leftCancel_whiskerLeft _ _))

end Bridge

end Cattrace.BraidedMonoidalBicategory
