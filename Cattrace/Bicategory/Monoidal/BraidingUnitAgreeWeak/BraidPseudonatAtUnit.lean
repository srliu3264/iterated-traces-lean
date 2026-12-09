import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Bridge
import Cattrace.Bicategory.Monoidal.Weak.BraidInvNatMate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.VerticalMate

/-!
# Region C1 of the direct proof of `lem_braiding_unit_2cells_agree_weak`: the braiding cells of (W) after (H)

DAG node `lem_braiding_unit_agree_weak_braid_pseudonat_at_unit` (G3; region C1 of `lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §3).
Let `B` be a braided monoidal bicategory in the fully weak sense, `I` its unit, `b := b_{I,I}`, `b• := b•_{I,I}` its adjoint inverse
(`braidInv`, unit `η^b = braidUnit I I`, counit `ε^b = braidCounit I I`). In the equation (W) of region A (`braidUnitAgreeW`,
`BraidingUnitAgreeWeak/Bridge.lean`) with the identity (H) of region B3 (`lem_braiding_unit_agree_weak_shuffle22_at_unit`: `R_{I,I,I}` as
`S_{I,I,I}` dressed by unit cells) substituted for `R⁻¹_{I,I,I}` (the cell `Φ'3` of `Ψ'_I`), the hexagon `S_{I,I,I}` occurs once on each side and
cancels, and every remaining braiding cell — `b⁻¹_{(R_I,U_I)}` (`Φ8`), `b⁻¹_{(U_I,L_I)}` (`Φ'8`), the `b_{(f,g)}` at unit 1-cells from (H), `R_b`
(region A), `R_{b•}` (`Φ5`), `L_{b•}` (`Φ'6`), `η^b` (`Φ2`, `Φ9`, `Φ'2`, `Φ'9`) — reduces to identities and to the tensored cells `U_I ⊗ υ_I`,
`υ_I ⊗ U_I`, leaving an equation (M) among monoidal cells at `I` only (region C2).

## State of this module

The main theorem of the node, `braidUnitAgree_W_of_M : (H) → (M) → braidUnitAgreeW B`, cannot be STATED before the exact composite of
(H) is fixed (B3, hand BU, PLAN.md §10: the dressings `D_S`, `D_R` and the contexts in which `S_{I,I,I}` sits decide where the two `S` meet
and which `b_{(f,g)}` remain), and (M) is the OUTPUT of this region's computation. This module therefore holds, proved and reusable, the
(H)-independent bricks the region needs for its step 3 — the braiding-pseudonaturality content that does not depend on (H):

* `runitNat_adjInv_eq_vmate`, `lunitNat_adjInv_eq_vmate`: for ANY adjoint equivalence `s ⊣ s'` (unit `η`, counit `ε`, right triangle) in `B`,
  the pseudonaturality 2-cell of the right (left) unitor at the adjoint inverse `s'` is the vertical mate (`vmate`, `Cattrace.Bicategory.VerticalMate`)
  of its 2-cell at `s`, along `s ⊗ U_I ⊣ s' ⊗ U_I` (resp. `U_I ⊗ s ⊣ U_I ⊗ s'`) with the whiskered counit `whiskerRightEquivCounit ε I`
  (`whiskerLeftEquivCounit I ε`) and `s ⊣ s'` with `η`. The generic form of G2's `runitNat_assocInv_eq` (`SlotUnitForms/SinkUnitCarry.lean`,
  at `a ⊣ a•`); proof: Mathlib's `StrongTrans.naturality_naturality` at `ε` (`runitNat_natural₂`), `naturality_comp` (`runitNat_comp_hom`,
  `UnitNatComp`), `naturality_id` (`naturality_id_hom` with the unit constraint of `rightUnitSource`), and the mate uniqueness
  `eq_vmate_of_whiskerRight` with the right triangle of `s ⊣ s'`.
* `runitNat_braidInv_eq_vmate`, `lunitNat_braidInv_eq_vmate`: the instances at `b ⊣ b•`: `R_{b•}` (`Φ5`) and `L_{b•}` (`Φ'6`) are the vertical
  mates of `R_b` (region A's cell) and `L_b` along `η^b`, `ε^b` and their whiskered counits (node step 3, first half).
* The second half of step 3 — the pseudonaturality cell of the adjoint inverse BRAIDING, `b•_{(f,g)}`, as the vertical mate of `b_{(f,g)}` —
  is G4's landed brick `Cattrace.BraidedMonoidalBicategory.braidInvNat_eq_vmate` (instance of the generic
  `Cattrace.Pseudofunctor.AdjEquiv.inv_naturality_eq_vmate`; module `Cattrace.Bicategory.Monoidal.Weak.BraidInvNatMate`, node
  `lem_braidinvnat_mate`), imported and cited, not restated.

Steps 1, 2, 4, 5 of the node (the `S`-cancellation, `braidNat_natural (𝟙 (𝟙 I)) υ_I`, `naturality_comp` of `b` at the unit pairs with
`braidNat_id_id`, the triangle identities of `η^b`, `ε^b` against `Φ9`, `Φ'9`, and the assembly into (M)) follow in this module once (H) is
relayed. Nothing of the closed coherence route, no fold engine, no cast calculus.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section UnitorAtAdjointInverse

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `R_{(U_Z)}` on the nose, `ι_{Z,I} ▷ R_Z ; l° ; r°⁻¹`: Mathlib's `StrongTrans.naturality_id_hom` of `(runitEquiv B).hom`, whose source
`rightUnitSource` has the unit constraint `ι_{Z,I} = (tensorFun B).mapId (Z, I)` (that of `Prod.sectL` being an identity) and whose target
`Pseudofunctor.id B` has the trivial one. -/
private theorem nl_runitNat_id_hom (Z : B) :
    (runitNat (𝟙 Z)).hom =
      ((tensorFun B).mapId (Z, unitObj B)).hom ▷ runit Z ≫ (λ_ (runit Z)).hom ≫ (ρ_ (runit Z)).inv := by
  have h := (runitEquiv B).hom.naturality_id_hom Z
  have e : ((rightUnitSource B (tensorFun B) (unitObj B)).mapId Z).hom =
      ((tensorFun B).mapId (Z, unitObj B)).hom := by
    show (tensorFun B).map₂ (eqToHom rfl) ≫ ((tensorFun B).mapId (Z, unitObj B)).hom = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, Category.id_comp]
  erw [Pseudofunctor.id_mapId, Iso.refl_inv, whiskerLeft_id, Category.comp_id] at h
  rw [e] at h
  exact h

/-- `L_{(U_Z)}` on the nose, `ι_{I,Z} ▷ L_Z ; l° ; r°⁻¹`: the mirror of `nl_runitNat_id_hom` for `(lunitEquiv B).hom` (source `leftUnitSource`,
`Prod.sectR`). -/
private theorem nl_lunitNat_id_hom (Z : B) :
    (lunitNat (𝟙 Z)).hom =
      ((tensorFun B).mapId (unitObj B, Z)).hom ▷ lunit Z ≫ (λ_ (lunit Z)).hom ≫ (ρ_ (lunit Z)).inv := by
  have h := (lunitEquiv B).hom.naturality_id_hom Z
  have e : ((leftUnitSource B (tensorFun B) (unitObj B)).mapId Z).hom =
      ((tensorFun B).mapId (unitObj B, Z)).hom := by
    show (tensorFun B).map₂ (eqToHom rfl) ≫ ((tensorFun B).mapId (unitObj B, Z)).hom = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, Category.id_comp]
  erw [Pseudofunctor.id_mapId, Iso.refl_inv, whiskerLeft_id, Category.comp_id] at h
  rw [e] at h
  exact h

/-- **The pseudonaturality 2-cell of the right unitor at an adjoint inverse is the vertical mate of its 2-cell at the 1-cell.** For an adjoint
equivalence `s ⊣ s'` of `B` (unit `η : 𝟙 ≅ s ⊙ s'`, counit `ε : s' ⊙ s ≅ 𝟙`, right triangle `hRT`),
`R_{s'} = vmate (ε ⊗ U_I) η R_s : (s' ⊗ U_I) ⊙ R ≅ R ⊙ s'`, along `s ⊗ U_I ⊣ s' ⊗ U_I` (whiskered counit `whiskerRightEquivCounit ε I`) and
`s ⊣ s'`. **Proof.** `naturality_naturality` of `R` at `ε : s' ⊙ s ⇒ 𝟙` (`runitNat_natural₂`), with `R_{s' ⊙ s}` opened by `naturality_comp`
(`runitNat_comp_hom`) and `R_{𝟙}` by `naturality_id` (`nl_runitNat_id_hom`), is exactly the hypothesis of the mate-uniqueness lemma
`eq_vmate_of_whiskerRight` for `m = R_{s'}` against `n = R_s`, whose other input is the right triangle of `s ⊣ s'`. ∎ (The generic form of
G2's `runitNat_assocInv_eq` at `a ⊣ a•`; the node's "`R_{b•}` is the mate of `R_b`" is the instance `runitNat_braidInv_eq_vmate`.) -/
theorem runitNat_adjInv_eq_vmate {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (ε : s' ≫ s ≅ 𝟙 Z)
    (hRT : s' ◁ η.hom ⊗≫ ε.hom ▷ s' = (ρ_ s').hom ≫ (λ_ s').inv) :
    runitNat s' = vmate (whiskerRightEquivCounit ε (unitObj B)) η (runitNat s) := by
  have hn := runitNat_natural₂ ε.hom
  rw [runitNat_comp_hom, nl_runitNat_id_hom] at hn
  simp only [Category.assoc] at hn
  apply eq_vmate_of_whiskerRight _ _ ε hRT
  simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

/-- **The pseudonaturality 2-cell of the left unitor at an adjoint inverse is the vertical mate of its 2-cell at the 1-cell**: the mirror of
`runitNat_adjInv_eq_vmate`, `L_{s'} = vmate (U_I ⊗ ε) η L_s` along `U_I ⊗ s ⊣ U_I ⊗ s'` (whiskered counit `whiskerLeftEquivCounit I ε`) and
`s ⊣ s'`; by `lunitNat_natural₂`, `lunitNat_comp_hom`, `nl_lunitNat_id_hom` and `eq_vmate_of_whiskerRight`. -/
theorem lunitNat_adjInv_eq_vmate {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (ε : s' ≫ s ≅ 𝟙 Z)
    (hRT : s' ◁ η.hom ⊗≫ ε.hom ▷ s' = (ρ_ s').hom ≫ (λ_ s').inv) :
    lunitNat s' = vmate (whiskerLeftEquivCounit (unitObj B) ε) η (lunitNat s) := by
  have hn := lunitNat_natural₂ ε.hom
  rw [lunitNat_comp_hom, nl_lunitNat_id_hom] at hn
  simp only [Category.assoc] at hn
  apply eq_vmate_of_whiskerRight _ _ ε hRT
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc]
  rw [hn]
  simp

end UnitorAtAdjointInverse

section BraidInverse

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **`R_{b•_{X,Y}}` is the vertical mate of `R_{b_{X,Y}}`** along `b ⊗ U_I ⊣ b• ⊗ U_I` (whiskered counit `ε^b ⊗ U_I`) and `b ⊣ b•` (unit `η^b`):
DAG node `lem_braiding_unit_agree_weak_braid_pseudonat_at_unit`, step 3, first half, for the cell `Φ5 = R_{b•}` of `Ψ_I` against region A's
`R_b`; the instance of `runitNat_adjInv_eq_vmate` at the component adjoint equivalence `(braidEquiv B).app (X, Y)` (right triangle
`right_triangle_hom`). Only the braiding's adjoint-equivalence data is used. -/
theorem runitNat_braidInv_eq_vmate (X Y : B) :
    runitNat (braidInv X Y) =
      vmate (whiskerRightEquivCounit (braidCounit X Y) (unitObj B)) (braidUnit X Y) (runitNat (braid X Y)) :=
  runitNat_adjInv_eq_vmate (braidUnit X Y) (braidCounit X Y) ((braidEquiv B).app (X, Y)).right_triangle_hom

/-- **`L_{b•_{X,Y}}` is the vertical mate of `L_{b_{X,Y}}`** along `U_I ⊗ b ⊣ U_I ⊗ b•` and `b ⊣ b•`: the mirror instance, for the cell
`Φ'6 = L_{b•}` of `Ψ'_I` (node step 3, first half). -/
theorem lunitNat_braidInv_eq_vmate (X Y : B) :
    lunitNat (braidInv X Y) =
      vmate (whiskerLeftEquivCounit (unitObj B) (braidCounit X Y)) (braidUnit X Y) (lunitNat (braid X Y)) :=
  lunitNat_adjInv_eq_vmate (braidUnit X Y) (braidCounit X Y) ((braidEquiv B).app (X, Y)).right_triangle_hom

end BraidInverse

end Cattrace.BraidedMonoidalBicategory
