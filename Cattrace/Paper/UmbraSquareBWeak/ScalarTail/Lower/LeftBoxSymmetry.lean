import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SymmetryBridge
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetricWeak
import Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# At the unit 0-cell the centrality of the left scalar box is the symmetry of the unit endomorphisms

Two theorems, proved, no `sorry` (proved by SHEAF G2 hand t1 for G4, 2026-12-02), for endo-1-cells `s`, `w : I ⟶ I` of the unit 0-cell:

* `MonoidalBicategory.unitEndSymmetry_eq_scalarBoxLNat s w`:
  `unitEndSymmetry s w = (scalarBoxLUnit s).inv ▷ w ≫ (scalarBoxLNat w s).hom ≫ w ◁ (scalarBoxLUnit s).hom`;
* `MonoidalBicategory.scalarBoxLNat_symmetry s w : ScalarBoxLNatSymmetry s w`, that is
  `w ◁ (scalarBoxLUnit s).hom ≫ (β_ w s).hom = (scalarBoxLNat w s).inv ≫ (scalarBoxLUnit s).hom ▷ w`.

The proposition `ScalarBoxLNatSymmetry s w` is that of its statement module, unchanged
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions`, where it carries the label (c1)). In the declaration docstrings
"the bridge (B)" is the abstract statement `Cattrace.scalarBox_symmetry_bridge` used in the proof, and (G) is the twin proposition
`ScalarBoxNatSymmetry` for the right scalar box.

## In words

`I` is the unit 0-cell, `U` an identity 1-cell, `L`, `R` the unitors, `L•` the adjoint inverse of `L`, `υ_I : L_I ≅ R_I` the agreement of the
unitors at `I` (`unitorsAgreeIso`). The LEFT SCALAR BOX of a scalar `s : I ⟶ I` at a 0-cell `X` is the endo-1-cell
`scalarBoxL s = L•_X ⊙ (s ⊗ U_X) ⊙ L_X` of `X` (the scalar to the left of the strand `X`). Its two cells
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`):

* `scalarBoxLNat g s : scalarBoxL s ⊙ g ≅ g ⊙ scalarBoxL s`, THE CENTRALITY of the box at a 1-cell `g` — the pseudonaturality of `L` at
  `g` inverted, the interchange of `s ⊗ U` with `U ⊗ g` (`(blockInterchange s g).symm`), the pseudonaturality of `L•` at `g` inverted;
* `scalarBoxLUnit s : scalarBoxL s ≅ s` at `X = I`, THE UNIT CELL of the box — `scalarLunitFst s : (s ⊗ U_I) ⊙ L_I ≅ L_I ⊙ s`
  (`Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells`), then the counit of `L_I`.

`γ_{X,Y} = unitEndSymmetry X Y : X ⊙ Y ⟹ Y ⊙ X` is the Eckmann–Hilton symmetry of the endomorphisms of `I`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetry`), and `(β_ w s).hom` is `unitEndSymmetry w s` by definition (the braiding of
the category `I ⟶ I`, scoped instance `Cattrace.EndMonoidal.unitEndBraidedCategoryWeak`,
`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategoryWeak`).

The first theorem: `γ_{s,w}` is the centrality of the box of `s` at `w` between the unit cells of the box. The second: the same solved
for the inverse centrality, with `γ_{w,s}` in the place of `γ_{s,w}⁻¹`. No datum, no duality 2-cell, and no braiding of `B` in either
statement.

## The class

Both theorems bind `SymmetricMonoidalBicategoryWeak`, the class over which the proposition is typed. The cells of the box are typed
over `MonoidalBicategoryWeak`; the symmetric class enters through the two landed facts about `γ` named below.

## Proof

*First theorem.* The abstract statement `Cattrace.scalarBox_symmetry_bridge`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.SymmetryBridge`; any bicategory: stack / unstack through `l' ⊙ − ⊙ r` is the centrality of
a box `u' ⊙ S ⊙ u` between its unit cells) at the cells of the left box: `u = L_I`, `u' = L•_I` with `η = lUnit I`, `ε = lCounit I`;
`S = s ⊗ U_I`, `W = U_I ⊗ w`, `T = s ⊗ w`; `bu = scalarBoxLUnit s`; `n = lunitNat w`, `n' = lunitInvNaturality w`;
`x = (blockInterchange s w).symm`; the stacking `l' = L•_I`, `r = R_I` with `ρs = unitEndMulRho s`, `ρw = unitEndMulLambda w`,
`θ = unitEndTheta`, `σ₁ = blockUnitMerge s w`, `σ₂ = unitBlockMerge s w`; the comparison of the frames `a = Iso.refl L•_I`,
`b = unitorsAgreeIso`. Its hypotheses:

* the two triangle identities are those of the adjunction `lunitAdj I` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`);
* the modification axiom of the unit is `lUnit_whiskerRight_lunitInvNaturality w`
  (`Cattrace.Bicategory.Monoidal.ScalarBoxLeftUnit`);
* `hu` — `scalarBoxLUnit s` is `υ_I` on the last letter, then `unitEndMulRho s`: the same cells (`unitEndMulRho s` unfolded by `rfl`,
  `scalarBoxLUnit`, `scalarLunitFst` unfolded, the tactic `bicategory`);
* `hw` — the reading of `w` through `L_I` (`lunitNat w`, then the counit) is `υ_I`, then `unitEndMulLambda w` (unfolded by `rfl`;
  `υ_I ≫ υ_I⁻¹` cancels);
* `hθ` — `unitEndTheta` is `υ_I⁻¹`, then the inverse unit of `L_I`: its definition (`rfl`);
* `hx` — `blockInterchange s w` is `unitBlockMerge s w` against `blockUnitMerge s w`: its definition
  (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).

The left side of the abstract conclusion is `unitEndSymmetry s w` by `unitEndSymmetry_eq_stack_comp_stack'_inv s w`
(`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetryViaBraiding`: `γ_{s,w}` is stack / unstack), after unfolding `unitEndStack`,
`unitEndStackIso`, `unitEndStackIso'`, `unitEndMulTensor`, `unitEndMulMapIso` and the two merges; the right side is the right side of the
theorem after unfolding `scalarBoxLNat`; both by `bicategory` (the same cells, other associators).

*Second theorem.* `unitEndSymmetry_symmetry_weak s w` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetricWeak`):
`γ_{s,w} ≫ γ_{w,s} = 𝟙`. With the first theorem for `γ_{s,w}`, two cancellations give the form of the proposition.

**Source.** No document states it: it is the Eckmann–Hilton argument read through the left unitor. The consumer is G4's direct route
for the weak big square, which uses the proposition in the form stated in `SwapRegions`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace.MonoidalBicategory

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The symmetry of `B(I, I)` read through the left scalar box**: `γ_{s,w} = u_L⁻¹ ▷ w ≫ cL_w ≫ w ◁ u_L` — the abstract statement
`scalarBox_symmetry_bridge` (the bridge (B)) at the cells of the left box (the left twin of (G), the proposition
`ScalarBoxNatSymmetry` of the right scalar box). -/
theorem unitEndSymmetry_eq_scalarBoxLNat (s w : unitObj B ⟶ unitObj B) :
    unitEndSymmetry s w =
      (scalarBoxLUnit s).inv ▷ w ≫ (scalarBoxLNat w s).hom ≫ w ◁ (scalarBoxLUnit s).hom := by
  have hu : (scalarBoxLUnit s).hom =
      (Iso.refl (lunitInv (unitObj B))).hom ▷ ((s ⊗ₘ 𝟙 (unitObj B)) ≫ lunit (unitObj B)) ≫
        lunitInv (unitObj B) ◁ (s ⊗ₘ 𝟙 (unitObj B)) ◁ unitorsAgreeIso.hom ≫ (unitEndMulRho s).hom := by
    -- `ρ^φ_s` with its cells in sight (`rfl`: the counit of `L` is typed on `leftUnitSource`, so `simp` does not open the composite)
    have e : (unitEndMulRho s).hom =
        lunitInv (unitObj B) ◁ (runitNat s).hom ≫ lunitInv (unitObj B) ◁ unitorsAgreeIso.inv ▷ s ≫
          (α_ (lunitInv (unitObj B)) (lunit (unitObj B)) s).inv ≫ (lCounit (unitObj B)).hom ▷ s ≫ (λ_ s).hom := rfl
    rw [e]
    simp only [scalarBoxLUnit, scalarLunitFst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have hw : lunitInv (unitObj B) ◁ (lunitNat w).hom ≫ (α_ (lunitInv (unitObj B)) (lunit (unitObj B)) w).inv ≫
        (lCounit (unitObj B)).hom ▷ w ≫ (λ_ w).hom =
      (Iso.refl (lunitInv (unitObj B))).hom ▷ ((𝟙 (unitObj B) ⊗ₘ w) ≫ lunit (unitObj B)) ≫
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ w) ◁ unitorsAgreeIso.hom ≫ (unitEndMulLambda w).hom := by
    have e : (unitEndMulLambda w).hom =
        lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ w) ◁ unitorsAgreeIso.inv ≫ lunitInv (unitObj B) ◁ (lunitNat w).hom ≫
          (α_ (lunitInv (unitObj B)) (lunit (unitObj B)) w).inv ≫ (lCounit (unitObj B)).hom ▷ w ≫ (λ_ w).hom := rfl
    rw [e, Iso.refl_hom, id_whiskerRight, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.whiskerLeft_comp,
      Iso.hom_inv_id, Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_id, Category.id_comp]
  have hθ : (unitEndTheta (B := B)).hom =
      unitorsAgreeIso.inv ▷ lunitInv (unitObj B) ≫ lunit (unitObj B) ◁ (Iso.refl (lunitInv (unitObj B))).inv ≫
        (lUnit (unitObj B)).inv := by
    rw [Iso.refl_inv, Bicategory.whiskerLeft_id, Category.id_comp]
    rfl
  have hx : (blockInterchange s w).symm.hom ≫ (unitBlockMerge s w).hom = (blockUnitMerge s w).hom := by
    simp only [blockInterchange, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hB := scalarBox_symmetry_bridge (lUnit (unitObj B)) (lCounit (unitObj B)) (scalarBoxLUnit s) (lunitNat w)
    (lunitInvNaturality w) (blockInterchange s w).symm (unitEndMulRho s) (unitEndMulLambda w) unitEndTheta
    (blockUnitMerge s w) (unitBlockMerge s w) (Iso.refl (lunitInv (unitObj B))) unitorsAgreeIso
    (lunitAdj (unitObj B)).left_triangle (lunitAdj (unitObj B)).right_triangle
    (lUnit_whiskerRight_lunitInvNaturality w) hu hw hθ hx
  refine Eq.trans ?_ (Eq.trans hB ?_)
  · rw [unitEndSymmetry_eq_stack_comp_stack'_inv]
    simp only [unitEndStack, unitEndStackIso, unitEndStackIso', unitEndMulTensor, unitEndMulMapIso, blockUnitMerge, unitBlockMerge,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv]
    bicategory
  · simp only [scalarBoxLNat, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory

/-- **`ScalarBoxLNatSymmetry s w`** (the proposition labelled (c1) in `SwapRegions`): at the unit object the centrality of the left scalar
box at `w : I ⟶ I` is the symmetry of `B(I, I)`, `w ◁ u_L ≫ γ_{w,s} = cL_w⁻¹ ≫ u_L ▷ w`. From `unitEndSymmetry_eq_scalarBoxLNat s w`
(`γ_{s,w}` is `cL_w` between the unit cells) and `γ_{s,w} ≫ γ_{w,s} = 𝟙` (`unitEndSymmetry_symmetry_weak`); `(β_ w s).hom` is
`unitEndSymmetry w s` by definition. -/
theorem scalarBoxLNat_symmetry (s w : unitObj B ⟶ unitObj B) : ScalarBoxLNatSymmetry s w := by
  have hS := unitEndSymmetry_symmetry_weak s w
  rw [unitEndSymmetry_eq_scalarBoxLNat s w] at hS
  show w ◁ (scalarBoxLUnit s).hom ≫ unitEndSymmetry w s = (scalarBoxLNat w s).inv ≫ (scalarBoxLUnit s).hom ▷ w
  calc w ◁ (scalarBoxLUnit s).hom ≫ unitEndSymmetry w s
      = (scalarBoxLNat w s).inv ≫ (scalarBoxLUnit s).hom ▷ w ≫
          (((scalarBoxLUnit s).inv ▷ w ≫ (scalarBoxLNat w s).hom ≫ w ◁ (scalarBoxLUnit s).hom) ≫ unitEndSymmetry w s) := by
        simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    _ = (scalarBoxLNat w s).inv ≫ (scalarBoxLUnit s).hom ▷ w := by rw [hS, Category.comp_id]

end Cattrace.MonoidalBicategory
