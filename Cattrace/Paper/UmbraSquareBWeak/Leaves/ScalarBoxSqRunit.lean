import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ScalarBoxUnitCells
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxAssoc
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The centrality of the right scalar box at the right unitor `R_A` — the proof of `ScalarBoxSqRunit A s`

One theorem, a lemma and three formal lemmas, proved, no `sorry` (proved by SHEAF G4 hand RF3, 2026-12-02):

`TwoDualizableData.scalarBoxSqRunit (A : B) (s : I ⟶ I) : ScalarBoxSqRunit A s`.

The proposition is that of its statement module, unchanged (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`,
where it is numbered (Q5)): with `[s]_X` the right scalar box, `sbn` its centrality, `STL` its reading under `U ⊗ −` and
`Cattrace.ScalarBox.scalarBoxUnit s : [s]_I ≅ s` (`Cattrace.ScalarBox.scalarBox`, `Cattrace.ScalarBox.scalarBoxNat`, `Cattrace.ScalarBox.scalarBoxTensorLeft`,
`Cattrace.Bicategory.Monoidal.ScalarBox`),

`STL(A, I) ▷ R_A ≫ sbn(R_A) = (U_A ⊗ scalarBoxUnit s) ▷ R_A ≫ boxOfRunit A s`,

where `boxOfRunit A s : (U_A ⊗ s) ⊙ R_A ≅ R_A ⊙ [s]_A` reads the bare block next to `R_A` as the box behind it
(`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`). The 1-cell passed is the right unitor `R_A : A ⊗ I ⟶ A` itself.

## The proof

Whiskering on the left by the equivalences `U_A ⊗ R_I` and `a_{A,I,I}` is injective on 2-cells (the landed
`whiskerLeft_injective_of_counit`, `Cattrace.Bicategory.VerticalMate`); the whiskered equation is the formal lemma `scalarBoxSqRunit_abs` (any
bicategory) at:

* the mate square `evalWindow_inv_boxOfRunit A I s` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxTransfer`) and the
  window `evalWindow_inv A I s` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenShift`);
* the unit square `boxOfRunit_scalarBoxNat (runit A) s` of the box at the 1-cell `R_A`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`);
* the landed Kelly identity (`Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift`): the pseudonaturality cell of `R`
  at its own component is `R_{R_A}⁻¹ = θ_A ▷ R_A` (`kellyTheta_g4_whiskerRight A`) with
  `θ_A = ρ_{A,I} ; a ◁ (U_A ⊗ υ_I⁻¹) ; μ_{A,I}⁻¹` (`kellyTheta_eq_K_g4 A`; `ρ = rightTwoUnitor`, `μ = middleTwoUnitor`,
  `υ_I = unitorsAgreeIso`);
* the lemma of this module `MonoidalBicategory.middleTwoUnitor_blockInterchange_runit A s` — the modification axiom of the middle
  2-unitor `μ` at `(U_A, s)` in letters: the interchange of `R_A` and `s` between `μ_{A,I}⁻¹` and `μ_{A,I}` is the pseudonaturality
  cell of `a` at `(U_A, U_I, s)` backwards (`k16Gen A I s`) and the pseudonaturality cell of `L` at `s` under `U_A ⊗ −`. It comes from
  the axiom `middleTwoUnitor_naturality (𝟙 A) s` of the class (`Cattrace.Bicategory.Monoidal.Weak.Basic`), the landed
  `whiskerNatRight_runitNat_id` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`: the unit axiom of `R` under `− ⊗ s`) and the formal
  lemma `twoUnitor_modification_id_left_abs`; the landed `whiskerNatLeft_id_hom_g4` writes its last cell through the tensorators;
* the unit square `boxOfRunit_scalarBoxUnit s` of the box at the unit 0-cell
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.BoxUnit`) carried through the pseudofunctor `U_A ⊗ −` (`tensorLeft A`,
  `tensorLeft_mapComp_eq`, `Cattrace.Bicategory.Monoidal.TensorWith`) by the formal lemma `scalarBoxUnitSquare_transport_abs`.

## The class

The theorem binds `SymmetricMonoidalBicategoryWeak`, the class over which the statement module types the proposition; the lemma
binds `MonoidalBicategoryWeak`; `twoUnitor_modification_id_left_abs` and `scalarBoxSqRunit_abs` hold in any bicategory, `scalarBoxUnitSquare_transport_abs` for any pseudofunctor between
two bicategories. No braiding and no syllepsis occur.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Formal lemmas -/

/-- A unit square `hU3` (a box `bor` behind `r` ended by `sbU`, equal to the passage through a second 1-cell `l` by `ups`, `ln`, `ups'`)
carried through a pseudofunctor `F`, each cell between the composition constraints of `F`. -/
theorem scalarBoxUnitSquare_transport_abs {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D] (F : Pseudofunctor C D)
    {i ii : C} {v : ii ⟶ ii} {r l : ii ⟶ i} {b s : i ⟶ i}
    {bor : v ≫ r ⟶ r ≫ b} {sbU : b ⟶ s} {ups : r ⟶ l} {ups' : l ⟶ r} {ln : v ≫ l ⟶ l ≫ s}
    (hU3 : bor ≫ r ◁ sbU = v ◁ ups ≫ ln ≫ ups' ▷ s) :
    F.map v ◁ F.map₂ ups ≫ ((F.mapComp v l).inv ≫ F.map₂ ln ≫ (F.mapComp l s).hom) ≫ F.map₂ ups' ▷ F.map s =
      ((F.mapComp v r).inv ≫ F.map₂ bor ≫ (F.mapComp r b).hom) ≫ F.map r ◁ F.map₂ sbU := by
  have h := congrArg F.map₂ hU3
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Category.assoc] at h
  have h2 := congrArg (fun z => (F.mapComp v r).inv ≫ z ≫ (F.mapComp r s).hom) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h2
  simp only [Category.assoc]
  rw [h2]

/-- The modification axiom of a 2-unitor `μ` at a pair whose first 1-cell is an identity, in letters: `h` the axiom with the unit
constraint `tid` in its source square, `hk` the slot cell `k` through `tid`. -/
theorem twoUnitor_modification_id_left_abs {C : Type u} [Bicategory.{w, v} C] {pI p mx : C} {t₀ tP : pI ⟶ pI} {ℓI : pI ⟶ p} {aX : pI ⟶ mx}
    {uL : mx ⟶ p} {vX : mx ⟶ mx} {tQ : p ⟶ p} {tid : t₀ ≅ tP} {μ : ℓI ≅ aX ≫ uL} {an : t₀ ≫ aX ≅ aX ≫ vX}
    {bi : tP ≫ ℓI ≅ ℓI ≫ tQ} {LN : vX ≫ uL ⟶ uL ≫ tQ} {k : aX ≫ vX ≅ tP ≫ aX}
    (h : t₀ ◁ μ.hom ≫ ((α_ _ _ _).inv ≫ an.hom ▷ uL ≫ (α_ _ _ _).hom ≫ aX ◁ LN ≫ (α_ _ _ _).inv) =
      (tid.hom ▷ ℓI ≫ bi.hom) ≫ μ.hom ▷ tQ)
    (hk : k.inv = tid.inv ▷ aX ≫ an.hom) :
    tP ◁ μ.inv ≫ bi.hom ≫ μ.hom ▷ tQ =
      (α_ _ _ _).inv ≫ k.inv ▷ uL ≫ (α_ _ _ _).hom ≫ aX ◁ LN ≫ (α_ _ _ _).inv := by
  have hex : tid.inv ▷ ℓI ≫ t₀ ◁ μ.hom = tP ◁ μ.hom ≫ tid.inv ▷ (aX ≫ uL) := by rw [whisker_exchange]
  have h' : bi.hom ≫ μ.hom ▷ tQ = tid.inv ▷ ℓI ≫ t₀ ◁ μ.hom ≫
      ((α_ _ _ _).inv ≫ an.hom ▷ uL ≫ (α_ _ _ _).hom ≫ aX ◁ LN ≫ (α_ _ _ _).inv) := by
    rw [h]; simp
  rw [h', ← Category.assoc (tid.inv ▷ ℓI), hex, hk]
  simp

/-- The square of the box at the right unitor, formally: `hMX` the mate square at the source pair,
`hU1` the unit square of the box at `ℓ` (whose target unitor is `ℓ`
itself), `hKw`, `hK` the Kelly identity, `hWX` the window, `hμ` the modification axiom of `μ` in letters, `hH5` the unit
square of the box at the unit 0-cell, lifted. -/
theorem scalarBoxSqRunit_abs {C : Type u} [Bicategory.{w, v} C] {p q pI mx : C}
    {ℓ : p ⟶ q} {ℓI : pI ⟶ p} {rP : pI ⟶ p} {rP' : p ⟶ pI} {rQ' : q ⟶ p}
    {tP : pI ⟶ pI} {tQ : p ⟶ p} {aX : pI ⟶ mx} {uX uL : mx ⟶ p} {vX : mx ⟶ mx} {bX : p ⟶ p}
    {borP : tP ≫ rP ⟶ rP ≫ (rP' ≫ (tP ≫ rP))} {borQ : tQ ≫ ℓ ⟶ ℓ ≫ (rQ' ≫ (tQ ≫ ℓ))}
    {bLX : vX ≫ uX ≅ uX ≫ bX} {WX : tP ≫ rP ≅ aX ≫ (vX ≫ uX)} {ρX : rP ≅ aX ≫ uX}
    {stlX : bX ⟶ rP' ≫ (tP ≫ rP)} {sbn : (rP' ≫ (tP ≫ rP)) ≫ ℓ ⟶ ℓ ≫ (rQ' ≫ (tQ ≫ ℓ))}
    {rn : ℓI ≫ ℓ ≅ rP ≫ ℓ} {bi : tP ≫ ℓI ≅ ℓI ≫ tQ} {K : rP ⟶ ℓI} {ΥI : uX ≅ uL} {μ : ℓI ≅ aX ≫ uL}
    {kX : aX ≫ vX ≅ tP ≫ aX} {LN : vX ≫ uL ⟶ uL ≫ tQ} {σ : bX ⟶ tQ}
    (hMX : WX.inv ≫ borP = 𝟙 _ ⊗≫ aX ◁ bLX.hom ⊗≫ (aX ≫ uX) ◁ stlX ⊗≫ ρX.inv ▷ (rP' ≫ (tP ≫ rP)) ⊗≫ 𝟙 _)
    (hU1 : borP ▷ ℓ ≫ (α_ _ _ _).hom ≫ rP ◁ sbn = (α_ _ _ _).hom ≫ tP ◁ rn.inv ≫ (α_ _ _ _).inv ≫ bi.hom ▷ ℓ ≫
      (α_ _ _ _).hom ≫ ℓI ◁ borQ ≫ (α_ _ _ _).inv ≫ rn.hom ▷ (rQ' ≫ (tQ ≫ ℓ)) ≫ (α_ _ _ _).hom)
    (hKw : K ▷ ℓ = rn.inv)
    (hK : K = ρX.hom ≫ aX ◁ ΥI.hom ≫ μ.inv)
    (hWX : WX.inv = (α_ _ _ _).inv ≫ kX.hom ▷ uX ≫ (α_ _ _ _).hom ≫ tP ◁ ρX.inv)
    (hμ : tP ◁ μ.inv ≫ bi.hom ≫ μ.hom ▷ tQ =
      (α_ _ _ _).inv ≫ kX.inv ▷ uL ≫ (α_ _ _ _).hom ≫ aX ◁ LN ≫ (α_ _ _ _).inv)
    (hH5 : vX ◁ ΥI.hom ≫ LN ≫ ΥI.inv ▷ tQ = bLX.hom ≫ uX ◁ σ) :
    aX ◁ (uX ◁ (stlX ▷ ℓ ≫ sbn)) = aX ◁ (uX ◁ (σ ▷ ℓ ≫ borQ)) := by
  have hc : ρX.inv ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) = 𝟙 _ := by
    rw [inv_hom_whiskerRight]
  have hKK : K ≫ (μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) = 𝟙 _ := by rw [hK]; simp
  have hrn : rn.hom = (μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ▷ ℓ := by
    have h1 : K ▷ ℓ ≫ (μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ▷ ℓ = 𝟙 _ := by
      rw [← comp_whiskerRight, hKK, id_whiskerRight]
    rw [hKw] at h1
    calc rn.hom = rn.hom ≫ (rn.inv ≫ (μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ▷ ℓ) := by rw [h1, Category.comp_id]
      _ = _ := by rw [Iso.hom_inv_id_assoc]
  have hKρ : (μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ≫ ρX.hom = μ.hom ≫ aX ◁ ΥI.inv := by simp
  have hWK : WX.inv ≫ tP ◁ K = (α_ _ _ _).inv ≫ kX.hom ▷ uX ≫ (α_ _ _ _).hom ≫ tP ◁ (aX ◁ ΥI.hom ≫ μ.inv) := by
    rw [hWX, hK]; simp
  have hex1 : ℓI ◁ borQ ≫ ((μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ≫ ρX.hom) ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ ℓ))) =
      ((μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ≫ ρX.hom) ▷ (tQ ≫ ℓ) ≫ (aX ≫ uX) ◁ borQ := by
    rw [whisker_exchange]
  have hexk : kX.hom ▷ (uX ≫ ℓ) ≫ (tP ≫ aX) ◁ (ΥI.hom ▷ ℓ) = (aX ≫ vX) ◁ (ΥI.hom ▷ ℓ) ≫ kX.hom ▷ (uL ≫ ℓ) := by
    rw [whisker_exchange]
  have hck : kX.hom ▷ (uL ≫ ℓ) ≫ kX.inv ▷ (uL ≫ ℓ) = 𝟙 _ := by rw [hom_inv_whiskerRight]
  have key : (𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) :
        aX ≫ ((vX ≫ uX) ≫ ℓ) ⟶ (aX ≫ uX) ≫ (ℓ ≫ (rQ' ≫ (tQ ≫ ℓ)))) =
      𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (σ ▷ ℓ ≫ borQ) := by
    calc _ = 𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ ((aX ≫ uX) ◁ stlX) ▷ ℓ ⊗≫
            (ρX.inv ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ)) ⊗≫ (aX ≫ uX) ◁ sbn ⊗≫ 𝟙 _ := by
          rw [hc]; bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ borP) ▷ ℓ ⊗≫
            (ρX.hom ▷ ((rP' ≫ (tP ≫ rP)) ≫ ℓ) ≫ (aX ≫ uX) ◁ sbn) ⊗≫ 𝟙 _ := by
          rw [hMX]; bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ borP) ▷ ℓ ⊗≫
            (rP ◁ sbn ≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ ℓ)))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ WX.inv ▷ ℓ ⊗≫ (borP ▷ ℓ ≫ (α_ _ _ _).hom ≫ rP ◁ sbn) ⊗≫ ρX.hom ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ ℓ))) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (WX.inv ≫ tP ◁ K) ▷ ℓ ⊗≫ bi.hom ▷ ℓ ⊗≫
            (ℓI ◁ borQ ≫ ((μ.hom ≫ aX ◁ ΥI.inv ≫ ρX.inv) ≫ ρX.hom) ▷ (ℓ ≫ (rQ' ≫ (tQ ≫ ℓ)))) ⊗≫ 𝟙 _ := by
          rw [hU1, ← hKw, hrn]; bicategory
      _ = 𝟙 _ ⊗≫ kX.hom ▷ (uX ≫ ℓ) ⊗≫ (tP ≫ aX) ◁ (ΥI.hom ▷ ℓ) ⊗≫ (tP ◁ μ.inv ≫ bi.hom ≫ μ.hom ▷ tQ) ▷ ℓ ⊗≫
            (aX ◁ ΥI.inv) ▷ (tQ ≫ ℓ) ⊗≫ (aX ≫ uX) ◁ borQ ⊗≫ 𝟙 _ := by
          rw [hex1, hKρ, hWK]; bicategory
      _ = 𝟙 _ ⊗≫ (kX.hom ▷ (uX ≫ ℓ) ≫ (tP ≫ aX) ◁ (ΥI.hom ▷ ℓ)) ⊗≫ kX.inv ▷ (uL ≫ ℓ) ⊗≫ aX ◁ LN ▷ ℓ ⊗≫
            (aX ◁ ΥI.inv) ▷ (tQ ≫ ℓ) ⊗≫ (aX ≫ uX) ◁ borQ ⊗≫ 𝟙 _ := by
          rw [hμ]; bicategory
      _ = 𝟙 _ ⊗≫ (aX ≫ vX) ◁ (ΥI.hom ▷ ℓ) ⊗≫ (kX.hom ▷ (uL ≫ ℓ) ≫ kX.inv ▷ (uL ≫ ℓ)) ⊗≫ aX ◁ LN ▷ ℓ ⊗≫
            (aX ◁ ΥI.inv) ▷ (tQ ≫ ℓ) ⊗≫ (aX ≫ uX) ◁ borQ ⊗≫ 𝟙 _ := by
          rw [hexk]; bicategory
      _ = 𝟙 _ ⊗≫ aX ◁ (vX ◁ ΥI.hom ≫ LN ≫ ΥI.inv ▷ tQ) ▷ ℓ ⊗≫ (aX ≫ uX) ◁ borQ ⊗≫ 𝟙 _ := by
          rw [hck]; bicategory
      _ = _ := by
          rw [hH5]; bicategory
  have hi : aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ = 𝟙 _ := by
    rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]
  calc _ = 𝟙 _ ⊗≫ (aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ) ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) ⊗≫ 𝟙 _ := by
        rw [hi]; bicategory
    _ = 𝟙 _ ⊗≫ aX ◁ bLX.inv ▷ ℓ ⊗≫ (𝟙 _ ⊗≫ aX ◁ bLX.hom ▷ ℓ ⊗≫ (aX ≫ uX) ◁ (stlX ▷ ℓ ≫ sbn) :
        aX ≫ ((vX ≫ uX) ≫ ℓ) ⟶ (aX ≫ uX) ≫ (ℓ ≫ (rQ' ≫ (tQ ≫ ℓ)))) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (aX ◁ bLX.inv ▷ ℓ ≫ aX ◁ bLX.hom ▷ ℓ) ⊗≫ (aX ≫ uX) ◁ (σ ▷ ℓ ≫ borQ) ⊗≫ 𝟙 _ := by
        rw [key]; bicategory
    _ = _ := by
        rw [hi]; bicategory

namespace MonoidalBicategory

open Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The modification axiom of `μ` at `(U_A, s)` in letters: the interchange of `R_A` and `s` between `μ_{A,I}⁻¹` and `μ_{A,I}` is the
naturality of `a` at `(U_A, U_I, s)` backwards and the pseudonaturality of `L` at `s` under `U_A ⊗ −`. -/
theorem middleTwoUnitor_blockInterchange_runit (A : B) (s : unitObj B ⟶ unitObj B) :
    (𝟙 (A ⊗ unitObj B) ⊗ₘ s) ◁ (middleTwoUnitor A (unitObj B)).inv ≫ (blockInterchange (runit A) s).hom ≫
        (middleTwoUnitor A (unitObj B)).hom ▷ (𝟙 A ⊗ₘ s) =
      (α_ _ _ _).inv ≫ (k16Gen A (unitObj B) s).inv ▷ (𝟙 A ⊗ₘ lunit (unitObj B)) ≫ (α_ _ _ _).hom ≫
        assoc A (unitObj B) (unitObj B) ◁ (whiskerNatLeft (𝟙 A) (lunitNat s)).hom ≫ (α_ _ _ _).inv := by
  have h := middleTwoUnitor_naturality (𝟙 A) s
  have hS : (middleTwoUnitorSrcNat (𝟙 A) s).hom =
      (tensorIdLeft A (unitObj B) s).hom ▷ (runit A ⊗ₘ 𝟙 (unitObj B)) ≫ (blockInterchange (runit A) s).hom := by
    show (whiskerNatRight (runitNat (𝟙 A)) s).hom = _
    rw [whiskerNatRight_runitNat_id]
    rfl
  have hT : (middleTwoUnitorTgtNat (𝟙 A) s).hom =
      (α_ _ _ _).inv ≫ (assocNat (𝟙 A) (𝟙 (unitObj B)) s).hom ▷ (𝟙 A ⊗ₘ lunit (unitObj B)) ≫ (α_ _ _ _).hom ≫
        assoc A (unitObj B) (unitObj B) ◁ (whiskerNatLeft (𝟙 A) (lunitNat s)).hom ≫ (α_ _ _ _).inv := by
    simp only [middleTwoUnitorTgtNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [hS, hT] at h
  exact twoUnitor_modification_id_left_abs (tid := tensorIdLeft A (unitObj B) s) (an := assocNat (𝟙 A) (𝟙 (unitObj B)) s)
    (k := k16Gen A (unitObj B) s) h (by simp [k16Gen])

end MonoidalBicategory

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory Cattrace.ScalarBox

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(Q5)** `ScalarBoxSqRunit A s`: the centrality of the scalar box at `R_A`, after the reading `scalarBoxTensorLeft A I s`, is
the end of the box at the unit 0-cell under `U_A ⊗ −` followed by the box behind `R_A`. -/
theorem scalarBoxSqRunit (A : B) (s : unitObj B ⟶ unitObj B) : ScalarBoxSqRunit A s := by
  have hK : kellyTheta_g4 A =
      (rightTwoUnitor A (unitObj B)).hom ≫
        assoc A (unitObj B) (unitObj B) ◁
          ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (unitorsAgreeIso (B := B)).symm)).hom ≫
        (middleTwoUnitor A (unitObj B)).inv := by
    rw [kellyTheta_eq_K_g4]
    rfl
  have hμ := middleTwoUnitor_blockInterchange_runit A s
  rw [whiskerNatLeft_id_hom_g4] at hμ
  have hH5 := scalarBoxUnitSquare_transport_abs (tensorLeft A) (boxOfRunit_scalarBoxUnit s)
  simp only [tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at hH5
  unfold ScalarBoxSqRunit
  apply whiskerLeft_injective_of_counit (whiskerLeftEquivCounit A (rCounit (unitObj B)))
  apply whiskerLeft_injective_of_counit (assocCounit A (unitObj B) (unitObj B))
  refine scalarBoxSqRunit_abs (μ := middleTwoUnitor A (unitObj B)) (kX := k16Gen A (unitObj B) s)
    (ΥI := ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) (unitorsAgreeIso (B := B)).symm) :
      (𝟙 A ⊗ₘ runit (unitObj B)) ≅ (𝟙 A ⊗ₘ lunit (unitObj B))))
    (evalWindow_inv_boxOfRunit A (unitObj B) s) (boxOfRunit_scalarBoxNat (runit A) s)
    (kellyTheta_g4_whiskerRight A) ?hK (evalWindow_inv A (unitObj B) s) hμ ?hH5
  case hK => exact hK
  case hH5 => exact hH5

end TwoDualizableData

end Cattrace
