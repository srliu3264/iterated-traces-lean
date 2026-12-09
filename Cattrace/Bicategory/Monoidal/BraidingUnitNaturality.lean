import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.SlotGenericCells

/-!
# Naturality of `R^•_X ≅ L^•_X ⊙ b_{I,X}`, and its value at `I`

DAG node `lem_braiding_unit_runit_inv_natural`. Two bricks for the slot-generic cells of
`Cattrace.Bicategory.Monoidal.SlotGenericCells` (DAG node `lem_slot_generic_cells_decompose`), about the
isomorphism `m_X := runitInv_iso_lunitInv_braidUnit X : R^•_X ≅ L^•_X ⊙ b_{I,X}` of
`Cattrace.Bicategory.Monoidal.BraidingUnit` (DAG node `lem_braiding_unit`), the 1-cell form of the
invertible modification `u_X : b_{I,X} ⊙ R_X ≅ L_X` with both unitors inverted:

* (U1) `runitInv_iso_lunitInv_braidUnit_natural`: `m` is a modification between the pseudonatural
  prefixes `X ↦ R^•_X` (naturality `runitInvNatIso f`) and `X ↦ L^•_X ⊙ b_{I,X}` (naturality
  `compNat (lunitInvNatIso f) (braidNat (𝟙 I) f)`), i.e. for every `f : X ⟶ X'`,
  `(f ◁ m_{X'}) ; (L^•⊙b)_f = (R^•)_f ; (m_X ▷ (f ⊗ U))`. This is the field `hm` of
  `SlotCell.ofModification runitInvPrefix _ m`.
* (U2) `lunitInvIsoRunitInv_comp_braidUnitInv`: at `X = I`, `υ^•_I ; m_I = (L^•_I ◁ β_I ; r°)⁻¹`, where
  `υ^•_I = lunitInvIsoRunitInv : L^•_I ≅ R^•_I` is `υ_I` transported to the adjoint inverses and
  `β_I : b_{I,I} ≅ U_{I⊗I}` is `braidUnitBetaIso`.

## Proofs

(U1) `m_X` is the variation (V1) along `L_X` of the variation (V4) along `R_X` of `u_X⁻¹`
(`runitInv_iso_lunitInv_braidUnit = varSrcFirst ε^L_X (varTgtLast η^R_X u_X⁻¹)`). The modification axiom
of `u` is `braidUnitU_naturality` (`IsModif (compNat (braidNat (𝟙 I) f) (runitNat f)) (lunitNat f) u_{X'} u_X`),
those of the unit `η^R` and the counit `ε^L` are `runitUnit_isModif`, `lunitCounit_isModif`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`), and the calculus of
`Cattrace.Bicategory.ComponentModification` (`IsModif.symm`, `whiskerLeft`, `whiskerRight`, `associator`,
`leftUnitor_inv`, `rightUnitor`, `comp`) transports the axiom through the two variations factor by
factor: the squares compose by `compNat` exactly as the 1-cells do, and the resulting squares are
`runitInvNatIso f` and `compNat (lunitInvNatIso f) (braidNat (𝟙 I) f)`.

(U2) Both sides unfold to composites of `η^R_I`, `υ_I⁻¹`, `u_I⁻¹`, `(η^R_I)⁻¹` and structural cells of `B`
under `L^•_I ◁ −`: the left side is `υ^•_I = r°⁻¹ ; (L^• ◁ η^R) ; a⁻¹ ; ((L^• ◁ υ⁻¹) ▷ R^•) ; (ε^L ▷ R^•) ; l°`
(`Cattrace.fullMate`) followed by `m_I = l°⁻¹ ; ((ε^L)⁻¹ ▷ R^•) ; a ; (L^• ◁ ((u_I⁻¹ ▷ R^•) ; a ; (b ◁ (η^R)⁻¹) ; r°))`,
in which `ε^L` cancels against `(ε^L)⁻¹`; the right side is `r°⁻¹ ; (L^• ◁ β_I⁻¹)` with
`β_I⁻¹ = rightCancel η^R θ_I⁻¹` and `θ_I⁻¹ = l° ; υ⁻¹ ; u_I⁻¹` (`braidUnitBetaIso`, `braidUnitThetaIso`,
`Bicategory.rightCancel`). After the cancellation the two sides have the same atoms in the same order
and differ by structural cells only (coherence of `B`, the `bicategory` tactic).

## Conventions

As in `Cattrace.Bicategory.Monoidal.BraidingUnit`: `f ≫ g` is the paper's `f ⊙ g`, `≫` of 2-cells is
vertical composition, `◁`, `▷` the whiskerings, `α_`, `λ_`, `ρ_` the structural cells of `B`,
`I := unitObj B`, `X ⊗ f := 𝟙 X ⊗ₘ f`; `runitInv X = R^•_X`, `lunitInv X = L^•_X`, `braid I X = b_{I,X}`,
`braidNat (𝟙 I) f : (𝟙 I ⊗ₘ f) ≫ braid I X' ≅ braid I X ≫ (f ⊗ₘ 𝟙 I)`, `compNat` the naturality square of a
composite (`Cattrace.MonoidalBicategory.compNat`), `runitInvNatIso f`, `lunitInvNatIso f` the naturality
squares of `R^•`, `L^•` (`Cattrace.Bicategory.Monoidal.SlotGenericCells`). The statements are those
consumed by the slot-generic planner and are kept verbatim.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- (U1) The modification axiom of `m_X = runitInv_iso_lunitInv_braidUnit X : R^•_X ≅ L^•_X ⊙ b_{I,X}` at
`f : X ⟶ X'`, in the `IsModif` form: `(f ◁ m_{X'}) ; compNat (L^•)_f b_{(𝟙 I, f)} = (R^•)_f ; (m_X ▷ (f ⊗ U))`.
It is the field `hm` of `SlotCell.ofModification runitInvPrefix _ (fun X => m_X.hom)` (DAG node
`lem_braiding_unit_runit_inv_natural` (U1)). Proof: the axiom `braidUnitU_naturality` of `u`, inverted
(`IsModif.symm`), transported through the variation (V4) along `R_X` (`whiskerRight` by `(R^•)_f`,
`associator`, `whiskerLeft` by the inverted unit axiom `runitUnit_isModif`, `rightUnitor`), then through
the variation (V1) along `L_X` (`leftUnitor_inv`, `whiskerRight` by the inverted counit axiom
`lunitCounit_isModif`, `associator`, `whiskerLeft`). -/
theorem runitInv_iso_lunitInv_braidUnit_natural {X X' : B} (f : X ⟶ X') :
    f ◁ (runitInv_iso_lunitInv_braidUnit X').hom ≫
        (compNat (lunitInvNatIso f) (braidNat (𝟙 (unitObj B)) f)).hom =
      (runitInvNatIso f).hom ≫ (runitInv_iso_lunitInv_braidUnit X).hom ▷ (f ⊗ₘ 𝟙 (unitObj B)) := by
  -- the modification axiom of `u`, as an `IsModif`
  have hu : IsModif (compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f)) (lunitNat f)
      (braidUnitUIso X').hom (braidUnitUIso X).hom :=
    braidUnitU_naturality f
  -- (V4): `lunitRunitInv_iso_braidUnit X = varTgtLast η^R_X u_X⁻¹ : L_X ⊙ R^•_X ≅ b_{I,X}`
  have h₁ : IsModif (compNat (lunitNat f) (runitInvNatIso f)) (braidNat (𝟙 (unitObj B)) f)
      (lunitRunitInv_iso_braidUnit X').hom (lunitRunitInv_iso_braidUnit X).hom :=
    (hu.symm.whiskerRight (runitInvNatIso f)).comp
      ((IsModif.associator (braidNat (𝟙 (unitObj B)) f) (runitNat f) (runitInvNatIso f)).comp
        ((IsModif.whiskerLeft (braidNat (𝟙 (unitObj B)) f) (runitUnit_isModif f).symm).comp
          (IsModif.rightUnitor (braidNat (𝟙 (unitObj B)) f))))
  -- (V1): `runitInv_iso_lunitInv_braidUnit X = varSrcFirst ε^L_X (lunitRunitInv_iso_braidUnit X)`
  have h₂ : IsModif (runitInvNatIso f) (compNat (lunitInvNatIso f) (braidNat (𝟙 (unitObj B)) f))
      (runitInv_iso_lunitInv_braidUnit X').hom (runitInv_iso_lunitInv_braidUnit X).hom :=
    (IsModif.leftUnitor_inv (runitInvNatIso f)).comp
      (((lunitCounit_isModif f).symm.whiskerRight (runitInvNatIso f)).comp
        ((IsModif.associator (lunitInvNatIso f) (lunitNat f) (runitInvNatIso f)).comp
          (IsModif.whiskerLeft (lunitInvNatIso f) h₁)))
  exact h₂

set_option backward.isDefEq.respectTransparency false in
/-- (U2) At `X = I`: `υ^•_I ; m_I = (braidUnitLunitInvIso)⁻¹`, i.e. `υ_I` transported to the adjoint
inverses (`lunitInvIsoRunitInv : L^•_I ≅ R^•_I`) followed by `m_I : R^•_I ≅ L^•_I ⊙ b_{I,I}` is the inverse
of `L^•_I ◁ β_I ; r° : L^•_I ⊙ b_{I,I} ≅ L^•_I` (DAG node `lem_braiding_unit_runit_inv_natural` (U2)).
Proof: unfold `fullMate`, `varSrcFirst`, `varTgtLast`, `rightCancel` and `braidUnitThetaIso`; the counit
`ε^L_I` of `υ^•_I` cancels against `(ε^L_I)⁻¹` of `m_I`; what remains on both sides is
`L^•_I ◁ (η^R_I ; (υ_I⁻¹ ▷ R^•_I) ; (u_I⁻¹ ▷ R^•_I) ; a ; (b_{I,I} ◁ (η^R_I)⁻¹) ; r°)` up to structural cells
(coherence of `B`). -/
theorem lunitInvIsoRunitInv_comp_braidUnitInv :
    (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv (B := B)).hom ≫
        (runitInv_iso_lunitInv_braidUnit (unitObj B)).hom =
      (braidUnitLunitInvIso (B := B)).inv := by
  rw [runitInv_iso_lunitInv_braidUnit_hom]
  simp only [Cattrace.MonoidalBicategory.lunitInvIsoRunitInv, fullMate, braidUnitLunitInvIso,
    braidUnitBetaIso, Bicategory.rightCancelIso, Bicategory.rightCancel, braidUnitThetaIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  bicategory

end Cattrace.BraidedMonoidalBicategory
