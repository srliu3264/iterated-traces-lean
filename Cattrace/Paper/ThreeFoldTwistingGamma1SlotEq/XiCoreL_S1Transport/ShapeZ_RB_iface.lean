import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_RB_Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ_RB_Cells

/-! # `XiCoreL_S1Transport.ShapeZ_RB_iface`: the bookkeeping row of the Z brick is the statement's `rebr` (interface)

INTERFACE (G1 worker, Z taker, 2026-10-27 11:50Z; one `sorry`, `xcLS1_tz_rowB_rebr`; prefix `xcLS1_tz_`, helpers `xcLS1_tz_rb_…`). Piece A of
the Z shape assembles G4's brick `sinkAcrossZF` as a three-row pasting `squarePaste rowB (squarePaste 𝕋 𝔼)`; the statement
(`Shapes_stmt.xcLS1_t_Z_sq`) has in that position `rebr (cross ⬝ AIn₁) (AIn₀ ⬝ tplσ)`, the bookkeeping cell of the two words. The row with its
vertical edges converted to the statement's words, `ShapeZ_RB_Defs.xcLS1_tz_rowBc`, is that `rebr` backwards. The taker replaces only the `sorry`.

## Route (every piece is a formal cell; `rebr_eq_cell`, `Cell.eval_unique`)
All pieces are structural cells between coherence words, so the identity is the uniqueness half of the bookkeeping node: write each as a
`rebr` and compose (`rebr_trans`, `rebr_symm`, `rebr_compL/R`, `rebr_whiskerL/R`, `associator_eq_rebr`, `leftUnitor_eq_rebr`,
`tensorLeftComp_eq_rebr`, `mapId_eq_rebr`, `ctxIso_rebr`), the `braids` side conditions by `simp only [Word.braids, Word.braidsAux]`/`rfl`.
* `slotKappaInv y₁ y₂ G = assocInvNat (𝟙 y₁) (𝟙 y₂) G ≪≫ wl _ (tensorIdLeft y₁ y₂ G)` is `Tools.xcLS1_t_assocInvNatR_eq_rebr (atom y₁) (atom y₂) Ew`
  (`tensorIdLeft y₁ y₂ G = tensorIsoL (mapId (y₁,y₂)) G` by `rfl`).
* `xcLS1_tz_r₂ = pentRev⁻¹ ≪≫ α⁻¹ ≪≫ wl _ (tensorIdRight a• W T)⁻¹` (`pentRev_eq_rebr`, `associator_eq_rebr`); the unit constraint `tensorIdRight`
  is the one of `Tools.xcLS1_t_assocInvNatL_eq_rebr` for the next square `assocInvNat a• U_W U_T` (`tensorIsoR u (mapId).symm`), so the two
  cancel across the `compNat` (`SlotUnitForms.compNat_conj_lower`/`compNat_conj_upper`).
* `whiskerNatRight (braidNat a• U_W) U_T`: `Tools.xcLS1_t_braidNatL_eq_rebr` for `braidNat a• U_W`, and `whiskerNatRight n (𝟙 T) =
  tensorRightComp _ _ T ≪≫ trIso n T ≪≫ (tensorRightComp _ _ T).symm` (its definition with `unitors_equal`; `tensorRightComp_eq_rebr`, `rebr_whiskerR`).
* `assocNat U_W a• U_T` is `Jump.assocNat_id_id_eq_rebr`.
* `xcLS1_tz_A₆a` (ShapeZ_E7_Defs): `sinkNestCounitF` is `Cell.compAssoc`/`whiskerLComp`/`assocUnit`/`whiskerLId`/`idComp` (its definition through
  `≪⊗≫` is that composite up to coherence: `ext; simp [bicategoricalIsoComp]; bicategory`), `pentRev_eq_rebr`, `assocCounit_eq_rebr`, the unitors.
* `whiskerNatLeft (𝟙 W) n = tlComp₂₂ W n` (`Modif.tlComp₂₂_eq_whiskerNatLeft`), and `tlComp₂₂` of a `rebr` is `Letter4.xcLS1_t_tlComp₂₂_rebr`.
* `compNat` of `rebr`s: `compNat n m = α⁻¹ ≪≫ wr n _ ≪≫ α ≪≫ wl _ m ≪≫ α⁻¹` (`compNat` unfolds), each factor a `rebr`.
* The conversions `cS`, `cT`: `tensorLeftComp_eq_rebr`, `associator_eq_rebr`, `rebr_whiskerL`, `rebr_compL/R`.
Alternatively build one `Cell (cross ⬝ AIn₁) (AIn₀ ⬝ tplσ)` mirroring the row and conclude by `rebr_eq_cell` and `Iso.ext`/`rfl` on the pieces. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section RowB
variable (y₁ y₂ W : B) (Z T Zn Zn' : Obj B) (Ew : Word Zn (Z.tensor ((Obj.atom W).tensor T))) (E'w : Word (Z.tensor T) Zn')

/-- **The bookkeeping row is the statement's `rebr`**: the `a•_{y₁,y₂}`-squares of the seven letters, pasted and converted to the statement's
words, are the bookkeeping cell of `cross ⬝ AIn₁` and `AIn₀ ⬝ tplσ`, backwards. -/
theorem xcLS1_tz_rowB_rebr :
    xcLS1_tz_rowBc y₁ y₂ W Z T Zn Zn' Ew E'w =
      (rebr (Word.comp (xcLS1_tZcross y₁ y₂ W Z T Zn Zn' Ew E'w) (xcLS1_tZAIn₁ y₁ y₂ W Zn'))
        (Word.comp (xcLS1_tZAIn₀ y₁ y₂ Zn) (xcLS1_tZtplσ y₁ y₂ W Z T Zn Zn' Ew E'w)) (xcLS1_tZ_br y₁ y₂ W Z T Zn Zn' Ew E'w)).symm := by
  rw [rebr_symm, rebr_eq_cell (xcLS1_tz_rb_cell y₁ y₂ W Z T Zn Zn' Ew E'w)]
  exact xcLS1_tz_rb_rowBc_eval y₁ y₂ W Z T Zn Zn' Ew E'w

end RowB

end

end TwoDualizableData

end Cattrace
