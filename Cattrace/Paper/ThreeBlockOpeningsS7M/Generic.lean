import Cattrace.Paper.ThreeBlockOpeningsS7.SplitTools
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.Generic`: generic lemmas of the (O°) S7° sorting missing from the lower's families (G1 hand G)

`CastWord₂.s7m_merge_eq`: a two-letter cast word read as a MERGE equation with a continuation (the reverse of `CastWord₂.eq`/`eq_reassoc`:
the two letters with a cast between them, followed by `κ`, equal the one letter `θ` between its own casts, followed by `κ`) — the `simp only`
form of the assembly for the (C) merges (R6 · R7 into `Σ_{𝟙R'⊗M, k₇ ⊙ k₆}⁻¹`, `o · l` into `Σ_{𝟙R'⊗E'_S, (E'_P ⊗ U_P) ⊙ L_P ⊙ Q}` before the
hexagon). Stated here once; G2 may take it into its generic layer. -/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
section Generic
variable {B : Type u} [Bicategory.{w, v} B]

/-- Two letters with a cast between them, then `κ`, are the one letter `θ` of their cast word between its casts, then `κ`. -/
theorem CastWord₂.s7m_merge_eq {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂}
    (h : CastWord₂ θ L₁ L₂) (q : b₁ = a₂) {e : X ⟶ Y} (κ : b₂ ⟶ e) :
    L₁ ≫ eqToHom q ≫ L₂ ≫ κ = eqToHom h.choose.symm ≫ θ ≫ eqToHom h.choose_spec.choose_spec.choose.symm ≫ κ := by
  have e := h.choose_spec.choose_spec.choose_spec
  have e' : eqToHom h.choose.symm ≫ θ ≫ eqToHom h.choose_spec.choose_spec.choose.symm ≫ κ =
      eqToHom h.choose.symm ≫ (eqToHom h.choose ≫ L₁ ≫ eqToHom h.choose_spec.choose ≫ L₂ ≫
        eqToHom h.choose_spec.choose_spec.choose) ≫ eqToHom h.choose_spec.choose_spec.choose.symm ≫ κ := by
    rw [← e]
  rw [e']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Generic

section GenericBraid
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The braid with a unit strand on its second argument, followed by any cast: `b_{X, I ⊗ Y} ⊙ [cast] = [cast] ⊙ b_{X,Y} ⊙ [cast]`
((QS.2) at `L_Y`, the unitor a cast) — the `simp only` form for the tails `… ⊙ b_{R', I ⊗ R} ⊙ a ⊙ (U_I ⊗ E'_R) ⊙ R_I` of the slid R8
against the LEFT's `… ⊙ (U_{R'} ⊗ L_R) ⊙ b_{R',R} ⊙ E'_R`. -/
theorem s7m_braid_unit_snd_assoc (X Y : B) {Z : B} (p : (unitObj B ⊗ Y) ⊗ X = Z) {T : B} (κ : Z ⟶ T) :
    braid X (unitObj B ⊗ Y) ≫ eqToHom p ≫ κ =
      eqToHom (congrArg (X ⊗ ·) (unit_tensorObj Y)) ≫ braid X Y ≫ eqToHom ((congrArg (· ⊗ X) (unit_tensorObj Y)).symm.trans p) ≫ κ := by
  subst p
  have h := (braid_natural_id_fst (X := X) (lunit Y)).symm
  rw [lunit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, comp_eqToHom_iff] at h
  rw [h]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]

end GenericBraid

section GenericDiii
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
open MonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **(D-iii) as a one-letter cast word**: `Σ_{f ⊗ U_Z, k}` conjugated by the casts `(X ⊗ Z) ⊗ Y = X ⊗ (Z ⊗ Y)` is `Σ_{f, U_Z ⊗ k}`
(`interchanger_tensorHom_id_id_tensorHom_eqToHom_conj`) — the middle-strand law that matches the LEFT's `b`, `d`, `l` (first argument
`f ⊗ U_Z`, from L6's (C-left) split and L7) with the RIGHT's (second argument `U_Z ⊗ k`, from R2's and R3's (C-right) splits). -/
theorem s7m_diii {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    CastWord₁ ((eqToHom (tensorObj_assoc X Z Y).symm ◁ (interchanger (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y'))
      (interchanger f (𝟙 Z ⊗ₘ k)).hom :=
  CastWord₁.of_eq (interchanger_tensorHom_id_id_tensorHom_eqToHom_conj f Z k)

end GenericDiii
end Cattrace
