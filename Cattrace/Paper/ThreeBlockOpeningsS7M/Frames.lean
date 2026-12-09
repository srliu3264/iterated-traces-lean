import Cattrace.Paper.ThreeBlockOpeningsS7M.SplitsFrames
import Cattrace.Paper.ThreeBlockOpeningsS7.SplitTools2

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.Frames`: the 1-cell frame equations of the (O°) S7° sorting (G1 hand G)

The equations between spellings of the goal's 1-cell words that the phase-B moves need (PLAN.md §8.2: frames are compared by explicit 1-cell
equations, never re-associated by `simp` inside a whisker). Generic: `s7m_core_shift` — the shifted tail `P^{mir}_{R,Y} ⊙ (E'_Y ⊗ E'_R) ⊙ R_I`
equals the unshifted one `a ⊙ (U_{R'} ⊗ bc°_Y) ⊙ b_{R',R} ⊙ E'_R` (the braid's naturality (QS.2) at the closing word, the associators and unitors
being casts); every letter whose right frame carries `cyclicShiftMirror` is "unshifted" by it before it is moved. Instances: the prefixes and
tails of the LEFT atoms (`s7m_frame_*`), proved in the cast normal form (G2's `s7_id_tensorObj_tensorHom`, `tensorHom_assoc`, `tensorHom_id`,
`id_tensorHom`, `id_tensorHom_comp`, `comp_tensorHom_id`, the cast forms of the constraint cells; PLAN.md §8.16) or by the rebracketing laws (`tensorHom_assoc_comp_assoc`, `tensorHom_assoc_comp_assocInv`,
`id_tensorHom_comp`, `id_tensorHom_comp_lunit`, `tensorHom_id_comp_runit`, `tensorHom_eq_comp`) and the cast forms of the constraint cells. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory


section Core
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R Y : B} (dR : ShadowDatum .upper R) (dY : ShadowDatum .upper Y)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The shift unshifted.** `P^{mir}_{R,Y} ⊙ (E'_Y ⊗ E'_R) ⊙ R_I = a_{R',Y,Y'⊗R} ⊙ (U_{R'} ⊗ bc°_Y R) ⊙ b_{R',R} ⊙ E'_R`: the braid `b_{R',Y⊗(Y'⊗R)}`
of the mirrored cyclic shift passes the closing word `bc°_Y R = a• ⊙ (E'_Y ⊗ U_R) ⊙ L_R` by (QS.2) (`braid_natural_id_fst`), the rest is casts. -/
theorem s7m_core_shift :
    cyclicShiftMirror R dR.dual Y dY.dual ≫ (dY.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) =
      assoc dR.dual Y (dY.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dY.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev := by
  rw [reassoc_of% (braid_natural_id_fst (dY.blockCloseMirror R))]
  simp only [cyclicShiftMirror, ShadowDatum.blockCloseMirror, Category.assoc, comp_tensorHom_id, tensorHom_eq_comp dY.ev dR.ev]
  congr 1; congr 1
  rw [← lunit_unit_eq_runit_unit, id_tensorHom_comp_lunit, tensorHom_id_id_assoc]
  simp only [ShadowSide.pair, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id,
    eqToHom_trans_assoc, Category.assoc]

end Core

section Left
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The merged coevaluations of `L2`'s frame unmerged (`tensorHom_eq_comp`): `L2`'s prefix in `L3`'s spelling. -/
theorem s7m_frame_L2pre :
    (dR.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) =
      (dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) := by
  rw [tensorHom_eq_comp dR.coev dP.coev, Category.assoc]

/-- `L1`'s prefix `C'_R ⊙ (U_{R'} ⊗ R•_R) ⊙ a•_{R',R,I}` is `L3`'s prefix `R•_I ⊙ (C'_R ⊗ U_I)` (unit naturality, casts). -/
theorem s7m_frame_L1pre :
    dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B) =
      runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B)) := by
  have h := tensorHom_id_comp_runit dR.coev
  rw [runit_eqToHom, runit_eqToHom, comp_eqToHom_iff] at h
  rw [h]
  simp only [ShadowSide.pair, runitInv_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The unshifted tail of `L3` is the tail after `L2` (its (D-ii) letter's target spelling). -/
theorem s7m_frame_L3tail :
    (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫
        braid dR.dual R ≫ dR.ev =
      assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫
        (𝟙 (dR.dual ⊗ (P ⊗ dP.dual)) ⊗ₘ Q) ≫ ((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 R) ≫ assoc dR.dual (unitObj B) R ≫
        (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev := by
  simp only [ShadowDatum.blockCloseMirror, id_tensorHom_comp, Category.assoc]
  rw [← id_tensorHom_id dR.dual P, reassoc_of% (tensorHom_assoc_comp_assoc (𝟙 dR.dual) (𝟙 P) (𝟙 dP.dual ⊗ₘ Q))]
  rw [← id_tensorHom_id dR.dual (P ⊗ dP.dual), ← reassoc_of% (tensorHom_assoc_comp_assocInv (𝟙 dR.dual) (𝟙 (P ⊗ dP.dual)) Q)]
  rw [reassoc_of% (tensorHom_assoc_comp_assoc (𝟙 dR.dual) dP.ev (𝟙 R))]
  rw [← reassoc_of% (id_tensorHom_comp dR.dual (𝟙 P ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) (assocInv P dP.dual R)),
    tensorHom_assoc_comp_assocInv (𝟙 P) (𝟙 dP.dual) Q, id_tensorHom_id, id_tensorHom_comp]
  simp only [assoc_eqToHom, assocInv_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The tail of `L1` is the source tail of `L2` (its (D-ii) letter's source spelling). -/
theorem s7m_frame_L1tail :
    assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 dR.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫
        (𝟙 dR.dual ⊗ₘ lunit P) ≫ (𝟙 dR.dual ⊗ₘ Q) ≫ braid dR.dual R ≫ dR.ev =
      assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫
        ((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q) ≫ assoc dR.dual (unitObj B) R ≫
        (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev := by
  rw [← id_tensorHom_id dR.dual (unitObj B), reassoc_of% (tensorHom_assoc_comp_assoc (𝟙 dR.dual) (𝟙 (unitObj B)) Q),
    ← reassoc_of% (tensorHom_assoc_comp_assocInv (𝟙 dR.dual) dP.ev (𝟙 P))]
  rw [← reassoc_of% (id_tensorHom_comp dR.dual (𝟙 (unitObj B) ⊗ₘ Q) (lunit R)), id_tensorHom_comp_lunit, id_tensorHom_comp]
  simp only [assoc_eqToHom, assocInv_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **FRAME EQ (f, L4).** `f`'s prefix (`L3`'s target spelling, `C'_R ⊗ U_I ⊙ ((U_{R'} ⊗ F) ⊗ U_I) ⊙ (U_{R'⊗P} ⊗ C'_P)`) is `L4`'s word up to the
`P`-coevaluation, with `F = M ⊙ T_S ⊙ N` opened as `L4`'s letter spells it (cast normal form). -/
theorem s7m_frame_fL4 :
    (dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 dR.dual ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) =
      runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B) ≫
        ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ dS.coev) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair,
    s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **FRAME EQ (L4, L5).** `L4`'s target word up to the `P`-coevaluation is `L5`'s source word up to it (`C'_R ⊗ C'_S` unmerged by
`tensorHom_eq_comp`, the rest cast normal form). -/
theorem s7m_frame_L4L5 :
    runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B) ≫
        (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) =
      runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S ≫
        ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 S) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ N) ≫ assoc dR.dual (unitObj B) P ≫
        (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) := by
  rw [tensorHom_eq_comp dR.coev dS.coev]
  simp only [ShadowSide.pair, tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_comp,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **FRAME EQ (L5, L6).** `L5`'s target word up to the `P`-coevaluation is `L6`'s source word up to it (the box pair
`(U_{R'} ⊗ M) ⊗ (U_{S'} ⊗ N)` split by `tensorHom_eq_comp`, `bc°_S P` opened, the rest cast normal form). -/
theorem s7m_frame_L5L6 :
    runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S ≫
        (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P) ≫ assoc dR.dual (unitObj B) P ≫
        (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) =
      (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ
            𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) := by
  rw [tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)]
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror, tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id,
    id_tensorHom_comp, comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom,
    runitInv_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]

end Left
end ShadowDatum
end Cattrace
