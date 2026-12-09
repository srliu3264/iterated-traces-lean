import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools

/-! # `XiLAssemblyCoreSegBTools`: the generic shapes of the SEG-B reordering (`xlc_segB`)

G2 hand (hand-off from the G3 left holder), 2026-10-31; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBTools`
(prefix `xlc_`; fully proved). SEG-B's left side is a chain of adjacent passes in the ungrouped 23-event frame; it is brought into the right side's
order by three kinds of elementary moves, each one lemma over abstract 1-cells and isos of any bicategory (instantiated by `exact`, which unifies
through `Word.eval`/`Obj.eval`): the commutation of two passes on disjoint factors (shape P of `XiLAssemblyCoreSegLTools`, `xlc_passBefore`), the
inverse of a pass (`xlc_pass_symm`: the landed "undo" steps are `(U_k).symm`), the braid relation of three pairwise passes (from the hexagon of their bricks, the library's `srcBottomPast_swap`/`sinkBottomPast_swap`; the
bridge lemmas follow once the cells are generated), and the cancellation of an inverse pair (`xlc_cancel_pair`). -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace TwoDualizableData

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- A pass written on the first two factors of a rest `R`, as the chains write it. -/
abbrev xlc_pass {o₀ o₁ o₁' o₂ o₃ : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {a' : o₀ ⟶ o₁'} {b' : o₁' ⟶ o₂} (θ : a ≫ b ≅ a' ≫ b') (R : o₂ ⟶ o₃) :
    a ≫ (b ≫ R) ≅ a' ≫ (b' ≫ R) :=
  (α_ a b R).symm ≪≫ whiskerRightIso θ R ≪≫ α_ a' b' R

/-- The inverse of a pass is the pass of the inverse brick. -/
theorem xlc_pass_symm {o₀ o₁ o₁' o₂ o₃ : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {a' : o₀ ⟶ o₁'} {b' : o₁' ⟶ o₂} (θ : a ≫ b ≅ a' ≫ b')
    (R : o₂ ⟶ o₃) : (xlc_pass θ R).symm = xlc_pass θ.symm R := by
  ext; simp [xlc_pass]

/-- The cancellation of an inverse pair in a chain. -/
theorem xlc_cancel_pair {a b : C} {f g h : a ⟶ b} (U : f ≅ g) (R : f ≅ h) : U ≪≫ (U.symm ≪≫ R) = R := by
  rw [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]

/-- A local equation of two consecutive cells, placed in a right-nested chain. -/
theorem xlc_swap_in {a b : C} {f g h k : a ⟶ b} {X : f ≅ g} {Y : g ≅ h} {X' : f ≅ k} {Y' : k ≅ h} (e : X ≪≫ Y = X' ≪≫ Y')
    {l : a ⟶ b} (R : h ≅ l) : X ≪≫ (Y ≪≫ R) = X' ≪≫ (Y' ≪≫ R) := by
  rw [← Iso.trans_assoc, e, Iso.trans_assoc]

/-- A local equation of three consecutive cells, placed in a right-nested chain. -/
theorem xlc_yb_in {a b : C} {f g h i k m : a ⟶ b} {X : f ≅ g} {Y : g ≅ h} {Z : h ≅ i} {X' : f ≅ k} {Y' : k ≅ m} {Z' : m ≅ i}
    (e : X ≪≫ Y ≪≫ Z = X' ≪≫ Y' ≪≫ Z') {l : a ⟶ b} (R : i ≅ l) : X ≪≫ (Y ≪≫ (Z ≪≫ R)) = X' ≪≫ (Y' ≪≫ (Z' ≪≫ R)) := by
  rw [← Iso.trans_assoc, ← Iso.trans_assoc, Iso.trans_assoc X, e, ← Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]

/-- Rewriting under a prefix cell. -/
theorem xlc_under {a b : C} {f g h : a ⟶ b} (P : f ≅ g) {X Y : g ≅ h} (e : X = Y) : P ≪≫ X = P ≪≫ Y := by rw [e]

/-- The cancellation of an inverse pair placed in a chain (the pass and its inverse written as `xlc_pass` of inverse bricks). -/
theorem xlc_cancel_in {a b : C} {f g h : a ⟶ b} {U : f ≅ g} {V : g ≅ f} (e : V = U.symm) (R : f ≅ h) : U ≪≫ (V ≪≫ R) = R := by
  rw [e, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]

/-- The cancellation of an inverse pair at the end of a chain. -/
theorem xlc_cancel_end {a b : C} {f g h : a ⟶ b} {U : g ≅ h} {V : h ≅ g} (e : V = U.symm) (X : f ≅ g) : X ≪≫ (U ≪≫ V) = X := by
  rw [e, Iso.self_symm_id, Iso.trans_refl]

end Generic

end TwoDualizableData

end Cattrace
