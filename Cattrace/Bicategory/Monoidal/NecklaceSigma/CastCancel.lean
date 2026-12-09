import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase

/-!
# The Σ-commutation library, part 16: a swap undone by its reverse is a cast (`IsCast.of_cancel`)
(G4 Σ hand, 2026-10-31; for the Erase hand's SEQ-DIFF CANCEL route of the κ-squares.) When a side's Σ-swap `σ` is undone by the reverse
`σ'` of the same swap after some cast steps `κ`, and `σ'.inv` is the ordinary EQUAL head of `σ` (`CastConj σ σ'.inv`: the two spellings
of one swap on words differing by casts), the composite `σ ≫ κ ≫ σ'.hom` is a cast: with `σ'.inv = eqToHom p ≫ σ ≫ eqToHom q` the
cast `κ : b ⟶ c` is `eqToHom q` (casts between the same 1-cells agree), so the composite is `eqToHom p.symm ≫ σ'.inv ≫ σ'.hom`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B}

/-- **A swap undone by its reverse after casts is a cast**: `CastConj σ σ'.inv` and `IsCast κ` give `IsCast (σ ≫ κ ≫ σ'.hom)`. -/
theorem IsCast.of_cancel {a b c d : X ⟶ Y} {σ : a ⟶ b} {κ : b ⟶ c} {σ' : c ≅ d} (h : CastConj σ σ'.inv) (hκ : IsCast κ) :
    IsCast (σ ≫ κ ≫ σ'.hom) := by
  obtain ⟨p, q, e⟩ := h
  obtain ⟨q', rfl⟩ := hκ
  refine ⟨p.symm, ?_⟩
  have e' : σ ≫ CategoryTheory.eqToHom q' ≫ σ'.hom = CategoryTheory.eqToHom p.symm ≫ (CategoryTheory.eqToHom p ≫ σ ≫ CategoryTheory.eqToHom q) ≫ σ'.hom := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [e', ← e, Iso.inv_hom_id, Category.comp_id]

/-- The swap undone at once: `CastConj σ σ'.inv` gives `IsCast (σ ≫ σ'.hom)`. -/
theorem IsCast.of_cancel₀ {a b d : X ⟶ Y} {σ : a ⟶ b} {σ' : b ≅ d} (h : CastConj σ σ'.inv) : IsCast (σ ≫ σ'.hom) := by
  have h' := IsCast.of_cancel h (IsCast.eqToHom (rfl : b = b))
  simpa only [eqToHom_refl, Category.id_comp] using h'

end Cattrace
