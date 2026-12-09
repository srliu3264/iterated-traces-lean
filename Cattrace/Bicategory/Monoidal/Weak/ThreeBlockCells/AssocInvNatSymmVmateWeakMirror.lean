import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# `a`'s naturality cell as the vertical mate of `a•`'s — the mirror of `assocInvNat_symm_eq_vmate_weak`

Toolkit brick for region R4° of the residue (O°) (DAG node `lem_three_block_openings_residue_mirror_transcription`; no node of its own, as its
lower twin `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak`). The lower lemma reads the naturality cell of `a•` as the
vertical mate of that of `a` along the counit at the source and the unit at the target. Under the mirror dictionary (`a ↔ a•` with the letters
reversed, hence the adjunction `a• ⊣ a` with unit `ε⁻¹` and counit `η⁻¹`) its mirror reads the naturality cell of `a` as the vertical mate of that
of `a•` along `(assocUnit …).symm` at the source and `(assocCounit …).symm` at the target. It is NOT the lower lemma read backwards: the mate is
taken along the other adjunction, and the proof uses the modification axiom of the UNIT (`assocUnit_isModif`) and the inverted left triangle
(`assocCounit_inv_assocUnit_inv_right`) where the lower proof uses the counit's axiom and the right triangle. Cited by the mirror of
`assocCounit_inv_last_pair` (`AssocCounitLastPair`). Binder `[MonoidalBicategoryWeak B]`; no cast.
G2 hand o5, 2026-12-02.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `assocInvNat_symm_eq_vmate_weak` (`AssocInvNatSymmVmateWeak`): `a`'s naturality cell at `(h, g, f)` is the vertical mate of `a•`'s,
along the inverted unit `(assocUnit Z Y X).symm : a ⊙ a• ≅ 𝟙` at the source and the inverted counit `(assocCounit Z' Y' X').symm : 𝟙 ≅ a• ⊙ a` at
the target. Proof: `eq_vmate_of_whiskerRight`, whose triangle hypothesis is `assocCounit_inv_assocUnit_inv_right Z' Y' X'` and whose closing
equation is the modification axiom of the unit, `assocUnit_isModif h g f`, solved for `a ◁ assocInvNat`. -/
theorem assocInvNat_symm_eq_vmate_weak_mirror {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat h g f).symm =
      vmate (assocUnit Z Y X).symm (assocCounit Z' Y' X').symm (assocInvNat h g f).symm := by
  apply eq_vmate_of_whiskerRight (assocUnit Z Y X).symm (assocCounit Z' Y' X').symm (assocUnit Z' Y' X').symm
  · have t := assocCounit_inv_assocUnit_inv_right Z' Y' X'
    simp only [Iso.symm_hom]
    rw [← t]
    bicategory
  · have e := (assocUnit_isModif h g f).eq
    rw [idNat_hom, compNat_hom] at e
    have e' : (α_ _ _ _).hom ≫ assoc Z Y X ◁ (assocInvNat h g f).hom ≫ (α_ _ _ _).inv =
        (assocNat h g f).inv ▷ assocInv Z' Y' X' ≫ (α_ _ _ _).hom ≫ ((h ⊗ₘ g) ⊗ₘ f) ◁ (assocUnit Z' Y' X').inv ≫
          (ρ_ _).hom ≫ (λ_ _).inv ≫ (assocUnit Z Y X).hom ▷ ((h ⊗ₘ g) ⊗ₘ f) := by
      simp only [Category.assoc] at e
      rw [← e]
      simp only [whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
    simp only [Iso.symm_hom, Iso.symm_inv]
    rw [reassoc_of% e']
    simp only [hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

end Cattrace.MonoidalBicategory
