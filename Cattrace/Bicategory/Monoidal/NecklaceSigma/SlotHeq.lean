import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains

/-!
# The Σ-commutation library: the slot carry is the interchanger (NecklaceSigma.SlotHeq)

(G1 hand I, for the slot stars of the left leaf `rcL_sideB` — `castSq_rcLg1sBOpStep37_head1`, a slot `Z` on a pair with its event `N`
on the rest passing the strand `A` crossing over the pair — and the slot-step files that cite them.) The slot twins of SinkSlide §4:
the engine's slot carry `slotPast Z G` (NecklaceSlotMoves; the slot `Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂` on the pair passing the event `G` on
the rest) is, under `HEq`, the interchanger `blockInterchange Z G` / `interchanger Z G` — its two bookkeeping squares `κ⁻`, `κ`
(`slotPast_eq_compNat`) are casts (`isCast_slotKappaInv`, `isCast_slotKappa`) — and its source and target 1-cells are the
interchanger's up to `tensorObj_assoc`. With these four rows a slot carry enters BraidSlide's `star_core_g` exactly as a sink carry
does (DepthCores' `sink_under_strand`): `g = Z ⊗ 𝟙 R₀`, `k` the event, `hσ := heq_slotPast_inv` composed with the Gray strand law
`interchanger_tensorHom_id_id_tensorHom_heq`.

* `heq_slotLetter`: the slot letter `a• ⊙ (Z ⊗ U_R) ⊙ a` is `Z ⊗ U_R` (the twin of `heq_sinkLetter`).
* `heq_slotPast_hom`: `(slotPast Z G).hom ≈ (blockInterchange Z G).hom` (the twin of `heq_sinkBottomPast_hom`).
* `heq_slot_src`, `heq_slot_tgt`: the interchanger's source and target against the carry's (the twins of `heq_sink_src`, `heq_sink_tgt`).
* `heq_slotPast_inv`: `(slotPast Z G).inv ≈ (interchanger Z G).hom` (the twin of `heq_sinkBottomPast_inv`).

Every lemma is cast-free in SIGMA_LIB.md's sense except through the quasistrict facts it cites by name (the associator casts
`assoc_eqToHom`, `assocInv_eqToHom`, the cast squares `isCast_slotKappa`, `isCast_slotKappaInv`). Stated over a symmetric monoidal
bicategory, as the cast squares of NecklaceCasts are (SinkSlide §5's context).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace MonoidalBicategory

section SlotHeq

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The slot letter `a• ⊙ (Z ⊗ U_R) ⊙ a` is `Z ⊗ U_R` up to the casts (the slot twin of SinkSlide's `heq_sinkLetter`:
`assocInv_eqToHom`, `assoc_eqToHom`, the casts erased under `HEq`). -/
theorem heq_slotLetter {y₁ y₂ : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (R : B) :
    HEq (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) (Z ⊗ₘ 𝟙 R) := by
  rw [assocInv_eqToHom, assoc_eqToHom]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- **The slot carry is the interchanger** (the slot twin of SinkSlide's `heq_sinkBottomPast_hom`): `slotPast Z G` is the pasting of
the squares `κ⁻`, `blockInterchange Z G`, `κ` (`slotPast_eq_compNat`, `compNat_hom`); the squares `κ⁻`, `κ` are casts
(`isCast_slotKappaInv`, `isCast_slotKappa`), the associators of `B` are casts, and casts vanish under `HEq` (`heq_cast_comp`,
`heq_comp_cast`); the whiskering 1-cells `a•`, `a` are casts (`heq_eqToHom_whiskerLeft`, `heq_whiskerRight_eqToHom`). -/
theorem heq_slotPast_hom {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    HEq (slotPast Z G).hom (blockInterchange Z G).hom := by
  rw [slotPast_eq_compNat]
  simp only [compNat_hom, whiskerLeft_comp, Category.assoc]
  refine (heq_cast_comp (IsCastIso.associator _ _ _).inv _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerRight (isCast_slotKappaInv _ _ _) _) _).trans ?_
  refine (heq_cast_comp (IsCastIso.associator _ _ _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) _).trans ?_
  refine (heq_comp_cast _ (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_slotKappa _ _ _)))
      (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (IsCastIso.associator _ _ _).inv)))).trans ?_
  rw [assocInv_eqToHom, assoc_eqToHom]
  exact (heq_eqToHom_whiskerLeft _ _).trans (heq_whiskerRight_eqToHom _ _)

/-- The source of the interchanger `blockInterchange Z G`'s target — `(Z ⊗ U_R) ⊙ (U_{y₁⊗y₂} ⊗ G)`, the slot first — against the target of
the slot carry (the slot twin of SinkSlide's `heq_sink_src`: `heq_comp_congr` on `heq_slotLetter` and `heq_id_id_tensorHom`). -/
theorem heq_slot_src {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    HEq ((Z ⊗ₘ 𝟙 R) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ G))
      ((assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))) :=
  heq_comp_congr (tensorObj_assoc y₁ y₂ R) (tensorObj_assoc y₁ y₂ R) (tensorObj_assoc y₁ y₂ R') (heq_slotLetter Z R).symm
    (heq_id_id_tensorHom y₁ y₂ G)

/-- The source of the interchanger `blockInterchange Z G` — `(U_{y₁⊗y₂} ⊗ G) ⊙ (Z ⊗ U_{R'})`, the event first — against the source of
the slot carry (the slot twin of SinkSlide's `heq_sink_tgt`). -/
theorem heq_slot_tgt {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    HEq ((𝟙 (y₁ ⊗ y₂) ⊗ₘ G) ≫ (Z ⊗ₘ 𝟙 R'))
      ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ≫ (assocInv y₁ y₂ R' ≫ (Z ⊗ₘ 𝟙 R') ≫ assoc y₁ y₂ R')) :=
  heq_comp_congr (tensorObj_assoc y₁ y₂ R) (tensorObj_assoc y₁ y₂ R') (tensorObj_assoc y₁ y₂ R') (heq_id_id_tensorHom y₁ y₂ G)
    (heq_slotLetter Z R').symm

/-- **The inverse slot carry is the interchanger `Σ_{Z,G}`** (the slot twin of SinkSlide's `heq_sinkBottomPast_inv`:
`blockInterchange_inv_eq_interchanger_hom`, `Iso.heq_inv_of_heq_hom` on `heq_slotPast_hom` with the rows `heq_slot_src`, `heq_slot_tgt`). -/
theorem heq_slotPast_inv {y₁ y₂ R R' : B} (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) (G : R ⟶ R') :
    HEq (slotPast Z G).inv (interchanger Z G).hom := by
  rw [← blockInterchange_inv_eq_interchanger_hom]
  exact Iso.heq_inv_of_heq_hom (tensorObj_assoc y₁ y₂ R).symm (tensorObj_assoc y₁ y₂ R').symm (heq_slot_tgt Z G).symm
    (heq_slot_src Z G).symm (heq_slotPast_hom Z G)

end SlotHeq

end MonoidalBicategory

end Cattrace
