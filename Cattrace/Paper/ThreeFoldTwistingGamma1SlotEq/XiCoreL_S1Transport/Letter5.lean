import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5Sq

/-! # `XiCoreL_S1Transport.Letter5`: letter 5 (`s6^Z`, W shape) of the transport (T) — the instantiation of the generic W shape

G3 worker af404 (the left Ξ holder), 2026-10-27. Prefix `xcLS1_t5_`. No `sorry`. Module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter5`.

**What it does.** `xcLS1_tLet5` (Letter5_stmt) says that G4's brick `g1eBSinkWAcross4 d M N P` is the transport-and-erase square of the
station's hole-word letter `xcLS1_tL5` (nine letters, the hole-word's bracketing) between the bridges. The generic W shape `xcLS1_t_W_sq`
(Shapes_stmt, a450e; proved by G1) says the same for the generic brick `sinkAcrossWg F Z₁ Z₂ W T` and the seven-letter W TEMPLATE
`xcLS1_tWtpl` (G4's bracketing). At letter 5 the data coincide by `rfl` (`g1eBSinkWAcross4 = sinkAcrossWg d.coevDual A A* A T₅`, the
station's G4 letters `xcLS1_tG5`/`xcLS1_tF5` and associators `xcLS1_tAIn5w`/`xcLS1_tAIn4w` are the generic words `xcLS1_tWcross`/`'`,
`xcLS1_tWAIn₁`/`₀`, the sink forms `xcLS1_tσ5`/`σ4` and the merge `xcLS1_tM4` are the statement's `xcLS1_tSinkBr`/`D2`/`xcLS1_tWM₀` at the
idle rest `e = Obj.hom F Th₅` with `ι = Obj.homIdIso I Th₅`, and `Word.transport F L5g`/`Word.eraseNat L5g` of the template instance
`L5g := xcLS1_tWtpl A A* A Th₅` are `xcLS1_tW𝕋`/`xcLS1_tW𝔼`); what remains is the RESHAPING of the station's letter to the template:
* the braids facts `xcLS1_t5_br_*` and the template instance `L5g` are in `Letter5Words` (imported);
* `xcLS1_t5_rebr_fill` / `xcLS1_t5_sq_reshape` (the reshaping of the square: `rebr_subst`, `xcLS1_t_squarePaste_rebr`) are in `Letter5Sq` (imported);
* `xcLS1_t5_fold_front`/`_back`: the statement's two `rebr`s factor through the template words (`rebr_trans`, `rebr_compL`, `rebr_symm`);
* `xcLS1_t5_conj_mid`/`_outer`: the reshaping `rebr`s are absorbed by whisker exchange and the associator's naturality (plain bicategory);
* the assembly itself is the proof of `xcLS1_tLet5` in `Letter5_stmt` (a helper must not restate the frozen statement): `xcLS1_t_W_sq`
  at the station's data, then `sq_reshape`, the two conjugations, the three folds, `rfl`.

Footprint: standard axioms + the bookkeeping node (`rebr`, `rebr_transport`, `rebr_eraseNat`, `rebr_subst`) + whatever `xcLS1_t_W_sq` uses. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

set_option linter.unusedSimpArgs false

section Conj
variable {B : Type u} [Bicategory.{w, v} B]

/-- The middle of the shape with the reshaping `rebr`s `R` (fill) and `R_E` (erase) absorbed: the template's square `(p ◁ R_E ≪≫ sq ≪≫ R⁻¹ ▷ q)`
between `ℓ ◁ σ⁻¹` and `σ' ▷ E`, then `S ◁ r'`, equals `R ▷ s` followed by the station's square between `ℓ' ◁ σ⁻¹` and `σ' ▷ E'`, then
`S ◁ (R_E⁻¹ ≪≫ r')` (whisker exchange twice). -/
theorem xcLS1_t5_conj_mid {X₁ X₂ X₂' X₃ : B} {ℓ ℓ' : X₁ ⟶ X₂} (R : ℓ ≅ ℓ') {s q : X₂ ⟶ X₃} (σ : q ≅ s) {p S : X₁ ⟶ X₂'} (σ' : p ≅ S)
    {E E' Fe : X₂' ⟶ X₃} (R_E : E ≅ E') (sq : p ≫ E' ≅ ℓ' ≫ q) (r' : E ≅ Fe) :
    whiskerLeftIso ℓ σ.symm ≪≫ (whiskerLeftIso p R_E ≪≫ sq ≪≫ whiskerRightIso R.symm q).symm ≪≫ whiskerRightIso σ' E ≪≫
        whiskerLeftIso S r' =
      whiskerRightIso R s ≪≫ (whiskerLeftIso ℓ' σ.symm ≪≫ sq.symm ≪≫ whiskerRightIso σ' E' ≪≫ whiskerLeftIso S (R_E.symm ≪≫ r')) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp]
  rw [whisker_exchange_assoc R.hom σ.inv, whisker_exchange_assoc σ'.hom R_E.inv]

/-- The outer frame: `r ▷ s ≪≫ α ≪≫ a ◁ (R ▷ s ≪≫ M)` is `(r ≪≫ a ◁ R) ▷ s ≪≫ α ≪≫ a ◁ M` (the associator's naturality). -/
theorem xcLS1_t5_conj_outer {X₀ X₁ X₂ X₃ Y : B} {G : X₀ ⟶ Y} {A5 : Y ⟶ X₂} {a : X₀ ⟶ X₁} {ℓ ℓ' : X₁ ⟶ X₂} (r : G ≫ A5 ≅ a ≫ ℓ) (R : ℓ ≅ ℓ')
    (s : X₂ ⟶ X₃) {Z : X₁ ⟶ X₃} (M : ℓ' ≫ s ≅ Z) {v : X₀ ⟶ X₃} (k : a ≫ Z ≅ v) :
    whiskerRightIso r s ≪≫ α_ a ℓ s ≪≫ whiskerLeftIso a (whiskerRightIso R s ≪≫ M) ≪≫ k =
      whiskerRightIso (r ≪≫ whiskerLeftIso a R) s ≪≫ α_ a ℓ' s ≪≫ whiskerLeftIso a M ≪≫ k := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [associator_naturality_middle_assoc]
end Conj

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The statement's pair-grouping `rebr` through the ten-strand template word (`rebr_trans`). -/
theorem xcLS1_t5_fold_front (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG5 d) (xcLS1_tAIn5w d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d)) (xcLS1_tLet5_br d) =
      rebr (Word.comp (xcLS1_tG5 d) (xcLS1_tAIn5w d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_t5_L5gσ d))
          ((xcLS1_tLet5_br d).trans (braids_compL (xcLS1_tAIn4w d) (xcLS1_t5_br_σ d).symm)) ≪≫
        rebr (Word.comp (xcLS1_tAIn4w d) (xcLS1_t5_L5gσ d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d))
          (braids_compL (xcLS1_tAIn4w d) (xcLS1_t5_br_σ d)) :=
  (rebr_trans _ _ _ _ _).symm

/-- Its second factor is the reshaping `rebr` under the pair-grouping associator (`rebr_compL`). -/
theorem xcLS1_t5_fold_front_wl (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tAIn4w d) (xcLS1_t5_L5gσ d)) (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d))
        (braids_compL (xcLS1_tAIn4w d) (xcLS1_t5_br_σ d)) =
      whiskerLeftIso (xcLS1_tAIn4w d).eval (rebr (xcLS1_t5_L5gσ d) (xcLS1_tL5σ d) (xcLS1_t5_br_σ d)) :=
  rebr_compL _ _ _ _ _

/-- The statement's fired `rebr` through the erased template word: the reshaping `rebr` (inverted) then the template's. -/
theorem xcLS1_t5_fold_back (d : TwoDualizableData A) :
    rebr ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)) (xcLS1_tF5 d) (xcLS1_tLet5_brE d) =
      (rebr ((xcLS1_t5_L5g d).erase (xcLS1_t5_L5g_proper d) (xcLS1_t5_L5g_holes d)) ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d))
          (xcLS1_t5_br_erase d)).symm ≪≫
        rebr ((xcLS1_t5_L5g d).erase (xcLS1_t5_L5g_proper d) (xcLS1_t5_L5g_holes d)) (xcLS1_tF5 d) ((xcLS1_t5_br_erase d).trans (xcLS1_tLet5_brE d)) := by
  rw [rebr_symm]; exact (rebr_trans _ _ _ _ _).symm


end
end TwoDualizableData
end Cattrace
