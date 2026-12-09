import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.HoleFree
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Lifts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandEraseRebr

/-! # `XiCoreL_S1Transport.Letter6`: helpers of letter 6 (`s7`) of the transport (T), and the reshaping of a letter

G3 worker a450e, 2026-10-27 09:30Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letter6`; no `sorry`; prefix `xcLS1_t`.
Shared with the takers of letters 1, 2, 3, 5:

* **`xcLS1_t_squarePaste_rebr`** — the transport-and-erase square of a hole-word `w₁` is that of any braids-equal hole-word `w₂` (same source and target),
  conjugated by the bookkeeping cells: `squarePaste (transport f w₁) (eraseNat w₁) = whiskerLeftIso (s.hom f ≫ ε_s) (rebr w₁.erase w₂.erase) ≪≫
  squarePaste (transport f w₂) (eraseNat w₂) ≪≫ whiskerRightIso (rebr (w₁.fill X) (w₂.fill X)).symm (t.hom f ≫ ε_t)` (`rebr_transport`, `rebr_eraseNat`; the
  middle `rebr` at the unit filling cancels). With it a letter `xcLS1_tLk` of the station is replaced by a G4-shaped hole-word (the same braids); the `rebr`
  at the `fill` boundary goes to the ten strands by `rebr_subst`.
* The braid facts of letter 6 against its G4-shaped form `xcLS1_tL6g = whiskerL (atom none) (xcLS1_tE7w)` (HoleFree): at the pair filling, at the unit
  filling, and the erased letter against G4's fired `s7`.
* **The assembly of letter 6** (`Letter6_stmt.xcLS1_tLet6`, proved 2026-10-27 08:55Z): `xcLS1_t_hf0_inner`/`xcLS1_t_hf0_assemble` — the uniform letter
  statement at a hole-free letter of depth 0 follows from HoleFree's `xcLS1_t_holeFree_sq` once the station letter is reshaped to the G4-shaped one
  (`xcLS1_t_squarePaste_rebr`, `xcLS1_tL6g_transport`, `xcLS1_tL6g_eraseNat`): abstract 1-cells, whisker exchange, the associator's naturality.
  `xcLS1_tL6_kappa` — the letter's first `rebr` followed by the reshaping `rebr` carried to the ten strands (`xcLS1_tL6gσ`; `rebr_subst`) is `slotKappaInv`
  (`rebr_compL`, `rebr_trans`, `Cell.assocInvNatR` via `xcLS1_t_assocInvNatR_eq_rebr`). The proof of `xcLS1_tLet6` is then four rewrites and `exact`.
  Footprint of `xcLS1_tLet6`: the standard axioms, the bookkeeping node (`rebr`), `rebr_transport`, `rebr_eraseNat` (through `xcLS1_t_squarePaste_rebr`)
  and `rebr_subst` (once, in `xcLS1_tL6_kappa`); `#print axioms` shows `propext, sorryAx, Classical.choice, Quot.sound`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- **Reshaping a letter**: the transport-and-erase square of a hole-word `w₁` is that of any braids-equal hole-word `w₂`, conjugated by the
bookkeeping cells (`rebr_transport`, `rebr_eraseNat`; the middle `rebr` at the unit filling cancels). -/
theorem xcLS1_t_squarePaste_rebr {X : B} (f : X ⟶ unitObj B) {s t : Obj (Option B)} (w₁ w₂ : Word s t) (hp₁ : w₁.Proper) (hp₂ : w₂.Proper)
    (h : s.holes ≤ 1) (hX : (w₁.fill X).braids = (w₂.fill X).braids) (hI : (w₁.fill (unitObj B)).braids = (w₂.fill (unitObj B)).braids)
    (hE : (w₁.erase hp₁ h).braids = (w₂.erase hp₂ h).braids) :
    squarePaste (Word.transport f w₁) (Word.eraseNat w₁ hp₁ h) =
      whiskerLeftIso (s.hom f ≫ s.eraseHom) (rebr (w₁.erase hp₁ h) (w₂.erase hp₂ h) hE) ≪≫
        squarePaste (Word.transport f w₂) (Word.eraseNat w₂ hp₂ h) ≪≫
        whiskerRightIso (rebr (w₁.fill X) (w₂.fill X) hX).symm (t.hom f ≫ t.eraseHom) := by
  have hT := rebr_transport f w₁ w₂ hX hI
  have hE' := rebr_eraseNat w₁ w₂ hp₁ hp₂ h hE hI
  have hE1 : (Word.eraseNat w₁ hp₁ h).hom =
      s.eraseHom ◁ (rebr (w₁.erase hp₁ h) (w₂.erase hp₂ h) hE).hom ≫ (Word.eraseNat w₂ hp₂ h).hom ≫
        (rebr (Word.fill (unitObj B) w₁) (Word.fill (unitObj B) w₂) hI).inv ▷ t.eraseHom := by
    rw [← Category.assoc, hE', Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  have hT1 : (Word.transport f w₁).hom =
      Obj.hom f s ◁ (rebr (Word.fill (unitObj B) w₁) (Word.fill (unitObj B) w₂) hI).hom ≫ (Word.transport f w₂).hom ≫
        (rebr (Word.fill X w₁) (Word.fill X w₂) hX).inv ▷ Obj.hom f t := by
    rw [← Category.assoc, hT, Category.assoc, hom_inv_whiskerRight, Category.comp_id]
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [hE1, hT1]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, associator_inv_naturality_middle_assoc,
    xcLS1_t_wlwr_inv_hom_assoc]
  bicategory

variable {A : B}

set_option linter.unusedSimpArgs false   -- the braid proofs share one `simp` set

theorem xcLS1_tL6_br_pair (d : TwoDualizableData A) :
    (Word.fill (A ⊗ d.dual) (xcLS1_tL6 d)).braids = (Word.fill (A ⊗ d.dual) (xcLS1_tL6g d)).braids := by
  simp only [xcLS1_tL6, xcLS1_tL6g, xcLS1_tE7w, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc, List.nil_append, List.append_nil]
theorem xcLS1_tL6_br_unit (d : TwoDualizableData A) :
    (Word.fill (unitObj B) (xcLS1_tL6 d)).braids = (Word.fill (unitObj B) (xcLS1_tL6g d)).braids := by
  simp only [xcLS1_tL6, xcLS1_tL6g, xcLS1_tE7w, Word.fill, Word.braids, Word.braidsAux, Obj.strands, Obj.fill, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tL6_br_fired (d : TwoDualizableData A) (hp : (xcLS1_tL6 d).Proper) (h : _) :
    ((xcLS1_tL6 d).erase hp h).braids = (xcLS1_tF6 d).braids := by
  simp only [xcLS1_tL6, xcLS1_tF6, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-! ### Letter 6: the assembly of HoleFree's shape into the letter statement -/

omit [SymmetricMonoidalBicategory B] in
/-- The inner part of `xcLS1_t_hf0_assemble`: the reshaping `rebr`s on the pair filling and on the erased letters pass the sink forms by whisker
exchange, and the erased one cancels against the letter statement's last `rebr`. -/
theorem xcLS1_t_hf0_inner {X₂ X₃ Y₂ Y₃ : B} {ℓ ℓg : X₃ ⟶ X₂} {H' S : X₂ ⟶ Y₂} {H S₀ : X₃ ⟶ Y₃} {ℓE ℓgE : Y₃ ⟶ Y₂}
    (ρX : ℓ ≅ ℓg) (ρE : ℓE ≅ ℓgE) (σ' : H' ≅ S) (σ : H ≅ S₀) (SP : H ≫ ℓgE ≅ ℓg ≫ H') :
    whiskerLeftIso ℓ σ'.symm ≪≫ (whiskerLeftIso H ρE ≪≫ SP ≪≫ whiskerRightIso ρX.symm H').symm ≪≫
        whiskerRightIso σ ℓE ≪≫ whiskerLeftIso S₀ ρE =
      whiskerRightIso ρX S ≪≫ (whiskerLeftIso ℓg σ'.symm ≪≫ SP.symm ≪≫ whiskerRightIso σ ℓgE) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  slice_lhs 1 2 => rw [whisker_exchange]
  slice_lhs 4 5 => rw [whisker_exchange]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- The uniform letter statement at a hole-free letter of depth 0 follows from HoleFree's shape: the letter's two bookkeeping `rebr`s and
the reshaping `rebr`s (`xcLS1_t_squarePaste_rebr`) cancel against `slotKappaInv` (`hκ`) and against each other (whisker exchange). Abstract
1-cells: `G ⊙ a ≅ a' ⊙ ℓg` is `κ` (`slotKappaInv`), `ρ` the letter's first `rebr`, `ρX` the reshaping `rebr` on the pair filling, `ρE` the one on the
erased letters, `σ'`/`σ` the sink forms, `SP` the template's transport-and-erase square. -/
theorem xcLS1_t_hf0_assemble {X₀ X₁ X₂ X₃ Y₂ Y₃ : B} {G : X₀ ⟶ X₁} {a : X₁ ⟶ X₂} {a' : X₀ ⟶ X₃} {ℓ ℓg : X₃ ⟶ X₂} {H' S : X₂ ⟶ Y₂}
    {H S₀ : X₃ ⟶ Y₃} {ℓE ℓgE : Y₃ ⟶ Y₂} {κ : G ≫ a ≅ a' ≫ ℓg} {ρ : G ≫ a ≅ a' ≫ ℓ} {ρX : ℓ ≅ ℓg} {ρE : ℓE ≅ ℓgE} {σ' : H' ≅ S} {σ : H ≅ S₀}
    {SP : H ≫ ℓgE ≅ ℓg ≫ H'} (hκ : ρ ≪≫ whiskerLeftIso a' ρX = κ) :
    (α_ G a S).symm ≪≫ whiskerRightIso κ S ≪≫ α_ a' ℓg S ≪≫
      whiskerLeftIso a' (whiskerLeftIso ℓg σ'.symm ≪≫ SP.symm ≪≫ whiskerRightIso σ ℓgE) ≪≫ (α_ a' S₀ ℓgE).symm =
    (α_ G a S).symm ≪≫ whiskerRightIso ρ S ≪≫ α_ a' ℓ S ≪≫
      whiskerLeftIso a' (whiskerLeftIso ℓ σ'.symm ≪≫ (whiskerLeftIso H ρE ≪≫ SP ≪≫ whiskerRightIso ρX.symm H').symm ≪≫
        whiskerRightIso σ ℓE ≪≫ whiskerLeftIso S₀ ρE) ≪≫ (α_ a' S₀ ℓgE).symm := by
  subst hκ
  rw [xcLS1_t_hf0_inner]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
    associator_naturality_middle_assoc]

/-- Letter 6's reshaped ten-strand letter: the G4-shaped hole-word with the pair substituted for the hole. -/
abbrev xcLS1_tL6gσ (d : TwoDualizableData A) := ((xcLS1_tL6g d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL6σ_br (d : TwoDualizableData A) : (xcLS1_tL6σ d).braids = (xcLS1_tL6gσ d).braids := by
  simp only [xcLS1_tL6, xcLS1_tL6g, xcLS1_tE7w, xcLS1_tL6σ, xcLS1_tL6gσ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids,
    Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tL6σ_br' (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)).braids = (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6gσ d)).braids := by
  simp only [xcLS1_tL6, xcLS1_tL6g, xcLS1_tE7w, xcLS1_tL6σ, xcLS1_tL6gσ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids,
    Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 6's first bookkeeping `rebr`, followed by the reshaping `rebr` carried to the ten strands (`rebr_subst`, accepted leaf), is
`slotKappaInv`: `rebr_compL`, `rebr_trans`, then the cell `Cell.assocInvNatR` (`xcLS1_t_assocInvNatR_eq_rebr`). -/
theorem xcLS1_tL6_kappa (d : TwoDualizableData A) :
    rebr (Word.comp (xcLS1_tG6 d) (xcLS1_tAIn6w d)) (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)) (xcLS1_tLet6_br d) ≪≫
      whiskerLeftIso (xcLS1_tAIn5w d).eval
        (rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL6 d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL6g d)) (xcLS1_tL6_br_pair d)) =
    slotKappaInv A d.dual (xcLS1_tE7 d) := by
  have h1 : rebr (Word.fill (A ⊗ d.dual) (xcLS1_tL6 d)) (Word.fill (A ⊗ d.dual) (xcLS1_tL6g d)) (xcLS1_tL6_br_pair d) =
      rebr (xcLS1_tL6σ d) (xcLS1_tL6gσ d) (xcLS1_tL6σ_br d) :=
    (eq_of_heq (rebr_subst (xcLS1_tPair d) (unitObj B) (xcLS1_tL6 d) (xcLS1_tL6g d) (xcLS1_tL6σ_br d) (xcLS1_tL6_br_pair d))).symm
  have h2 : rebr (Word.comp (xcLS1_tG6 d) (xcLS1_tAIn6w d)) (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)) (xcLS1_tLet6_br d) ≪≫
      whiskerLeftIso (xcLS1_tAIn5w d).eval (rebr (xcLS1_tL6σ d) (xcLS1_tL6gσ d) (xcLS1_tL6σ_br d)) = slotKappaInv A d.dual (xcLS1_tE7 d) := by
    erw [← rebr_compL (xcLS1_tAIn5w d) _ _ (xcLS1_tL6σ_br d) (xcLS1_tL6σ_br' d), rebr_trans]
    exact (xcLS1_t_assocInvNatR_eq_rebr (Obj.atom A) (Obj.atom d.dual) (xcLS1_tF6 d) _).symm
  rw [h1]
  exact h2

end TwoDualizableData

end Cattrace
