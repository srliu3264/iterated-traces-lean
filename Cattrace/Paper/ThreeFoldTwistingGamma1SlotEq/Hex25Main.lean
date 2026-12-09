import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25E5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Mid

/-! Block square (25, 1) of `gamma1Slot_eq` side A (G3 worker a0426): the REF identification of the pasted W₇-side slot
event with the generated one (the W₃ side's is `τ25c_eq'` of `Hex25Ref`), the hexagon at the level of `R` and the hexagon
`hex25` inside `A ⊗ (A* ⊗ −)`. (v2: the restatement `τ25c_eq` of `τ25c_eq'` dropped — a word-for-word duplicate.) -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **(E5') The REF identification of the pasted W₇-side slot event `τ25c'` with the generated one `τ25'`** — the primed twin
of `τ25c_eq'` (open; G3 worker a0426, 2026-10-26; DAG node `lem_gamma1_slot_eq_block_25_ref_prime`). Source: not in the paper,
one identity of the step-by-step comparison of the two generated composites of `gamma1Slot_eq` (block (25, 1),
`lem_gamma1_slot_eq_block_25`).

`τ25c'` (`Hex25Pre`) is the W₇-side slot event pasted from its ends: the `L1` end `τ25L1c'` (equal to its REF form `τ25L1'`
by `τ25L1c'_eq`, `Hex25RefG`), the two `srcBottomPastR`-splittings around the crossing, and the regroup end `τ25ρc'`
(`Hex25Rho`, the hexagon `hex25ρc`); `τ25'` (`Hex25`) is G4's generated slot event: the letters `τ25₂'`, `τ25₆'`, the
generated coherence `coh25ρ'` (a `rebr`) and the refinement `ref25g` read backwards. Proof (the route of the unprimed twin
`τ25c_eq'`, `Hex25Ref`, with the primed ends):
1. *The regroup end* (`τ25ρc' = τ25ρ'`, the twin of `τ25ρc_eq`). `τ25ρc'` is the slot carry of the nested right insertion
   `E_b'` through `rhoNest`, `τ25ρ'` the top carry of its letters conjugated by the two un-nestings; `srcNestRightIns_symm_eq`
   (`Hex25Lift`) writes the nested insertion (`srcNestRunitInv` and the two slot squares) as the tower of two
   `topInsertUnnest'`. Split the slot carry by `slotKappa_comp` into (ri) the `runitInv` piece, which is `slotKappa_runitInv_eq`
   (the unit equation mated), (b-id) the piece `slotKappa X Y (𝟙 Z ⊗ₘ S)` against `blockInterchange (assoc X Y Z) S`, which is
   the naturality of the pentagonator in its last variable at unit letters (`pentagonator_isModif_unit_unit_rest`,
   `Modif.lean`, read through `topInsertUnnest'_eq_slotKappa`), and a pure coherence piece (`bicategory`).
2. *The lift to level `A`.* Conjugate 1 into `A ⊗ (A* ⊗ −)` by `tlComp₂₂_srcBottomPastR_conj`, `topInsertUnnest_conj`
   (`Hex25Unit`) and `unnestEdge_natural`, `unnestEdge_tensorLeftComp(_assoc)` (`Hex25Lift`), as `τ25ρc_eq` does for the
   unprimed end.
3. *The middle.* As in `τ25c_eq'`: `srcBottomPastR_comp` twice, the generated coherence of `g1eAD25x10` (`D25x10_cell_eq`) read
   as an explicit `Cell` by `rebr_eq_cell` (four columns, `coh25ρ'` is itself a `rebr`), `compNat_squarePaste` twice, and the
   column identifications (the twins of `col₁25_eq`, `col₂25_eq`, `col₃25_eq`).
4. *Assembly.* The twin of `τ25c_eq_chain`, then `τ25L1c'_eq`, 1–3, `compNat_assoc`, `ext`, `simp only [compNat, squarePaste,
   …]` with rfl-explicit forms (never `simp` with `Word.eval`), `bicategory`. -/
theorem τ25c'_eq (d : TwoDualizableData A) (M N P : A ⟶ A) : τ25c' d = τ25' d M N P := by
  exact τ25c'_eq' d M N P (τ25ρc'_eq d)

/-- The hexagon of block (25, 1) at the level of `R` (`hexR_c` with the two pasted events identified with the generated ones). -/
theorem hexR25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
          (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))) (w25₇g d) ≪≫
        squarePaste (g1eASrcAcross1 d M N P).symm (τ25' d M N P) =
      squarePaste (τ25 d M N P) (g1eASrcAcross4 d M N P).symm ≪≫ whiskerLeftIso (w25₃ d) (J25₂ d) := by
  rw [← τ25c_eq' d M N P, ← τ25c'_eq d M N P]
  exact hexR_c d M N P

/-- The hexagon of block (25, 1), inside `A ⊗ (A* ⊗ −)`: the `R`-level hexagon `hexR25` lifted through `tlComp₂₂` twice. -/
theorem hex25 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    whiskerRightIso (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
          (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))))) _ ≪≫
        squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (g1eASrcAcross1 d M N P))).symm
          (tlComp₂₂ A (tlComp₂₂ d.dual (τ25' d M N P))) =
      squarePaste (tlComp₂₂ A (tlComp₂₂ d.dual (τ25 d M N P)))
          (tlComp₂₂ A (tlComp₂₂ d.dual (g1eASrcAcross4 d M N P))).symm ≪≫
        whiskerLeftIso _ (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
          (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))))) := by
  have h := hexR25 d M N P
  rw [← Iso.symm_symm_eq (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
    (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))), ← Iso.symm_symm_eq (J25₂ d)] at h
  have h₂ := tlComp₂₂_squarePaste_comm d.dual h
  have h₃ := tlComp₂₂_squarePaste_comm A h₂
  rw [tlComp₂₂_symm d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
      (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual)))))),
    tlComp₂₂_symm A (tlComp₂₂ d.dual (tlComp₂₂ A (tlComp₂₂ d.dual (tlComp₂₂ A
      (srcBottomPast d.evDual (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))),
    tlComp₂₂_symm d.dual (g1eASrcAcross1 d M N P), tlComp₂₂_symm A (tlComp₂₂ d.dual (g1eASrcAcross1 d M N P)),
    tlComp₂₂_symm d.dual (g1eASrcAcross4 d M N P), tlComp₂₂_symm A (tlComp₂₂ d.dual (g1eASrcAcross4 d M N P)),
    tlComp₂₂_symm d.dual (J25₂ d), tlComp₂₂_symm A (tlComp₂₂ d.dual (J25₂ d)),
    ← tlComp₂₂_eq_whiskerNatLeft d.dual (τ25' d M N P), ← tlComp₂₂_eq_whiskerNatLeft A (tlComp₂₂ d.dual (τ25' d M N P)),
    ← tlComp₂₂_eq_whiskerNatLeft d.dual (τ25 d M N P), ← tlComp₂₂_eq_whiskerNatLeft A (tlComp₂₂ d.dual (τ25 d M N P))] at h₃
  simp only [Iso.symm_symm_eq] at h₃
  exact h₃

end

end Cattrace.TwoDualizableData
