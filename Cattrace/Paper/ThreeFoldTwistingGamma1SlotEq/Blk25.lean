import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Main
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# `g1eABlk25x1` (DAG node `lem_gamma1_slot_eq_block_25`)

The statement of this module is one open square of `lem_3_fold_twisting_gamma1_eq_slot`'s bridge programs, stated here in a module of its own (one module per node); the generated parts import it. Proof (natural language):

1. The slot step g1eAD25x8 is not a plain transport of the slot event: E*_b = U ⊗ (U ⊗ (U ⊗ (r⁻¹ ⊙ (U ⊗ ev*)))) creates the rest A* ⊗ A at the end, so the crossing block passes from its restless word W₃ (brick 1, g1eASrcAcross1) to the 7-letter word with rest (brick 4, g1eASrcAcross4); the cell is the chain of the top-insert unnesting (topInsertUnnest, tlComp₁₂ refinements), the naturality of the right unitor at W₃, the block interchange of W₃ with ev*, and a rebracketing square.

2. G3's route (a), three pasted rest-changing hexagons (hexRestR-type, SlotUnitForms.Hex v4/v5): (i) brick 1 against the unitor letter — brick 1 is the κ-conjugate of srcAcrossRest d (unitObj B) (the 7-letter brick at the unit rest); (ii) brick 1 against U ⊗ ev* — the transport of ev* across the 7-letter word with the hole at the unit rest (Word.transport naturality); (iii) brick 1 ⊗ U_{T'} against brick 4 along the re-nesting — g1eASrcAcross4_symm_eq glue as in blocks 31/35. Pasting the three hexagons gives the square; everything is bookkeeping of the Words kind plus the SrcAcross bricks' naturality, no new coherence input.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedVariables false

noncomputable section

/-- Block square (25, 1): the carried event passes through the slot brick's own events — `E8` through the slot step's events `Eb`, `beta1` (before) / `beta1`, `Eb` (after) (an interacting square: G3's transport-commutation lemmas; LOCAL ONLY placeholder). -/
theorem g1eABlk25x1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eAD25x8 d M N P).hom ≫ (g1eACarry25Step9 d M N P).hom ≫ (g1eACarry25Step10 d M N P).hom =
      (g1eACarry24Step9 d M N P).hom ≫ (g1eACarry24Step10 d M N P).hom ≫ (g1eAD25x10 d M N P).hom := by
  rw [D25x8_cell_eq, D25x10_cell_eq]
  simp only [g1eACarry25Step9, g1eACarry25Step10, g1eACarry24Step9, g1eACarry24Step10,
    whiskerLeftIso_hom, ← Bicategory.whiskerLeft_comp]
  iterate 3 (congr 1)
  exact blockSquare_of_squarePaste _ _ _ _ _ _ (hex25 d M N P) _

end

end TwoDualizableData

end Cattrace
