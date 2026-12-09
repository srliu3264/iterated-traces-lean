import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-!
# rcrRES: the bridge of `rcbStep22` (G1 hand CRB, plan (b′) 2026-10-31; G12_RES_hex_bridges.md 653076e6, BRIDGE_SPECS_RES.md d93a3562;
compiled and delivered by G3's LEFT_HOLDER under the text protocol, 2026-10-31 15:5xZ: CRB's text a9178113 verbatim plus `@[reassoc]` on the hex (G4's ruling: the Fold rewrites with `hex_<step>_assoc`); it is green on a root holding the RES Gen oleans WholeCells/Gen/GenEqLanded, which CRB's root lacked)
The SIGMA step `rcbStep22` swaps `E8` (the source `d.evDual` inserted above the strand `y`) past the sink `Ed` (`sinkBottomPast d.ev E8`
under `A`). Its two κ-ends differ as 1-cells (class ACROSS): κ(w) = `kR21` sorts with `E8` spelled DEEP (inserted below `a′, y′`, the cup
below the bundle `a′ y′ b b′`), κ(w′) = `kR22` swaps the two events back at its step 9 (`srcBottomPast d.evDual Ed`, `E8` respelled as the TOP
insertion above `a′`) and sorts with `E8` above the bundle: its steps 13–14 move `E8` past `bp` and `Ey`, its steps 22–23 move `Ed` past `b`
(a `Word.transport` cast) and `E6`. The Bridge is the explicit connecting run of kit cells through the sorted position of the two events:
κ(w)'s steps 18..9 read backwards (its box moves and `E8`'s three moves undone), the step's own Σ-cell at that position (`rcbStep22_aux_S8`,
the swap `(E8, Ed)` under `Cc Ey bp Eb Ca N`), κ(w′)'s step 9 (the swap read back with `E8` on top) and κ(w′)'s steps 10..23. The hex is
then exactly the far commutation of the step's Σ-cell past κ(w′)'s steps 1..8 (`sigma_far_comm`, the swaps at disjoint positions), the
cancellation `kR21Step_k ≫ kR21Step_k⁻¹` doing the rest. No unproved residue, no cast between words whose generating events differ in order.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## The step's Σ-cell carried along the first eight sort moves -/
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 1 (`M` past `C2`): the same cell under the
same six letters, with the move's effect on the rest. -/
noncomputable def rcbStep22_aux_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word1 d M N P ≅ kR22Word1 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 2 (`C2` past `b` (the `rebr` bookkeeping)): the same cell under the
same six letters, with the move's effect on the rest. -/
noncomputable def rcbStep22_aux_S2 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word2 d M N P ≅ kR22Word2 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 3 (`C2` past `E6`): the same cell under the
same six letters, with the move's effect on the rest. -/
noncomputable def rcbStep22_aux_S3 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word3 d M N P ≅ kR22Word3 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 4 (`Cc` past `N`): the same cell under the
same six letters, with the move's effect on the prefix. -/
noncomputable def rcbStep22_aux_S4 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word4 d M N P ≅ kR22Word4 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 5 (`Cc` past `Ca`): the same cell under the
same six letters, with the move's effect on the prefix. -/
noncomputable def rcbStep22_aux_S5 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word5 d M N P ≅ kR22Word5 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 6 (`Cc` past `Eb`): the same cell under the
same six letters, with the move's effect on the prefix. -/
noncomputable def rcbStep22_aux_S6 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word6 d M N P ≅ kR22Word6 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 7 (`Cc` past `bp`): the same cell under the
same six letters, with the move's effect on the prefix. -/
noncomputable def rcbStep22_aux_S7 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word7 d M N P ≅ kR22Word7 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-- The step's swap `(E8, Ed)` (`tlComp₂₂ A (sinkBottomPast d.ev E8)`) on the words after sort move 8 (`Cc` past `Ey`): the same cell under the
same six letters, with the move's effect on the prefix. -/
noncomputable def rcbStep22_aux_S8 (d : TwoDualizableData A) (M N P : A ⟶ A) : kR21Word8 d M N P ≅ kR22Word8 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (tlComp₂₂ A (sinkBottomPast d.ev ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) _ ≪≫ α_ _ _ _)))))))
/-! ## The eight far commutations: the step's Σ-cell passes each sort move of κ(w′), becoming the same move of κ(w) -/
/-- Far commutation 1: `M` past `C2` — the move acts at depth 9 on the rest below the swapped pair (`sigma_far_comm` with the step's swap as `σ`). -/
theorem rcbStep22_aux_far1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22 d M N P).hom ≫ (kR22Step1 d M N P).hom = (kR21Step1 d M N P).hom ≫ (rcbStep22_aux_S1 d M N P).hom := by
  simp only [rcbStep22, kR22Step1, kR21Step1, rcbStep22_aux_S1, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 6 (congr 1)
  exact sigma_far_comm _ _
/-- Far commutation 2: `C2` past `b` (the `rebr` bookkeeping) — the move acts at depth 13 on the rest below the swapped pair (`sigma_far_comm` with the step's swap as `σ`). -/
theorem rcbStep22_aux_far2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S1 d M N P).hom ≫ (kR22Step2 d M N P).hom = (kR21Step2 d M N P).hom ≫ (rcbStep22_aux_S2 d M N P).hom := by
  simp only [rcbStep22_aux_S1, kR22Step2, kR21Step2, rcbStep22_aux_S2, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 6 (congr 1)
  exact sigma_far_comm _ _
/-- Far commutation 3: `C2` past `E6` — the move acts at depth 11 on the rest below the swapped pair (`sigma_far_comm` with the step's swap as `σ`). -/
theorem rcbStep22_aux_far3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S2 d M N P).hom ≫ (kR22Step3 d M N P).hom = (kR21Step3 d M N P).hom ≫ (rcbStep22_aux_S3 d M N P).hom := by
  simp only [rcbStep22_aux_S2, kR22Step3, kR21Step3, rcbStep22_aux_S3, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 6 (congr 1)
  exact sigma_far_comm _ _
/-- Far commutation 4: `Cc` past `N` — the move's swap acts at depth 4, above the step's pair (`sigma_far_comm` with the move as `σ`, read backwards). -/
theorem rcbStep22_aux_far4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S3 d M N P).hom ≫ (kR22Step4 d M N P).hom = (kR21Step4 d M N P).hom ≫ (rcbStep22_aux_S4 d M N P).hom := by
  simp only [rcbStep22_aux_S3, kR22Step4, kR21Step4, rcbStep22_aux_S4, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 4 (congr 1)
  exact (sigma_far_comm _ _).symm
/-- Far commutation 5: `Cc` past `Ca` — the move's swap acts at depth 3, above the step's pair (`sigma_far_comm` with the move as `σ`, read backwards). -/
theorem rcbStep22_aux_far5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S4 d M N P).hom ≫ (kR22Step5 d M N P).hom = (kR21Step5 d M N P).hom ≫ (rcbStep22_aux_S5 d M N P).hom := by
  simp only [rcbStep22_aux_S4, kR22Step5, kR21Step5, rcbStep22_aux_S5, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 3 (congr 1)
  exact (sigma_far_comm _ _).symm
/-- Far commutation 6: `Cc` past `Eb` — the move's swap acts at depth 2, above the step's pair (`sigma_far_comm` with the move as `σ`, read backwards). -/
theorem rcbStep22_aux_far6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S5 d M N P).hom ≫ (kR22Step6 d M N P).hom = (kR21Step6 d M N P).hom ≫ (rcbStep22_aux_S6 d M N P).hom := by
  simp only [rcbStep22_aux_S5, kR22Step6, kR21Step6, rcbStep22_aux_S6, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 2 (congr 1)
  exact (sigma_far_comm _ _).symm
/-- Far commutation 7: `Cc` past `bp` — the move's swap acts at depth 1, above the step's pair (`sigma_far_comm` with the move as `σ`, read backwards). -/
theorem rcbStep22_aux_far7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S6 d M N P).hom ≫ (kR22Step7 d M N P).hom = (kR21Step7 d M N P).hom ≫ (rcbStep22_aux_S7 d M N P).hom := by
  simp only [rcbStep22_aux_S6, kR22Step7, kR21Step7, rcbStep22_aux_S7, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    ← Bicategory.whiskerLeft_comp]
  iterate 1 (congr 1)
  exact (sigma_far_comm _ _).symm
/-- Far commutation 8: `Cc` past `Ey` — the move's swap acts at depth 0, above the step's pair (`sigma_far_comm` with the move as `σ`, read backwards). -/
theorem rcbStep22_aux_far8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22_aux_S7 d M N P).hom ≫ (kR22Step8 d M N P).hom = (kR21Step8 d M N P).hom ≫ (rcbStep22_aux_S8 d M N P).hom := by
  simp only [rcbStep22_aux_S7, kR22Step8, kR21Step8, rcbStep22_aux_S8, whiskerLeftIso_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  exact (sigma_far_comm _ _).symm
/-! ## The Bridge and the hex -/

/-- **Bridge of `rcbStep22`**: κ(w)'s end word ≅ κ(w′)'s end word, the connecting run of kit cells through the sorted position of `(E8, Ed)`:
κ(w)'s steps 18..9 backwards (`P` past `Ca`, `P` past `Ed`, `N` past `Ca`, `M` past `Ca`, `M` past `N`, `M` past `Ed`, `M` past `P`, `E8` past
`Eb`, `E8` past `Ca`, `E8` past `N`, all undone), the step's Σ-swap `(E8, Ed)` there (`sinkBottomPast d.ev E8` under `A`), κ(w′)'s swap back
`(Ed, E8)` with `E8` on top (`srcBottomPast d.evDual Ed`), then κ(w′)'s steps 10..23 (`E8` past `N`, `Ca`, `Eb`, `bp`, `Ey`; the seven box moves;
`Ed` past `b` — the `Word.transport` cast `kR22Aux2`; `Ed` past `E6`). -/
noncomputable def Bridge_rcbStep22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcrRES.kR21Word18 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR22Word23 d M N P :=
  (kR21Step18 d M N P).symm ≪≫ (kR21Step17 d M N P).symm ≪≫ (kR21Step16 d M N P).symm ≪≫ (kR21Step15 d M N P).symm ≪≫
    (kR21Step14 d M N P).symm ≪≫ (kR21Step13 d M N P).symm ≪≫ (kR21Step12 d M N P).symm ≪≫ (kR21Step11 d M N P).symm ≪≫
    (kR21Step10 d M N P).symm ≪≫ (kR21Step9 d M N P).symm ≪≫ rcbStep22_aux_S8 d M N P ≪≫
    kR22Step9 d M N P ≪≫ kR22Step10 d M N P ≪≫ kR22Step11 d M N P ≪≫ kR22Step12 d M N P ≪≫ kR22Step13 d M N P ≪≫
    kR22Step14 d M N P ≪≫ kR22Step15 d M N P ≪≫ kR22Step16 d M N P ≪≫ kR22Step17 d M N P ≪≫ kR22Step18 d M N P ≪≫
    kR22Step19 d M N P ≪≫ kR22Step20 d M N P ≪≫ kR22Step21 d M N P ≪≫ kR22Step22 d M N P ≪≫ kR22Step23 d M N P

/-- **The hex square of `rcbStep22`**: the step followed by κ(w′) equals κ(w) followed by the Bridge. PROOF: the step's Σ-cell passes κ(w′)'s
first eight sort moves by the eight far commutations, arriving at `rcbStep22_aux_S8` after κ(w)'s first eight moves; the Bridge's inverted
κ(w) steps cancel against κ(w)'s steps 9..18, and what remains is the same composite on both sides. -/
@[reassoc]
theorem hex_rcbStep22 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcbStep22 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR22C d M N P).hom =
      (Cattrace.TwoDualizableData.RcrRES.kR21C d M N P).hom ≫ (Bridge_rcbStep22 d M N P).hom := by
  simp only [kR22C, kR21C, Bridge_rcbStep22, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% (rcbStep22_aux_far1 d M N P), reassoc_of% (rcbStep22_aux_far2 d M N P), reassoc_of% (rcbStep22_aux_far3 d M N P),
    reassoc_of% (rcbStep22_aux_far4 d M N P), reassoc_of% (rcbStep22_aux_far5 d M N P), reassoc_of% (rcbStep22_aux_far6 d M N P),
    reassoc_of% (rcbStep22_aux_far7 d M N P), reassoc_of% (rcbStep22_aux_far8 d M N P)]

end

end RcrRES

end TwoDualizableData

end Cattrace
