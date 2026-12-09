import Cattrace.Paper.CompareThreeShadowsPentagonRightBraid
import Cattrace.Paper.ThreeFoldTwistingGamma2SlotR
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Chains

/-!
# The two whole-word cells of the right generated program `GEN` (RES part (b), the owner's module)

`GEN` (`Closed/RES/Gen.lean`, the emitter's engine steps `rcgStep1 … rcgStep120`) has two steps that are not engine terms but braid
comparisons taken whole (RES/STATEMENT.md §3.2, G2 and G6; RES/rcrRES_input.py `WHOLE_CELLS`):

* step 51, `β⁰`: the braid comparison `jEy, bp, jEb, b, t1, t2, t3, t4 ≅ G2a, G2b, G1` on the SLOT-FREE normal forms (`Π'_A ≅ Π'_B`).
  The landed comparison `pentRNA_eq_NB d M N P Z : pentRNA … Z ≅ pentRNB … Z` is stated on the words WITH the unit slot `Z` on the pair
  `(A, d.dual)` at the bottom of the stack; at `Z := 𝟙 (A ⊗ d.dual)` its two words equal the slot-free words of `GEN` except for the one
  factor `assocInv A d.dual R ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ 𝟙 R) ≫ assoc A d.dual R`, which is the identity 1-cell (`unitSlot_src_eq_tgt`,
  NecklaceCasts.Chains, GM2 + GM3). So `rcgBetaA` is the landed cell conjugated by the two unit-slot casts (`eqToIso` of the word equations).
* step 93, `Ξ'⁻¹`: the braid comparison `G2a, G2b, G1, t1, t2 ≅ piJa, piJb` read backwards. The words of `GEN` at that step ARE the landed
  words `gamma2SlotRJWord13 d M N P d.TStar` and `gamma2SlotRS1Word18 d M N P d.TStar` (byte for byte, RES/scratch), so `rcgBetaXi` is the
  landed `gamma2SlotRXi d M N P d.TStar` itself.

`Gen.lean` cites `rcgBetaA d M N P` and `(rcgBetaXi d M N P).symm` at the types `GENWord50 ≅ GENWord51` and `GENWord92 ≅ GENWord93`; the
word abbreviations below are the same texts as `GENWord50` / `GENWord51` (the engine's slot-free words), so the citations type-check by
unfolding. No `sorry`.
-/

universe u v w

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The unit slot on `(y₁, y₂)` under the rest `R`, written with `𝟙 (y₁ ⊗ y₂)` (the form `Z := 𝟙 _` takes in the landed words), is the
identity 1-cell: `unitSlot_src_eq_tgt` through `id_tensorHom_id`. -/
theorem unitSlotId_src_eq_tgt (y₁ y₂ R : B) :
    assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R = 𝟙 (y₁ ⊗ (y₂ ⊗ R)) := by
  rw [← id_tensorHom_id]; exact unitSlot_src_eq_tgt y₁ y₂ R

/-- `unitSlotId_src_eq_tgt` in the form `simp only [Category.assoc]` leaves a word in. -/
theorem unitSlotId_src_eq_tgt_assoc (y₁ y₂ R : B) {T : B} (f : y₁ ⊗ (y₂ ⊗ R) ⟶ T) :
    assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≫ f = f := by
  rw [show assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ≫ f =
      (assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) ≫ f by simp only [Category.assoc],
    unitSlotId_src_eq_tgt, Category.id_comp]

/-- The slot-free normal form `N'(Π'_A)⁰` (= `GENWord50`, the word after `GEN` step 50). -/
abbrev rcgBetaAWordA (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (d.dual ⊗ A) d.dual (d.dual ⊗ A))) ≫ ((braid (d.dual ⊗ A) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc d.dual A (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ (assoc A d.dual (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((braid d.dual (d.dual ⊗ A)) ≫ (assoc d.dual A d.dual))))))) ≫ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid A d.dual) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ ((((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ (assocInv (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((braid (d.dual ⊗ A) A) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))) ≫ ((assoc A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 A ⊗ₘ (assoc d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((assocInv d.dual A d.dual) ≫ (braid (d.dual ⊗ A) d.dual))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) d.dual (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- The slot-free normal form `N'(Π'_B)⁰` (= `GENWord51`, the word after `GEN` step 51). -/
abbrev rcgBetaAWordB (d : TwoDualizableData A) (M N P : A ⟶ A) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ ((((𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (assocInv A (d.dual ⊗ A) (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid A (d.dual ⊗ A)) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((assoc (d.dual ⊗ A) A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (assoc d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ (((assocInv d.dual A (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (((assocInv d.dual d.dual A) ≫ ((braid d.dual d.dual) ⊗ₘ 𝟙 A)) ≫ (assoc d.dual d.dual A))))))) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ lunit (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ d.coevDual

/-- The landed `pentRNA … (𝟙 (A ⊗ d.dual))` is the slot-free word `rcgBetaAWordA`: the unit slot is the identity 1-cell. -/
theorem rcgBetaAWordA_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcgBetaAWordA d M N P = pentRNA d M N P (𝟙 (A ⊗ d.dual)) := by
  simp only [rcgBetaAWordA, pentRNA, pentRnAWord58, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- The landed `pentRNB … (𝟙 (A ⊗ d.dual))` is the slot-free word `rcgBetaAWordB`. -/
theorem rcgBetaAWordB_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    pentRNB d M N P (𝟙 (A ⊗ d.dual)) = rcgBetaAWordB d M N P := by
  simp only [rcgBetaAWordB, pentRNB, pentRnBWord15, Category.assoc, unitSlotId_src_eq_tgt_assoc]

/-- **`β⁰`** (`GEN` step 51): the slot-free braid comparison `Π'_A ≅ Π'_B`, the landed `pentRNA_eq_NB` at `Z := 𝟙 (A ⊗ d.dual)`
conjugated by the two unit-slot casts. -/
def rcgBetaA (d : TwoDualizableData A) (M N P : A ⟶ A) : rcgBetaAWordA d M N P ≅ rcgBetaAWordB d M N P :=
  eqToIso (rcgBetaAWordA_eq d M N P) ≪≫ pentRNA_eq_NB d M N P (𝟙 (A ⊗ d.dual)) ≪≫ eqToIso (rcgBetaAWordB_eq d M N P)

/-- **`Ξ'`** (`GEN` step 93, used read backwards): the landed `gamma2SlotRXi` at the slot `d.TStar` — `GEN`'s words at that step are the
landed ones. -/
def rcgBetaXi (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma2SlotRJWord13 d M N P d.TStar ≅ gamma2SlotRS1Word18 d M N P d.TStar :=
  gamma2SlotRXi d M N P d.TStar

end

end TwoDualizableData

end Cattrace
