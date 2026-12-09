import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# The Σ-commutation library, part 11: a pair crossing a four-strand bundle in one letter (`NecklaceSigma.PairCrossBundle`)

(G1 hand CRB, 2026-10-31; for the κ pipeline's DEPTH TOP heads of the right side-A leaf, `rcRg1rAOpStep34/50`.) The engine's merged
crossing letter of a pair `(y₁, y₂)` over a FOUR-strand bundle `(s₁, s₂, s₃, s₄)` with the rest `R` — the four strands regrouped into one
bundle, one braid, the bundle regrouped back — is `pairCross4` (the four-strand twin of DepthCores' `pairCross`). With it the two
DEPTH TOP heads are `star_core_k` (BraidSlide) with the rows of `braidSlide_rows_letter`:

* §1 `pairCross4` as spelled by the engine, its coherence `Word` (`pairCross4Word`, `pairCross4Word_eval`), the interchanger with any
  letter a cast (QS.3, `isCast_blockInterchange_pairCross4`), the letter with a rest against the restless letter tensored with the rest
  (`heq_pairCross4_rest`: the associators are casts).
* §2 The box slides along the crossing (QS.2, `Word.transport_isCast` on the holed word): a box on the pair's first strand
  (`box_slide_pairCross4_fst`), a box on the bundle's third strand (`box_slide_pairCross4_bundle₃`).
* §3 The two cores: a box `M` on the pair's first strand swapping with a partner `k` on the rest, before the crossing (the four bundle
  strands and `y₂` between) against after it (only `y₂` between, under the bundle) — `boxOnPair_past_bundle4_core`; a box `P` on the
  bundle's third strand swapping with `k`, before the crossing (under `y₁ y₂ s₁ s₂`, `s₄` between) against after it (under `s₁ s₂`;
  `s₄ y₁ y₂` between) — `boxOnBundle₃_past_pair4_core`. Each is `star_core_k` with `P = []`, the restless letter as the crossing core.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The letter -/

/-- The engine's crossing of the pair `(y₁, y₂)` over the four-strand bundle `(s₁, s₂, s₃, s₄)` with the rest `R`, in one letter: the bundle
regrouped (under the pair), the pair and the bundle grouped, the braid, the bundle regrouped back with the pair at its bottom. -/
abbrev pairCross4 (s₁ s₂ s₃ s₄ y₁ y₂ R : B) :
    y₁ ⊗ (y₂ ⊗ (s₁ ⊗ (s₂ ⊗ (s₃ ⊗ (s₄ ⊗ R))))) ⟶ s₁ ⊗ (s₂ ⊗ (s₃ ⊗ (s₄ ⊗ (y₁ ⊗ (y₂ ⊗ R))))) :=
  ((((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 s₁ ⊗ₘ ((𝟙 s₂ ⊗ₘ (assocInv s₃ s₄ R)) ≫ (assocInv s₂ (s₃ ⊗ s₄) R))) ≫ (assocInv s₁ (s₂ ⊗ (s₃ ⊗ s₄)) R)))) ≫
      (assocInv y₁ y₂ ((s₁ ⊗ (s₂ ⊗ (s₃ ⊗ s₄))) ⊗ R))) ≫ (assocInv (y₁ ⊗ y₂) (s₁ ⊗ (s₂ ⊗ (s₃ ⊗ s₄))) R)) ≫
    ((braid (y₁ ⊗ y₂) (s₁ ⊗ (s₂ ⊗ (s₃ ⊗ s₄)))) ⊗ₘ 𝟙 R)) ≫
    ((assoc (s₁ ⊗ (s₂ ⊗ (s₃ ⊗ s₄))) (y₁ ⊗ y₂) R) ≫ ((assoc s₁ (s₂ ⊗ (s₃ ⊗ s₄)) ((y₁ ⊗ y₂) ⊗ R)) ≫
      (𝟙 s₁ ⊗ₘ ((assoc s₂ (s₃ ⊗ s₄) ((y₁ ⊗ y₂) ⊗ R)) ≫ (𝟙 s₂ ⊗ₘ ((assoc s₃ s₄ ((y₁ ⊗ y₂) ⊗ R)) ≫
        (𝟙 s₃ ⊗ₘ (𝟙 s₄ ⊗ₘ (assoc y₁ y₂ R)))))))))

/-- `pairCross4` as a coherence word (its `eval` is `pairCross4`, definitionally). -/
def pairCross4Word (s₁ s₂ s₃ s₄ y₁ y₂ R : B) :
    Word ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor ((Obj.atom s₁).tensor ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor
        ((Obj.atom s₄).tensor (Obj.atom R)))))))
      ((Obj.atom s₁).tensor ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor ((Obj.atom s₄).tensor ((Obj.atom y₁).tensor
        ((Obj.atom y₂).tensor (Obj.atom R))))))) :=
  .comp (.comp (.comp (.comp
    (.whiskerL (.atom y₁) (.whiskerL (.atom y₂) (.comp (.whiskerL (.atom s₁) (.comp (.whiskerL (.atom s₂) (.assocInv (.atom s₃) (.atom s₄) (.atom R)))
      (.assocInv (.atom s₂) ((Obj.atom s₃).tensor (.atom s₄)) (.atom R))))
      (.assocInv (.atom s₁) ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor (.atom s₄))) (.atom R)))))
    (.assocInv (.atom y₁) (.atom y₂) (((Obj.atom s₁).tensor ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor (.atom s₄)))).tensor (.atom R))))
    (.assocInv ((Obj.atom y₁).tensor (.atom y₂)) ((Obj.atom s₁).tensor ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor (.atom s₄)))) (.atom R)))
    (.whiskerR (.braid ((Obj.atom y₁).tensor (.atom y₂)) ((Obj.atom s₁).tensor ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor (.atom s₄))))) (.atom R)))
    (.comp (.assoc ((Obj.atom s₁).tensor ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor (.atom s₄)))) ((Obj.atom y₁).tensor (.atom y₂)) (.atom R))
      (.comp (.assoc (.atom s₁) ((Obj.atom s₂).tensor ((Obj.atom s₃).tensor (.atom s₄))) (((Obj.atom y₁).tensor (.atom y₂)).tensor (.atom R)))
        (.whiskerL (.atom s₁) (.comp (.assoc (.atom s₂) ((Obj.atom s₃).tensor (.atom s₄)) (((Obj.atom y₁).tensor (.atom y₂)).tensor (.atom R)))
          (.whiskerL (.atom s₂) (.comp (.assoc (.atom s₃) (.atom s₄) (((Obj.atom y₁).tensor (.atom y₂)).tensor (.atom R)))
            (.whiskerL (.atom s₃) (.whiskerL (.atom s₄) (.assoc (.atom y₁) (.atom y₂) (.atom R))))))))))

theorem pairCross4Word_eval (s₁ s₂ s₃ s₄ y₁ y₂ R : B) : (pairCross4Word s₁ s₂ s₃ s₄ y₁ y₂ R).eval = pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R := rfl

/-- (QS.3) The interchanger of the crossing `pairCross4` with any letter is a cast. -/
theorem isCast_blockInterchange_pairCross4 (s₁ s₂ s₃ s₄ y₁ y₂ R : B) {Y Y' : B} (k : Y ⟶ Y') :
    IsCastIso (blockInterchange (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R) k) := by
  rw [← pairCross4Word_eval]; exact isCast_blockInterchange_eval _ k

/-- The letter with the rest `R` against the restless letter tensored with `𝟙 R` (every factor but the braid is a cast). -/
theorem heq_pairCross4_rest (s₁ s₂ s₃ s₄ y₁ y₂ R : B) :
    HEq (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R) (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) ⊗ₘ 𝟙 R) := by
  simp only [pairCross4, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, comp_tensorHom_id, eqToHom_tensorHom_id,
    tensorHom_id_id_assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [DualPair.tensorHom_id_cast (braid (y₁ ⊗ y₂) (s₁ ⊗ (s₂ ⊗ (s₃ ⊗ s₄)))) (unit_tensorObj R)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-! ## §2 The box slides -/

/-- `pairCross4` with the hole on the pair's first strand. -/
def pairCross4WordFst (s₁ s₂ s₃ s₄ y₂ R : B) :
    Word (B := Option B) ((Obj.atom none).tensor ((Obj.atom (some y₂)).tensor ((Obj.atom (some s₁)).tensor ((Obj.atom (some s₂)).tensor
        ((Obj.atom (some s₃)).tensor ((Obj.atom (some s₄)).tensor (Obj.atom (some R))))))))
      ((Obj.atom (some s₁)).tensor ((Obj.atom (some s₂)).tensor ((Obj.atom (some s₃)).tensor ((Obj.atom (some s₄)).tensor
        ((Obj.atom none).tensor ((Obj.atom (some y₂)).tensor (Obj.atom (some R)))))))) :=
  pairCross4Word (B := Option B) (some s₁) (some s₂) (some s₃) (some s₄) none (some y₂) (some R)

/-- (QS.2) A box `M` on the pair's first strand slides along `pairCross4`. -/
theorem box_slide_pairCross4_fst (s₁ s₂ s₃ s₄ y₁ y₂ R : B) (M : y₁ ⟶ y₁) :
    (M ⊗ₘ 𝟙 (y₂ ⊗ (s₁ ⊗ (s₂ ⊗ (s₃ ⊗ (s₄ ⊗ R)))))) ≫ pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R =
      pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R ≫ (𝟙 s₁ ⊗ₘ (𝟙 s₂ ⊗ₘ (𝟙 s₃ ⊗ₘ (𝟙 s₄ ⊗ₘ (M ⊗ₘ 𝟙 (y₂ ⊗ R)))))) := by
  have h := (Word.transport_isCast M (pairCross4WordFst s₁ s₂ s₃ s₄ y₂ R)).choose
  simpa only [pairCross4WordFst, pairCross4Word, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] using h

/-- `pairCross4` with the hole on the bundle's third strand. -/
def pairCross4WordBundle₃ (s₁ s₂ s₄ y₁ y₂ R : B) :
    Word (B := Option B) ((Obj.atom (some y₁)).tensor ((Obj.atom (some y₂)).tensor ((Obj.atom (some s₁)).tensor ((Obj.atom (some s₂)).tensor
        ((Obj.atom none).tensor ((Obj.atom (some s₄)).tensor (Obj.atom (some R))))))))
      ((Obj.atom (some s₁)).tensor ((Obj.atom (some s₂)).tensor ((Obj.atom none).tensor ((Obj.atom (some s₄)).tensor
        ((Obj.atom (some y₁)).tensor ((Obj.atom (some y₂)).tensor (Obj.atom (some R)))))))) :=
  pairCross4Word (B := Option B) (some s₁) (some s₂) none (some s₄) (some y₁) (some y₂) (some R)

/-- (QS.2) A box `P` on the bundle's third strand slides along `pairCross4`. -/
theorem box_slide_pairCross4_bundle₃ (s₁ s₂ s₃ s₄ y₁ y₂ R : B) (P : s₃ ⟶ s₃) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 s₁ ⊗ₘ (𝟙 s₂ ⊗ₘ (P ⊗ₘ 𝟙 (s₄ ⊗ R)))))) ≫ pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R =
      pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ R ≫ (𝟙 s₁ ⊗ₘ (𝟙 s₂ ⊗ₘ (P ⊗ₘ 𝟙 (s₄ ⊗ (y₁ ⊗ (y₂ ⊗ R)))))) := by
  have h := (Word.transport_isCast P (pairCross4WordBundle₃ s₁ s₂ s₄ y₁ y₂ R)).choose
  simpa only [pairCross4WordBundle₃, pairCross4Word, Word.fill, Word.eval, Obj.fill, Obj.eval, Obj.hom, id_tensorHom_id] using h

/-! ## §3 The cores -/

/-- A nested rest is the unit-based nest tensored with the rest (`braidSlide_rows_letter`'s `hR`). -/
theorem nestObj_eq_nest_unit_tensor (mid : List B) (N : B) : nestObj mid N = nestObj mid (unitObj B) ⊗ N :=
  (unit_tensorObj_nest mid N).symm.trans (nestObj_tensor mid (unitObj B) N).symm

/-- **The box on the pair's first strand past the bundle**: the swap of the box `M` (on `y₁`) with the partner `k` on the rest before the
crossing — `y₂` and the four bundle strands between — followed by the crossing with the rest `N'`, against the crossing with the rest `N`
followed by the swap under the bundle (`y₂` between): `star_core_k` with the restless `pairCross4` as the crossing core. -/
theorem boxOnPair_past_bundle4_core (s₁ s₂ s₃ s₄ y₁ y₂ : B) (M : y₁ ⟶ y₁) {N N' : B} (k : N ⟶ N') :
    CastConj ((blockInterchange M (𝟙 y₂ ⊗ₘ (𝟙 s₁ ⊗ₘ (𝟙 s₂ ⊗ₘ (𝟙 s₃ ⊗ₘ (𝟙 s₄ ⊗ₘ k)))))).symm.hom ▷ pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N')
      (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N ◁
        (tlComp₂₂ s₁ (tlComp₂₂ s₂ (tlComp₂₂ s₃ (tlComp₂₂ s₄ (blockInterchange M (𝟙 y₂ ⊗ₘ k)).symm)))).hom) := by
  obtain ⟨hσ₁, hs₁, ht₁⟩ := braidSlide_rows_letter [y₂, s₁, s₂, s₃, s₄] M k
  obtain ⟨hσ₂, hs₂, ht₂⟩ := braidSlide_rows_letter [y₂] M k
  have star := star_core_k (B := B) [] [] [s₁, s₂, s₃, s₄] M (nestObj [y₂, s₁, s₂, s₃, s₄] (unitObj B)) (nestObj [y₂] (unitObj B)) k
    (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B)) (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B))
    (by simpa only [nestHom, nestObj] using box_slide_pairCross4_fst s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) M)
    (isCast_blockInterchange_pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) k) (isCast_blockInterchange_pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) k)
    (blockInterchange M (nestHom [y₂, s₁, s₂, s₃, s₄] k)).symm (by simp only [nestObj, tensorObj_assoc, unit_tensorObj])
    (by simp only [nestObj, tensorObj_assoc, unit_tensorObj]) hs₁ ht₁ hσ₁
    (blockInterchange M (nestHom [y₂] k)).symm (by simp only [nestObj, tensorObj_assoc, unit_tensorObj])
    (by simp only [nestObj, tensorObj_assoc, unit_tensorObj]) hs₂ ht₂ hσ₂
    (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N) (heq_pairCross4_rest s₁ s₂ s₃ s₄ y₁ y₂ N)
    (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N') (heq_pairCross4_rest s₁ s₂ s₃ s₄ y₁ y₂ N')
  simpa only [nestComp₂₂, nestHom] using star

/-- **The box on the bundle's third strand past the pair**: the swap of the box `P` (on `s₃`) with the partner `k` on the rest before the
crossing — under `y₁ y₂ s₁ s₂`, `s₄` between — followed by the crossing with the rest `N'`, against the crossing with the rest `N` followed
by the swap under `s₁ s₂` with `s₄ y₁ y₂` between: `star_core_k` with the restless `pairCross4` as the crossing core. -/
theorem boxOnBundle₃_past_pair4_core (s₁ s₂ s₃ s₄ y₁ y₂ : B) (P : s₃ ⟶ s₃) {N N' : B} (k : N ⟶ N') :
    CastConj ((tlComp₂₂ y₁ (tlComp₂₂ y₂ (tlComp₂₂ s₁ (tlComp₂₂ s₂ (blockInterchange P (𝟙 s₄ ⊗ₘ k)).symm)))).hom ▷
        pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N')
      (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N ◁
        (tlComp₂₂ s₁ (tlComp₂₂ s₂ (blockInterchange P (𝟙 s₄ ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k)))).symm)).hom) := by
  obtain ⟨hσ₁, hs₁, ht₁⟩ := braidSlide_rows_letter [s₄] P k
  obtain ⟨hσ₂, hs₂, ht₂⟩ := braidSlide_rows_letter [s₄, y₁, y₂] P k
  have star := star_core_k (B := B) [] [y₁, y₂, s₁, s₂] [s₁, s₂] P (nestObj [s₄] (unitObj B)) (nestObj [s₄, y₁, y₂] (unitObj B)) k
    (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B)) (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B))
    (by simpa only [nestHom, nestObj] using box_slide_pairCross4_bundle₃ s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) P)
    (isCast_blockInterchange_pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) k) (isCast_blockInterchange_pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ (unitObj B) k)
    (blockInterchange P (nestHom [s₄] k)).symm (by simp only [nestObj, tensorObj_assoc, unit_tensorObj])
    (by simp only [nestObj, tensorObj_assoc, unit_tensorObj]) hs₁ ht₁ hσ₁
    (blockInterchange P (nestHom [s₄, y₁, y₂] k)).symm (by simp only [nestObj, tensorObj_assoc, unit_tensorObj])
    (by simp only [nestObj, tensorObj_assoc, unit_tensorObj]) hs₂ ht₂ hσ₂
    (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N) (heq_pairCross4_rest s₁ s₂ s₃ s₄ y₁ y₂ N)
    (pairCross4 s₁ s₂ s₃ s₄ y₁ y₂ N') (heq_pairCross4_rest s₁ s₂ s₃ s₄ y₁ y₂ N')
  simpa only [nestComp₂₂, nestHom] using star

end

end Cattrace.MonoidalBicategory
