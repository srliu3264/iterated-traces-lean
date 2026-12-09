import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW7
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW6
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_rebrO

/-! # `XiCoreL_S1Transport.ShapeW8`: the W shape, piece A — the brick's bookkeeping is the statement's first `rebr`; the brick at `U_T`

HELPER MODULE (G1 worker, W hand, 2026-10-30; prefix `xcLS1_tw_`). (1) The small iso-level laws the assembly's normalization uses
(`xcLS1_tw_compNat_rebracket`, `xcLS1_tw_assocInv_pass`, `xcLS1_tw_squarePaste_eq`, `xcLS1_tw_junction_assoc`, `xcLS1_tw_merge_cancel`,
`xcLS1_tw_merge_cancel'`, `xcLS1_tw_mergeJ`; drafted by the previous W hand, 2026-10-27). (2) The bookkeeping: the formal cell
`xcLS1_tw_R₁cell` from `AIn₀ ⬝ tplσ` to `cross ⬝ AIn₁` (the seven-letter rebracketing `xcLS1_tw_reb7Cell`, the pentagon square, the
two-strand tensorator split `xcLS1_tw_tlc₂Cell`, the bookkeeping block, the end bookkeeping, the tensorator merge, the rebracketing back),
built from `Cell.compAssoc`, `Cell.whiskerLComp` and the three bookkeeping cells `(threeFoldBraid_quasistrictBookkeeping _ _ _).some` of
`xcLS1_tw_pent_rebrO`, `xcLS1_tw_BK₄_rebrO`, `xcLS1_tw_ψ_rebrO` (ShapeW_rebr_iface, ShapeW_rebrO), in the order the brick has them; the three
cells with explicit types (`xcLS1_tw_rP`, `xcLS1_tw_rB`, `xcLS1_tw_rΨ`), `xcLS1_tw_pent_eq`, `xcLS1_tw_BK₄ψ_eq` (the unit constraints of
the far strand cancel in the middle of `compNat BK₄ ψ`), and `xcLS1_tw_R₁symm_eq`: **the inverse of the statement's first `rebr` is the
brick's bookkeeping composite**, by `Cell.eval_unique` (`rebr_eq_cell`) and `rfl`. (3) `xcLS1_tw_main₀`: **G4's brick core at the idle
`U_T` is the inverse of the statement's right-hand side**, in the explicit world: the previous hand's normalization (ShapeW5, ShapeW6),
the content block (`xcLS1_tw_content_eq`, ShapeW7), the common prefix peeled, and the bookkeeping block closed by `bicategory` once its
non-structural cells (`rP`, the tensorators, `rB`, `rΨ`) are the same on both sides. No `sorry`; footprint: standard axioms, the
bookkeeping node (`rebr`, `Cell.eval_unique`), and `xcLS1_tw_B7_sq` (ShapeW_B7_iface, proved). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

omit [SymmetricMonoidalBicategory B] in
/-- A three-square pasting whose middle square is an associator, re-bracketed so that the letter boundary sits at the
third square's first factor. -/
theorem xcLS1_tw_compNat_rebracket {P Q R S T U Y₂' C' : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ T} {a : T ⟶ U} {A : U ⟶ R}
    (N : x ≫ s ≅ t ≫ (a ≫ A)) {Y₂ : R ⟶ Y₂'} {c : Y₂' ⟶ C'} {t₂ : U ⟶ S} {y : S ⟶ C'} (M : (A ≫ Y₂) ≫ c ≅ t₂ ≫ y) :
    compNat N (compNat (α_ a A Y₂) M) =
      compNat (N ≪≫ (α_ t a A).symm) ((α_ A Y₂ c).symm ≪≫ M) ≪≫ whiskerRightIso (α_ t a t₂) y := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- `α⁻¹` passes an upper-letter cell and a strand cell under a common prefix. -/
theorem xcLS1_tw_assocInv_pass {P Q R S : B} (A : P ⟶ Q) (b : Q ⟶ R) {c c' : R ⟶ S} (θ : c ≅ c') {b' b'' : Q ⟶ R}
    (J₁ : b ≅ b') (J₂ : b' ≅ b'') {m : P ⟶ S} (Rr : (A ≫ b'') ≫ c' ≅ m) :
    (α_ A b c).symm ≪≫ (whiskerLeftIso (A ≫ b) θ ≪≫
      (whiskerRightIso (whiskerLeftIso A J₁ ≪≫ whiskerLeftIso A J₂) c' ≪≫ Rr)) =
      whiskerLeftIso A (whiskerLeftIso b θ ≪≫ (whiskerRightIso J₁ c' ≪≫ whiskerRightIso J₂ c')) ≪≫
        ((α_ A b'' c').symm ≪≫ Rr) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← associator_inv_naturality_right_assoc, ← associator_inv_naturality_middle_assoc,
    ← associator_inv_naturality_middle_assoc]

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tw_squarePaste_eq {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ τ = α_ a b w'' ≪≫ whiskerLeftIso a τ ≪≫ (α_ a w' b').symm ≪≫ whiskerRightIso σ b' ≪≫ α_ w a' b' := rfl

/-- The junction lemma, fully right-associated, with a continuation. -/
theorem xcLS1_tw_junction_assoc {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B) {m : _ ⟶ _}
    (R : (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T))) ≫
      ((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (lunit W ⊗ₘ 𝟙 T)))) ≅ m) :
    tlIso Z₁ (tlIso Z₂ (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) T)) ≪≫
      (tlIso Z₁ (tlIso Z₂ (tensorRightComp (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) T).symm) ≪≫
        ((xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ 𝟙 T)).symm ≪≫
          (whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)))
              (tlIso Z₁ (tlIso Z₂ (tensorRightComp (F ⊗ₘ 𝟙 W) (lunit W) T).symm)) ≪≫
            (whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)))
              (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (lunit W ⊗ₘ 𝟙 T)).symm ≪≫ R)))) =
    (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) ≫ (lunit W ⊗ₘ 𝟙 T))).symm ≪≫
      (whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T)))
        (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (lunit W ⊗ₘ 𝟙 T)).symm ≪≫ R) := by
  have e := congrArg (fun X => X ≪≫ R) (xcLS1_tw_junction F Z₁ Z₂ W T)
  simpa only [Iso.trans_assoc, whiskerLeftIso_trans'] using e

omit [SymmetricMonoidalBicategory B] in
/-- A merge on the far strand of a square, cancelled by its inverse split in the next square's source. -/
theorem xcLS1_tw_merge_cancel {P Q R S : B} (a : P ⟶ Q) {s s' : Q ⟶ R} (mg : s ≅ s') (J : s' ≅ s) (h : mg ≪≫ J = Iso.refl s)
    {c c' : R ⟶ S} (θ : c ≅ c') {m : Q ⟶ S} (M : s ≫ c' ≅ m) {u : P ⟶ S} (Rr : a ≫ m ≅ u) :
    whiskerRightIso (whiskerLeftIso a mg) c ≪≫ (α_ a s' c ≪≫
      (whiskerLeftIso a (whiskerLeftIso s' θ ≪≫ (whiskerRightIso J c' ≪≫ M)) ≪≫ Rr)) =
    α_ a s c ≪≫ (whiskerLeftIso a (whiskerLeftIso s θ ≪≫ M) ≪≫ Rr) := by
  have h' : mg.hom ≫ J.hom = 𝟙 s := by simpa using congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc,
    Category.assoc, ← comp_whiskerRight, h', id_whiskerRight, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- Variant of `xcLS1_tw_merge_cancel`: the inverse split comes in two whiskered pieces and nothing follows. -/
theorem xcLS1_tw_merge_cancel' {P Q R S : B} (a : P ⟶ Q) {s s' s'' : Q ⟶ R} (mg : s ≅ s') (J₁ : s' ≅ s'') (J₂ : s'' ≅ s)
    (h : mg ≪≫ (J₁ ≪≫ J₂) = Iso.refl s) {c c' : R ⟶ S} (θ : c ≅ c') :
    whiskerRightIso (whiskerLeftIso a mg) c ≪≫ (α_ a s' c ≪≫
      whiskerLeftIso a (whiskerLeftIso s' θ ≪≫ (whiskerRightIso J₁ c' ≪≫ whiskerRightIso J₂ c'))) =
    α_ a s c ≪≫ whiskerLeftIso a (whiskerLeftIso s θ) := by
  have h' : mg.hom ≫ J₁.hom ≫ J₂.hom = 𝟙 s := by simpa using congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp, Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, h',
    id_whiskerRight, Category.comp_id]

section Main
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The merge of the far strands of the first end cancels the split of the middle's source. -/
theorem xcLS1_tw_mergeJ (T : B) :
    (xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T) ≪≫
        tlIso Z₁ (tlIso Z₂ (whiskerLeftIso ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (trIso (xcLS1_tw_ℓIso W) T)))) ≪≫
      ((xcLS1_tw_tlc₂ Z₁ Z₂ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T) (lunit W ⊗ₘ 𝟙 T)).symm ≪≫
        whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T))) (xcLS1_tw_hmS Z₁ Z₂ T (xcLS1_tw_ℓIso W)).symm) =
    Iso.refl _ := by
  rw [xcLS1_tw_tlIso₂_whiskerLeftIso, xcLS1_tw_hmS_eq]
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl, whiskerLeftIso_symm_eq,
    whiskerLeftIso_self_symm_assoc, whiskerLeftIso_self_symm]

end Main

section Rebr
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B)

omit [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] in
/-- The seven-letter rebracketing `(((t₁ t₂) t₃) t₄) (t₅ (t₆ t₇)) → t₁ ((((t₂ t₃) t₄) t₅) (t₆ t₇))` as a formal cell. -/
def xcLS1_tw_reb7Cell {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B} (t₁ : Word X₀ X₁) (t₂ : Word X₁ X₂) (t₃ : Word X₂ X₃) (t₄ : Word X₃ X₄)
    (t₅ : Word X₄ X₅) (t₆ : Word X₅ X₆) (t₇ : Word X₆ X₇) :
    Cell ((((t₁.comp t₂).comp t₃).comp t₄).comp (t₅.comp (t₆.comp t₇)))
      (t₁.comp ((((t₂.comp t₃).comp t₄).comp t₅).comp (t₆.comp t₇))) :=
  Cell.trans (Cell.compR (Cell.trans (Cell.compAssoc (t₁.comp t₂) t₃ t₄)
      (Cell.trans (Cell.compAssoc t₁ t₂ (t₃.comp t₄)) (Cell.compL t₁ (Cell.symm (Cell.compAssoc t₂ t₃ t₄))))) (t₅.comp (t₆.comp t₇)))
    (Cell.trans (Cell.compAssoc t₁ ((t₂.comp t₃).comp t₄) (t₅.comp (t₆.comp t₇)))
      (Cell.compL t₁ (Cell.symm (Cell.compAssoc ((t₂.comp t₃).comp t₄) t₅ (t₆.comp t₇)))))

/-- The two-strand tensorator `xcLS1_tw_tlc₂ Z₁ Z₂` as a formal cell. -/
def xcLS1_tw_tlc₂Cell {s t r : Obj B} (u : Word s t) (v : Word t r) :
    Cell ((Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) u)).comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) v)))
      (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (u.comp v))) :=
  Cell.trans (Cell.whiskerLComp (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) u) (Word.whiskerL (Obj.atom Z₂) v))
    (Cell.whiskerL (Obj.atom Z₁) (Cell.whiskerLComp (Obj.atom Z₂) u v))

/-- The ten-strand letters of the W words (`Obj B`): `xcLS1_tw_wt k` the template's letters at the pair, `xcLS1_tw_wc k` G4's. -/
abbrev xcLS1_tw_wt₁ := Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T))
abbrev xcLS1_tw_wt₂ := Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)).tensor T)
abbrev xcLS1_tw_wt₃ := Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) T
abbrev xcLS1_tw_wt₄ := Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W))) T
abbrev xcLS1_tw_wt₅ := Word.assoc (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T
abbrev xcLS1_tw_wt₆ := Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)
abbrev xcLS1_tw_wt₇ := Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))
abbrev xcLS1_tw_wc₁₁ := Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T)))
abbrev xcLS1_tw_wc₁₂ := Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T))
abbrev xcLS1_tw_wc₁ := Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂)
  (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T)) (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T)))
abbrev xcLS1_tw_wc₂ := Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) (((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))).tensor T)
abbrev xcLS1_tw_wc₃ := Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) T
abbrev xcLS1_tw_wc₄ := Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) T
abbrev xcLS1_tw_wc₅ := Word.assoc ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T
abbrev xcLS1_tw_wc₆ := Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)
abbrev xcLS1_tw_wc₇ := Word.whiskerL (Obj.atom y₁) (Word.comp (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
  (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))
/-- The pair-grouping associator under the two strands and the rest (`Z₁ ◁ Z₂ ◁ (a• ▷ T)`), and on the far strand (`a• ▷ ((Z₁ Z₂) T)`). -/
abbrev xcLS1_tw_wv := Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W)) T))
abbrev xcLS1_tw_waT := Word.whiskerR (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)

/-- The words of the three bookkeeping lemmas (`xcLS1_tw_pent_rebrO`, `xcLS1_tw_BK₄_rebrO`, `xcLS1_tw_ψ_rebrO`), as there. -/
abbrev xcLS1_tw_wP₁ := Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor T))))
  (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.assocInv ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) T)))
abbrev xcLS1_tw_wP₂ := Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))))
  (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.comp (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))))
abbrev xcLS1_tw_wB₁ := Word.comp (Word.whiskerL (Obj.atom Z₁) (Word.whiskerL (Obj.atom Z₂) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T)))
  (xcLS1_tw_mWordO Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)))
abbrev xcLS1_tw_wB₂ := Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
  (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
abbrev xcLS1_tw_wΨ₁ := Word.comp (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
  (Word.comp (Word.assoc ((Obj.atom y₁).tensor (Obj.atom y₂)) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
    (Word.whiskerL ((Obj.atom y₁).tensor (Obj.atom y₂)) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))
abbrev xcLS1_tw_wΨ₂ := Word.comp (Word.comp (Word.assoc (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
    (Word.whiskerL (Obj.atom y₁) (Word.comp (Word.assoc (Obj.atom y₂) (Obj.atom W) (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T))
      (Word.whiskerL (Obj.atom y₂) (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))))
  (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) ((Obj.atom W).tensor ((Obj.atom Z₁).tensor ((Obj.atom Z₂).tensor T))))

/-- The rest after the first letter: the block at the pair then the last two letters. -/
abbrev xcLS1_tw_wR := Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)))
  (Word.comp (xcLS1_tw_wt₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₇ y₁ y₂ Z₁ Z₂ W T))

/-- **The formal bookkeeping cell of the W brick**, from `AIn₀ ⬝ tplσ` to `cross ⬝ AIn₁`, in the order of the brick: the rebracketing,
the pentagon square, the tensorator split, the block, the end bookkeeping, the tensorator merge, the rebracketing back. -/
def xcLS1_tw_R₁cell :
    Cell (Word.comp (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWtplσ y₁ y₂ Z₁ Z₂ W T))
      (Word.comp (xcLS1_tWcross y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T)) :=
  Cell.trans (Cell.compL (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_reb7Cell (xcLS1_tw_wt₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₂ y₁ y₂ Z₁ Z₂ W T)
      (xcLS1_tw_wt₃ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₄ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₅ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₆ y₁ y₂ Z₁ Z₂ W T)
      (xcLS1_tw_wt₇ y₁ y₂ Z₁ Z₂ W T)))
  (Cell.trans (Cell.symm (Cell.compAssoc (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wR y₁ y₂ Z₁ Z₂ W T)))
  (Cell.trans (Cell.compR (threeFoldBraid_quasistrictBookkeeping (xcLS1_tw_wP₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wP₂ y₁ y₂ Z₁ Z₂ W T) rfl).some
      (xcLS1_tw_wR y₁ y₂ Z₁ Z₂ W T))
  (Cell.trans (Cell.compR (Cell.compL (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Cell.symm (xcLS1_tw_tlc₂Cell Z₁ Z₂
      (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T) (Word.whiskerR (xcLS1_tw_a₂Word y₁ y₂ W) T))))
      (xcLS1_tw_wR y₁ y₂ Z₁ Z₂ W T))
  (Cell.trans (Cell.compAssoc (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Word.comp (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wv y₁ y₂ Z₁ Z₂ W T))
      (xcLS1_tw_wR y₁ y₂ Z₁ Z₂ W T))
  (Cell.trans (Cell.compL (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Cell.compAssoc (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wv y₁ y₂ Z₁ Z₂ W T)
      (xcLS1_tw_wR y₁ y₂ Z₁ Z₂ W T)))
  (Cell.trans (Cell.compL (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Cell.compL (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T) (Cell.symm (Cell.compAssoc
      (xcLS1_tw_wv y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_mWordO Z₁ Z₂ T (((Obj.atom y₁).tensor (Obj.atom y₂)).tensor (Obj.atom W)))
      (Word.comp (xcLS1_tw_wt₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₇ y₁ y₂ Z₁ Z₂ W T))))))
  (Cell.trans (Cell.compL (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Cell.compL (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T)
      (Cell.compR (threeFoldBraid_quasistrictBookkeeping (xcLS1_tw_wB₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wB₂ y₁ y₂ Z₁ Z₂ W T)
        (xcLS1_tw_BK₄_brO y₁ y₂ Z₁ Z₂ W T)).some (Word.comp (xcLS1_tw_wt₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₇ y₁ y₂ Z₁ Z₂ W T)))))
  (Cell.trans (Cell.compL (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Cell.compL (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T) (Cell.compAssoc
      (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (xcLS1_tw_waT y₁ y₂ Z₁ Z₂ W T)
      (Word.comp (xcLS1_tw_wt₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wt₇ y₁ y₂ Z₁ Z₂ W T)))))
  (Cell.trans (Cell.compL (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (Cell.compL (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T)
      (Cell.compL (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
        (threeFoldBraid_quasistrictBookkeeping (xcLS1_tw_wΨ₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wΨ₂ y₁ y₂ Z₁ Z₂ W T) rfl).some)))
  (Cell.trans (Cell.symm (Cell.compAssoc (xcLS1_tw_wc₁₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₁₂ y₁ y₂ Z₁ Z₂ W T)
      (Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (xcLS1_tw_wΨ₂ y₁ y₂ Z₁ Z₂ W T))))
  (Cell.trans (Cell.compR (xcLS1_tw_tlc₂Cell Z₁ Z₂ (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom W) T))
      (Word.assocInv (Obj.atom y₁) ((Obj.atom y₂).tensor (Obj.atom W)) T))
      (Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W)))) (xcLS1_tw_wΨ₂ y₁ y₂ Z₁ Z₂ W T)))
  (Cell.trans (Cell.compL (xcLS1_tw_wc₁ y₁ y₂ Z₁ Z₂ W T) (Cell.symm (Cell.compAssoc
      (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
      (Word.comp (xcLS1_tw_wc₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₇ y₁ y₂ Z₁ Z₂ W T)) (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T))))
  (Cell.trans (Cell.symm (Cell.compAssoc (xcLS1_tw_wc₁ y₁ y₂ Z₁ Z₂ W T)
      (Word.comp (xcLS1_tw_mWordO Z₁ Z₂ T ((Obj.atom y₁).tensor ((Obj.atom y₂).tensor (Obj.atom W))))
        (Word.comp (xcLS1_tw_wc₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₇ y₁ y₂ Z₁ Z₂ W T))) (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T)))
  (Cell.compR (Cell.symm (xcLS1_tw_reb7Cell (xcLS1_tw_wc₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₂ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₃ y₁ y₂ Z₁ Z₂ W T)
      (xcLS1_tw_wc₄ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₅ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₆ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wc₇ y₁ y₂ Z₁ Z₂ W T)))
      (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T)))))))))))))))

theorem xcLS1_tw_reb7Cell_eval {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : Obj B} (t₁ : Word X₀ X₁) (t₂ : Word X₁ X₂) (t₃ : Word X₂ X₃)
    (t₄ : Word X₃ X₄) (t₅ : Word X₄ X₅) (t₆ : Word X₅ X₆) (t₇ : Word X₆ X₇) :
    (xcLS1_tw_reb7Cell t₁ t₂ t₃ t₄ t₅ t₆ t₇).eval = xcLS1_tw_reb7 t₁.eval t₂.eval t₃.eval t₄.eval t₅.eval t₆.eval t₇.eval := rfl

theorem xcLS1_tw_tlc₂Cell_eval {s t r : Obj B} (u : Word s t) (v : Word t r) :
    (xcLS1_tw_tlc₂Cell Z₁ Z₂ u v).eval = xcLS1_tw_tlc₂ Z₁ Z₂ u.eval v.eval := rfl

/-- The three bookkeeping cells of the brick, typed on the explicit 1-cells: the pentagon square under the two strands, the bookkeeping
block, the end bookkeeping. -/
def xcLS1_tw_rP :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval)) ≅
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 y₁ ⊗ₘ assocInv y₂ W T.eval))) ≫
        (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ (y₂ ⊗ W) T.eval ≫ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)))) :=
  rebr (xcLS1_tw_wP₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wP₂ y₁ y₂ Z₁ Z₂ W T) rfl

def xcLS1_tw_rB :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval))) ≫ xcLS1_tw_mL Z₁ Z₂ T.eval ((y₁ ⊗ y₂) ⊗ W) ≅
      xcLS1_tw_mL Z₁ Z₂ T.eval (y₁ ⊗ (y₂ ⊗ W)) ≫ (assocInv y₁ y₂ W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T.eval)) :=
  rebr (xcLS1_tw_wB₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wB₂ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_BK₄_brO y₁ y₂ Z₁ Z₂ W T)

def xcLS1_tw_rΨ :
    (assocInv y₁ y₂ W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T.eval)) ≫
        (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))) ≅
      (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫
          (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))))) ≫
        assocInv y₁ y₂ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))) :=
  rebr (xcLS1_tw_wΨ₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_wΨ₂ y₁ y₂ Z₁ Z₂ W T) rfl

/-- The pentagon square under the two strands is `rP` (`xcLS1_tw_pent_rebrO`). -/
theorem xcLS1_tw_pent_eq :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (pentRev y₁ y₂ W T.eval).symm) = xcLS1_tw_rP y₁ y₂ Z₁ Z₂ W T :=
  xcLS1_tw_pent_rebrO y₁ y₂ Z₁ Z₂ W T

/-- The bookkeeping block pasted with the end bookkeeping is `compNat rB rΨ`: the unit constraints of the far strand cancel in the middle. -/
theorem xcLS1_tw_BK₄ψ_eq :
    compNat (xcLS1_tw_BK₄ Z₁ Z₂ T.eval W) (xcLS1_tw_B7_ψ Z₁ Z₂ W T.eval) =
      compNat (xcLS1_tw_rB y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_rΨ y₁ y₂ Z₁ Z₂ W T) := by
  have h := xcLS1_tw_BK₄_rebrO y₁ y₂ Z₁ Z₂ W T
  have h' : xcLS1_tw_BK₄ Z₁ Z₂ T.eval W =
      xcLS1_tw_rB y₁ y₂ Z₁ Z₂ W T ≪≫
        (whiskerLeftIso (xcLS1_tw_mL Z₁ Z₂ T.eval (y₁ ⊗ (y₂ ⊗ W)))
          (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T.eval))))).symm := by
    have hh : (xcLS1_tw_BK₄ Z₁ Z₂ T.eval W).hom ≫ xcLS1_tw_mL Z₁ Z₂ T.eval (y₁ ⊗ (y₂ ⊗ W)) ◁
        (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂))) (Iso.refl (𝟙 T.eval)))).hom =
        (xcLS1_tw_rB y₁ y₂ Z₁ Z₂ W T).hom := by
      have e := congrArg Iso.hom h
      simp only [Iso.trans_hom, whiskerLeftIso_hom] at e
      exact e
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv]
    rw [← hh, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  have hψ : xcLS1_tw_B7_ψ Z₁ Z₂ W T.eval =
      whiskerRightIso (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tιTens (xcLS1_tιTens (Iso.refl (𝟙 Z₁)) (Iso.refl (𝟙 Z₂)))
        (Iso.refl (𝟙 T.eval)))) _ ≪≫ xcLS1_tw_rΨ y₁ y₂ Z₁ Z₂ W T :=
    xcLS1_tw_ψ_rebrO y₁ y₂ Z₁ Z₂ W T
  rw [h', hψ, whiskerLeftIso_symm_eq, compNat_conj_middle, whiskerRightIso_symm_self_assoc]

/-- **The inverse of the statement's first bookkeeping cell**, as the brick has it: the rebracketing, the pentagon square, the tensorator
split, the block, the end bookkeeping, the tensorator merge, the rebracketing back (`xcLS1_tw_R₁cell` evaluated). -/
theorem xcLS1_tw_R₁symm_eq :
    (xcLS1_tw_R₁ y₁ y₂ Z₁ Z₂ W T).symm =
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval)))
        (xcLS1_tw_reb7 (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval)) (assocInv Z₁ Z₂ (((y₁ ⊗ y₂) ⊗ W) ⊗ T.eval))
          (assocInv (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) T.eval) (braid (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) ⊗ₘ 𝟙 T.eval)
          (assoc ((y₁ ⊗ y₂) ⊗ W) (Z₁ ⊗ Z₂) T.eval) (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval))
          (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))) ≪≫
      ((α_ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval))) (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval))
          (xcLS1_tw_mL Z₁ Z₂ T.eval ((y₁ ⊗ y₂) ⊗ W) ≫
            (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))))).symm ≪≫
      (whiskerRightIso (xcLS1_tw_rP y₁ y₂ Z₁ Z₂ W T) _ ≪≫
      (whiskerRightIso (whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (𝟙 y₁ ⊗ₘ assocInv y₂ W T.eval)))
          (xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ (y₂ ⊗ W) T.eval) (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)).symm) _ ≪≫
      (α_ _ _ _ ≪≫
      (whiskerLeftIso _ (α_ _ _ _) ≪≫
      (whiskerLeftIso _ (whiskerLeftIso _ (α_ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T.eval)))
          (xcLS1_tw_mL Z₁ Z₂ T.eval ((y₁ ⊗ y₂) ⊗ W))
          (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)))).symm) ≪≫
      (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (xcLS1_tw_rB y₁ y₂ Z₁ Z₂ W T) _)) ≪≫
      (whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (xcLS1_tw_rΨ y₁ y₂ Z₁ Z₂ W T))) ≪≫
      ((α_ _ _ _).symm ≪≫
      (whiskerRightIso (xcLS1_tw_tlc₂ Z₁ Z₂ (𝟙 y₁ ⊗ₘ assocInv y₂ W T.eval) (assocInv y₁ (y₂ ⊗ W) T.eval)) _ ≪≫
      (whiskerLeftIso _ (α_ (xcLS1_tw_mL Z₁ Z₂ T.eval (y₁ ⊗ (y₂ ⊗ W)))
          (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫
            (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)))))
          (assocInv y₁ y₂ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))))).symm ≪≫
      ((α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tw_reb7
          (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ W T.eval) ≫ assocInv y₁ (y₂ ⊗ W) T.eval)))
          (assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval)) (assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T.eval)
          (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T.eval) (assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T.eval)
          (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T.eval))
          (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))))).symm
        (assocInv y₁ y₂ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))))))))))))))))) := by
  have h : (xcLS1_tw_R₁ y₁ y₂ Z₁ Z₂ W T).symm = (xcLS1_tw_R₁cell y₁ y₂ Z₁ Z₂ W T).eval :=
    (rebr_symm _ _ _).trans (rebr_eq_cell _ _)
  rw [h]
  unfold xcLS1_tw_R₁cell xcLS1_tw_rP xcLS1_tw_rB xcLS1_tw_rΨ rebr
  simp only [Cell.eval, xcLS1_tw_reb7Cell_eval, xcLS1_tw_tlc₂Cell_eval, Word.eval, Obj.eval]
  rfl

end Rebr

section Merge
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The merge `xcLS1_tWM₀`, explicit. -/
abbrev xcLS1_tw_M₀ex := xcLS1_tw_tlc₂ Z₁ Z₂ (assocInv y₁ y₂ (W ⊗ T.eval)) ((F ⊗ₘ 𝟙 (W ⊗ T.eval)) ≫ lunit (W ⊗ T.eval))

theorem xcLS1_tw_M₀ex_eq : @xcLS1_tWM₀ B _ _ y₁ y₂ Z₁ Z₂ W T F = xcLS1_tw_M₀ex y₁ y₂ Z₁ Z₂ W T F := rfl

/-- **G4's W brick at the idle `U_T` is the statement's right-hand side, inverted** (explicit world): the previous hand's normalization of
the brick (`xcLS1_tw_B1_eq`, the source splits, `xcLS1_tw_mid_t`, `xcLS1_tw_B7_sq`, `xcLS1_tw_midB7`, `xcLS1_tw_frontEnd`), the content block
(`xcLS1_tw_content_eq`), and the bookkeeping (`xcLS1_tw_pent_eq`, `xcLS1_tw_BK₄ψ_eq`, `xcLS1_tw_R₁symm_eq`), closed by `bicategory`. -/
theorem xcLS1_tw_main₀ :
    compNat (compNat (compNat (sinkAcrossB1g F Z₁ Z₂ W T.eval)
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W) (𝟙 T.eval)))
      (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)) (𝟙 T.eval)))
    (compNat (assocNat (sinkAtF F W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T.eval)) (sinkAcrossB7g F Z₁ Z₂ W T.eval)) =
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tw_R₁ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_Send F Z₁ Z₂ W T) ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval)))
        (whiskerLeftIso (xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T) (xcLS1_tw_σ₁ F Z₁ Z₂ W T).symm ≪≫
          (squarePaste (xcLS1_tw_𝕋ex F Z₁ Z₂ W T) (xcLS1_tw_𝔼ex Z₁ Z₂ W T)).symm ≪≫
          whiskerRightIso (xcLS1_tw_σsrc F Z₁ Z₂ W T) (xcLS1_tw_tplEEx Z₁ Z₂ W T) ≪≫
          whiskerLeftIso (xcLS1_tw_Ssrc F Z₁ Z₂ W T) (xcLS1_tw_R₂ Z₁ Z₂ W T)) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tw_M₀ex y₁ y₂ Z₁ Z₂ W T F) (xcLS1_tw_cr'Ex Z₁ Z₂ W T)).symm := by
  conv_lhs =>
    rw [xcLS1_tw_B1_eq, xcLS1_tw_compNat_srcSplit', xcLS1_tw_compNat_srcSplit', xcLS1_tw_compNat_srcSplit',
      compNat_assoc', xcLS1_tw_mid_t, xcLS1_tw_B7_sq, xcLS1_tw_midB7, xcLS1_tw_frontEnd]
    unfold xcLS1_tw_φ₂
    rw [← Iso.trans_assoc (compNat _ _), compNat_conj_middle, compNat_conj_lower, xcLS1_tw_exchange_iso_assoc]
    simp only [Iso.trans_assoc]
    rw [whiskerRightIso_trans_assoc, xcLS1_tw_hcS_eq, xcLS1_tw_hcS_eq]
    simp only [Iso.trans_assoc, whiskerLeftIso_trans']
    rw [xcLS1_tw_junction_assoc, compNat_assoc, compNat_conj_first, compNat_conj_middle, xcLS1_tw_exchange_iso_assoc]
    simp only [Iso.trans_assoc]
    rw [whiskerRightIso_trans_assoc, Iso.self_symm_id_assoc, ← compNat_conj_middle, xcLS1_tw_compNat_rebracket,
      xcLS1_tw_squarePaste_eq (compNat (xcLS1_tw_BK₄ _ _ _ _) (xcLS1_tw_B7_ψ _ _ _ _))]
    simp only [Iso.trans_assoc]
    rw [xcLS1_tw_assocInv_pass]
    simp only [Iso.trans_assoc, Iso.symm_self_id_assoc]
    rw [whiskerLeftIso_trans_assoc, compNat_conj_upper₂]
    simp only [Iso.trans_assoc]
    rw [whiskerLeftIso_trans_assoc]
    unfold xcLS1_tw_Cx
    simp only [Iso.trans_assoc, whiskerRightIso_trans']
    rw [xcLS1_tw_merge_cancel' _ _ _ _ (xcLS1_tw_mergeJ y₁ y₂ Z₁ Z₂ W F T.eval)]
    rw [compNat_conj_upper₂]
    simp only [Iso.trans_assoc]
    rw [← Iso.trans_assoc (whiskerLeftIso _ _) (whiskerLeftIso _ _), ← whiskerLeftIso_trans']
  conv_rhs =>
    simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq, Iso.trans_assoc]
  rw [xcLS1_tw_content_eq]
  simp only [whiskerLeftIso_trans', Iso.trans_assoc]
  refine congrArg (Iso.trans _) ?_
  refine congrArg (Iso.trans _) ?_
  refine congrArg (Iso.trans _) ?_
  refine congrArg (Iso.trans _) ?_
  refine congrArg (Iso.trans _) ?_
  refine congrArg (Iso.trans _) ?_
  rw [xcLS1_tw_pent_eq, xcLS1_tw_BK₄ψ_eq, xcLS1_tw_R₁symm_eq]
  unfold xcLS1_tw_tlc₂ xcLS1_tw_reb7
  dsimp only [xcLS1_tw_mL, xcLS1_tw_Send, xcLS1_tw_crEx, xcLS1_tw_tplσEx, sinkAtF]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, compNat_hom, Iso.refl_hom, id_whiskerRight, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

end Merge

end
end TwoDualizableData
end Cattrace
