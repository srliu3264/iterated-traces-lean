import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW4

/-! # `XiCoreL_S1Transport.ShapeW7`: the W shape, piece A — the explicit world, and the content block of the brick

HELPER MODULE (G1 worker, W hand, 2026-10-30; prefix `xcLS1_tw_`). The statement `xcLS1_t_W_sq` is written on the `Word.eval`s of its
ten-strand words; the brick `sinkAcrossWg` on the explicit 1-cells. The two agree only up to unfolding `Word.eval`, which `rw` does not
see (a goal holding both is not type-correct at reducible transparency and `rw` fails on it), so every intermediate lemma of the assembly is
stated on the explicit 1-cells and the statement is reached by one `exact` at the end (ShapeW_stmt). Here: the explicit 1-cells
(`xcLS1_tw_crEx` = G4's `cross`, `xcLS1_tw_cr'Ex`, `xcLS1_tw_tplσEx`, `xcLS1_tw_tplEEx`, `xcLS1_tw_tplIEx`, the sink strands `xcLS1_tw_hS`,
`xcLS1_tw_Ssrc`, `xcLS1_tw_Send`) with `rfl` bridges to the `Word.eval`s; the statement's two bookkeeping cells with explicit types
(`xcLS1_tw_R₁`, `xcLS1_tw_R₂`), its 𝕋 and 𝔼 at the idle `U_T` as explicit nests (`xcLS1_tw_𝕋ex`, `xcLS1_tw_𝔼ex`, `rfl` to `xcLS1_tW𝕋`,
`xcLS1_tW𝔼`), the sink forms `xcLS1_tw_σsrc`, `xcLS1_tw_σ₁` and the squares `xcLS1_tw_S₁`, `S₆`, `S₇`; the seven-letter rebracketing
`xcLS1_tw_reb7`; two iso-level laws (`xcLS1_tw_exchange_iso_assoc`, `xcLS1_tw_compNat_fold₀`).

* `xcLS1_tw_R₂_eq`: the statement's second `rebr` is the removal of the erased template's two unit letters (`λ_`, `(tensorFun B).mapId` twice,
  `λ_`), by `rebr_eq_cell` with the formal cell and `rfl`.
* `xcLS1_tw_content_eq`: **the content block of the brick** (the statement's `σ_src⁻¹`, the unit letter, `S₁`, the block `squarePaste 𝕋₂₅ 𝔼₂₅`,
  the B7 interface's `S₆ S₇`, `σ₁`, as `xcLS1_tw_main₀`'s normalization leaves them under `AIn₀ ◁`) **is the statement's inner block at `U_T`**
  (`wl Ssrc R₂⁻¹ ≪≫ wr σsrc⁻¹ tplE ≪≫ squarePaste 𝕋 𝔼 ≪≫ wl tplσ σ₁`) up to the rebracketing `xcLS1_tw_reb7` of the template's letters:
  both nests are brought to `compNat S₁ (compNat S₂ … (compNat S₆ S₇))` (`compNat_squarePaste`, `compNat_assoc`, the `compNat_conj_*` laws),
  `σsrc⁻¹` is moved to the front by one whisker exchange, and the rest is coherence (`bicategory`): the non-structural cells left are
  `σsrc⁻¹`, the two unit constraints of `xcLS1_tw_u₂`, the seven-square nest and `σ₁`, in the same order on both sides.

No `sorry`; footprint: standard axioms plus the bookkeeping node (`rebr`, `Cell.eval_unique`) through `xcLS1_tw_R₂`. -/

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
/-- The rebracketing of seven letters from the template's nesting `(((t₁ t₂) t₃) t₄) (t₅ (t₆ t₇))` to `t₁ ((((t₂ t₃) t₄) t₅) (t₆ t₇))`
(the first letter alone, then the block of four, then the last two). -/
def xcLS1_tw_reb7 {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : B} (t₁ : X₀ ⟶ X₁) (t₂ : X₁ ⟶ X₂) (t₃ : X₂ ⟶ X₃) (t₄ : X₃ ⟶ X₄) (t₅ : X₄ ⟶ X₅)
    (t₆ : X₅ ⟶ X₆) (t₇ : X₆ ⟶ X₇) :
    (((t₁ ≫ t₂) ≫ t₃) ≫ t₄) ≫ (t₅ ≫ (t₆ ≫ t₇)) ≅ t₁ ≫ ((((t₂ ≫ t₃) ≫ t₄) ≫ t₅) ≫ (t₆ ≫ t₇)) :=
  whiskerRightIso (α_ (t₁ ≫ t₂) t₃ t₄ ≪≫ α_ t₁ t₂ (t₃ ≫ t₄) ≪≫ whiskerLeftIso t₁ (α_ t₂ t₃ t₄).symm) (t₅ ≫ (t₆ ≫ t₇)) ≪≫
    α_ t₁ ((t₂ ≫ t₃) ≫ t₄) (t₅ ≫ (t₆ ≫ t₇)) ≪≫ whiskerLeftIso t₁ (α_ ((t₂ ≫ t₃) ≫ t₄) t₅ (t₆ ≫ t₇)).symm

omit [SymmetricMonoidalBicategory B] in
/-- Whisker exchange at the level of isomorphisms, with a continuation. -/
theorem xcLS1_tw_exchange_iso_assoc {X Y Z : B} {f g : X ⟶ Y} (ζ : f ≅ g) {k k' : Y ⟶ Z} (χ : k ≅ k') {m : X ⟶ Z}
    (R : g ≫ k' ≅ m) :
    whiskerRightIso ζ k ≪≫ (whiskerLeftIso g χ ≪≫ R) = whiskerLeftIso f χ ≪≫ (whiskerRightIso ζ k' ≪≫ R) := by
  ext; simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]; rw [whisker_exchange_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- `▷n ≪≫ α ≪≫ ◁m = α ≪≫ compNat n m ≪≫ α` (the definition of `compNat`, read backwards, without a continuation). -/
theorem xcLS1_tw_compNat_fold₀ {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    whiskerRightIso n s₂ ≪≫ (α_ t₁ y₁ s₂ ≪≫ whiskerLeftIso t₁ m) = α_ x s₁ s₂ ≪≫ (compNat n m ≪≫ α_ t₁ t₂ y) := by
  simp only [compNat, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id, Iso.trans_refl]

section Ex
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B)

/-- G4's `cross` (the brick's upper side), explicit. -/
abbrev xcLS1_tw_crEx : Z₁ ⊗ (Z₂ ⊗ (y₁ ⊗ (y₂ ⊗ (W ⊗ T.eval)))) ⟶ y₁ ⊗ (y₂ ⊗ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)))) :=
  (((((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ W T.eval) ≫ assocInv y₁ (y₂ ⊗ W) T.eval))) ≫
        assocInv Z₁ Z₂ ((y₁ ⊗ (y₂ ⊗ W)) ⊗ T.eval)) ≫ assocInv (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) T.eval) ≫
      (braid (Z₁ ⊗ Z₂) (y₁ ⊗ (y₂ ⊗ W)) ⊗ₘ 𝟙 T.eval)) ≫
    (assoc (y₁ ⊗ (y₂ ⊗ W)) (Z₁ ⊗ Z₂) T.eval ≫
      (assoc y₁ (y₂ ⊗ W) ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫
        (𝟙 y₁ ⊗ₘ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)))))))

/-- G4's `cross'` (the fired letter), explicit. -/
abbrev xcLS1_tw_cr'Ex : Z₁ ⊗ (Z₂ ⊗ (W ⊗ T.eval)) ⟶ W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)) :=
  ((assocInv Z₁ Z₂ (W ⊗ T.eval) ≫ assocInv (Z₁ ⊗ Z₂) W T.eval) ≫ (braid (Z₁ ⊗ Z₂) W ⊗ₘ 𝟙 T.eval)) ≫
    (assoc W (Z₁ ⊗ Z₂) T.eval ≫ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))

/-- The template with the pair substituted (`xcLS1_tWtplσ`), explicit. -/
abbrev xcLS1_tw_tplσEx : Z₁ ⊗ (Z₂ ⊗ ((y₁ ⊗ y₂) ⊗ (W ⊗ T.eval))) ⟶ (y₁ ⊗ y₂) ⊗ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))) :=
  ((((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval)) ≫ assocInv Z₁ Z₂ (((y₁ ⊗ y₂) ⊗ W) ⊗ T.eval)) ≫
      assocInv (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) T.eval) ≫ (braid (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) ⊗ₘ 𝟙 T.eval)) ≫
    (assoc ((y₁ ⊗ y₂) ⊗ W) (Z₁ ⊗ Z₂) T.eval ≫
      (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))))

/-- The erased template (`xcLS1_tWtplE`), explicit. -/
abbrev xcLS1_tw_tplEEx : Z₁ ⊗ (Z₂ ⊗ (W ⊗ T.eval)) ⟶ W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)) :=
  ((((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ 𝟙 (W ⊗ T.eval))) ≫ assocInv Z₁ Z₂ (W ⊗ T.eval)) ≫ assocInv (Z₁ ⊗ Z₂) W T.eval) ≫
      (braid (Z₁ ⊗ Z₂) W ⊗ₘ 𝟙 T.eval)) ≫
    (assoc W (Z₁ ⊗ Z₂) T.eval ≫ (𝟙 (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T.eval)) ≫ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)))

theorem xcLS1_tw_crEx_eq : (xcLS1_tWcross y₁ y₂ Z₁ Z₂ W T).eval = xcLS1_tw_crEx y₁ y₂ Z₁ Z₂ W T := rfl
theorem xcLS1_tw_cr'Ex_eq : (xcLS1_tWcross' Z₁ Z₂ W T).eval = xcLS1_tw_cr'Ex Z₁ Z₂ W T := rfl
theorem xcLS1_tw_tplσEx_eq : (xcLS1_tWtplσ y₁ y₂ Z₁ Z₂ W T).eval = xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T := rfl
theorem xcLS1_tw_tplEEx_eq : (xcLS1_tWtplE Z₁ Z₂ W T).eval = xcLS1_tw_tplEEx Z₁ Z₂ W T := rfl
theorem xcLS1_tw_AIn₀_eq : (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T).eval = 𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval)) := rfl
theorem xcLS1_tw_AIn₁_eq : (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T).eval = assocInv y₁ y₂ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))) := rfl

/-- The statement's first bookkeeping cell, typed on the explicit 1-cells. -/
def xcLS1_tw_R₁ :
    xcLS1_tw_crEx y₁ y₂ Z₁ Z₂ W T ≫ assocInv y₁ y₂ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))) ≅
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv y₁ y₂ (W ⊗ T.eval))) ≫ xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T :=
  rebr (Word.comp (xcLS1_tWcross y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWAIn₁ y₁ y₂ Z₁ Z₂ W T))
    (Word.comp (xcLS1_tWAIn₀ y₁ y₂ Z₁ Z₂ W T) (xcLS1_tWtplσ y₁ y₂ Z₁ Z₂ W T)) (xcLS1_tW_br y₁ y₂ Z₁ Z₂ W T)

/-- The statement's second bookkeeping cell, typed on the explicit 1-cells. -/
def xcLS1_tw_R₂ : xcLS1_tw_tplEEx Z₁ Z₂ W T ≅ xcLS1_tw_cr'Ex Z₁ Z₂ W T :=
  rebr (xcLS1_tWtplE Z₁ Z₂ W T) (xcLS1_tWcross' Z₁ Z₂ W T) (xcLS1_tW_brE Z₁ Z₂ W T)

/-- **The second bookkeeping cell is the removal of the two unit letters**: `U_{Z₁} ⊗ (U_{Z₂} ⊗ U) ≅ U` (the unit constraint twice) and
`λ_` on the first letter, `λ_` on the sixth. -/
theorem xcLS1_tw_R₂_eq :
    xcLS1_tw_R₂ Z₁ Z₂ W T =
      whiskerRightIso (whiskerRightIso (whiskerRightIso
        (whiskerRightIso (tlIso Z₁ ((tensorFun B).mapId (Z₂, W ⊗ T.eval)) ≪≫ (tensorFun B).mapId (Z₁, Z₂ ⊗ (W ⊗ T.eval)))
            (assocInv Z₁ Z₂ (W ⊗ T.eval)) ≪≫ λ_ (assocInv Z₁ Z₂ (W ⊗ T.eval)))
        (assocInv (Z₁ ⊗ Z₂) W T.eval)) (braid (Z₁ ⊗ Z₂) W ⊗ₘ 𝟙 T.eval))
        (assoc W (Z₁ ⊗ Z₂) T.eval ≫ (𝟙 (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T.eval)) ≫ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))) ≪≫
      whiskerLeftIso ((assocInv Z₁ Z₂ (W ⊗ T.eval) ≫ assocInv (Z₁ ⊗ Z₂) W T.eval) ≫ (braid (Z₁ ⊗ Z₂) W ⊗ₘ 𝟙 T.eval))
        (whiskerLeftIso (assoc W (Z₁ ⊗ Z₂) T.eval) (λ_ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))) := by
  unfold xcLS1_tw_R₂
  rw [rebr_eq_cell (Cell.trans
      (Cell.compR (Cell.compR (Cell.compR
        (Cell.trans (Cell.compR (Cell.trans (Cell.whiskerL (Obj.atom Z₁) (Cell.whiskerLId (Obj.atom Z₂) ((Obj.atom W).tensor T)))
            (Cell.whiskerLId (Obj.atom Z₁) ((Obj.atom Z₂).tensor ((Obj.atom W).tensor T))))
          (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((Obj.atom W).tensor T)))
          (Cell.idComp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((Obj.atom W).tensor T))))
        (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W) T))
        (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W)) T))
        (Word.comp (Word.assoc (Obj.atom W) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)
          (Word.comp (Word.id ((Obj.atom W).tensor (((Obj.atom Z₁).tensor (Obj.atom Z₂)).tensor T)))
            (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T)))))
      (Cell.compL (Word.comp (Word.comp (Word.assocInv (Obj.atom Z₁) (Obj.atom Z₂) ((Obj.atom W).tensor T))
            (Word.assocInv ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W) T))
          (Word.whiskerR (Word.braid ((Obj.atom Z₁).tensor (Obj.atom Z₂)) (Obj.atom W)) T))
        (Cell.compL (Word.assoc (Obj.atom W) ((Obj.atom Z₁).tensor (Obj.atom Z₂)) T)
          (Cell.idComp (Word.whiskerL (Obj.atom W) (Word.assoc (Obj.atom Z₁) (Obj.atom Z₂) T))))))]
  rfl

/-- The template filled with the unit (`xcLS1_tWtplI`), explicit. -/
abbrev xcLS1_tw_tplIEx : Z₁ ⊗ (Z₂ ⊗ (unitObj B ⊗ (W ⊗ T.eval))) ⟶ unitObj B ⊗ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))) :=
  ((((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (unitObj B) W T.eval)) ≫ assocInv Z₁ Z₂ ((unitObj B ⊗ W) ⊗ T.eval)) ≫
      assocInv (Z₁ ⊗ Z₂) (unitObj B ⊗ W) T.eval) ≫ (braid (Z₁ ⊗ Z₂) (unitObj B ⊗ W) ⊗ₘ 𝟙 T.eval)) ≫
    (assoc (unitObj B ⊗ W) (Z₁ ⊗ Z₂) T.eval ≫
      (assoc (unitObj B) W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))))

theorem xcLS1_tw_tplIEx_eq : (xcLS1_tWtplI Z₁ Z₂ W T).eval = xcLS1_tw_tplIEx Z₁ Z₂ W T := rfl

end Ex

section Sink
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W : B) (T : Obj B)

/-- The transport sink strand at the start station, `hS₁ ⊙ hS₂` (the source of 𝕋 then of 𝔼). -/
abbrev xcLS1_tw_hS : Z₁ ⊗ (Z₂ ⊗ ((y₁ ⊗ y₂) ⊗ (W ⊗ T.eval))) ⟶ Z₁ ⊗ (Z₂ ⊗ (W ⊗ T.eval)) :=
  (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (F ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)))) ≫
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) ≫ lunit (W ⊗ T.eval))))

/-- G4's sink at the start station (depth 2). -/
abbrev xcLS1_tw_Ssrc : Z₁ ⊗ (Z₂ ⊗ ((y₁ ⊗ y₂) ⊗ (W ⊗ T.eval))) ⟶ Z₁ ⊗ (Z₂ ⊗ (W ⊗ T.eval)) :=
  𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 (W ⊗ T.eval)) ≫ lunit (W ⊗ T.eval)))

/-- The sink at the end station without its pair-grouping associator. -/
abbrev xcLS1_tw_Send : (y₁ ⊗ y₂) ⊗ (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval))) ⟶ W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)) :=
  (F ⊗ₘ 𝟙 (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)))) ≫ lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)))

/-- The statement's sink form at the start station, at the idle `U_T`. -/
abbrev xcLS1_tw_σsrc := xcLS1_tSinkD2 Z₁ Z₂ F (𝟙 W ⊗ₘ 𝟙 T.eval) (xcLS1_tιCons W (Iso.refl (𝟙 T.eval)))

/-- The statement's sink form at the end station, at the idle `U_T` (the B7 interface's `σ₁`). -/
abbrev xcLS1_tw_σ₁ := xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T.eval) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T.eval)

/-- `S₁ = squarePaste T₁ E₁`, the transport-and-erase square of the first letter. -/
abbrev xcLS1_tw_S₁ :=
  squarePaste (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) (𝟙 T.eval))))
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (xcLS1_tw_E₁core W T.eval)))

abbrev xcLS1_tw_S₆ := squarePaste (xcLS1_tw_B7_T₆ F Z₁ Z₂ W T.eval) (xcLS1_tw_B7_E₆ Z₁ Z₂ W T.eval)
abbrev xcLS1_tw_S₇ := squarePaste (xcLS1_tw_B7_T₇ F Z₁ Z₂ W T.eval) (xcLS1_tw_B7_E₇ Z₁ Z₂ W T.eval)

/-- The statement's 𝕋 at the idle `U_T`, the same seven-square nest elaborated on the explicit 1-cells. -/
def xcLS1_tw_𝕋ex :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (F ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)))) ≫ xcLS1_tw_tplIEx Z₁ Z₂ W T ≅
      xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T ≫ (F ⊗ₘ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ 𝟙 T.eval)))) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) (𝟙 T.eval))))
    (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval)))
    (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) (𝟙 T.eval)))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) (𝟙 T.eval)))
    (compNat (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T.eval))
      (compNat (assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T.eval))
        (whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 T.eval))))))

theorem xcLS1_tw_𝕋ex_eq : xcLS1_tW𝕋 Z₁ Z₂ W F (𝟙 T.eval) = xcLS1_tw_𝕋ex F Z₁ Z₂ W T := rfl

/-- The statement's 𝔼 at the idle `U_T`, the same seven-square nest elaborated on the explicit 1-cells. -/
def xcLS1_tw_𝔼ex :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) ≫ lunit (W ⊗ T.eval)))) ≫ xcLS1_tw_tplEEx Z₁ Z₂ W T ≅
      xcLS1_tw_tplIEx Z₁ Z₂ W T ≫
        ((𝟙 (unitObj B) ⊗ₘ (𝟙 W ⊗ₘ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ 𝟙 T.eval)))) ≫ lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T.eval)))) :=
  compNat (compNat (compNat (compNat
    (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
      (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) (𝟙 T.eval)) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (𝟙 T.eval)).symm)))
    (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ 𝟙 T.eval)))
    (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) (𝟙 T.eval)))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W)) (𝟙 T.eval)))
    (compNat (assocNat ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T.eval))
      (compNat
        (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T.eval) ≪≫
          whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T.eval)) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T.eval)) _ ≪≫ α_ _ _ _)
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 T.eval)))) _ ≪≫
          α_ _ _ _)))

theorem xcLS1_tw_𝔼ex_eq : xcLS1_tW𝔼 Z₁ Z₂ W (𝟙 T.eval) = xcLS1_tw_𝔼ex Z₁ Z₂ W T := rfl

end Sink

section Content
variable (y₁ y₂ Z₁ Z₂ W : B) (T : Obj B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- **The content block of the brick is the statement's inner block** (at `e := U_T`), up to the rebracketing of the template's letters. -/
theorem xcLS1_tw_content_eq :
    ((xcLS1_tw_σsrc F Z₁ Z₂ W T).symm ▷ᵢ xcLS1_tw_cr'Ex Z₁ Z₂ W T ≪≫
      (ρ_ (xcLS1_tw_hS F Z₁ Z₂ W T)).symm ▷ᵢ xcLS1_tw_cr'Ex Z₁ Z₂ W T ≪≫
      (xcLS1_tw_hS F Z₁ Z₂ W T ◁ᵢ (xcLS1_tw_u₂ Z₁ Z₂ (W ⊗ T.eval)).symm) ▷ᵢ xcLS1_tw_cr'Ex Z₁ Z₂ W T ≪≫
      xcLS1_tw_S₁ F Z₁ Z₂ W T ▷ᵢ xcLS1_tw_cr'Ex Z₁ Z₂ W T ≪≫
      α_ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval))
        ((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T.eval))))
        (xcLS1_tw_cr'Ex Z₁ Z₂ W T) ≪≫
      (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval)) ◁ᵢ
        (((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T.eval))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T.eval)))) ◁ᵢ
          (α_ ((assocInv Z₁ Z₂ (W ⊗ T.eval) ≫ assocInv (Z₁ ⊗ Z₂) W T.eval) ≫ (braid (Z₁ ⊗ Z₂) W ⊗ₘ 𝟙 T.eval))
            (assoc W (Z₁ ⊗ Z₂) T.eval) (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)).symm)) ≪≫
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval)) ◁ᵢ
      compNat (squarePaste (xcLS1_tw_𝕋₂₅ Z₁ Z₂ T.eval F W) (xcLS1_tw_𝔼₂₅ Z₁ Z₂ T.eval W))
        ((((F ⊗ₘ 𝟙 W) ⊗ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T.eval)) ≫ (xcLS1_tw_ℓ W ⊗ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T.eval))) ◁ᵢ
            (λ_ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)).symm ≪≫
          compNat (xcLS1_tw_S₆ F Z₁ Z₂ W T) (xcLS1_tw_S₇ F Z₁ Z₂ W T) ≪≫
          (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval))) ◁ᵢ
            xcLS1_tw_σ₁ F Z₁ Z₂ W T) =
    xcLS1_tw_Ssrc F Z₁ Z₂ W T ◁ᵢ (xcLS1_tw_R₂ Z₁ Z₂ W T).symm ≪≫
      (xcLS1_tw_σsrc F Z₁ Z₂ W T).symm ▷ᵢ xcLS1_tw_tplEEx Z₁ Z₂ W T ≪≫
      squarePaste (xcLS1_tw_𝕋ex F Z₁ Z₂ W T) (xcLS1_tw_𝔼ex Z₁ Z₂ W T) ≪≫
      xcLS1_tw_tplσEx y₁ y₂ Z₁ Z₂ W T ◁ᵢ xcLS1_tw_σ₁ F Z₁ Z₂ W T ≪≫
      xcLS1_tw_reb7 (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv (y₁ ⊗ y₂) W T.eval)) (assocInv Z₁ Z₂ (((y₁ ⊗ y₂) ⊗ W) ⊗ T.eval))
        (assocInv (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) T.eval) (braid (Z₁ ⊗ Z₂) ((y₁ ⊗ y₂) ⊗ W) ⊗ₘ 𝟙 T.eval)
        (assoc ((y₁ ⊗ y₂) ⊗ W) (Z₁ ⊗ Z₂) T.eval) (assoc (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T.eval))
        (𝟙 (y₁ ⊗ y₂) ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T.eval)) ▷ᵢ xcLS1_tw_Send F Z₁ Z₂ W T ≪≫
      α_ _ _ _ := by
  rw [xcLS1_tw_R₂_eq]
  conv_rhs =>
    unfold xcLS1_tw_𝕋ex xcLS1_tw_𝔼ex
    rw [← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste,
      ← compNat_squarePaste]
  conv_lhs =>
    rw [compNat_conj_upper₂, compNat_conj_last]
    rw [← compNat_squarePaste, ← compNat_squarePaste, ← compNat_squarePaste]
    simp only [Iso.trans_assoc]
    rw [← whiskerLeftIso_trans', xcLS1_tw_compNat_fold₀]
    rw [compNat_conj_upper₂, compNat_conj_upper₂, compNat_conj_last]
    rw [compNat_assoc, compNat_assoc, compNat_assoc]
    simp only [Iso.trans_assoc]
    rw [compNat_conj_upper₂, compNat_conj_upper₂, compNat_conj_upper₂]
    simp only [← Iso.trans_assoc]
    rw [compNat_conj_lower₂, compNat_conj_lower₂, compNat_conj_lower₂]
    simp only [Iso.trans_assoc]
  conv_rhs =>
    rw [compNat_assoc, compNat_assoc, compNat_assoc]
    simp only [Iso.trans_assoc]
    rw [← xcLS1_tw_exchange_iso_assoc]
  unfold xcLS1_tw_u₂ tensorIdIso xcLS1_tw_reb7
  dsimp only [xcLS1_tw_S₁, xcLS1_tw_S₆, xcLS1_tw_S₇, xcLS1_tw_ℓ, xcLS1_tw_B7_T₆, xcLS1_tw_B7_E₆, xcLS1_tw_B7_T₇,
    xcLS1_tw_B7_E₇, xcLS1_tw_B7_eY, xcLS1_tw_E₁core]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end Content

end
end TwoDualizableData
end Cattrace
