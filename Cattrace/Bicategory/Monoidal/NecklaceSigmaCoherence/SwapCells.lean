import Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence.SwapCellsHexCasts2
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SwapWindowIndependence.StepsD7a

/-!
# Coherence of Σ-galleries, part: the square (S2) and the hexagon (S3) — `swapCell_square`, `swapCell_hexagon`

PART module of `Cattrace.Bicategory.Monoidal.NecklaceSigmaCoherence` (G2 worker s2core's head; node `lem_necklace_sigma_coherence`), G2 hand et,
2026-11-17. The two statements are the head's, verbatim (the head drops its stubs and imports this part when the set lands). Proofs: S2 —
two Σ-moves on disjoint pairs commute (`whisker_exchange`, the casts between the windows); S3 — the Gray hexagon on three pairwise
incomparable adjacent events. Generic helpers in the kits `SwapCellsKit`, `SwapCellsHexCasts`, `SwapCellsHexCasts2`. STATUS: S2 proved; S3 in progress (`HEXAGON_PLAN.md`).
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section HexWindows

/-! ### The window normalizations: each window cell is a cast-conjugate of its Gray cell (`hexCell…`) whiskered by `hexP`, `hexQ` -/

/-- **W₂**: the (a,c)-swap with out b moved below in c and back, after the b-box under in a (as the chain `deepBlock`), is the (a,c)-swap
with c UNDER out b, after `𝟙 A ⊗ (g ⊗ 𝟙 Z)` (`hexCellW₂`). -/
theorem castConj_hexCellW₂ (I : Interp r B) (a b c : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (hexP I a b c ρ) ◁ (hexCellW₂ I a b c ρ ▷ eqToHom (hexQ I a b c ρ)))
      ((deepBlock I b (r.inputs a) (r.inputs c ++ ρ) ≫ blockLetter I.obj (r.inputs a) (r.outputs b) (r.inputs c) ρ) ◁
        (standardSwap I a c (r.outputs b ++ ρ) ▷ blockLetter I.obj (r.outputs a) (r.outputs c) (r.outputs b) ρ)) := by
  have hA := castConj_standardSwap_append I a c (r.outputs b) ρ
  have hB := (hA.whiskerRight (blockLetter I.obj (r.outputs a) (r.outputs c) (r.outputs b) ρ)).whiskerLeft
    (deepBlock I b (r.inputs a) (r.inputs c ++ ρ) ≫ blockLetter I.obj (r.inputs a) (r.outputs b) (r.inputs c) ρ)
  refine CastConj.trans hB ?_
  rw [deepBlock_eq]
  unfold blockLetter
  -- flatten the outer whiskerings
  refine CastConj.trans (castConj_whisker_outer _ _ _ _ _) ?_
  -- the whiskering 1-cells as tensor chains
  have hu : ((eqToHom (windowIn_eq_block I b (r.inputs a) (r.inputs c ++ ρ)) ≫
      (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs c ++ ρ)))) ≫
        eqToHom (windowOut_eq_block I b (r.inputs a) (r.inputs c ++ ρ)).symm) ≫
      eqToHom (blockLetter_eq I.obj (r.inputs a) (r.outputs b) (r.inputs c) ρ) ≫
        (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (braid (tensorStrands I.obj (r.outputs b)) (tensorStrands I.obj (r.inputs c)) ⊗ₘ
          𝟙 (tensorStrands I.obj ρ))) ≫ eqToHom (blockLetter_eq I.obj (r.inputs a) (r.inputs c) (r.outputs b) ρ).symm) ≫
      eqToHom ((windowIn_eq I a c (r.outputs b ++ ρ)).trans (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·)
        (congrArg (tensorStrands I.obj (r.inputs c) ⊗ ·) (tensorStrands_append I.obj (r.outputs b) ρ)))) =
    eqToHom (windowIn_eq_block I b (r.inputs a) (r.inputs c ++ ρ)) ≫
      (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs c ++ ρ)))) ≫
      eqToHom ((windowOut_eq_block I b (r.inputs a) (r.inputs c ++ ρ)).symm.trans
        (blockLetter_eq I.obj (r.inputs a) (r.outputs b) (r.inputs c) ρ)) ≫
      (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ ((braid (tensorStrands I.obj (r.outputs b)) (tensorStrands I.obj (r.inputs c)) ⊗ₘ
        𝟙 (tensorStrands I.obj ρ)) ≫ eqToHom (tensorObj_assoc _ _ _))) := by
    rw [id_tensorHom_comp, id_tensorHom_eqToHom]
    simp only [Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hv : eqToHom ((windowOut_eq I a c (r.outputs b ++ ρ)).trans (congrArg (tensorStrands I.obj (r.outputs a) ⊗ ·)
        (congrArg (tensorStrands I.obj (r.outputs c) ⊗ ·) (tensorStrands_append I.obj (r.outputs b) ρ)))).symm ≫
      (eqToHom (blockLetter_eq I.obj (r.outputs a) (r.outputs c) (r.outputs b) ρ) ≫
        (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (braid (tensorStrands I.obj (r.outputs c)) (tensorStrands I.obj (r.outputs b)) ⊗ₘ
          𝟙 (tensorStrands I.obj ρ))) ≫ eqToHom (blockLetter_eq I.obj (r.outputs a) (r.outputs b) (r.outputs c) ρ).symm) =
    (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (eqToHom (tensorObj_assoc _ _ _).symm ≫
        (braid (tensorStrands I.obj (r.outputs c)) (tensorStrands I.obj (r.outputs b)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))) ≫
      eqToHom (blockLetter_eq I.obj (r.outputs a) (r.outputs b) (r.outputs c) ρ).symm := by
    rw [id_tensorHom_comp, id_tensorHom_eqToHom]
    simp only [Bicategory.Strict.assoc, eqToHom_trans_assoc]
  refine CastConj.trans (castConj_whiskerLeft_of_eq hu _) ?_
  refine CastConj.trans ((castConj_whiskerRight_of_eq _ hv).whiskerLeft _) ?_
  -- split the layers
  refine CastConj.trans (castConj_whisker_split _ _ _ _ _ _ _) ?_
  -- the inner window: `(𝟙 A ⊗ β₁') ◁ ((Σ₂ ▷ (𝟙 A' ⊗ β₂')) ▷ eqToHom E₄)` → D2 → G1 → N4
  refine CastConj.trans ((((castConj_whisker_assoc _ _ _).symm.whiskerLeft _).whiskerLeft _).whiskerLeft _) ?_
  refine CastConj.trans (((((castConj_swap_conj (I.cell a) (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs b) ⊗ tensorStrands I.obj ρ))
    (isCast_blockInterchange_braid_tensorHom_id_eqToHom_snd _ _) (isCast_blockInterchange_eqToHom_braid_tensorHom_id_snd _ _)).whiskerRight
      _).whiskerLeft _).whiskerLeft _).whiskerLeft _) ?_
  refine CastConj.trans (((((castConj_blockInterchange_inv_of_eq (I.cell a) (box_under_block_conj (I.cell c))).whiskerRight _).whiskerLeft
    _).whiskerLeft _).whiskerLeft _) ?_
  refine CastConj.trans (((((CastConj.congr_eqToHom (CastConj.refl _) (blockInterchange_inv_eqToHom_conj (I.cell a) _ _ _)).whiskerRight
    _).whiskerLeft _).whiskerLeft _).whiskerLeft _) ?_
  -- merge the cast layers around Σ₃
  refine CastConj.trans ((((castConj_whisker_assoc _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _) ?_
  refine CastConj.trans (((castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft _ _ _).whiskerLeft _).whiskerLeft _) ?_
  refine CastConj.trans ((((castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _) ?_
  -- the target side reduces to the same form
  have hpl : 𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ placed I c ρ =
      eqToHom (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·) (tensorStrands_append I.obj (r.inputs c) ρ)) ≫
        (𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
        eqToHom (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·) (tensorStrands_append I.obj (r.outputs c) ρ)).symm := by
    unfold placed
    rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom]
  have hR : CastConj
      (eqToHom (hexP I a b c ρ) ◁ ((𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs c ++ ρ)))) ◁
        (eqToHom (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·)
            (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·) (tensorStrands_append I.obj (r.inputs c) ρ))) ◁
          ((blockInterchange (I.cell a) (𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))).inv ▷
            eqToHom ((congrArg (tensorStrands I.obj (r.outputs a) ⊗ ·)
              (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·) (tensorStrands_append I.obj (r.outputs c) ρ))).symm.trans
                (hexQ I a b c ρ))))))
      (eqToHom (hexP I a b c ρ) ◁ (hexCellW₂ I a b c ρ ▷ eqToHom (hexQ I a b c ρ))) := by
    refine CastConj.trans ((castConj_whisker_assoc _ _ _).whiskerLeft _) ?_
    refine CastConj.trans ((((castConj_blockInterchange_inv_of_eq (I.cell a) hpl).whiskerRight _).whiskerLeft _).whiskerLeft _) ?_
    refine CastConj.trans ((((CastConj.congr_eqToHom (CastConj.refl _) (blockInterchange_inv_eqToHom_conj (I.cell a) _ _ _)).whiskerRight
      _).whiskerLeft _).whiskerLeft _) ?_
    refine CastConj.trans (((castConj_whisker_assoc _ _ _).whiskerLeft _).whiskerLeft _) ?_
    exact (((castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _
  exact hR.symm

/-- A window cell with two left and four right whiskering factors, split into its layers. -/
theorem castConj_whisker_split' {a₁ a₂ a₃ b₁ b₂ b₃ b₄ b₅ : B} (u₁ : a₁ ⟶ a₂) (u₂ : a₂ ⟶ a₃) {s t : a₃ ⟶ b₁} (σ : s ⟶ t)
    (v₁ : b₁ ⟶ b₂) (v₂ : b₂ ⟶ b₃) (v₃ : b₃ ⟶ b₄) (v₄ : b₄ ⟶ b₅) :
    CastConj (u₁ ◁ (u₂ ◁ ((((σ ▷ v₁) ▷ v₂) ▷ v₃) ▷ v₄))) ((u₁ ≫ u₂) ◁ (σ ▷ (v₁ ≫ v₂ ≫ v₃ ≫ v₄))) :=
  (castConj_comp_whiskerLeft u₁ u₂ _).trans
    ((((castConj_whiskerRight_comp σ v₁ _).trans
      ((castConj_whiskerRight_comp _ v₂ _).trans (castConj_whiskerRight_comp _ v₃ v₄))).whiskerLeft u₂).whiskerLeft u₁)

/-- **V₂**: the (a,c)-swap with in b moved below in c and back, followed by the b-box under out a (`deepBlock`), is the (a,c)-swap with c
UNDER in b, followed by `𝟙 A' ⊗ (g ⊗ 𝟙 Z')` (`hexCellV₂`). -/
theorem castConj_hexCellV₂ (I : Interp r B) (a b c : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (hexP I a b c ρ) ◁ (hexCellV₂ I a b c ρ ▷ eqToHom (hexQ I a b c ρ)))
      (blockLetter I.obj (r.inputs a) (r.inputs b) (r.inputs c) ρ ◁
        (standardSwap I a c (r.inputs b ++ ρ) ▷
          (blockLetter I.obj (r.outputs a) (r.outputs c) (r.inputs b) ρ ≫ deepBlock I b (r.outputs a) (r.outputs c ++ ρ)))) := by
  have hA := castConj_standardSwap_append I a c (r.inputs b) ρ
  have hB := (hA.whiskerRight (blockLetter I.obj (r.outputs a) (r.outputs c) (r.inputs b) ρ ≫ deepBlock I b (r.outputs a) (r.outputs c ++ ρ))).whiskerLeft
    (blockLetter I.obj (r.inputs a) (r.inputs b) (r.inputs c) ρ)
  refine CastConj.trans hB ?_
  rw [deepBlock_eq]
  unfold blockLetter
  refine CastConj.trans (castConj_whisker_outer _ _ _ _ _) ?_
  have hu : (eqToHom (blockLetter_eq I.obj (r.inputs a) (r.inputs b) (r.inputs c) ρ) ≫
        (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (braid (tensorStrands I.obj (r.inputs b)) (tensorStrands I.obj (r.inputs c)) ⊗ₘ
          𝟙 (tensorStrands I.obj ρ))) ≫ eqToHom (blockLetter_eq I.obj (r.inputs a) (r.inputs c) (r.inputs b) ρ).symm) ≫
      eqToHom ((windowIn_eq I a c (r.inputs b ++ ρ)).trans (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·)
        (congrArg (tensorStrands I.obj (r.inputs c) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) ρ)))) =
    eqToHom (blockLetter_eq I.obj (r.inputs a) (r.inputs b) (r.inputs c) ρ) ≫
      (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ ((braid (tensorStrands I.obj (r.inputs b)) (tensorStrands I.obj (r.inputs c)) ⊗ₘ
        𝟙 (tensorStrands I.obj ρ)) ≫ eqToHom (tensorObj_assoc _ _ _))) := by
    rw [id_tensorHom_comp, id_tensorHom_eqToHom]
    simp only [Bicategory.Strict.assoc, eqToHom_trans]
  have hv : eqToHom ((windowOut_eq I a c (r.inputs b ++ ρ)).trans (congrArg (tensorStrands I.obj (r.outputs a) ⊗ ·)
        (congrArg (tensorStrands I.obj (r.outputs c) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) ρ)))).symm ≫
      (eqToHom (blockLetter_eq I.obj (r.outputs a) (r.outputs c) (r.inputs b) ρ) ≫
        (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (braid (tensorStrands I.obj (r.outputs c)) (tensorStrands I.obj (r.inputs b)) ⊗ₘ
          𝟙 (tensorStrands I.obj ρ))) ≫ eqToHom (blockLetter_eq I.obj (r.outputs a) (r.inputs b) (r.outputs c) ρ).symm) ≫
      eqToHom (windowIn_eq_block I b (r.outputs a) (r.outputs c ++ ρ)) ≫
      (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))) ≫
      eqToHom (windowOut_eq_block I b (r.outputs a) (r.outputs c ++ ρ)).symm =
    (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (eqToHom (tensorObj_assoc _ _ _).symm ≫
        (braid (tensorStrands I.obj (r.outputs c)) (tensorStrands I.obj (r.inputs b)) ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))) ≫
      eqToHom ((blockLetter_eq I.obj (r.outputs a) (r.inputs b) (r.outputs c) ρ).symm.trans
        (windowIn_eq_block I b (r.outputs a) (r.outputs c ++ ρ))) ≫
      (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))) ≫
      eqToHom (windowOut_eq_block I b (r.outputs a) (r.outputs c ++ ρ)).symm := by
    rw [id_tensorHom_comp, id_tensorHom_eqToHom]
    simp only [Bicategory.Strict.assoc, eqToHom_trans_assoc]
  refine CastConj.trans (castConj_whiskerLeft_of_eq hu _) ?_
  refine CastConj.trans ((castConj_whiskerRight_of_eq _ hv).whiskerLeft _) ?_
  refine CastConj.trans (castConj_whisker_split' _ _ _ _ _ _ _) ?_
  -- the inner window to the front: `(𝟙 A ⊗ β₁') ◁ (((X ▷ E) ▷ T') ▷ F₂)` → `((((𝟙 A ⊗ β₁') ◁ X) ▷ E) ▷ T') ▷ F₂`
  refine CastConj.trans ((castConj_whisker_assoc _ _ _).symm.whiskerLeft _) ?_
  refine CastConj.trans (((castConj_whisker_assoc _ _ _).symm.whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans ((((castConj_whisker_assoc _ _ _).symm.whiskerRight _).whiskerRight _).whiskerLeft _) ?_
  -- D2, G1, N4
  refine CastConj.trans (((((castConj_swap_conj (I.cell a) (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs b) ⊗ tensorStrands I.obj ρ))
    (isCast_blockInterchange_braid_tensorHom_id_eqToHom_snd _ _) (isCast_blockInterchange_eqToHom_braid_tensorHom_id_snd _ _)).whiskerRight
      _).whiskerRight _).whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans (((((castConj_blockInterchange_inv_of_eq (I.cell a) (box_under_block_conj (I.cell c))).whiskerRight _).whiskerRight
    _).whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans (((((CastConj.congr_eqToHom (CastConj.refl _) (blockInterchange_inv_eqToHom_conj (I.cell a) _ _ _)).whiskerRight
    _).whiskerRight _).whiskerRight _).whiskerLeft _) ?_
  -- refold and merge
  refine CastConj.trans ((((castConj_whisker_assoc _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans (((castConj_whisker_assoc _ _ _).whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans ((castConj_whisker_assoc _ _ _).whiskerLeft _) ?_
  refine CastConj.trans (castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft _ _ _) ?_
  refine CastConj.trans ((((castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _) ?_
  -- the target side
  have hpl : 𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ =
      eqToHom (congrArg (tensorStrands I.obj (r.inputs b) ⊗ ·) (tensorStrands_append I.obj (r.inputs c) ρ)) ≫
        (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj ρ))) ≫
        eqToHom (congrArg (tensorStrands I.obj (r.inputs b) ⊗ ·) (tensorStrands_append I.obj (r.outputs c) ρ)).symm := by
    unfold placed
    rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom]
  have hR : CastConj
      (eqToHom ((hexP I a b c ρ).trans (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·)
          (congrArg (tensorStrands I.obj (r.inputs b) ⊗ ·) (tensorStrands_append I.obj (r.inputs c) ρ)))) ◁
        ((((blockInterchange (I.cell a) (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))).inv ▷
          eqToHom (congrArg (tensorStrands I.obj (r.outputs a) ⊗ ·)
            (congrArg (tensorStrands I.obj (r.inputs b) ⊗ ·) (tensorStrands_append I.obj (r.outputs c) ρ))).symm) ▷
          (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ))))) ▷
          eqToHom (hexQ I a b c ρ)))
      (eqToHom (hexP I a b c ρ) ◁ (hexCellV₂ I a b c ρ ▷ eqToHom (hexQ I a b c ρ))) := by
    refine CastConj.trans ((((castConj_blockInterchange_inv_of_eq (I.cell a) hpl).whiskerRight _).whiskerRight _).whiskerLeft _) ?_
    refine CastConj.trans ((((CastConj.congr_eqToHom (CastConj.refl _) (blockInterchange_inv_eqToHom_conj (I.cell a) _ _ _)).whiskerRight
      _).whiskerRight _).whiskerLeft _) ?_
    refine CastConj.trans (((castConj_whisker_assoc _ _ _).whiskerRight _).whiskerLeft _) ?_
    refine CastConj.trans ((castConj_whisker_assoc _ _ _).whiskerLeft _) ?_
    exact castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft _ _ _
  exact hR.symm

/-- **W₁**: the (a,b)-swap with in c below, followed by the c-box under out a, out b (`deepBlock₂`), is the (a,b)-swap followed by
`𝟙 A' ⊗ (𝟙 B' ⊗ placed c ρ)` (`hexCellW₁`). -/
theorem castConj_hexCellW₁ (I : Interp r B) (a b c : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (hexP I a b c ρ) ◁ (hexCellW₁ I a b c ρ ▷ eqToHom (hexQ I a b c ρ)))
      (standardSwap I a b (r.inputs c ++ ρ) ▷ deepBlock₂ I c (r.outputs a) (r.outputs b) ρ) := by
  have hA := castConj_standardSwap I a b (r.inputs c ++ ρ)
  have hB := hA.whiskerRight (deepBlock₂ I c (r.outputs a) (r.outputs b) ρ)
  refine CastConj.trans hB ?_
  rw [deepBlock₂_eq]
  refine CastConj.trans (castConj_whisker_assoc _ _ _) ?_
  refine CastConj.trans ((castConj_whiskerRight_comp _ _ _).whiskerLeft _) ?_
  refine CastConj.trans ((castConj_whiskerRight_comp _ _ _).whiskerLeft _) ?_
  refine CastConj.trans ((((castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerRight _).whiskerRight _).whiskerLeft _) ?_
  -- the target side
  have hpl : 𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ placed I c ρ) =
      eqToHom (congrArg (tensorStrands I.obj (r.outputs a) ⊗ ·) (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·)
          (tensorStrands_append I.obj (r.inputs c) ρ))) ≫
        (𝟙 (tensorStrands I.obj (r.outputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.outputs b)) ⊗ₘ (I.cell c ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))) ≫
        eqToHom (congrArg (tensorStrands I.obj (r.outputs a) ⊗ ·) (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·)
          (tensorStrands_append I.obj (r.outputs c) ρ).symm)) := by
    unfold placed
    simp only [id_tensorHom_comp, id_tensorHom_eqToHom]
  refine CastConj.symm ?_
  refine CastConj.trans (((castConj_whiskerRight_of_eq _ hpl).whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans (((castConj_whiskerRight_comp _ _ _).whiskerRight _).whiskerLeft _) ?_
  refine CastConj.trans (((castConj_whiskerRight_comp _ _ _).whiskerRight _).whiskerLeft _) ?_
  exact (castConj_whiskerRight_eqToHom_whiskerRight_eqToHom _ _ _).whiskerLeft _


/-! #### W₃, V₁, V₃ — G2 hand lv (text protocol, 2026-11-17; stub e8d0b17c, delivery 207fd030) -/

/-! #### Private helpers (G2 hand lv, 2026-11-17) -/

/-- A braid at equal second objects, through the casts. -/
theorem braid_congr_right_lv (X : B) {Y Y' : B} (p : Y = Y') :
    braid X Y = eqToHom (congrArg (X ⊗ ·) p) ≫ braid X Y' ≫ eqToHom (congrArg (· ⊗ X) p).symm := by
  subst p; simp

/-- A braid at equal first objects, through the casts. -/
theorem braid_congr_left_lv {X X' : B} (p : X = X') (Y : B) :
    braid X Y = eqToHom (congrArg (· ⊗ Y) p) ≫ braid X' Y ≫ eqToHom (congrArg (Y ⊗ ·) p).symm := by
  subst p; simp

/-- `tlComp₂₂ X e` inverted is `𝟙 X ⊗ e.inv` between the (cast) tensorators. -/
theorem castConj_tlComp₂₂_inv_lv (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (e : a ≫ b ≅ a' ≫ b') :
    CastConj ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ e.inv)) (tlComp₂₂ X e).inv := by
  simp only [tlComp₂₂, tlWhisk, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  exact CastConj.comp_left (isCast_tensorLeftComp X a' b') (CastConj.comp_right (CastConj.refl _) (IsCastIso.inv (isCast_tensorLeftComp X a b)))

/-- **(D-i) inverted, as a cast-conjugacy**: `Σ⁻¹_{f, k ⊗ 𝟙 Z}` is `Σ⁻¹_{f,k} ⊗ U_Z` under the associativity casts. -/
theorem castConj_blockInterchange_inv_tensorHom_id_lv {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') (Z : B) :
    CastConj ((eqToHom (tensorObj_assoc X Y Z).symm ◁ (tensorFun B).map₂ ((blockInterchange f k).inv ×ₘ 𝟙 (𝟙 Z))) ▷
        eqToHom (tensorObj_assoc X' Y' Z))
      (blockInterchange f (k ⊗ₘ 𝟙 Z)).inv := by
  have hD : CastConj (blockInterchange f (k ⊗ₘ 𝟙 Z)).hom
      (whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc X Y Z).symm)
        ((tensorFun B).map₂Iso (Iso.prod (blockInterchange f k) (Iso.refl (𝟙 Z))))) (eqToHom (tensorObj_assoc X' Y' Z))).hom :=
    ⟨_, _, blockInterchange_tensorHom_id_eqToHom_conj f k Z⟩
  have h := CastConj.symm (CastConj.inv hD)
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv] using h

/-- `ts(σ ++ (ρ ++ υ)) = ts(σ ++ ρ) ⊗ ts υ`. -/
theorem tensorStrands_append_assoc_lv (obj : Strand m → B) (σ ρ υ : List (Strand m)) :
    tensorStrands obj (σ ++ (ρ ++ υ)) = tensorStrands obj (σ ++ ρ) ⊗ tensorStrands obj υ := by
  simp only [tensorStrands_append, tensorObj_assoc]

/-- The event placed on `ρ ++ σ` is the event placed on `ρ`, tensored with `U_σ`, between the casts. -/
theorem placed_append_right_lv (I : Interp r B) (e : Ev n) (ρ σ : List (Strand m)) :
    placed I e (ρ ++ σ) =
      eqToHom (tensorStrands_append_assoc_lv I.obj (r.inputs e) ρ σ) ≫
        (placed I e ρ ⊗ₘ 𝟙 (tensorStrands I.obj σ)) ≫
        eqToHom (tensorStrands_append_assoc_lv I.obj (r.outputs e) ρ σ).symm := by
  unfold placed
  rw [comp_tensorHom_id, comp_tensorHom_id, eqToHom_tensorHom_id, eqToHom_tensorHom_id, tensorHom_id_id_assoc,
    tensorHom_id_congr (I.cell e) (tensorStrands_append I.obj ρ σ)]
  simp only [Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `𝟙 U₁ ⊗ (𝟙 U₂ ⊗ placed e ρ)` is `𝟙 U₁ ⊗ (𝟙 U₂ ⊗ (cell e ⊗ 𝟙 ρ))` between the casts (`placed` unfolded under two blocks;
the `placed` form of `deepBlock₂_eq`). -/
theorem id_tensorHom_id_tensorHom_placed_lv (I : Interp r B) (e : Ev n) (U₁ U₂ : B) (ρ : List (Strand m)) :
    (𝟙 U₁ ⊗ₘ (𝟙 U₂ ⊗ₘ placed I e ρ)) =
      eqToHom (congrArg (U₁ ⊗ ·) (congrArg (U₂ ⊗ ·) (tensorStrands_append I.obj (r.inputs e) ρ))) ≫
        (𝟙 U₁ ⊗ₘ (𝟙 U₂ ⊗ₘ (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj ρ)))) ≫
        eqToHom (congrArg (U₁ ⊗ ·) (congrArg (U₂ ⊗ ·) (tensorStrands_append I.obj (r.outputs e) ρ))).symm := by
  unfold placed
  simp only [id_tensorHom_comp, id_tensorHom_eqToHom]

/-- `𝟙 a ◁ θ` is `θ` up to the (strict) left unitor casts. -/
theorem castConj_id_whiskerLeft_lv {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) : CastConj θ (𝟙 a ◁ θ) := by
  refine ⟨(Bicategory.Strict.id_comp f), (Bicategory.Strict.id_comp g).symm, ?_⟩
  rw [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  rfl

/-- Whiskering by a cast of an object to itself is a cast conjugation. -/
theorem castConj_eqToHom_refl_whiskerLeft_lv {a b : B} (h : a = a) {f g : a ⟶ b} (θ : f ⟶ g) : CastConj θ (eqToHom h ◁ θ) := by
  rw [eqToHom_refl]; exact castConj_id_whiskerLeft_lv θ

/-- **Bookkeeping, inner slot** (objects and cast 1-cells as variables): a 2-cell `S` that is `a₁ ◁ (Θ₀ ▷ b₁)` up to casts, where `Θ₀` is
`a₂ ◁ (Θ₂ ▷ b₂)` up to casts and `Θ₂` is `(a₃ ◁ M) ▷ b₃` up to casts, all `aᵢ`, `bᵢ` casts, is `eqToHom ◁ (M ▷ eqToHom)` up to casts. -/
theorem innerSlot_assemble_lv {Mi Mo F F' G G' H H' : B}
    {S₀ T₀ : Mi ⟶ Mo} {s₁ t₁ : F ⟶ F'} {s₂ t₂ : G ⟶ G'} {s₃ t₃ : H ⟶ H'}
    {S : S₀ ⟶ T₀} {Θ₀ : s₁ ⟶ t₁} {Θ₂ : s₂ ⟶ t₂} {M : s₃ ⟶ t₃}
    {a₁ : Mi ⟶ F} {b₁ : F' ⟶ Mo} {a₂ : F ⟶ G} {b₂ : G' ⟶ F'} {a₃ : G ⟶ H} {b₃ : H' ⟶ G'}
    {hA₁ : Mi = F} {hB₁ : F' = Mo} {hA₂ : F = G} {hB₂ : G' = F'} {hA₃ : G = H} {hB₃ : H' = G'}
    (ha₁ : a₁ = eqToHom hA₁) (hb₁ : b₁ = eqToHom hB₁) (ha₂ : a₂ = eqToHom hA₂) (hb₂ : b₂ = eqToHom hB₂)
    (ha₃ : a₃ = eqToHom hA₃) (hb₃ : b₃ = eqToHom hB₃)
    (p₁ : S₀ = a₁ ≫ s₁ ≫ b₁) (q₁ : a₁ ≫ t₁ ≫ b₁ = T₀)
    (p₂ : s₁ = a₂ ≫ s₂ ≫ b₂) (q₂ : a₂ ≫ t₂ ≫ b₂ = t₁)
    (p₃ : s₂ = (a₃ ≫ s₃) ≫ b₃) (q₃ : (a₃ ≫ t₃) ≫ b₃ = t₂)
    (hS : S = eqToHom p₁ ≫ (a₁ ◁ (Θ₀ ▷ b₁)) ≫ eqToHom q₁)
    (hΘ₀ : Θ₀ = eqToHom p₂ ≫ (a₂ ◁ (Θ₂ ▷ b₂)) ≫ eqToHom q₂)
    (hΘ₂ : Θ₂ = eqToHom p₃ ≫ ((a₃ ◁ M) ▷ b₃) ≫ eqToHom q₃)
    {c₁ : Mi ⟶ H} {c₂ : H' ⟶ Mo} {W₁ : Mi = H} {W₂ : H' = Mo} (hc₁ : c₁ = eqToHom W₁) (hc₂ : c₂ = eqToHom W₂) :
    CastConj (c₁ ◁ (M ▷ c₂)) S := by
  subst hA₁ hB₁ hA₂ hB₂ hA₃ hB₃
  simp only [eqToHom_refl] at ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hc₁ hc₂
  subst ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hc₁ hc₂
  subst p₁ q₁ p₂ q₂ p₃ q₃ hS hΘ₀ hΘ₂
  refine ⟨by simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id],
    by simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id], ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id,
    Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc, Bicategory.whiskerLeft_comp,
    whiskerLeft_eqToHom]

/-- The window arrangement `in b ++ (in c ++ (ρ ++ υ))` as the flat object `(Bo ⊗ Z) ⊗ U` (`Z = ts(in c ++ ρ)`, `U = ts υ`). -/
theorem windowIn_slot_eq_lv (I : Interp r B) (b c : Ev n) (ρ υ : List (Strand m)) :
    tensorStrands I.obj (windowIn (r := r) b c (ρ ++ υ)) =
      (tensorStrands I.obj (r.inputs b) ⊗ tensorStrands I.obj (r.inputs c ++ ρ)) ⊗ tensorStrands I.obj υ := by
  simp only [windowIn, tensorStrands_append, tensorObj_assoc]

theorem windowOut_slot_eq_lv (I : Interp r B) (b c : Ev n) (ρ υ : List (Strand m)) :
    (tensorStrands I.obj (r.outputs b) ⊗ tensorStrands I.obj (r.outputs c ++ ρ)) ⊗ tensorStrands I.obj υ =
      tensorStrands I.obj (windowOut (r := r) b c (ρ ++ υ)) := by
  simp only [windowOut, tensorStrands_append, tensorObj_assoc]

/-- **The standard swap of `(b, c)` on the rest `ρ ++ υ` is `Σ⁻¹_{g, placed c ρ} ⊗ U_υ`** between the arrangement casts: the definition,
N4 at `placed_append_right_lv`, (D-i) inverted, the cast layers merged (`innerSlot_assemble_lv`). -/
theorem castConj_standardSwap_slot_lv (I : Interp r B) (b c : Ev n) (ρ υ : List (Strand m)) :
    CastConj
      (eqToHom (windowIn_slot_eq_lv I b c ρ υ) ◁
        ((tensorFun B).map₂ ((blockInterchange (I.cell b) (placed I c ρ)).inv ×ₘ 𝟙 (𝟙 (tensorStrands I.obj υ))) ▷
          eqToHom (windowOut_slot_eq_lv I b c ρ υ)))
      (standardSwap I b c (ρ ++ υ)) := by
  have hS : standardSwap I b c (ρ ++ υ) =
      eqToHom (by simp only [windowFirst, Bicategory.Strict.assoc]) ≫
        (eqToHom (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ (ρ ++ υ))) ◁
          ((blockInterchange (I.cell b) (placed I c (ρ ++ υ))).inv ▷
            eqToHom (tensorStrands_append I.obj (r.outputs b) (r.outputs c ++ (ρ ++ υ))).symm)) ≫
        eqToHom (by simp only [windowSecond, Bicategory.Strict.assoc]) := rfl
  have hN4 : CastConj
      (eqToHom (congrArg (tensorStrands I.obj (r.inputs b) ⊗ ·) (tensorStrands_append_assoc_lv I.obj (r.inputs c) ρ υ)) ◁
        ((blockInterchange (I.cell b) (placed I c ρ ⊗ₘ 𝟙 (tensorStrands I.obj υ))).inv ▷
          eqToHom (congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·) (tensorStrands_append_assoc_lv I.obj (r.outputs c) ρ υ).symm)))
      (blockInterchange (I.cell b) (placed I c (ρ ++ υ))).inv :=
    (castConj_blockInterchange_inv_of_eq (I.cell b) (placed_append_right_lv I c ρ υ)).trans
      (CastConj.congr_eqToHom (CastConj.refl _)
        (blockInterchange_inv_eqToHom_conj (I.cell b) (tensorStrands_append_assoc_lv I.obj (r.inputs c) ρ υ)
          (placed I c ρ ⊗ₘ 𝟙 (tensorStrands I.obj υ)) (tensorStrands_append_assoc_lv I.obj (r.outputs c) ρ υ).symm))
  obtain ⟨p₂, q₂, hΘ₀⟩ := hN4
  obtain ⟨p₃, q₃, hΘ₂⟩ := castConj_blockInterchange_inv_tensorHom_id_lv (I.cell b) (placed I c ρ) (tensorStrands I.obj υ)
  exact innerSlot_assemble_lv
    (hA₁ := tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ (ρ ++ υ)))
    (hB₁ := (tensorStrands_append I.obj (r.outputs b) (r.outputs c ++ (ρ ++ υ))).symm)
    (hA₂ := congrArg (tensorStrands I.obj (r.inputs b) ⊗ ·) (tensorStrands_append_assoc_lv I.obj (r.inputs c) ρ υ))
    (hB₂ := congrArg (tensorStrands I.obj (r.outputs b) ⊗ ·) (tensorStrands_append_assoc_lv I.obj (r.outputs c) ρ υ).symm)
    (hA₃ := (tensorObj_assoc _ _ _).symm) (hB₃ := tensorObj_assoc _ _ _)
    (W₁ := windowIn_slot_eq_lv I b c ρ υ) (W₂ := windowOut_slot_eq_lv I b c ρ υ)
    rfl rfl rfl rfl rfl rfl _ _ p₂ q₂ p₃ q₃ hS hΘ₀ hΘ₂ rfl rfl

/-- `moveToBottom` unfolded: the braid of the block with the three blocks as one, between the arrangement casts. -/
theorem moveToBottom_eq_lv (obj : Strand m → B) (σ τ₁ τ₂ τ₃ : List (Strand m)) :
    moveToBottom obj σ τ₁ τ₂ τ₃ =
      eqToHom ((tensorStrands_append obj σ _).trans (congrArg (tensorStrands obj σ ⊗ ·) (tensorStrands_append obj τ₁ (τ₂ ++ τ₃)))) ≫
        braid (tensorStrands obj σ) (tensorStrands obj τ₁ ⊗ tensorStrands obj (τ₂ ++ τ₃)) ≫
        eqToHom (by simp only [tensorStrands_append, tensorObj_assoc] :
          (tensorStrands obj τ₁ ⊗ tensorStrands obj (τ₂ ++ τ₃)) ⊗ tensorStrands obj σ = tensorStrands obj (τ₁ ++ (τ₂ ++ (τ₃ ++ σ)))) := by
  unfold moveToBottom bottomLetter
  rw [braid_congr_right_lv (tensorStrands obj σ) (tensorStrands_append obj τ₁ (τ₂ ++ τ₃))]
  simp only [Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `moveToTop` unfolded. -/
theorem moveToTop_eq_lv (obj : Strand m → B) (τ₁ τ₂ τ₃ σ : List (Strand m)) :
    moveToTop obj τ₁ τ₂ τ₃ σ =
      eqToHom (by simp only [tensorStrands_append, tensorObj_assoc] :
          tensorStrands obj (τ₁ ++ (τ₂ ++ (τ₃ ++ σ))) = (tensorStrands obj τ₁ ⊗ tensorStrands obj (τ₂ ++ τ₃)) ⊗ tensorStrands obj σ) ≫
        braid (tensorStrands obj τ₁ ⊗ tensorStrands obj (τ₂ ++ τ₃)) (tensorStrands obj σ) ≫
        eqToHom ((tensorStrands_append obj σ _).trans (congrArg (tensorStrands obj σ ⊗ ·) (tensorStrands_append obj τ₁ (τ₂ ++ τ₃)))).symm := by
  unfold moveToTop bottomLetter
  rw [braid_congr_left_lv (tensorStrands_append obj τ₁ (τ₂ ++ τ₃)) (tensorStrands obj σ)]
  simp only [Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **Bookkeeping, outer slot** (objects and cast 1-cells as variables): `mB ◁ (S ▷ mT)` with `mB`, `mT` the braids of the block `U` with
the strands `Y`, `Y'` between casts, `S` the slot cell `c₁ ◁ (M ▷ c₂)` up to casts, D1 (`braid U Y ◁ (M ▷ braid Y' U)` is `N` up to casts)
and `T` equal to `N` up to casts, is `d₁ ◁ (T ▷ d₂)` up to casts. -/
theorem outerSlot_assemble_lv {Pw Mi Mo Qw U Y Y' : B}
    {S₀ T₀ : Mi ⟶ Mo} {s₃ t₃ : Y ⊗ U ⟶ Y' ⊗ U} {n₁ n₂ τ₁ τ₂ : U ⊗ Y ⟶ U ⊗ Y'}
    {S : S₀ ⟶ T₀} {M : s₃ ⟶ t₃} {N : n₁ ⟶ n₂} {T : τ₁ ⟶ τ₂} {mB : Pw ⟶ Mi} {mT : Mo ⟶ Qw}
    {e₁ : Pw ⟶ U ⊗ Y} {e₂ : Y ⊗ U ⟶ Mi} {e₃ : Mo ⟶ Y' ⊗ U} {e₄ : U ⊗ Y' ⟶ Qw}
    {c₁ : Mi ⟶ Y ⊗ U} {c₂ : Y' ⊗ U ⟶ Mo} {d₁ : Pw ⟶ U ⊗ Y} {d₂ : U ⊗ Y' ⟶ Qw}
    {h₁ : Pw = U ⊗ Y} {h₂ : Y ⊗ U = Mi} {h₃ : Mo = Y' ⊗ U} {h₄ : U ⊗ Y' = Qw}
    {h₅ : Mi = Y ⊗ U} {h₆ : Y' ⊗ U = Mo} {h₇ : Pw = U ⊗ Y} {h₈ : U ⊗ Y' = Qw}
    (he₁ : e₁ = eqToHom h₁) (he₂ : e₂ = eqToHom h₂) (he₃ : e₃ = eqToHom h₃) (he₄ : e₄ = eqToHom h₄)
    (hc₁ : c₁ = eqToHom h₅) (hc₂ : c₂ = eqToHom h₆) (hd₁ : d₁ = eqToHom h₇) (hd₂ : d₂ = eqToHom h₈)
    (hmB : mB = e₁ ≫ braid U Y ≫ e₂) (hmT : mT = e₃ ≫ braid Y' U ≫ e₄)
    (p : S₀ = c₁ ≫ s₃ ≫ c₂) (q : c₁ ≫ t₃ ≫ c₂ = T₀) (hS : S = eqToHom p ≫ (c₁ ◁ (M ▷ c₂)) ≫ eqToHom q)
    (k₁ : braid U Y ≫ s₃ ≫ braid Y' U = n₁) (k₂ : n₂ = braid U Y ≫ t₃ ≫ braid Y' U)
    (hD1 : braid U Y ◁ (M ▷ braid Y' U) = eqToHom k₁ ≫ N ≫ eqToHom k₂)
    (l₁ : τ₁ = n₁) (l₂ : n₂ = τ₂) (hT : T = eqToHom l₁ ≫ N ≫ eqToHom l₂) :
    CastConj (d₁ ◁ (T ▷ d₂)) (mB ◁ (S ▷ mT)) := by
  subst h₁ h₂ h₃ h₄
  simp only [eqToHom_refl] at he₁ he₂ he₃ he₄ hc₁ hc₂ hd₁ hd₂
  subst he₁ he₂ he₃ he₄ hc₁ hc₂ hd₁ hd₂
  subst hmB hmT p q hS l₁ l₂ hT k₁ k₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hD1
  refine ⟨by simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id],
    by simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id], ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id,
    Bicategory.comp_whiskerLeft, Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight]
  rw [hD1]

/-- **The (b,c)-window with the block `υ` moved to the bottom and back is the (b,c)-swap under `υ`** (`tlComp₂₂`), between the
arrangement casts: the inner slot (`castConj_standardSwap_slot_lv`), the letters unfolded, D1, `tlComp₂₂` as casts, the bookkeeping. -/
theorem castConj_moveBottom_window_lv (I : Interp r B) (b c : Ev n) (ρ υ : List (Strand m)) :
    CastConj
      (eqToHom ((tensorStrands_append I.obj υ _).trans
          (congrArg (tensorStrands I.obj υ ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))) ◁
        ((tlComp₂₂ (tensorStrands I.obj υ) (blockInterchange (I.cell b) (placed I c ρ))).inv ▷
          eqToHom ((tensorStrands_append I.obj υ _).trans
            (congrArg (tensorStrands I.obj υ ⊗ ·) (tensorStrands_append I.obj (r.outputs b) (r.outputs c ++ ρ)))).symm))
      (moveToBottom I.obj υ (r.inputs b) (r.inputs c) ρ ◁
        (standardSwap I b c (ρ ++ υ) ▷ moveToTop I.obj (r.outputs b) (r.outputs c) ρ υ)) := by
  obtain ⟨p, q, hS⟩ := castConj_standardSwap_slot_lv I b c ρ υ
  obtain ⟨l₁, l₂, hT⟩ := castConj_tlComp₂₂_inv_lv (tensorStrands I.obj υ) (blockInterchange (I.cell b) (placed I c ρ))
  exact outerSlot_assemble_lv rfl rfl rfl rfl rfl rfl rfl rfl (moveToBottom_eq_lv I.obj υ (r.inputs b) (r.inputs c) ρ)
    (moveToTop_eq_lv I.obj (r.outputs b) (r.outputs c) ρ υ) p q hS _ _
    (braid_whiskerLeft_tensorHom_id_whiskerRight_braid (U := tensorStrands I.obj υ) (blockInterchange (I.cell b) (placed I c ρ)).inv)
    l₁ l₂ hT

/-- `L ◁ (S ▷ (R ≫ v))` is `(L ◁ (S ▷ R)) ▷ v` through the strictness casts. -/
theorem whiskerLeft_whiskerRight_comp_cast_lv {a b c d e : B} (L : a ⟶ b) {f g : b ⟶ c} (S : f ⟶ g) (R : c ⟶ d) (v : d ⟶ e) :
    L ◁ (S ▷ (R ≫ v)) =
      eqToHom (by simp only [Bicategory.Strict.assoc]) ≫ (L ◁ (S ▷ R)) ▷ v ≫ eqToHom (by simp only [Bicategory.Strict.assoc]) := by
  rw [Bicategory.whiskerRight_comp, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, whiskerLeft_whiskerRight_cast L (S ▷ R) v]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- `(u ≫ L) ◁ θ` is `u ◁ (L ◁ θ)` through the strictness casts. -/
theorem comp_whiskerLeft_cast_lv {a b c d : B} (u : a ⟶ b) (L : b ⟶ c) {f g : c ⟶ d} (θ : f ⟶ g) :
    (u ≫ L) ◁ θ = eqToHom (by simp only [Bicategory.Strict.assoc]) ≫ u ◁ (L ◁ θ) ≫ eqToHom (by simp only [Bicategory.Strict.assoc]) := by
  rw [Bicategory.comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]

/-- The event placed on `σ ++ τ` with its rest split: `cell e ⊗ 𝟙 (ts σ ⊗ ts τ)` between the arrangement casts. -/
theorem placed_box_eq_lv (I : Interp r B) (e : Ev n) (σ τ : List (Strand m)) :
    placed I e (σ ++ τ) =
      eqToHom ((tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj (r.inputs e) ⊗ ·) (tensorStrands_append I.obj σ τ))) ≫
        (I.cell e ⊗ₘ 𝟙 (tensorStrands I.obj σ ⊗ tensorStrands I.obj τ)) ≫
        eqToHom ((tensorStrands_append I.obj _ _).trans (congrArg (tensorStrands I.obj (r.outputs e) ⊗ ·) (tensorStrands_append I.obj σ τ))).symm := by
  unfold placed
  rw [tensorHom_id_congr (I.cell e) (tensorStrands_append I.obj σ τ)]
  simp only [Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **Bookkeeping, box on the right**: `L ◁ (S ▷ (R ≫ pa))` with `L ◁ (S ▷ R)` the slot cell `d₁ ◁ (T ▷ d₂)` up to casts and `pa` the box
between casts is `d₃ ◁ ((T ▷ box) ▷ d₄)` up to casts. -/
theorem boxRight_assemble_lv {Pw Mi Mo Qm Qw U U' Y₀ Y₂ : B}
    {S₀ T₀ : Mi ⟶ Mo} {τ₁ τ₂ : U ⊗ Y₀ ⟶ U ⊗ Y₂} {S : S₀ ⟶ T₀} {T : τ₁ ⟶ τ₂} (box : U ⊗ Y₂ ⟶ U' ⊗ Y₂)
    {L : Pw ⟶ Mi} {R : Mo ⟶ Qm} {pa : Qm ⟶ Qw}
    {d₁ : Pw ⟶ U ⊗ Y₀} {d₂ : U ⊗ Y₂ ⟶ Qm} {j₁ : Qm ⟶ U ⊗ Y₂} {j₂ : U' ⊗ Y₂ ⟶ Qw} {d₃ : Pw ⟶ U ⊗ Y₀} {d₄ : U' ⊗ Y₂ ⟶ Qw}
    {h₁ : Pw = U ⊗ Y₀} {h₂ : U ⊗ Y₂ = Qm} {h₃ : Qm = U ⊗ Y₂} {h₄ : U' ⊗ Y₂ = Qw} {h₅ : Pw = U ⊗ Y₀} {h₆ : U' ⊗ Y₂ = Qw}
    (hd₁ : d₁ = eqToHom h₁) (hd₂ : d₂ = eqToHom h₂) (hj₁ : j₁ = eqToHom h₃) (hj₂ : j₂ = eqToHom h₄) (hd₃ : d₃ = eqToHom h₅)
    (hd₄ : d₄ = eqToHom h₆)
    {p : L ≫ S₀ ≫ R = d₁ ≫ τ₁ ≫ d₂} {q : d₁ ≫ τ₂ ≫ d₂ = L ≫ T₀ ≫ R}
    (hW : L ◁ (S ▷ R) = eqToHom p ≫ (d₁ ◁ (T ▷ d₂)) ≫ eqToHom q) (hpa : pa = j₁ ≫ box ≫ j₂) :
    CastConj (d₃ ◁ ((T ▷ box) ▷ d₄)) (L ◁ (S ▷ (R ≫ pa))) := by
  subst h₁ h₂ h₄
  simp only [eqToHom_refl] at hd₁ hd₂ hj₁ hj₂ hd₃ hd₄
  subst hd₁ hd₂ hj₁ hj₂ hd₃ hd₄ hpa
  rw [whiskerLeft_whiskerRight_comp_cast_lv L S R, hW]
  simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id] at p q
  refine ⟨by rw [← p]; simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc],
    by rw [q]; simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc], ?_⟩
  simp only [Category.assoc, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id,
    Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight]

/-- **Bookkeeping, box on the left**: `(pa ≫ L) ◁ (S ▷ R)` with `L ◁ (S ▷ R)` the slot cell `d₁ ◁ (T ▷ d₂)` up to casts and `pa` the box
between casts is `d₃ ◁ ((box ◁ T) ▷ d₄)` up to casts. -/
theorem boxLeft_assemble_lv {Pw Pm Mi Mo Qw U U' Y₀ Y₂ : B}
    {S₀ T₀ : Mi ⟶ Mo} {τ₁ τ₂ : U' ⊗ Y₀ ⟶ U' ⊗ Y₂} {S : S₀ ⟶ T₀} {T : τ₁ ⟶ τ₂} (box : U ⊗ Y₀ ⟶ U' ⊗ Y₀)
    {pa : Pw ⟶ Pm} {L : Pm ⟶ Mi} {R : Mo ⟶ Qw}
    {d₁ : Pm ⟶ U' ⊗ Y₀} {d₂ : U' ⊗ Y₂ ⟶ Qw} {j₁ : Pw ⟶ U ⊗ Y₀} {j₂ : U' ⊗ Y₀ ⟶ Pm} {d₃ : Pw ⟶ U ⊗ Y₀} {d₄ : U' ⊗ Y₂ ⟶ Qw}
    {h₁ : Pm = U' ⊗ Y₀} {h₂ : U' ⊗ Y₂ = Qw} {h₃ : Pw = U ⊗ Y₀} {h₄ : U' ⊗ Y₀ = Pm} {h₅ : Pw = U ⊗ Y₀} {h₆ : U' ⊗ Y₂ = Qw}
    (hd₁ : d₁ = eqToHom h₁) (hd₂ : d₂ = eqToHom h₂) (hj₁ : j₁ = eqToHom h₃) (hj₂ : j₂ = eqToHom h₄) (hd₃ : d₃ = eqToHom h₅)
    (hd₄ : d₄ = eqToHom h₆)
    {p : L ≫ S₀ ≫ R = d₁ ≫ τ₁ ≫ d₂} {q : d₁ ≫ τ₂ ≫ d₂ = L ≫ T₀ ≫ R}
    (hW : L ◁ (S ▷ R) = eqToHom p ≫ (d₁ ◁ (T ▷ d₂)) ≫ eqToHom q) (hpa : pa = j₁ ≫ box ≫ j₂) :
    CastConj (d₃ ◁ ((box ◁ T) ▷ d₄)) ((pa ≫ L) ◁ (S ▷ R)) := by
  subst h₁ h₂ h₃
  simp only [eqToHom_refl] at hd₁ hd₂ hj₁ hj₂ hd₃ hd₄
  subst hd₁ hd₂ hj₁ hj₂ hd₃ hd₄ hpa
  rw [comp_whiskerLeft_cast_lv, hW]
  simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id] at p q
  refine ⟨by rw [← p]; simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc],
    by rw [q]; simp only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc], ?_⟩
  simp only [Category.assoc, Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id,
    Bicategory.comp_whiskerLeft, Bicategory.Strict.associator_eqToIso,
    Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans,
    eqToHom_trans_assoc, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom]

/-- **W₃ (stub, lv)**: the (b,c)-swap with the a-strands moved to the BOTTOM of the window (`moveToBottom`), then back to the top and the
a-box (`moveToTop ≫ placed a`), is the (b,c)-swap UNDER in a followed by the a-box (`hexCellW₃ = (tlComp₂₂ A θ_bc).inv ▷ (f ⊗ 𝟙 (B' ⊗ Z'))`).
STEP ORDER: (1) `castConj_standardSwap I b c (ρ ++ in a)`: the swap is `eqToHom ◁ (Σ_{g, cell c ⊗ 𝟙 ts(ρ ++ in a)}⁻¹ ▷ eqToHom)`; (2) the
block `cell c ⊗ 𝟙 ts(ρ ++ in a)` is `cast ≫ ((cell c ⊗ 𝟙 R) ⊗ 𝟙 A) ≫ cast` (`tensorHom_id_congr` at `tensorStrands_append ρ (in a)`,
`tensorHom_id_id_assoc`), so by N4 the swap is `cast ◁ (Σ_{g, (cell c ⊗ 𝟙 R) ⊗ 𝟙 A}⁻¹ ▷ cast)`; (3) (D-i) in the `.inv` form
(`blockInterchange_tensorHom_id_eqToHom_conj g (cell c ⊗ 𝟙 R) A` + `whiskerLeft_whiskerRight_inv_of_hom`): `Σ_{g, k ⊗ 𝟙 A}⁻¹ =
cast ≫ (cast ◁ map₂ (Σ_{g,k}⁻¹ ×ₘ 𝟙 (𝟙 A)) ▷ cast) ≫ cast`, `k = cell c ⊗ 𝟙 R`; (4) the letters: `moveToBottom`/`moveToTop` unfold to
`cast ≫ braid A Y ≫ cast` / `cast ≫ braid Y' A ≫ cast` with `Y = ts(in b ++ (in c ++ ρ))`, `Y' = ts(out b ++ (out c ++ ρ))` (cast-equal to
`Bo ⊗ (C ⊗ R)`, `B' ⊗ (C' ⊗ R)`: `windowIn_eq`-type casts, the braid of cast-equal objects by a `subst` lemma); D1
`braid_whiskerLeft_tensorHom_id_whiskerRight_braid (θ := Σ_{g,k}⁻¹)` gives `cast ≫ map₂ (𝟙 (𝟙 A) ×ₘ Σ_{g,k}⁻¹) ≫ cast`; (5) the target:
`(tlComp₂₂ A (blockInterchange g (placed c ρ))).inv = (tensorLeftComp ..).hom ≫ map₂ (𝟙 (𝟙 A) ×ₘ (blockInterchange g (placed c ρ)).inv) ≫
(tensorLeftComp ..).inv` with `isCast_tensorLeftComp` (casts) and `placed c ρ = cast ≫ k ≫ cast` (N4 under `map₂ (𝟙 ×ₘ ·)`: the whiskers
by casts come out of `map₂` as casts — `id_tensorHom_eqToHom`, `IsCastIso.tensor_map₂_prod`/`tensor_map₂_id_eqToHom`); (6) the a-box:
`placed I a (out b ++ (out c ++ ρ)) = cast ≫ (f ⊗ 𝟙 (B' ⊗ Z')) ≫ cast` (`tensorHom_id_congr` at `windowOut_eq`-type casts); (7) assemble:
`CastConj.whiskerLeft/whiskerRight`, `castConj_comp_whiskerLeft`, `castConj_whisker_assoc`, the cast-layer merges, `.trans`. -/
theorem castConj_hexCellW₃ (I : Interp r B) (a b c : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (hexP I a b c ρ) ◁ (hexCellW₃ I a b c ρ ▷ eqToHom (hexQ I a b c ρ)))
      (moveToBottom I.obj (r.inputs a) (r.inputs b) (r.inputs c) ρ ◁
        (standardSwap I b c (ρ ++ r.inputs a) ▷
          (moveToTop I.obj (r.outputs b) (r.outputs c) ρ (r.inputs a) ≫ placed I a (r.outputs b ++ (r.outputs c ++ ρ))))) := by
  obtain ⟨p, q, hW⟩ := castConj_moveBottom_window_lv I b c ρ (r.inputs a)
  exact boxRight_assemble_lv (I.cell a ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs b) ⊗ tensorStrands I.obj (r.outputs c ++ ρ)))
    rfl rfl rfl rfl rfl rfl hW (placed_box_eq_lv I a (r.outputs b) (r.outputs c ++ ρ))

/-- **V₁ (stub, lv)**: the a-box, then the (b,c)-swap with the out-a-strands moved to the bottom and back, is the a-box followed by the
(b,c)-swap UNDER out a (`hexCellV₁ = (f ⊗ 𝟙 (Bo ⊗ Z)) ◁ (tlComp₂₂ A' θ_bc).inv`). STEP ORDER: as W₃ with `U = A' = ts(out a)` and the
a-box BEFORE the window: `placed I a (in b ++ (in c ++ ρ)) = cast ≫ (f ⊗ 𝟙 (Bo ⊗ Z)) ≫ cast` (`tensorHom_id_congr` at `windowIn_eq`-type
casts); steps (1)–(5) of W₃ with `ρ ++ out a`, `moveToBottom I.obj (out a) …`, `moveToTop … (out a)`; assemble with the box on the left. -/
theorem castConj_hexCellV₁ (I : Interp r B) (a b c : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (hexP I a b c ρ) ◁ (hexCellV₁ I a b c ρ ▷ eqToHom (hexQ I a b c ρ)))
      ((placed I a (r.inputs b ++ (r.inputs c ++ ρ)) ≫ moveToBottom I.obj (r.outputs a) (r.inputs b) (r.inputs c) ρ) ◁
        (standardSwap I b c (ρ ++ r.outputs a) ▷ moveToTop I.obj (r.outputs b) (r.outputs c) ρ (r.outputs a))) := by
  obtain ⟨p, q, hW⟩ := castConj_moveBottom_window_lv I b c ρ (r.outputs a)
  exact boxLeft_assemble_lv (I.cell a ⊗ₘ 𝟙 (tensorStrands I.obj (r.inputs b) ⊗ tensorStrands I.obj (r.inputs c ++ ρ)))
    rfl rfl rfl rfl rfl rfl hW (placed_box_eq_lv I a (r.inputs b) (r.inputs c ++ ρ))

/-- **V₃ (stub, lv)**: the c-box under in a, in b as a chain (`deepBlock₂ I c (in a) (in b) ρ`: the c-inputs brought to the top by two
block letters, `placed`, the outputs sent back by two), then the (a,b)-swap with out c below, is `(𝟙 A ⊗ (𝟙 Bo ⊗ h)) ◁ Σ_{f, g ⊗ 𝟙 Z'}⁻¹`
(`hexCellV₃`). STEP ORDER: (1) `castConj_standardSwap I a b (out c ++ ρ)` — already the target's `Σ_{f, g ⊗ 𝟙 Z'}⁻¹` between the casts
`windowIn_eq`/`windowOut_eq`; (2) the block: `deepBlock₂ I c (in a) (in b) ρ = eqToHom ≫ (𝟙 A ⊗ₘ (𝟙 Bo ⊗ₘ placed I c ρ)) ≫ eqToHom` — unfold
`deepBlock₂`, `blockLetter`, `placed`; the two inner letters (`blockLetter [] (in a) (in c) (in b ++ ρ)`, `blockLetter [] (out c) (in a)
(in b ++ ρ)`: `𝟙 (unitObj B) ⊗ₘ (braid A C ⊗ₘ 𝟙 R')`, `id_tensorHom` for the unit) with `placed c (in a ++ (in b ++ ρ))` form G1
`box_under_block (U := A) (R := ts(in b ++ ρ))` (after `tensorHom_id_congr` at `tensorStrands_append (in a) (in b ++ ρ)`), giving
`cast ≫ (𝟙 A ⊗ (cell c ⊗ 𝟙 R')) ≫ cast`; the two outer letters (`blockLetter (in a) (in b) (in c) ρ`, `blockLetter (in a) (out c) (in b) ρ`:
`𝟙 A ⊗ (braid Bo C ⊗ 𝟙 R)`) with it form, under `𝟙 A ⊗ ·` (`id_tensorHom_comp`, `id_tensorHom_eqToHom`, `R' = Bo ⊗ R`), G1 again
(`U := Bo`), giving `cast ≫ (𝟙 A ⊗ (𝟙 Bo ⊗ (cell c ⊗ 𝟙 R))) ≫ cast`; `𝟙 Bo ⊗ placed c ρ = cast ≫ (𝟙 Bo ⊗ (cell c ⊗ 𝟙 R)) ≫ cast`;
(3) `castConj_whiskerLeft_of_eq` with the block equation, then the cast layers merge (`castConj_comp_whiskerLeft`, the merges) into
`eqToHom (hexP ..) ◁ (hexCellV₃ ▷ eqToHom (hexQ ..))`. -/
theorem castConj_hexCellV₃ (I : Interp r B) (a b c : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (hexP I a b c ρ) ◁ (hexCellV₃ I a b c ρ ▷ eqToHom (hexQ I a b c ρ)))
      (deepBlock₂ I c (r.inputs a) (r.inputs b) ρ ◁ standardSwap I a b (r.outputs c ++ ρ)) := by
  have h1 := castConj_standardSwap I a b (r.outputs c ++ ρ)
  have h2 := CastConj.whiskerLeft (deepBlock₂ I c (r.inputs a) (r.inputs b) ρ) h1
  have hD : deepBlock₂ I c (r.inputs a) (r.inputs b) ρ =
      eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
        (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))) ≫
      (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ)) ≫
      eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
        (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.outputs c ++ ρ)))).symm := by
    rw [deepBlock₂_eq, id_tensorHom_id_tensorHom_placed_lv]
    simp only [Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have h3 := castConj_whiskerLeft_of_eq hD
    (eqToHom (windowIn_eq I a b (r.outputs c ++ ρ)) ◁
      ((blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv ▷
        eqToHom (windowOut_eq I a b (r.outputs c ++ ρ)).symm))
  have h4 := castConj_comp_whiskerLeft (eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
      (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))))
    ((𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ)) ≫
      eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
        (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.outputs c ++ ρ)))).symm)
    (eqToHom (windowIn_eq I a b (r.outputs c ++ ρ)) ◁
      ((blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv ▷
        eqToHom (windowOut_eq I a b (r.outputs c ++ ρ)).symm))
  have h5 := (castConj_comp_whiskerLeft (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ))
    (eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
      (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.outputs c ++ ρ)))).symm)
    (eqToHom (windowIn_eq I a b (r.outputs c ++ ρ)) ◁
      ((blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv ▷
        eqToHom (windowOut_eq I a b (r.outputs c ++ ρ)).symm))).whiskerLeft
    (eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
      (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))))
  have h6 := ((castConj_eqToHom_whiskerLeft_eqToHom_whiskerLeft
      ((tensorStrands_append I.obj (r.inputs a) _).trans
        (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.outputs c ++ ρ)))).symm
      (windowIn_eq I a b (r.outputs c ++ ρ))
      ((blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv ▷
        eqToHom (windowOut_eq I a b (r.outputs c ++ ρ)).symm)).whiskerLeft
    (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ))).whiskerLeft
    (eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
      (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))))
  have h7 := ((castConj_eqToHom_refl_whiskerLeft_lv rfl
      ((blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv ▷
        eqToHom (windowOut_eq I a b (r.outputs c ++ ρ)).symm)).whiskerLeft
    (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ))).whiskerLeft
    (eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
      (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))))
  have h8 := ((castConj_whisker_assoc (𝟙 (tensorStrands I.obj (r.inputs a)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs b)) ⊗ₘ placed I c ρ))
      (blockInterchange (I.cell a) (I.cell b ⊗ₘ 𝟙 (tensorStrands I.obj (r.outputs c ++ ρ)))).inv
      (eqToHom (windowOut_eq I a b (r.outputs c ++ ρ)).symm)).symm).whiskerLeft
    (eqToHom ((tensorStrands_append I.obj (r.inputs a) _).trans
      (congrArg (tensorStrands I.obj (r.inputs a) ⊗ ·) (tensorStrands_append I.obj (r.inputs b) (r.inputs c ++ ρ)))))
  exact ((((((h2.trans h3).trans h4).trans h5).trans h6).trans h7).trans h8)

end HexWindows

/-! ### The layouts of the hexagon: the six orders, the chains of the letters and blocks, the braid words -/

section Lists3

variable (ℓ : Order n) {i j : Pos n} (hij : i.val + 1 = j.val)
include hij

theorem castSucc_eq_succ_of_adj : j.castSucc = i.succ := Fin.ext (by simp; omega)

/-- At `j = i + 1`: the swap at `i` evaluated at `j` is the event at `i`. -/
theorem swapPos_castSucc_adj : swapPos ℓ i j.castSucc = ℓ i.castSucc := by
  rw [castSucc_eq_succ_of_adj hij, swapPos_succ]
theorem swapPos_succ_adj : swapPos ℓ i j.succ = ℓ j.succ := swapPos_apply_far ℓ i _ (by simp; omega) (by simp; omega)
theorem swapPos_castSucc_adj' : swapPos ℓ j i.castSucc = ℓ i.castSucc := swapPos_apply_far ℓ j _ (by simp; omega) (by simp; omega)
/-- At `j = i + 1`: the swap at `j` evaluated at `i + 1` is the event at `j + 1`. -/
theorem swapPos_succ_adj' : swapPos ℓ j i.succ = ℓ j.succ := by
  rw [← castSucc_eq_succ_of_adj hij, swapPos_castSucc]

/-- The order cut at three adjacent positions `i`, `i+1`, `i+2`. -/
theorem orderList_eq_take_triple_drop :
    orderList ℓ = (orderList ℓ).take i.val ++ [ℓ i.castSucc, ℓ i.succ, ℓ j.succ] ++ (orderList ℓ).drop (i.val + 3) := by
  have hj : j.val < n := j.isLt
  have h2 : (orderList ℓ).drop (i.val + 2) = ℓ j.succ :: (orderList ℓ).drop (i.val + 3) := by
    rw [List.drop_eq_getElem_cons (by simp only [orderList_length]; omega), orderList_getElem]
    congr 2; exact Fin.ext (by simp; omega)
  conv_lhs => rw [orderList_eq_take_pair_drop ℓ i, h2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

end Lists3

section ListCuts

variable {α : Type} {T L' : List α} {k : ℕ} (hT : T.length = k)
include hT

theorem take_len_append : (T ++ L').take k = T := List.take_left' hT
theorem take_len_succ_append (x : α) : (T ++ x :: L').take (k + 1) = T ++ [x] := by
  rw [show T ++ x :: L' = (T ++ [x]) ++ L' by simp, List.take_left' (by simp [hT])]
theorem drop_len_add_append (d : ℕ) : (T ++ L').drop (k + d) = L'.drop d := by
  rw [← List.drop_drop, List.drop_left' hT]

end ListCuts

section Orders

variable (ℓ : Order n) {i j : Pos n} (hij : i.val + 1 = j.val)
include hij

theorem take_orderList_length : ((orderList ℓ).take i.val).length = i.val := by
  have := i.isLt; simp only [List.length_take, orderList_length]; omega

/-- The events of the six orders at the swapped positions (`a = ℓ i`, `b = ℓ (i+1)`, `c = ℓ (i+2)`). -/
theorem swap_i_at_j_castSucc : swapPos ℓ i j.castSucc = ℓ i.castSucc := swapPos_castSucc_adj ℓ hij
theorem swap_i_at_j_succ : swapPos ℓ i j.succ = ℓ j.succ := swapPos_succ_adj ℓ hij
theorem swap_ij_at_i_castSucc : swapPos (swapPos ℓ i) j i.castSucc = ℓ i.succ := by
  rw [swapPos_castSucc_adj' _ hij, swapPos_castSucc]
theorem swap_ij_at_i_succ : swapPos (swapPos ℓ i) j i.succ = ℓ j.succ := by
  rw [swapPos_succ_adj' _ hij, swapPos_succ_adj _ hij]
theorem swap_j_at_j_castSucc : ℓ j.castSucc = ℓ i.succ := by rw [castSucc_eq_succ_of_adj hij]
theorem swap_j_at_i_castSucc : swapPos ℓ j i.castSucc = ℓ i.castSucc := swapPos_castSucc_adj' ℓ hij
theorem swap_j_at_i_succ : swapPos ℓ j i.succ = ℓ j.succ := swapPos_succ_adj' ℓ hij
theorem swap_ji_at_j_castSucc : swapPos (swapPos ℓ j) i j.castSucc = ℓ i.castSucc := by
  rw [swapPos_castSucc_adj _ hij, swapPos_castSucc_adj' _ hij]
theorem swap_ji_at_j_succ : swapPos (swapPos ℓ j) i j.succ = ℓ i.succ := by
  rw [swapPos_succ_adj _ hij, swapPos_succ, castSucc_eq_succ_of_adj hij]

/-- The six orders as `take i ++ [x, y, z] ++ drop (i + 3)`. -/
theorem orderList_swap_i :
    orderList (swapPos ℓ i) = (orderList ℓ).take i.val ++ [ℓ i.succ, ℓ i.castSucc, ℓ j.succ] ++ (orderList ℓ).drop (i.val + 3) := by
  have h2 : (orderList ℓ).drop (i.val + 2) = ℓ j.succ :: (orderList ℓ).drop (i.val + 3) := by
    have hj : j.val < n := j.isLt
    rw [List.drop_eq_getElem_cons (by simp only [orderList_length]; omega), orderList_getElem]
    congr 2; exact Fin.ext (by simp; omega)
  rw [orderList_swapPos ℓ i, h2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem orderList_swap_ij :
    orderList (swapPos (swapPos ℓ i) j) =
      (orderList ℓ).take i.val ++ [ℓ i.succ, ℓ j.succ, ℓ i.castSucc] ++ (orderList ℓ).drop (i.val + 3) := by
  rw [orderList_swapPos (swapPos ℓ i) j, orderList_swap_i ℓ hij, swap_i_at_j_castSucc ℓ hij, swap_i_at_j_succ ℓ hij, ← hij,
    show i.val + 1 + 2 = i.val + 3 by omega]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [take_len_succ_append (take_orderList_length ℓ hij), drop_len_add_append (take_orderList_length ℓ hij)]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]

theorem orderList_swap_iji :
    orderList (swapPos (swapPos (swapPos ℓ i) j) i) =
      (orderList ℓ).take i.val ++ [ℓ j.succ, ℓ i.succ, ℓ i.castSucc] ++ (orderList ℓ).drop (i.val + 3) := by
  rw [orderList_swapPos _ i, orderList_swap_ij ℓ hij, swap_ij_at_i_castSucc ℓ hij, swap_ij_at_i_succ ℓ hij]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [take_len_append (take_orderList_length ℓ hij), drop_len_add_append (take_orderList_length ℓ hij)]
  simp only [List.drop_succ_cons, List.drop_zero]

theorem orderList_swap_j :
    orderList (swapPos ℓ j) = (orderList ℓ).take i.val ++ [ℓ i.castSucc, ℓ j.succ, ℓ i.succ] ++ (orderList ℓ).drop (i.val + 3) := by
  rw [orderList_swapPos ℓ j, swap_j_at_j_castSucc ℓ hij, ← hij, show i.val + 1 + 2 = i.val + 3 by omega]
  conv_lhs => rw [orderList_eq_take_triple_drop ℓ hij]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [take_len_succ_append (take_orderList_length ℓ hij), drop_len_add_append (take_orderList_length ℓ hij)]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]

theorem orderList_swap_ji :
    orderList (swapPos (swapPos ℓ j) i) =
      (orderList ℓ).take i.val ++ [ℓ j.succ, ℓ i.castSucc, ℓ i.succ] ++ (orderList ℓ).drop (i.val + 3) := by
  rw [orderList_swapPos _ i, orderList_swap_j ℓ hij, swap_j_at_i_castSucc ℓ hij, swap_j_at_i_succ ℓ hij]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [take_len_append (take_orderList_length ℓ hij), drop_len_add_append (take_orderList_length ℓ hij)]
  simp only [List.drop_succ_cons, List.drop_zero]

theorem orderList_swap_jij :
    orderList (swapPos (swapPos (swapPos ℓ j) i) j) =
      (orderList ℓ).take i.val ++ [ℓ j.succ, ℓ i.succ, ℓ i.castSucc] ++ (orderList ℓ).drop (i.val + 3) := by
  rw [orderList_swapPos _ j, orderList_swap_ji ℓ hij, swap_ji_at_j_castSucc ℓ hij, swap_ji_at_j_succ ℓ hij, ← hij,
    show i.val + 1 + 2 = i.val + 3 by omega]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [take_len_succ_append (take_orderList_length ℓ hij), drop_len_add_append (take_orderList_length ℓ hij)]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]

end Orders

section Chains

variable (I : Interp r B)

/-- **Two well-formed chains of one event list from permuted starts end on permuted arrangements** (the WF part only: the `pre` cells are
braid words onto `inputs ++ rest`, so the rests are permuted, the `post` cells carry it on; the final cells are braid words). -/
theorem chain_wf_tgt_perm : ∀ {es : List (Ev n)} {σ σ' τ τ' : List (Strand m)} {c : Chain I es σ τ} {c' : Chain I es σ' τ'},
    c.WF → c'.WF → σ.Perm σ' → τ.Perm τ'
  | _, _, _, _, _, _, _, .nil β hβ, .nil β' hβ', h => (hβ.perm.trans h).trans hβ'.perm.symm
  | _, _, _, _, _, _, _, .cons e rest pre post c hpre hpost hc, .cons _ rest' pre' post' c' hpre' hpost' hc', h => by
    have h1 : (r.inputs e ++ rest).Perm (r.inputs e ++ rest') := hpre.perm.trans (h.trans hpre'.perm.symm)
    have h2 : rest.Perm rest' := (List.perm_append_left_iff _).mp h1
    exact chain_wf_tgt_perm hc hc' (hpost.perm.trans ((h2.append_left (r.outputs e)).trans hpost'.perm.symm))

/-- A spelled 1-cell and a well-formed chain of the same events from the same arrangement end on permuted arrangements. -/
theorem IsSpelledBy.tgt_perm_wf {es : List (Ev n)} {σ τ τ' : List (Strand m)} {f : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ}
    (hf : IsSpelledBy I es f) {c' : Chain I es σ τ'} (hc' : c'.WF) : τ.Perm τ' := by
  obtain ⟨c, hc, -, -⟩ := hf
  exact chain_wf_tgt_perm I hc hc' (List.Perm.refl σ)

/-- **An event between two braid words is spelled by that event** (the one-event chain `cons e rest pre post (nil 𝟙)`), when its two
arrangements are nodup. -/
theorem isSpelledBy_single (e : Ev n) (rest : List (Strand m)) {σ τ : List (Strand m)}
    {pre : tensorStrands I.obj σ ⟶ tensorStrands I.obj (r.inputs e ++ rest)}
    {post : tensorStrands I.obj (r.outputs e ++ rest) ⟶ tensorStrands I.obj τ}
    (hpre : IsBraidWord I.obj pre) (hpost : IsBraidWord I.obj post) (hσ : σ.Nodup) (hτ : τ.Nodup) :
    IsSpelledBy I [e] (pre ≫ placed I e rest ≫ post) :=
  ⟨.cons e rest pre post (.nil (𝟙 _)), .cons _ _ _ _ _ hpre hpost (.nil _ (IsBraidWord.id _ _)), .cons _ _ _ _ _ hσ (.nil _ hτ hτ),
    by simp only [Chain.eval, Category.comp_id]⟩

/-- The one-event chain, well-formed: its final arrangement is a permutation of any spelled 1-cell's of the same event from the same start. -/
theorem single_wf (e : Ev n) (rest : List (Strand m)) {σ τ : List (Strand m)}
    {pre : tensorStrands I.obj σ ⟶ tensorStrands I.obj (r.inputs e ++ rest)}
    {post : tensorStrands I.obj (r.outputs e ++ rest) ⟶ tensorStrands I.obj τ}
    (hpre : IsBraidWord I.obj pre) (hpost : IsBraidWord I.obj post) :
    (Chain.cons e rest pre post (.nil (𝟙 (tensorStrands I.obj τ)))).WF :=
  .cons _ _ _ _ _ hpre hpost (.nil _ (IsBraidWord.id _ _))

/-- `deepBlock` is spelled by its event (its letters are braid words), when its arrangements are nodup. -/
theorem isSpelledBy_deepBlock (e : Ev n) (υ ρ' : List (Strand m)) (hσ : (υ ++ (r.inputs e ++ ρ')).Nodup)
    (hτ : (υ ++ (r.outputs e ++ ρ')).Nodup) : IsSpelledBy I [e] (deepBlock I e υ ρ') :=
  isSpelledBy_single I e (υ ++ ρ') (isBraidWord_blockLetter I.obj [] υ (r.inputs e) ρ') (isBraidWord_blockLetter I.obj [] (r.outputs e) υ ρ') hσ hτ

/-- `deepBlock₂` is spelled by its event, when its arrangements are nodup. -/
theorem isSpelledBy_deepBlock₂ (e : Ev n) (υ₁ υ₂ ρ' : List (Strand m)) (hσ : (υ₁ ++ (υ₂ ++ (r.inputs e ++ ρ'))).Nodup)
    (hτ : (υ₁ ++ (υ₂ ++ (r.outputs e ++ ρ'))).Nodup) : IsSpelledBy I [e] (deepBlock₂ I e υ₁ υ₂ ρ') := by
  have h := isSpelledBy_single I e (υ₁ ++ (υ₂ ++ ρ'))
    (IsBraidWord.comp (isBraidWord_blockLetter I.obj υ₁ υ₂ (r.inputs e) ρ') (isBraidWord_blockLetter I.obj [] υ₁ (r.inputs e) (υ₂ ++ ρ')))
    (IsBraidWord.comp (isBraidWord_blockLetter I.obj [] (r.outputs e) υ₁ (υ₂ ++ ρ')) (isBraidWord_blockLetter I.obj υ₁ (r.outputs e) υ₂ ρ'))
    hσ hτ
  simpa only [deepBlock₂, Bicategory.Strict.assoc] using h

end Chains

section Letters

/-- `f ⊗ₘ 𝟙 X` for `X` equal to the unit (e.g. `tensorStrands obj []`): `f` between the unit casts (`tensorHom_id`). -/
theorem tensorHom_id_of_eq_unit {X Y Y' : B} (hX : X = unitObj B) (f : Y ⟶ Y') :
    f ⊗ₘ 𝟙 X = eqToHom (show Y ⊗ X = Y by rw [hX]; exact tensorObj_unit Y) ≫ f ≫
      eqToHom (show Y' = Y' ⊗ X by rw [hX]; exact (tensorObj_unit Y').symm) := by
  subst hX; exact tensorHom_id f

variable (obj : Strand m → B)

/-- The bottom letter is the block letter at depth `[]` with no rest, between the list casts. -/
theorem bottomLetter_eq_blockLetter (σ τ : List (Strand m)) :
    bottomLetter obj σ τ =
      eqToHom (congrArg (tensorStrands obj) (show σ ++ τ = [] ++ (σ ++ (τ ++ [])) by simp)) ≫ blockLetter obj [] σ τ [] ≫
        eqToHom (congrArg (tensorStrands obj) (show [] ++ (τ ++ (σ ++ [])) = τ ++ σ by simp)) := by
  rw [blockLetter_nil, tensorHom_id_of_eq_unit (X := tensorStrands obj []) rfl]
  unfold bottomLetter
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

theorem isBraidWord_bottomLetter (σ τ : List (Strand m)) : IsBraidWord obj (bottomLetter obj σ τ) := by
  rw [bottomLetter_eq_blockLetter]
  exact IsBraidWord.comp (IsBraidWord.cast obj (show σ ++ τ = [] ++ (σ ++ (τ ++ [])) by simp))
    (IsBraidWord.comp (isBraidWord_blockLetter obj [] σ τ []) (IsBraidWord.cast obj (show [] ++ (τ ++ (σ ++ [])) = τ ++ σ by simp)))

theorem isBraidWord_moveToBottom (σ τ₁ τ₂ τ₃ : List (Strand m)) : IsBraidWord obj (moveToBottom obj σ τ₁ τ₂ τ₃) :=
  IsBraidWord.comp (isBraidWord_bottomLetter obj _ _) (IsBraidWord.cast obj (by simp only [List.append_assoc]))

theorem isBraidWord_moveToTop (τ₁ τ₂ τ₃ σ : List (Strand m)) : IsBraidWord obj (moveToTop obj τ₁ τ₂ τ₃ σ) :=
  IsBraidWord.comp (IsBraidWord.cast obj (by simp only [List.append_assoc])) (isBraidWord_bottomLetter obj _ _)

/-- `placed` alone is spelled by its event (the chain with identity words), when its arrangements are nodup. -/
theorem isSpelledBy_placed (I : Interp r B) (e : Ev n) (rest : List (Strand m)) (hσ : (r.inputs e ++ rest).Nodup)
    (hτ : (r.outputs e ++ rest).Nodup) : IsSpelledBy I [e] (placed I e rest) := by
  have h := isSpelledBy_single I e rest (IsBraidWord.id I.obj _) (IsBraidWord.id I.obj _) hσ hτ
  simpa only [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id] using h

end Letters

section Assembly

/-! ### The assembly: six cast-conjugate cells and the core give the hexagon -/

omit [SymmetricMonoidalBicategory B] in
/-- Three whiskered cells with casts between, as the whiskering of the chain. -/
theorem whisker_chain₃_eq {X Y P₀ P₁ A₀ A₁ : B} (P : X ⟶ P₀) (T : P₁ ⟶ Y) (p : P₀ = A₀) (q : A₁ = P₁)
    {Λ₀ Λ₁ Λ₁' Λ₂ Λ₂' Λ₃ : A₀ ⟶ A₁} (Θ₁ : Λ₀ ⟶ Λ₁) (c₁ : Λ₁ = Λ₁') (Θ₂ : Λ₁' ⟶ Λ₂) (c₂ : Λ₂ = Λ₂') (Θ₃ : Λ₂' ⟶ Λ₃) :
    (P ◁ ((eqToHom p ◁ (Θ₁ ▷ eqToHom q)) ▷ T)) ≫ eqToHom (by rw [c₁]) ≫ (P ◁ ((eqToHom p ◁ (Θ₂ ▷ eqToHom q)) ▷ T)) ≫
        eqToHom (by rw [c₂]) ≫ (P ◁ ((eqToHom p ◁ (Θ₃ ▷ eqToHom q)) ▷ T)) =
      P ◁ ((eqToHom p ◁ ((Θ₁ ≫ eqToHom c₁ ≫ Θ₂ ≫ eqToHom c₂ ≫ Θ₃) ▷ eqToHom q)) ▷ T) := by
  subst c₁ c₂
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, eqToHom_refl, Category.id_comp]

/-- **The assembly of the hexagon from its six normalized cells and the core**: if each window cell is a cast-conjugate of its Gray cell
whiskered by the ambient data `P`, `p`, `q`, `T`, and the V-chain of Gray cells is a cast-conjugate of the W-chain (the core), the two
window composites are equal. -/
theorem hexagon_assembly {X Y P₀ P₁ A₀ A₁ : B} (P : X ⟶ P₀) (T : P₁ ⟶ Y) (p : P₀ = A₀) (q : A₁ = P₁)
    {Λ₀ Λ₁ Λ₁' Λ₂ Λ₂' Λ₃ N₀ M₁ M₁' M₂ M₂' N₃ : A₀ ⟶ A₁}
    (Θ₁ : Λ₀ ⟶ Λ₁) (c₁ : Λ₁ = Λ₁') (Θ₂ : Λ₁' ⟶ Λ₂) (c₂ : Λ₂ = Λ₂') (Θ₃ : Λ₂' ⟶ Λ₃)
    (Θ₄ : N₀ ⟶ M₁) (d₁ : M₁ = M₁') (Θ₅ : M₁' ⟶ M₂) (d₂ : M₂ = M₂') (Θ₆ : M₂' ⟶ N₃)
    (core : CastConj (Θ₄ ≫ eqToHom d₁ ≫ Θ₅ ≫ eqToHom d₂ ≫ Θ₆) (Θ₁ ≫ eqToHom c₁ ≫ Θ₂ ≫ eqToHom c₂ ≫ Θ₃))
    {s₀ s₁ s₂ s₃ t₁ t₂ t₃ : X ⟶ Y} (θ₁ : s₀ ⟶ s₁) (θ₂ : s₁ ⟶ s₂) (θ₃ : s₂ ⟶ s₃) (θ₄ : s₀ ⟶ t₁) (θ₅ : t₁ ⟶ t₂) (θ₆ : t₂ ⟶ t₃)
    (h : s₃ = t₃)
    (h₁ : CastConj (P ◁ ((eqToHom p ◁ (Θ₁ ▷ eqToHom q)) ▷ T)) θ₁) (h₂ : CastConj (P ◁ ((eqToHom p ◁ (Θ₂ ▷ eqToHom q)) ▷ T)) θ₂)
    (h₃ : CastConj (P ◁ ((eqToHom p ◁ (Θ₃ ▷ eqToHom q)) ▷ T)) θ₃) (h₄ : CastConj (P ◁ ((eqToHom p ◁ (Θ₄ ▷ eqToHom q)) ▷ T)) θ₄)
    (h₅ : CastConj (P ◁ ((eqToHom p ◁ (Θ₅ ▷ eqToHom q)) ▷ T)) θ₅) (h₆ : CastConj (P ◁ ((eqToHom p ◁ (Θ₆ ▷ eqToHom q)) ▷ T)) θ₆) :
    θ₁ ≫ θ₂ ≫ θ₃ ≫ eqToHom h = θ₄ ≫ θ₅ ≫ θ₆ := by
  have hW : CastConj (P ◁ ((eqToHom p ◁ ((Θ₁ ≫ eqToHom c₁ ≫ Θ₂ ≫ eqToHom c₂ ≫ Θ₃) ▷ eqToHom q)) ▷ T))
      (θ₁ ≫ θ₂ ≫ θ₃ ≫ eqToHom h) := by
    have := (castConj_comp (castConj_comp h₁ h₂ (by rw [c₁])) h₃ (by rw [c₂])).comp_right (IsCast.eqToHom h)
    simp only [Category.assoc] at this
    rw [whisker_chain₃_eq P T p q Θ₁ c₁ Θ₂ c₂ Θ₃] at this
    exact this
  have hV : CastConj (P ◁ ((eqToHom p ◁ ((Θ₄ ≫ eqToHom d₁ ≫ Θ₅ ≫ eqToHom d₂ ≫ Θ₆) ▷ eqToHom q)) ▷ T)) (θ₄ ≫ θ₅ ≫ θ₆) := by
    have := castConj_comp (castConj_comp h₄ h₅ (by rw [d₁])) h₆ (by rw [d₂])
    simp only [Category.assoc] at this
    rw [whisker_chain₃_eq P T p q Θ₄ d₁ Θ₅ d₂ Θ₆] at this
    exact this
  have hc := (((core.whiskerRight (eqToHom q)).whiskerLeft (eqToHom p)).whiskerRight T).whiskerLeft P
  exact CastConj.ext (hW.trans hc) hV

end Assembly

/-- **S2 for `i + 2 ≤ j`**: the joint layout `P ≫ W_i ≫ (M ≫ u) ≫ W_j ≫ (v ≫ T)` of the four spellings (the suffix of `W_i`'s window cut
at the second pair by `IsSpelledBy.split`, the pair's block a standard window between braid words by `IsSpelledBy.two_eq_window`), the
four windows replaced by it (`swapCellSp_eq_of_layout`), the two swaps on disjoint slots commuting (`swap_disjoint_comm_cast`). -/
theorem swapCell_square_of_le {I : Interp r B} {ℓ : Order n} {i j : Pos n} (hij : i.val + 2 ≤ j.val)
    {sp : Spelling I ℓ} {spi : Spelling I (swapPos ℓ i)} {spj : Spelling I (swapPos ℓ j)}
    {spij : Spelling I (swapPos (swapPos ℓ i) j)} {spji : Spelling I (swapPos (swapPos ℓ j) i)}
    (Wi : SwapWindow sp i spi) (Wij : SwapWindow spi j spij) (Wj : SwapWindow sp j spj) (Wji : SwapWindow spj i spji)
    (h : spij.eval = spji.eval) :
    swapCellSp Wi ≫ swapCellSp Wij ≫ eqToHom h = swapCellSp Wj ≫ swapCellSp Wji := by
  have hc : swapPos ℓ i j.castSucc = ℓ j.castSucc := swapPos_castSucc_far ℓ hij
  have hd : swapPos ℓ i j.succ = ℓ j.succ := swapPos_succ_far ℓ hij
  have ha : swapPos ℓ j i.castSucc = ℓ i.castSucc := swapPos_castSucc_far' ℓ hij
  have hb : swapPos ℓ j i.succ = ℓ i.succ := swapPos_succ_far' ℓ hij
  -- the suffix of `Wi` cut at the second pair
  have hSi : IsSpelledBy I (((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2)) ++
      ([ℓ j.castSucc, ℓ j.succ] ++ (orderList ℓ).drop (j.val + 2))) Wi.suffix_ := by
    rw [← List.append_assoc, ← drop_orderList_cut ℓ hij]; exact Wi.suffix_spelled
  obtain ⟨α, M, DT, hM, hDT, hS₁⟩ := IsSpelledBy.split _ hSi
  obtain ⟨ω, D, T, hD, hT, rfl⟩ := IsSpelledBy.split _ hDT
  obtain ⟨ρj, u, v, hu, hv, hin, hout, rfl⟩ := IsSpelledBy.two_eq_window hD Wj.disj₁
  -- the spelled pieces
  have hinI : (windowIn (r := r) (ℓ i.castSucc) (ℓ i.succ) Wi.ρ).Nodup := Wi.prefix_spelled.tgt_nodup
  have houtI : (windowOut (r := r) (ℓ i.castSucc) (ℓ i.succ) Wi.ρ).Nodup := hM.src_nodup
  have hWFi := windowFirst_isSpelledBy I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ hinI houtI Wi.disj₁
  have hWSi := windowSecond_isSpelledBy I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ hinI houtI Wi.disj₂
  have hWFj := windowFirst_isSpelledBy I (ℓ j.castSucc) (ℓ j.succ) ρj hin hout Wj.disj₁
  have hWSj := windowSecond_isSpelledBy I (ℓ j.castSucc) (ℓ j.succ) ρj hin hout Wj.disj₂
  have hMu : IsSpelledBy I (((orderList ℓ).drop (i.val + 2)).take (j.val - (i.val + 2))) (M ≫ u) := hM.comp_word hu hin
  have hvT : IsSpelledBy I ((orderList ℓ).drop (j.val + 2)) (v ≫ T) := IsSpelledBy.word_comp hv hout hT
  -- the window at `i` in the joint layout
  have hS_i : IsSpelledBy I ((orderList ℓ).drop (i.val + 2))
      ((M ≫ u) ≫ windowFirst I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T)) := by
    rw [drop_orderList_cut ℓ hij, List.append_assoc]; exact hMu.comp (hWFj.comp hvT)
  have e₁_i : sp.eval = Wi.prefix_ ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫
      ((M ≫ u) ≫ windowFirst I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T)) := by
    rw [Wi.eval_first, hS₁]; simp only [Bicategory.Strict.assoc]
  have e₂_i : spi.eval = Wi.prefix_ ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫
      ((M ≫ u) ≫ windowFirst I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T)) := by
    rw [Wi.eval_second, hS₁]; simp only [Bicategory.Strict.assoc]
  -- the window at `j` after the swap at `i`
  have hP_ij : IsSpelledBy I ((orderList (swapPos ℓ i)).take j.val)
      (Wi.prefix_ ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫ (M ≫ u)) := by
    rw [take_orderList_swapPos_far ℓ hij]; exact Wi.prefix_spelled.comp (hWSi.comp hMu)
  have hS_ij : IsSpelledBy I ((orderList (swapPos ℓ i)).drop (j.val + 2)) (v ≫ T) := by
    rw [drop_orderList_swapPos_far ℓ hij]; exact hvT
  have e₁_ij : spi.eval = (Wi.prefix_ ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫ (M ≫ u)) ≫
      windowFirst I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T) := by
    rw [e₂_i]; simp only [Bicategory.Strict.assoc]
  have e₂_ij : spij.eval = (Wi.prefix_ ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫ (M ≫ u)) ≫
      windowSecond I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T) := by
    refine IsSpelledBy.eq spij.isSpelledBy ?_
    rw [orderList_swapPos (swapPos ℓ i) j, hc, hd, List.append_assoc]
    exact hP_ij.comp (hWSj.comp hS_ij)
  -- the window at `j` before the swap at `i`
  have hP_j : IsSpelledBy I ((orderList ℓ).take j.val)
      (Wi.prefix_ ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫ (M ≫ u)) := by
    rw [take_orderList_far ℓ hij]; exact Wi.prefix_spelled.comp (hWFi.comp hMu)
  have e₁_j : sp.eval = (Wi.prefix_ ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫ (M ≫ u)) ≫
      windowFirst I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T) := by
    rw [e₁_i]; simp only [Bicategory.Strict.assoc]
  have e₂_j : spj.eval = (Wi.prefix_ ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫ (M ≫ u)) ≫
      windowSecond I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T) := by
    refine IsSpelledBy.eq spj.isSpelledBy ?_
    rw [orderList_swapPos ℓ j, List.append_assoc]
    exact hP_j.comp (hWSj.comp hvT)
  -- the window at `i` after the swap at `j`
  have hP_ji : IsSpelledBy I ((orderList (swapPos ℓ j)).take i.val) Wi.prefix_ := by
    rw [take_orderList_swapPos_far' ℓ hij]; exact Wi.prefix_spelled
  have hS_ji : IsSpelledBy I ((orderList (swapPos ℓ j)).drop (i.val + 2))
      ((M ≫ u) ≫ windowSecond I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T)) := by
    rw [drop_orderList_swapPos_far' ℓ hij]; exact hMu.comp (hWSj.comp hvT)
  have e₁_ji : spj.eval = Wi.prefix_ ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫
      ((M ≫ u) ≫ windowSecond I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T)) := by
    rw [e₂_j]; simp only [Bicategory.Strict.assoc]
  have e₂_ji : spji.eval = Wi.prefix_ ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ ≫
      ((M ≫ u) ≫ windowSecond I (ℓ j.castSucc) (ℓ j.succ) ρj ≫ (v ≫ T)) := by
    refine IsSpelledBy.eq spji.isSpelledBy ?_
    rw [orderList_swapPos (swapPos ℓ j) i, ha, hb, List.append_assoc]
    exact hP_ji.comp (hWSi.comp hS_ji)
  -- the four cells in the joint layout, and the core
  rw [swapCellSp_eq_of_layout Wi rfl rfl Wi.prefix_spelled hS_i Wi.disj₁ Wi.disj₂ e₁_i e₂_i,
    swapCellSp_eq_of_layout Wij hc hd hP_ij hS_ij Wj.disj₁ Wj.disj₂ e₁_ij e₂_ij,
    swapCellSp_eq_of_layout Wj rfl rfl hP_j hvT Wj.disj₁ Wj.disj₂ e₁_j e₂_j,
    swapCellSp_eq_of_layout Wji ha hb hP_ji hS_ji Wi.disj₁ Wi.disj₂ e₁_ji e₂_ji]
  have core := swap_disjoint_comm_cast Wi.prefix_ (standardSwap I (ℓ i.castSucc) (ℓ i.succ) Wi.ρ) (M ≫ u)
    (standardSwap I (ℓ j.castSucc) (ℓ j.succ) ρj) (v ≫ T) (by simp only [Bicategory.Strict.assoc]) (by simp only [Bicategory.Strict.assoc])
    (by simp only [Bicategory.Strict.assoc]) (by simp only [Bicategory.Strict.assoc])
  have key := congrArg (fun z => eqToHom e₁_i ≫ z ≫ eqToHom e₂_ji.symm) core
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at key
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using key

/-- **The square (S2)**: two Σ-moves on disjoint pairs commute. For positions `i`, `j` at distance `≥ 2`, spellings at the four corners and
windows on the four edges, the two paths compose to the same 2-cell. PROOF: the two standard swaps act on disjoint factors of the common
word; the interchange law of the 2-category (`whisker_exchange`), with `sigma_far_comm`/`far_slide` for the casts between them; the
corner spellings are identified by S0. -/
theorem swapCell_square {I : Interp r B} {ℓ : Order n} {i j : Pos n} (hij : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val)
    {sp : Spelling I ℓ} {spi : Spelling I (swapPos ℓ i)} {spj : Spelling I (swapPos ℓ j)}
    {spij : Spelling I (swapPos (swapPos ℓ i) j)} {spji : Spelling I (swapPos (swapPos ℓ j) i)}
    (Wi : SwapWindow sp i spi) (Wij : SwapWindow spi j spij) (Wj : SwapWindow sp j spj) (Wji : SwapWindow spj i spji)
    (h : spij.eval = spji.eval) :
    swapCellSp Wi ≫ swapCellSp Wij ≫ eqToHom h = swapCellSp Wj ≫ swapCellSp Wji := by
  rcases hij with hij | hij
  · exact swapCell_square_of_le hij Wi Wij Wj Wji h
  · have H := swapCell_square_of_le hij Wj Wji Wi Wij h.symm
    rw [← Category.assoc, ← H]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-! ### The hexagon: the joint layout of the six windows -/

/-- The events after the pair at `i`, `j = i + 1`: `drop (i + 2) = ℓ (i+2) :: drop (i + 3)`. -/
theorem drop_two_orderList (ℓ : Order n) {i j : Pos n} (hij : i.val + 1 = j.val) :
    (orderList ℓ).drop (i.val + 2) = ℓ j.succ :: (orderList ℓ).drop (i.val + 3) := by
  have hj : j.val < n := j.isLt
  rw [List.drop_eq_getElem_cons (by simp only [orderList_length]; omega), orderList_getElem]
  congr 2; exact Fin.ext (by simp; omega)

/-- A one-event spelled 1-cell replaces the event's inputs by its outputs, up to permutation. -/
theorem IsSpelledBy.tgt_perm_single (I : Interp r B) {e : Ev n} {σ τ κ : List (Strand m)}
    {D : tensorStrands I.obj σ ⟶ tensorStrands I.obj τ} (hD : IsSpelledBy I [e] D) (h : σ.Perm (r.inputs e ++ κ)) :
    τ.Perm (r.outputs e ++ κ) := by
  obtain ⟨c, hc, -, -⟩ := hD
  exact chain_wf_tgt_perm I hc (single_wf I e κ (IsBraidWord.id I.obj _) (IsBraidWord.id I.obj _)) h

/-- `l₁ ++ (l₂ ++ l₃)` is a permutation of `l₂ ++ (l₁ ++ l₃)`. -/
theorem perm_swap_prefix {α : Type} (l₁ l₂ l₃ : List α) : (l₁ ++ (l₂ ++ l₃)).Perm (l₂ ++ (l₁ ++ l₃)) := by
  rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right l₃

/-- **The hexagon (S3)**: for three pairwise incomparable adjacent events at positions `i`, `i+1`, the galleries `[i, i+1, i]` and
`[i+1, i, i+1]` compose to the same 2-cell (the Gray hexagon: naturality of the interchanger in one argument applied to the interchanger
of the other two, `sigma_hexagon_src_rest`/`_sink_rest`/`_boxes_rest` and the `_under` forms; the corner spellings identified by S0). -/
theorem swapCell_hexagon {I : Interp r B} {ℓ : Order n} {i j : Pos n} (hij : i.val + 1 = j.val)
    {sp : Spelling I ℓ} {sp₁ : Spelling I (swapPos ℓ i)} {sp₂ : Spelling I (swapPos (swapPos ℓ i) j)}
    {sp₃ : Spelling I (swapPos (swapPos (swapPos ℓ i) j) i)}
    {sq₁ : Spelling I (swapPos ℓ j)} {sq₂ : Spelling I (swapPos (swapPos ℓ j) i)} {sq₃ : Spelling I (swapPos (swapPos (swapPos ℓ j) i) j)}
    (W₁ : SwapWindow sp i sp₁) (W₂ : SwapWindow sp₁ j sp₂) (W₃ : SwapWindow sp₂ i sp₃)
    (V₁ : SwapWindow sp j sq₁) (V₂ : SwapWindow sq₁ i sq₂) (V₃ : SwapWindow sq₂ j sq₃) (h : sp₃.eval = sq₃.eval) :
    swapCellSp W₁ ≫ swapCellSp W₂ ≫ swapCellSp W₃ ≫ eqToHom h = swapCellSp V₁ ≫ swapCellSp V₂ ≫ swapCellSp V₃ := by
  -- the events of the six orders at the swapped positions
  have hc2 : swapPos ℓ i j.castSucc = ℓ i.castSucc := swap_i_at_j_castSucc ℓ hij
  have hd2 : swapPos ℓ i j.succ = ℓ j.succ := swap_i_at_j_succ ℓ hij
  have hc3 : swapPos (swapPos ℓ i) j i.castSucc = ℓ i.succ := swap_ij_at_i_castSucc ℓ hij
  have hd3 : swapPos (swapPos ℓ i) j i.succ = ℓ j.succ := swap_ij_at_i_succ ℓ hij
  have hc4 : ℓ j.castSucc = ℓ i.succ := swap_j_at_j_castSucc ℓ hij
  have hc5 : swapPos ℓ j i.castSucc = ℓ i.castSucc := swap_j_at_i_castSucc ℓ hij
  have hd5 : swapPos ℓ j i.succ = ℓ j.succ := swap_j_at_i_succ ℓ hij
  have hc6 : swapPos (swapPos ℓ j) i j.castSucc = ℓ i.castSucc := swap_ji_at_j_castSucc ℓ hij
  have hd6 : swapPos (swapPos ℓ j) i j.succ = ℓ i.succ := swap_ji_at_j_succ ℓ hij
  -- the three events are pairwise disjoint
  have dab := W₁.disj₁
  have dba := W₁.disj₂
  have dac : ∀ s ∈ r.outputs (ℓ i.castSucc), s ∉ r.inputs (ℓ j.succ) := by have := W₂.disj₁; rwa [hc2, hd2] at this
  have dca : ∀ s ∈ r.outputs (ℓ j.succ), s ∉ r.inputs (ℓ i.castSucc) := by have := W₂.disj₂; rwa [hc2, hd2] at this
  have dbc : ∀ s ∈ r.outputs (ℓ i.succ), s ∉ r.inputs (ℓ j.succ) := by have := V₁.disj₁; rwa [hc4] at this
  have dcb : ∀ s ∈ r.outputs (ℓ j.succ), s ∉ r.inputs (ℓ i.succ) := by have := V₁.disj₂; rwa [hc4] at this
  -- W₁'s layout: its suffix is the c-block followed by the tail
  have hS₀ : IsSpelledBy I ([ℓ j.succ] ++ (orderList ℓ).drop (i.val + 3)) W₁.suffix_ := by
    have := W₁.suffix_spelled; rwa [drop_two_orderList ℓ hij] at this
  obtain ⟨ω, D, T₀, hD, hT₀, hS₀eq⟩ := IsSpelledBy.split _ hS₀
  -- the inputs of c sit in W₁'s rest
  have hW₂in : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ j.succ) ++ W₂.ρ)).Nodup := by
    have := W₂.prefix_spelled.tgt_nodup; rwa [hc2, hd2] at this
  have hicnd : (r.inputs (ℓ j.succ)).Nodup := hW₂in.of_append_right.of_append_left
  have hsub : r.inputs (ℓ j.succ) ⊆ W₁.ρ := by
    obtain ⟨cD, wfD, -, -⟩ := hD
    cases cD with
    | cons _ rest pre post tail =>
      cases wfD with
      | cons _ _ _ _ _ hpre _ _ =>
        intro s hs
        have hs' := hpre.perm.subset (List.mem_append_left rest hs)
        rcases List.mem_append.1 hs' with h1 | h2
        · exact absurd hs (dac s h1)
        · rcases List.mem_append.1 h2 with h2 | h3
          · exact absurd hs (dbc s h2)
          · exact h3
  obtain ⟨ρ, hρ⟩ := exists_perm_append_of_subset hicnd hsub   -- W₁.ρ ~ in c ++ ρ
  -- the canonical start Ar₀ = in a ++ (in b ++ (in c ++ ρ)) is nodup
  have hAr₀' : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ W₁.ρ)).Nodup := W₁.prefix_spelled.tgt_nodup
  have hAr₀ : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ))).Nodup :=
    ((hρ.append_left _).append_left _).nodup_iff.mp hAr₀'
  -- the canonical prefix P: W₁'s prefix followed by the shifted word onto `in c ++ ρ`
  obtain ⟨w₀, hw₀⟩ := exists_word_of_perm hρ hAr₀.of_append_right.of_append_right
  have hw₂ : applyWord (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ W₁.ρ))
      ((w₀.map (· + (r.inputs (ℓ i.succ)).length)).map (· + (r.inputs (ℓ i.castSucc)).length)) =
      r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ)) := by
    rw [applyWord_map_add, applyWord_map_add, hw₀]
  have hP : IsSpelledBy I ((orderList ℓ).take i.val)
      (W₁.prefix_ ≫ (arrWordCell I.obj _ _ ≫ eqToHom (congrArg (tensorStrands I.obj) hw₂))) :=
    W₁.prefix_spelled.comp_word ⟨_, hw₂, rfl⟩ hAr₀
  -- the canonical end Ar₁ = out a ++ (out b ++ (out c ++ ρ)) and the tail T
  have hw₂' : applyWord (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ W₁.ρ))
      ((w₀.map (· + (r.outputs (ℓ i.succ)).length)).map (· + (r.outputs (ℓ i.castSucc)).length)) =
      r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ)) := by
    rw [applyWord_map_add, applyWord_map_add, hw₀]
  have hω : ω.Perm (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))) :=
    IsSpelledBy.tgt_perm_wf I hD (single_wf I (ℓ j.succ) (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ ρ))
      (pre := (arrWordCell I.obj _ _ ≫ eqToHom (congrArg (tensorStrands I.obj) hw₂')) ≫
        blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ ≫
        blockLetter I.obj [] (r.outputs (ℓ i.castSucc)) (r.inputs (ℓ j.succ)) (r.outputs (ℓ i.succ) ++ ρ))
      (post := blockLetter I.obj [] (r.outputs (ℓ j.succ)) (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ) ++ ρ) ≫
        blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.outputs (ℓ i.succ)) ρ)
      (IsBraidWord.comp ⟨_, hw₂', rfl⟩ (IsBraidWord.comp (isBraidWord_blockLetter _ _ _ _ _) (isBraidWord_blockLetter _ _ _ _ _)))
      (IsBraidWord.comp (isBraidWord_blockLetter _ _ _ _ _) (isBraidWord_blockLetter _ _ _ _ _)))
  have hωnd : ω.Nodup := hD.tgt_nodup
  have hAr₁ : (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))).Nodup := hω.nodup_iff.mp hωnd
  obtain ⟨w₃, hw₃⟩ := exists_word_of_perm hω.symm hωnd
  have hT : IsSpelledBy I ((orderList ℓ).drop (i.val + 3))
      ((arrWordCell I.obj _ w₃ ≫ eqToHom (congrArg (tensorStrands I.obj) hw₃)) ≫ T₀) :=
    IsSpelledBy.word_comp ⟨_, hw₃, rfl⟩ hAr₁ hT₀
  -- the nodup canonical arrangements
  have hMab : (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ))).Nodup :=
    ((hρ.append_left _).append_left _).nodup_iff.mp W₁.suffix_spelled.src_nodup
  -- from W₂: the arrangement after b (under a)
  have hW₂take : (orderList (swapPos ℓ i)).take j.val = (orderList ℓ).take i.val ++ [ℓ i.succ] := by
    rw [orderList_swap_i ℓ hij, ← hij]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact take_len_succ_append (take_orderList_length ℓ hij) _
  have hW₂ρ : W₂.ρ.Perm (r.outputs (ℓ i.succ) ++ ρ) := by
    have hpre2 := W₂.prefix_spelled
    rw [hW₂take] at hpre2
    obtain ⟨σ', P₂', Dᵦ, hP₂', hDᵦ, -⟩ := IsSpelledBy.split _ hpre2
    have h1 := IsSpelledBy.tgt_perm hP hP₂'
    have h2 := IsSpelledBy.tgt_perm_single I hDᵦ (h1.symm.trans (perm_swap_prefix _ _ _))
    rw [hc2, hd2] at h2
    have h3 := (h2.trans (perm_swap_prefix _ _ _)).trans ((perm_swap_prefix _ _ _).append_left _)
    exact (List.perm_append_left_iff _).mp ((List.perm_append_left_iff _).mp h3)
  have hMb₂ : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ j.succ) ++ (r.outputs (ℓ i.succ) ++ ρ))).Nodup :=
    ((hW₂ρ.append_left _).append_left _).nodup_iff.mp hW₂in
  have hMb₁ : (r.inputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ))).Nodup :=
    ((perm_swap_prefix _ _ _).append_left _).nodup_iff.mp hMb₂
  have hMac₁ : (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ j.succ) ++ (r.outputs (ℓ i.succ) ++ ρ))).Nodup := by
    have := W₂.suffix_spelled.src_nodup; rw [hc2, hd2] at this
    exact ((hW₂ρ.append_left _).append_left _).nodup_iff.mp this
  -- the cuts of the six orders
  have hL := take_orderList_length ℓ hij
  have hW₂drop : (orderList (swapPos ℓ i)).drop (j.val + 2) = (orderList ℓ).drop (i.val + 3) := by
    rw [orderList_swap_i ℓ hij, ← hij, show i.val + 1 + 2 = i.val + 3 by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [drop_len_add_append hL]; simp only [List.drop_succ_cons, List.drop_zero]
  have hW₃take : (orderList (swapPos (swapPos ℓ i) j)).take i.val = (orderList ℓ).take i.val := by
    rw [orderList_swap_ij ℓ hij]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact take_len_append hL
  have hW₃drop : (orderList (swapPos (swapPos ℓ i) j)).drop (i.val + 2) = ℓ i.castSucc :: (orderList ℓ).drop (i.val + 3) := by
    rw [orderList_swap_ij ℓ hij]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [drop_len_add_append hL]; simp only [List.drop_succ_cons, List.drop_zero]
  have hV₁take : (orderList ℓ).take j.val = (orderList ℓ).take i.val ++ [ℓ i.castSucc] := by
    have e := orderList_eq_take_triple_drop ℓ hij
    conv_lhs => rw [e]
    rw [← hij]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact take_len_succ_append hL _
  have hV₁drop : (orderList ℓ).drop (j.val + 2) = (orderList ℓ).drop (i.val + 3) := by rw [← hij]
  have hV₂take : (orderList (swapPos ℓ j)).take i.val = (orderList ℓ).take i.val := by
    rw [orderList_swap_j ℓ hij]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact take_len_append hL
  have hV₂drop : (orderList (swapPos ℓ j)).drop (i.val + 2) = ℓ i.succ :: (orderList ℓ).drop (i.val + 3) := by
    rw [orderList_swap_j ℓ hij]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [drop_len_add_append hL]; simp only [List.drop_succ_cons, List.drop_zero]
  have hV₃take : (orderList (swapPos (swapPos ℓ j) i)).take j.val = (orderList ℓ).take i.val ++ [ℓ j.succ] := by
    rw [orderList_swap_ji ℓ hij, ← hij]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact take_len_succ_append hL _
  have hV₃drop : (orderList (swapPos (swapPos ℓ j) i)).drop (j.val + 2) = (orderList ℓ).drop (i.val + 3) := by
    rw [orderList_swap_ji ℓ hij, ← hij, show i.val + 1 + 2 = i.val + 3 by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [drop_len_add_append hL]; simp only [List.drop_succ_cons, List.drop_zero]
  -- the remaining nodup arrangements, from V₁, V₂, V₃, W₃
  have hV₁in : (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ V₁.ρ)).Nodup := by
    have := V₁.prefix_spelled.tgt_nodup; rwa [hc4] at this
  have hMa : (r.outputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ))).Nodup := by
    have hpre := V₁.prefix_spelled
    rw [hV₁take] at hpre
    obtain ⟨σ', P₅', Dₐ, hP₅', hDₐ, -⟩ := IsSpelledBy.split _ hpre
    have h1 := IsSpelledBy.tgt_perm hP hP₅'
    have h2 := IsSpelledBy.tgt_perm_single I hDₐ h1.symm
    rw [hc4] at h2
    exact h2.nodup_iff.mp hV₁in
  have hV₂in : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ j.succ) ++ V₂.ρ)).Nodup := by
    have := V₂.prefix_spelled.tgt_nodup; rwa [hc5, hd5] at this
  have hV₂ρ : V₂.ρ.Perm (r.inputs (ℓ i.succ) ++ ρ) := by
    have hpre := V₂.prefix_spelled
    rw [hV₂take] at hpre
    have h1 := IsSpelledBy.tgt_perm hP hpre
    rw [hc5, hd5] at h1
    have h3 := (((perm_swap_prefix _ _ _).append_left _).symm.trans h1).symm
    exact (List.perm_append_left_iff _).mp ((List.perm_append_left_iff _).mp h3)
  have hMac₂' : (r.outputs (ℓ i.castSucc) ++ (r.outputs (ℓ j.succ) ++ (r.inputs (ℓ i.succ) ++ ρ))).Nodup := by
    have := V₂.suffix_spelled.src_nodup; rw [hc5, hd5] at this
    exact ((hV₂ρ.append_left _).append_left _).nodup_iff.mp this
  have hMac₂ : (r.outputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))).Nodup :=
    ((perm_swap_prefix _ _ _).append_left _).nodup_iff.mp hMac₂'
  have hV₃in : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ V₃.ρ)).Nodup := by
    have := V₃.prefix_spelled.tgt_nodup; rwa [hc6, hd6] at this
  have hMc : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))).Nodup := by
    have hpre := V₃.prefix_spelled
    rw [hV₃take] at hpre
    obtain ⟨σ', P₆', D_c, hP₆', hD_c, -⟩ := IsSpelledBy.split _ hpre
    have h1 := IsSpelledBy.tgt_perm hP hP₆'
    have h2 := IsSpelledBy.tgt_perm_single I hD_c
      (h1.symm.trans (((perm_swap_prefix _ _ _).append_left _).trans (perm_swap_prefix _ _ _)))
    rw [hc6, hd6] at h2
    exact ((perm_swap_prefix _ _ _).append_left _).nodup_iff.mp ((perm_swap_prefix _ _ _).nodup_iff.mp (h2.nodup_iff.mp hV₃in))
  have hW₃in : (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ W₃.ρ)).Nodup := by
    have := W₃.prefix_spelled.tgt_nodup; rwa [hc3, hd3] at this
  have hW₃ρ : W₃.ρ.Perm (r.inputs (ℓ i.castSucc) ++ ρ) := by
    have hpre := W₃.prefix_spelled
    rw [hW₃take] at hpre
    have h1 := IsSpelledBy.tgt_perm hP hpre
    rw [hc3, hd3] at h1
    have h3 := (((perm_swap_prefix _ _ _).trans ((perm_swap_prefix _ _ _).append_left _)).symm.trans h1).symm
    exact (List.perm_append_left_iff _).mp ((List.perm_append_left_iff _).mp h3)
  have hMbc : (r.inputs (ℓ i.castSucc) ++ (r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))).Nodup := by
    have := W₃.suffix_spelled.src_nodup; rw [hc3, hd3] at this
    have h4 := ((hW₃ρ.append_left _).append_left _).nodup_iff.mp this
    exact ((perm_swap_prefix _ _ _).trans ((perm_swap_prefix _ _ _).append_left _)).symm.nodup_iff.mp h4
  -- the bottom-rest arrangements
  have hbot₀ : (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ (ρ ++ r.inputs (ℓ i.castSucc)))).Nodup := by
    have h := List.perm_append_comm (l₁ := r.inputs (ℓ i.castSucc)) (l₂ := r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ))
    simp only [List.append_assoc] at h
    exact h.nodup_iff.mp hAr₀
  have hbot₁ : (r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ (ρ ++ r.inputs (ℓ i.castSucc)))).Nodup := by
    have h := List.perm_append_comm (l₁ := r.inputs (ℓ i.castSucc)) (l₂ := r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))
    simp only [List.append_assoc] at h
    exact h.nodup_iff.mp hMbc
  have hbot₂ : (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ (ρ ++ r.outputs (ℓ i.castSucc)))).Nodup := by
    have h := List.perm_append_comm (l₁ := r.outputs (ℓ i.castSucc)) (l₂ := r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ))
    simp only [List.append_assoc] at h
    exact h.nodup_iff.mp hMa
  have hbot₃ : (r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ (ρ ++ r.outputs (ℓ i.castSucc)))).Nodup := by
    have h := List.perm_append_comm (l₁ := r.outputs (ℓ i.castSucc)) (l₂ := r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ))
    simp only [List.append_assoc] at h
    exact h.nodup_iff.mp hAr₁
  have hmid : (r.inputs (ℓ i.castSucc) ++ (r.inputs (ℓ j.succ) ++ (r.inputs (ℓ i.succ) ++ ρ))).Nodup :=
    ((perm_swap_prefix _ _ _).append_left _).nodup_iff.mp hAr₀
  -- the canonical prefix and tail as 1-cells
  generalize hPdef : W₁.prefix_ ≫ (arrWordCell I.obj _ _ ≫ eqToHom (congrArg (tensorStrands I.obj) hw₂)) = P at hP
  generalize hTdef : (arrWordCell I.obj _ w₃ ≫ eqToHom (congrArg (tensorStrands I.obj) hw₃)) ≫ T₀ = T at hT
  -- the spelled pieces
  have hLb₁ := isBraidWord_blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ
  have hLb₂ := isBraidWord_blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.outputs (ℓ i.succ)) ρ
  have hLv₁ := isBraidWord_blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ
  have hLv₂ := isBraidWord_blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.inputs (ℓ i.succ)) ρ
  have hDb₁ := isSpelledBy_deepBlock I (ℓ i.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ j.succ) ++ ρ) hAr₀ hMb₁
  have hDb₂ := isSpelledBy_deepBlock I (ℓ i.succ) (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ) ++ ρ) hMac₂ hAr₁
  have hDc₁ := isSpelledBy_deepBlock₂ I (ℓ j.succ) (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) ρ hMab hAr₁
  have hDc₂ := isSpelledBy_deepBlock₂ I (ℓ j.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) ρ hAr₀ hMc
  have hPa₁ := isSpelledBy_placed I (ℓ i.castSucc) (r.outputs (ℓ i.succ) ++ (r.outputs (ℓ j.succ) ++ ρ)) hMbc hAr₁
  have hPa₂ := isSpelledBy_placed I (ℓ i.castSucc) (r.inputs (ℓ i.succ) ++ (r.inputs (ℓ j.succ) ++ ρ)) hAr₀ hMa
  -- W₁: window (a,b | in c ++ ρ)
  have hS₁ : IsSpelledBy I ([ℓ j.succ] ++ (orderList ℓ).drop (i.val + 3))
      (deepBlock₂ I (ℓ j.succ) (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) ρ ≫ T) := hDc₁.comp hT
  have e₁₁ : sp.eval = P ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) (r.inputs (ℓ j.succ) ++ ρ) ≫
      (deepBlock₂ I (ℓ j.succ) (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) ρ ≫ T) := by
    refine IsSpelledBy.eq sp.isSpelledBy ?_
    rw [orderList_eq_take_triple_drop ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hP.comp ((windowFirst_isSpelledBy I _ _ _ hAr₀ hMab dab).comp hS₁)
  have e₁₂ : sp₁.eval = P ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) (r.inputs (ℓ j.succ) ++ ρ) ≫
      (deepBlock₂ I (ℓ j.succ) (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) ρ ≫ T) := by
    refine IsSpelledBy.eq sp₁.isSpelledBy ?_
    rw [orderList_swap_i ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hP.comp ((windowSecond_isSpelledBy I _ _ _ hAr₀ hMab dba).comp hS₁)
  have hW₁ := swapCellSp_eq_of_layout W₁ rfl rfl hP (by rw [drop_two_orderList ℓ hij]; exact hS₁) dab dba e₁₁ e₁₂
  -- W₂: window (a,c | out b ++ ρ) after the b-block under in a
  have hP₂ : IsSpelledBy I ((orderList ℓ).take i.val ++ [ℓ i.succ])
      (P ≫ (deepBlock I (ℓ i.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ j.succ) ++ ρ) ≫
        blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ)) := by
    have := (hP.comp hDb₁).comp_word hLb₁ hMb₂
    simpa only [Bicategory.Strict.assoc] using this
  have hS₂ : IsSpelledBy I ((orderList ℓ).drop (i.val + 3))
      (blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.outputs (ℓ i.succ)) ρ ≫ T) :=
    IsSpelledBy.word_comp hLb₂ hMac₁ hT
  have e₂₁ : sp₁.eval = (P ≫ (deepBlock I (ℓ i.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ j.succ) ++ ρ) ≫
      blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ)) ≫
      windowFirst I (ℓ i.castSucc) (ℓ j.succ) (r.outputs (ℓ i.succ) ++ ρ) ≫
      (blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.outputs (ℓ i.succ)) ρ ≫ T) := by
    refine IsSpelledBy.eq sp₁.isSpelledBy ?_
    rw [orderList_swap_i ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hP₂.comp ((windowFirst_isSpelledBy I _ _ _ hMb₂ hMac₁ dac).comp hS₂)
  have e₂₂ : sp₂.eval = (P ≫ (deepBlock I (ℓ i.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ j.succ) ++ ρ) ≫
      blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.outputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ)) ≫
      windowSecond I (ℓ i.castSucc) (ℓ j.succ) (r.outputs (ℓ i.succ) ++ ρ) ≫
      (blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.outputs (ℓ i.succ)) ρ ≫ T) := by
    refine IsSpelledBy.eq sp₂.isSpelledBy ?_
    rw [orderList_swap_ij ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      hP₂.comp ((windowSecond_isSpelledBy I _ _ _ hMb₂ hMac₁ dca).comp hS₂)
  have hW₂ := swapCellSp_eq_of_layout W₂ hc2 hd2 (by rw [hW₂take]; exact hP₂) (by rw [hW₂drop]; exact hS₂) dac dca e₂₁ e₂₂
  -- W₃: window (b,c | ρ ++ in a), the a-strands moved to the bottom and back, then the a-box
  have hP₃ : IsSpelledBy I ((orderList ℓ).take i.val) (P ≫ moveToBottom I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ) :=
    hP.comp_word (isBraidWord_moveToBottom I.obj _ _ _ _) hbot₀
  have hS₃ : IsSpelledBy I ([(ℓ i.castSucc)] ++ (orderList ℓ).drop (i.val + 3)) ((moveToTop I.obj (r.outputs (ℓ i.succ)) (r.outputs (ℓ j.succ)) ρ (r.inputs (ℓ i.castSucc)) ≫ placed I (ℓ i.castSucc) ((r.outputs (ℓ i.succ)) ++ ((r.outputs (ℓ j.succ)) ++ ρ))) ≫ T) := by
    have := IsSpelledBy.word_comp (isBraidWord_moveToTop I.obj _ _ _ _) hbot₁ (hPa₁.comp hT)
    simpa only [Bicategory.Strict.assoc] using this
  have e₃₁ : sp₂.eval = (P ≫ moveToBottom I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ) ≫ windowFirst I (ℓ i.succ) (ℓ j.succ) (ρ ++ (r.inputs (ℓ i.castSucc))) ≫ ((moveToTop I.obj (r.outputs (ℓ i.succ)) (r.outputs (ℓ j.succ)) ρ (r.inputs (ℓ i.castSucc)) ≫ placed I (ℓ i.castSucc) ((r.outputs (ℓ i.succ)) ++ ((r.outputs (ℓ j.succ)) ++ ρ))) ≫ T) := by
    refine IsSpelledBy.eq sp₂.isSpelledBy ?_
    rw [orderList_swap_ij ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₃.comp ((windowFirst_isSpelledBy I _ _ _ hbot₀ hbot₁ dbc).comp hS₃)
  have e₃₂ : sp₃.eval = (P ≫ moveToBottom I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ) ≫ windowSecond I (ℓ i.succ) (ℓ j.succ) (ρ ++ (r.inputs (ℓ i.castSucc))) ≫ ((moveToTop I.obj (r.outputs (ℓ i.succ)) (r.outputs (ℓ j.succ)) ρ (r.inputs (ℓ i.castSucc)) ≫ placed I (ℓ i.castSucc) ((r.outputs (ℓ i.succ)) ++ ((r.outputs (ℓ j.succ)) ++ ρ))) ≫ T) := by
    refine IsSpelledBy.eq sp₃.isSpelledBy ?_
    rw [orderList_swap_iji ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₃.comp ((windowSecond_isSpelledBy I _ _ _ hbot₀ hbot₁ dcb).comp hS₃)
  have hW₃ := swapCellSp_eq_of_layout W₃ hc3 hd3 (by rw [hW₃take]; exact hP₃) (by rw [hW₃drop]; exact hS₃) dbc dcb e₃₁ e₃₂
  -- V₁: the a-box, then window (b,c | ρ ++ out a) with the out-a-strands moved to the bottom and back
  have hP₄ : IsSpelledBy I ((orderList ℓ).take i.val ++ [(ℓ i.castSucc)]) (P ≫ (placed I (ℓ i.castSucc) ((r.inputs (ℓ i.succ)) ++ ((r.inputs (ℓ j.succ)) ++ ρ)) ≫ moveToBottom I.obj (r.outputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ)) :=
    hP.comp (hPa₂.comp_word (isBraidWord_moveToBottom I.obj _ _ _ _) hbot₂)
  have hS₄ : IsSpelledBy I ((orderList ℓ).drop (i.val + 3)) (moveToTop I.obj (r.outputs (ℓ i.succ)) (r.outputs (ℓ j.succ)) ρ (r.outputs (ℓ i.castSucc)) ≫ T) :=
    IsSpelledBy.word_comp (isBraidWord_moveToTop I.obj _ _ _ _) hbot₃ hT
  have e₄₁ : sp.eval = (P ≫ (placed I (ℓ i.castSucc) ((r.inputs (ℓ i.succ)) ++ ((r.inputs (ℓ j.succ)) ++ ρ)) ≫ moveToBottom I.obj (r.outputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ)) ≫ windowFirst I (ℓ i.succ) (ℓ j.succ) (ρ ++ (r.outputs (ℓ i.castSucc))) ≫ (moveToTop I.obj (r.outputs (ℓ i.succ)) (r.outputs (ℓ j.succ)) ρ (r.outputs (ℓ i.castSucc)) ≫ T) := by
    refine IsSpelledBy.eq sp.isSpelledBy ?_
    rw [orderList_eq_take_triple_drop ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₄.comp ((windowFirst_isSpelledBy I _ _ _ hbot₂ hbot₃ dbc).comp hS₄)
  have e₄₂ : sq₁.eval = (P ≫ (placed I (ℓ i.castSucc) ((r.inputs (ℓ i.succ)) ++ ((r.inputs (ℓ j.succ)) ++ ρ)) ≫ moveToBottom I.obj (r.outputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ)) ≫ windowSecond I (ℓ i.succ) (ℓ j.succ) (ρ ++ (r.outputs (ℓ i.castSucc))) ≫ (moveToTop I.obj (r.outputs (ℓ i.succ)) (r.outputs (ℓ j.succ)) ρ (r.outputs (ℓ i.castSucc)) ≫ T) := by
    refine IsSpelledBy.eq sq₁.isSpelledBy ?_
    rw [orderList_swap_j ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₄.comp ((windowSecond_isSpelledBy I _ _ _ hbot₂ hbot₃ dcb).comp hS₄)
  have hV₁ := swapCellSp_eq_of_layout V₁ hc4 rfl (by rw [hV₁take]; exact hP₄) (by rw [hV₁drop]; exact hS₄) dbc dcb e₄₁ e₄₂
  -- V₂: window (a,c | in b ++ ρ) after the letter (b,c), then the letter (c,b) under out a and the b-box under out a
  have hP₅ : IsSpelledBy I ((orderList ℓ).take i.val) (P ≫ blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ) := hP.comp_word hLv₁ hmid
  have hS₅ : IsSpelledBy I ([(ℓ i.succ)] ++ (orderList ℓ).drop (i.val + 3)) ((blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.inputs (ℓ i.succ)) ρ ≫ deepBlock I (ℓ i.succ) (r.outputs (ℓ i.castSucc)) ((r.outputs (ℓ j.succ)) ++ ρ)) ≫ T) := by
    have := IsSpelledBy.word_comp hLv₂ hMac₂' (hDb₂.comp hT)
    simpa only [Bicategory.Strict.assoc] using this
  have e₅₁ : sq₁.eval = (P ≫ blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ) ≫ windowFirst I (ℓ i.castSucc) (ℓ j.succ) ((r.inputs (ℓ i.succ)) ++ ρ) ≫ ((blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.inputs (ℓ i.succ)) ρ ≫ deepBlock I (ℓ i.succ) (r.outputs (ℓ i.castSucc)) ((r.outputs (ℓ j.succ)) ++ ρ)) ≫ T) := by
    refine IsSpelledBy.eq sq₁.isSpelledBy ?_
    rw [orderList_swap_j ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₅.comp ((windowFirst_isSpelledBy I _ _ _ hmid hMac₂' dac).comp hS₅)
  have e₅₂ : sq₂.eval = (P ≫ blockLetter I.obj (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) (r.inputs (ℓ j.succ)) ρ) ≫ windowSecond I (ℓ i.castSucc) (ℓ j.succ) ((r.inputs (ℓ i.succ)) ++ ρ) ≫ ((blockLetter I.obj (r.outputs (ℓ i.castSucc)) (r.outputs (ℓ j.succ)) (r.inputs (ℓ i.succ)) ρ ≫ deepBlock I (ℓ i.succ) (r.outputs (ℓ i.castSucc)) ((r.outputs (ℓ j.succ)) ++ ρ)) ≫ T) := by
    refine IsSpelledBy.eq sq₂.isSpelledBy ?_
    rw [orderList_swap_ji ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₅.comp ((windowSecond_isSpelledBy I _ _ _ hmid hMac₂' dca).comp hS₅)
  have hV₂ := swapCellSp_eq_of_layout V₂ hc5 hd5 (by rw [hV₂take]; exact hP₅) (by rw [hV₂drop]; exact hS₅) dac dca e₅₁ e₅₂
  -- V₃: the c-box under in a, in b, then window (a,b | out c ++ ρ)
  have hP₆ : IsSpelledBy I ((orderList ℓ).take i.val ++ [(ℓ j.succ)]) (P ≫ deepBlock₂ I (ℓ j.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) ρ) := hP.comp hDc₂
  have e₆₁ : sq₂.eval = (P ≫ deepBlock₂ I (ℓ j.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) ρ) ≫ windowFirst I (ℓ i.castSucc) (ℓ i.succ) ((r.outputs (ℓ j.succ)) ++ ρ) ≫ T := by
    refine IsSpelledBy.eq sq₂.isSpelledBy ?_
    rw [orderList_swap_ji ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₆.comp ((windowFirst_isSpelledBy I _ _ _ hMc hAr₁ dab).comp hT)
  have e₆₂ : sq₃.eval = (P ≫ deepBlock₂ I (ℓ j.succ) (r.inputs (ℓ i.castSucc)) (r.inputs (ℓ i.succ)) ρ) ≫ windowSecond I (ℓ i.castSucc) (ℓ i.succ) ((r.outputs (ℓ j.succ)) ++ ρ) ≫ T := by
    refine IsSpelledBy.eq sq₃.isSpelledBy ?_
    rw [orderList_swap_jij ℓ hij]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hP₆.comp ((windowSecond_isSpelledBy I _ _ _ hMc hAr₁ dba).comp hT)
  have hV₃ := swapCellSp_eq_of_layout V₃ hc6 hd6 (by rw [hV₃take]; exact hP₆) (by rw [hV₃drop]; exact hT) dab dba e₆₁ e₆₂
  -- the six swap cells as cast-conjugates of the six Gray cells under P and T
  have k₁ : CastConj (P ◁ ((eqToHom (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) ◁ (hexCellW₁ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ ▷ eqToHom (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ))) ▷ T)) (swapCellSp W₁) :=
    (CastConj.congr_eqToHom (CastConj.refl _) hW₁).trans
      (((castConj_whiskerRight_comp _ _ T).whiskerLeft P).trans
        (((castConj_hexCellW₁ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ).whiskerRight T).whiskerLeft P))
  have k₂ : CastConj (P ◁ ((eqToHom (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) ◁ (hexCellW₂ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ ▷ eqToHom (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ))) ▷ T)) (swapCellSp W₂) :=
    (CastConj.congr_eqToHom (CastConj.refl _) hW₂).trans
      ((castConj_whisker_outer P _ _ _ T).symm.trans (((castConj_hexCellW₂ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ).whiskerRight T).whiskerLeft P))
  have k₃ : CastConj (P ◁ ((eqToHom (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) ◁ (hexCellW₃ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ ▷ eqToHom (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ))) ▷ T)) (swapCellSp W₃) :=
    (CastConj.congr_eqToHom (CastConj.refl _) hW₃).trans
      ((castConj_whisker_outer P _ _ _ T).symm.trans (((castConj_hexCellW₃ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ).whiskerRight T).whiskerLeft P))
  have k₄ : CastConj (P ◁ ((eqToHom (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) ◁ (hexCellV₁ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ ▷ eqToHom (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ))) ▷ T)) (swapCellSp V₁) :=
    (CastConj.congr_eqToHom (CastConj.refl _) hV₁).trans
      ((castConj_whisker_outer P _ _ _ T).symm.trans (((castConj_hexCellV₁ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ).whiskerRight T).whiskerLeft P))
  have k₅ : CastConj (P ◁ ((eqToHom (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) ◁ (hexCellV₂ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ ▷ eqToHom (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ))) ▷ T)) (swapCellSp V₂) :=
    (CastConj.congr_eqToHom (CastConj.refl _) hV₂).trans
      ((castConj_whisker_outer P _ _ _ T).symm.trans (((castConj_hexCellV₂ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ).whiskerRight T).whiskerLeft P))
  have k₆ : CastConj (P ◁ ((eqToHom (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) ◁ (hexCellV₃ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ ▷ eqToHom (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ))) ▷ T)) (swapCellSp V₃) :=
    (CastConj.congr_eqToHom (CastConj.refl _) hV₃).trans
      ((castConj_comp_whiskerLeft P _ _).trans
        (((castConj_whisker_assoc _ _ T).symm.whiskerLeft P).trans
          (((castConj_hexCellV₃ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ).whiskerRight T).whiskerLeft P)))
  exact hexagon_assembly P T (hexP I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) (hexQ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ)
    (hexCellW₁ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) _ (hexCellW₂ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) _ (hexCellW₃ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ)
    (hexCellV₁ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) _ (hexCellV₂ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ) _ (hexCellV₃ I (ℓ i.castSucc) (ℓ i.succ) (ℓ j.succ) ρ)
    (hexagon_core_flat (I.cell (ℓ i.castSucc)) (I.cell (ℓ i.succ)) (placed I (ℓ j.succ) ρ))
    (swapCellSp W₁) (swapCellSp W₂) (swapCellSp W₃) (swapCellSp V₁) (swapCellSp V₂) (swapCellSp V₃) h k₁ k₂ k₃ k₄ k₅ k₆

end Cattrace.MonoidalBicategory.NecklaceSigma
