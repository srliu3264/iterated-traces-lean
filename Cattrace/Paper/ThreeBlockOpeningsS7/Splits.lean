import Cattrace.Paper.ThreeBlockOpeningsS7.SplitTools

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.Splits`: the LEFT-side (C)-splits of the (O) S7 sorting (G2 lead hand a698)

For the proof of `Cattrace.ShadowDatum.shadowThreeBlockOpeningsAgree_S7` (`threeblock_s7/PLAN.md` §3; atoms in G3's numbering
`lean/.sandbox/G3/threeblock/S7_ATOMS.md`). The composite-argument letters of the LEFT word are split by (C) into letters whose
arguments are single generators or `g ⊗ₘ 𝟙 Z` / `𝟙 Z ⊗ₘ g`, the factors at constraint 1-cells erased as casts; output form PLAN.md §3
(bare level, nested single-factor left whiskers, one right whisker `𝟙 X' ⊗ₘ (tail)`, `.inv` words in reverse factor order).

* `s7_split_L1`: `L1 = (dR.k3 dP (M ≫ dS.T ≫ N)).hom`, whose letter is `Σ_{C'_P, (M ⊙ T_S ⊙ N) ⊗ U_{R'}}⁻¹` (`k3_castWord₁`), is the four-letter word
  `a b c d = Σ_{C'_P, N ⊗ U}⁻¹ · Σ_{C'_P, (U_S ⊗ E'_S) ⊗ U}⁻¹ · Σ_{C'_P, (C'_S ⊗ U_S) ⊗ U}⁻¹ · Σ_{C'_P, M ⊗ U}⁻¹` (the three factors `L^•_S ⊗ U`,
  `a_{S,S',S} ⊗ U`, `R_S ⊗ U` of `T_S ⊗ U` are casts). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Left
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The box `(M ⊙ T_S ⊙ N) ⊗ U_{R'}` of `L1` as its right-nested factor word (seven factors; `comp_tensorHom_id`). -/
theorem s7_L1_box_eq :
    (M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual =
      (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCell, comp_tensorHom_id, Category.assoc]

/-- **L1 split.** `Σ_{C'_P, (M ⊙ T_S ⊙ N) ⊗ U_{R'}}⁻¹` is the four-letter word `a · b · c · d` (PLAN.md §2, §3): `C'_P` passes `N ⊗ U`,
`(U_S ⊗ E'_S) ⊗ U`, `(C'_S ⊗ U_S) ⊗ U`, `M ⊗ U` in this order (the `.inv` word lists the factors backwards), the letters at
`L^•_S ⊗ U`, `a_{S,S',S} ⊗ U`, `R_S ⊗ U` erased as casts. Frames: nested left whiskers `U_I ⊗ (factor)`, right whisker `U_{P⊗P'} ⊗ (tail)`. -/
theorem s7_split_L1 :
    CastWord₄ (interchanger dP.coev ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).inv
      ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((𝟙 (unitObj B) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁
        ((𝟙 (unitObj B) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ ((𝟙 (unitObj B) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((𝟙 (unitObj B) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁ ((𝟙 (unitObj B) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ◁
        (interchanger dP.coev (N ⊗ₘ 𝟙 dR.dual)).inv))))))
      ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((𝟙 (unitObj B) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁
        ((𝟙 (unitObj B) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ ((𝟙 (unitObj B) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))))))))
      ((𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ ((𝟙 (unitObj B) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).inv ▷
          (𝟙 (P ⊗ dP.dual) ⊗ₘ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫
            (N ⊗ₘ 𝟙 dR.dual))))))
      ((interchanger dP.coev (M ⊗ₘ 𝟙 dR.dual)).inv ▷
        (𝟙 (P ⊗ dP.dual) ⊗ₘ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)))) := by
  -- the factors
  have hk₂ : IsCastHom (lunitInv S ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.lunitInv S) (IsCastHom.id _)
  have hk₄ : IsCastHom (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.assoc S dS.dual S) (IsCastHom.id _)
  have hk₆ : IsCastHom (runit S ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.runit S) (IsCastHom.id _)
  -- the innermost split `k₆ ≫ k₇`: the letter at `k₆` is a cast
  have W₆ : CastWord₁ (interchanger dP.coev ((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).inv
      ((𝟙 (unitObj B) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ◁ (interchanger dP.coev (N ⊗ₘ 𝟙 dR.dual)).inv) :=
    (s7_splitR_inv dP.coev _ _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₆).inv.whiskerRight _)
  -- `k₅ ≫ (k₆ ≫ k₇)`: two letters
  have W₅ := (s7_splitR_inv dP.coev ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))).congr_left
    (W₆.whiskerLeft _)
  -- `k₄ ≫ …`: the letter at `k₄` is a cast
  have W₄ := ((s7_splitR_inv dP.coev (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₄).inv.whiskerRight _)).trans_castWord₂ (W₅.whiskerLeft _)
  -- `k₃ ≫ …`: three letters
  have W₃ := (s7_splitR_inv dP.coev ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) _).congr_left_castWord₂ (W₄.whiskerLeft _)
  -- `k₂ ≫ …`: the letter at `k₂` is a cast
  have W₂ := ((s7_splitR_inv dP.coev (lunitInv S ⊗ₘ 𝟙 dR.dual) _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₂).inv.whiskerRight _)).trans_castWord₃ (W₃.whiskerLeft _)
  -- `k₁ ≫ …`: four letters
  have W₁ := (s7_splitR_inv dP.coev (M ⊗ₘ 𝟙 dR.dual) _).congr_left_castWord₃ (W₂.whiskerLeft _)
  exact (s7_interchanger_congr_snd_inv dP.coev (s7_L1_box_eq dR dS M N)).trans_castWord₄ W₁

/-- The closing word `blockClose_S P ⊗ U_{R'}` of `L11` as its factor word (`comp_tensorHom_id`). -/
theorem s7_L11_close_eq :
    dS.blockClose P ⊗ₘ 𝟙 dR.dual =
      (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) := by
  simp only [ShadowDatum.blockClose, comp_tensorHom_id]

/-- **L11 split.** `L11 = (blockInterchange (Q ⊗ U_{P'}) (blockClose_S P ⊗ U_{R'})).hom`, whose letter is `Σ_{Q ⊗ U_{P'}, blockClose_S P ⊗ U_{R'}}⁻¹`
(`blockInterchange_castWord₁`), is the ONE letter `l = Σ_{Q ⊗ U_{P'}, (U_P ⊗ E'_S) ⊗ U_{R'}}⁻¹` (the factors `a_{P,S',S} ⊗ U`, `R_P ⊗ U` are casts). -/
theorem s7_split_L11 :
    CastWord₁ (interchanger (Q ⊗ₘ 𝟙 dP.dual) (dS.blockClose P ⊗ₘ 𝟙 dR.dual)).inv
      ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷ (𝟙 (R ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)))) := by
  have hk₁ : IsCastHom (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.assoc P dS.dual S) (IsCastHom.id _)
  have hk₃ : IsCastHom (runit P ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.runit P) (IsCastHom.id _)
  have W₂ : CastWord₁ (interchanger (Q ⊗ₘ 𝟙 dP.dual) (((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv
      ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷ (𝟙 (R ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual))) :=
    (s7_splitR_inv _ _ _).castWord₁_of_isCast_left
      ((s7_isCastIso_interchanger_castHom_snd (Q ⊗ₘ 𝟙 dP.dual) hk₃).inv.whiskerLeft _)
  have W₁ : CastWord₁ (interchanger (Q ⊗ₘ 𝟙 dP.dual) ((assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
      (runit P ⊗ₘ 𝟙 dR.dual))).inv
      ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        (interchanger (Q ⊗ₘ 𝟙 dP.dual) (((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv) :=
    (s7_splitR_inv _ _ _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd (Q ⊗ₘ 𝟙 dP.dual) hk₁).inv.whiskerRight _)
  exact ((s7_interchanger_congr_snd_inv (Q ⊗ₘ 𝟙 dP.dual) (s7_L11_close_eq dR dS)).trans W₁).trans (W₂.whiskerLeft _)

/-- **L12 split.** `L12 = (unitBlockMerge (Q ⊗ U_{P'}) ((N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'}))).hom`, whose letter is
`Σ_{Q ⊗ U_{P'}, (N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})}⁻¹` (`unitBlockMerge_castWord₁`), is the two-letter word `m₂ · m₁` (the block
`(N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'}) = ((N ⊗ U_{S'}) ⊗ U_{R⊗R'}) ⊙ (U_{P⊗S'} ⊗ (M ⊗ U_{R'}))`, `tensorHom_eq_comp`; the `.inv` word passes the second
factor first): `m₂ = Σ_{Q ⊗ U_{P'}, U_{P⊗S'} ⊗ (M ⊗ U_{R'})}⁻¹`, `m₁ = Σ_{Q ⊗ U_{P'}, (N ⊗ U_{S'}) ⊗ U_{R⊗R'}}⁻¹`. -/
theorem s7_split_L12 :
    CastWord₂ (interchanger (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv
      ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁
        (interchanger (Q ⊗ₘ 𝟙 dP.dual) (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv)
      ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷
        (𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) :=
  (s7_interchanger_congr_snd_inv (Q ⊗ₘ 𝟙 dP.dual) (tensorHom_eq_comp (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))).trans_castWord₂
    (s7_splitR_inv _ _ _)

/-! ### The S-opened form of `L1` (PLAN.md §6.6, the central simplification)

After the P-slot letters `L7 … L10` (`h i j k`) are pulled through `Σ_{C'_P, −}` by GM1 (a229's `s7_nat_second_inv`), `L1 · L2` is
`Σ_{C'_P, K'}⁻¹` with `K'` the slot's TARGET word (the source of `L11`'s frame inside `dP.coev ⊗ₘ −`):
`K' = L^•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ U) ⊗ (M ⊗ U)) ⊙ a^• ⊙ (a_{P,S',S} ⊗ U) ⊙ ((U_P ⊗ E'_S) ⊗ U) ⊙ (R_P ⊗ U)`. Its (C-right) split has three
genuine letters — `b` at `(U_P ⊗ E'_S) ⊗ U`, the box pair `(N ⊗ U) ⊗ (M ⊗ U)`, the coevaluation pair `C'_S ⊗ C'_R` — the two pairs split further by
`tensorHom_eq_comp` into `d · a` and `e · c` (`s7_split_boxPair`, `s7_split_coevPair`, bare). -/

/-- **L1 in the S-opened form, stage 1.** `Σ_{C'_P, K'}⁻¹` is the three-letter word `b · [box pair] · [coev pair]`: `C'_P` passes
`(U_P ⊗ E'_S) ⊗ U`, then the box pair `(N ⊗ U) ⊗ (M ⊗ U)`, then the coevaluation pair `C'_S ⊗ C'_R` (the factors `L^•_I`, `a^•`, `a ⊗ U`, `R_P ⊗ U`
erased as casts). -/
theorem s7_split_L1' :
    CastWord₃ (interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit P ⊗ₘ 𝟙 dR.dual))).inv
      ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        ((𝟙 (unitObj B) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ ((𝟙 (unitObj B) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
        ((𝟙 (unitObj B) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual))))))))
      ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ ((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        ((interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv ▷
          (𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual))))))
      ((𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
        ((interchanger dP.coev (dS.coev ⊗ₘ dR.coev)).inv ▷
          (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
            (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))))) := by
  have hk₁ : IsCastHom (lunitInv (unitObj B)) := IsCastHom.lunitInv _
  have hk₄ : IsCastHom (assocInv (P ⊗ dS.dual) S dR.dual) := IsCastHom.assocInv _ _ _
  have hk₅ : IsCastHom (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.assoc P dS.dual S) (IsCastHom.id _)
  have hk₇ : IsCastHom (runit P ⊗ₘ 𝟙 dR.dual) := IsCastHom.tensorHom (IsCastHom.runit P) (IsCastHom.id _)
  -- `k₆ ≫ k₇`: the letter at `k₇` is a cast
  have W₆ : CastWord₁ (interchanger dP.coev (((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))).inv
      ((interchanger dP.coev ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷ (𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual))) :=
    (s7_splitR_inv dP.coev _ _).castWord₁_of_isCast_left
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₇).inv.whiskerLeft _)
  -- `k₅ ≫ …`: cast
  have W₅ := ((s7_splitR_inv dP.coev (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₅).inv.whiskerRight _)).trans (W₆.whiskerLeft _)
  -- `k₄ ≫ …`: cast
  have W₄ := ((s7_splitR_inv dP.coev (assocInv (P ⊗ dS.dual) S dR.dual) _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₄).inv.whiskerRight _)).trans (W₅.whiskerLeft _)
  -- `k₃ ≫ …`: the box pair
  have W₃ := (s7_splitR_inv dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) _).congr_left (W₄.whiskerLeft _)
  -- `k₂ ≫ …`: the coevaluation pair
  have W₂ := (s7_splitR_inv dP.coev (dS.coev ⊗ₘ dR.coev) _).congr_left_castWord₂ (W₃.whiskerLeft _)
  -- `k₁ ≫ …`: cast
  exact ((s7_splitR_inv dP.coev (lunitInv (unitObj B)) _).castWord₁_of_isCast_right
      ((s7_isCastIso_interchanger_castHom_snd dP.coev hk₁).inv.whiskerRight _)).trans_castWord₃ (W₂.whiskerLeft _)

/-- **The box pair.** `Σ_{C'_P, (N ⊗ U_{S'}) ⊗ (M ⊗ U_{R'})}⁻¹` is `d · a` (`tensorHom_eq_comp`; the `.inv` word passes the second factor first):
`d = Σ_{C'_P, U_{P⊗S'} ⊗ (M ⊗ U)}⁻¹`, `a = Σ_{C'_P, (N ⊗ U_{S'}) ⊗ U_{R⊗R'}}⁻¹`. -/
theorem s7_split_boxPair :
    CastWord₂ (interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv
      ((𝟙 (unitObj B) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁
        (interchanger dP.coev (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv)
      ((interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷
        (𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)))) :=
  (s7_interchanger_congr_snd_inv dP.coev (tensorHom_eq_comp (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))).trans_castWord₂
    (s7_splitR_inv _ _ _)

/-- **The coevaluation pair.** `Σ_{C'_P, C'_S ⊗ C'_R}⁻¹` is `e · c`: `e = Σ_{C'_P, U_{S⊗S'} ⊗ C'_R}⁻¹`, `c = Σ_{C'_P, C'_S ⊗ U_I}⁻¹`. -/
theorem s7_split_coevPair :
    CastWord₂ (interchanger dP.coev (dS.coev ⊗ₘ dR.coev)).inv
      ((𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 (unitObj B))) ◁ (interchanger dP.coev (𝟙 (S ⊗ dS.dual) ⊗ₘ dR.coev)).inv)
      ((interchanger dP.coev (dS.coev ⊗ₘ 𝟙 (unitObj B))).inv ▷ (𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ dR.coev))) :=
  (s7_interchanger_congr_snd_inv dP.coev (tensorHom_eq_comp dS.coev dR.coev)).trans_castWord₂ (s7_splitR_inv _ _ _)

end Left

end ShadowDatum

end Cattrace
