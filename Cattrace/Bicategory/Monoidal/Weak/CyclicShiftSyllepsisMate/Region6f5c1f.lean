import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1b
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1c
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1d
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1e
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1x
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1W

/-!
# Region 6f₅c₁f: the tail of `cyclicShiftBHead₁` as `blockReorderSrc` of its cores

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; DESIGN57.md §7.6.P0 M-(B), P0_M_B_REGIONS.md B1.1;
`REMAINING_20261202.md`, block B1). The tail `Step₆ ≪≫ … ≪≫ Step₁₀` of `cyclicShiftBHead₁` (Region6f5a0H1) is the generic chain `blockReorderSrc`
(Region6f₅c₁x) of the cores of Region6f₅c₁a: `bhTail_eq_src` — the split theorems `bhStep₆_eq_core … bhStep₁₀_eq_core` (Region6f₅c₁b–e) and ONE coherence
proof with the nine cores as atoms. The adapters `cyclicShiftBC…A` re-bracket a core's end word to the grouping the generic lemma names (coherence isos
only); `cyclicShiftBCSuf₆`, `cyclicShiftBCFive₁/₂`, `cyclicShiftBCPre₉`, `cyclicShiftBCFar₀` name the groups. Region6f₅c₁g applies the reorder and B1.1.
Mirror (BB): the letterwise mirror with the mirror cores.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The letters after the Yang–Baxter window of Step 6: `R'×S' | R'×S` with their frames. -/
abbrev cyclicShiftBCSuf₆ (R R' S S' : B) : R' ⊗ ((S' ⊗ S) ⊗ R) ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assocInv R' (S' ⊗ S) R ≫ (assocInv R' S' S ⊗ₘ 𝟙 R) ≫ ((braid R' S' ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 R) ≫ cyclicShiftBHTail R R' S S'

/-- The first three of the five letters `R×S' · R×S` under `R' ⊗ −` (untouched by Step 7). -/
abbrev cyclicShiftBCFive₁ (R R' S S' : B) : R' ⊗ (R ⊗ (S' ⊗ S)) ⟶ R' ⊗ (S' ⊗ (R ⊗ S)) :=
  (𝟙 R' ⊗ₘ assocInv R S' S) ≫ (𝟙 R' ⊗ₘ (braid R S' ⊗ₘ 𝟙 S)) ≫ (𝟙 R' ⊗ₘ assoc S' R S)

/-- The last two of the five letters: `R×S` and its frame (moved by Step 7). -/
abbrev cyclicShiftBCFive₂ (R R' S S' : B) : R' ⊗ (S' ⊗ (R ⊗ S)) ⟶ R' ⊗ ((S' ⊗ S) ⊗ R) :=
  (𝟙 R' ⊗ₘ (𝟙 S' ⊗ₘ braid R S)) ≫ (𝟙 R' ⊗ₘ assocInv S' S R)

/-- `Word₅`'s first six letters: `S×R' · S'×R'` and the frame `a•_{R,R',S'⊗S}` of the far move. -/
abbrev cyclicShiftBCPre₉ (R R' S S' : B) : (R ⊗ S') ⊗ (S ⊗ R') ⟶ (R ⊗ R') ⊗ (S' ⊗ S) :=
  cyclicShiftBHPre₄' R R' S S' ≫ assocInv R R' (S' ⊗ S)

/-- The source of the far move `F@2`: `S'×S · R×R'`. -/
abbrev cyclicShiftBCFar₀ (R R' S S' : B) : (R ⊗ R') ⊗ (S' ⊗ S) ⟶ (R' ⊗ R) ⊗ (S ⊗ S') :=
  (𝟙 (R ⊗ R') ⊗ₘ braid S' S) ≫ (braid R R' ⊗ₘ 𝟙 (S ⊗ S'))

/-- `cyclicShiftBCSix` with its target grouped as `a ≫ a ≫ (the Yang–Baxter source) ≫ (the rest)`. -/
def cyclicShiftBCSixA (R R' S S' : B) :
    cyclicShiftBCTail₅ R R' S S' ≅
      assoc (R' ⊗ R) S S' ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S' ≫ cyclicShiftBCSuf₆ R R' S S' :=
  cyclicShiftBCSix R R' S S' ≪⊗≫ Iso.refl _

/-- The Yang–Baxter cell of Step 6 with its target grouped as `S×S'`, three letters, two letters. -/
def cyclicShiftBCYbA (R R' S S' : B) :
    cyclicShiftBWin₁₁Yb R R' S S' ≅
      (𝟙 R' ⊗ₘ (𝟙 R ⊗ₘ braid S S')) ≫ cyclicShiftBCFive₁ R R' S S' ≫ cyclicShiftBCFive₂ R R' S S' :=
  tensorLeftIso₆₆ R' (breenFramedIsoMirror R S S') ≪⊗≫ Iso.refl _

/-- `cyclicShiftBCSeven` with its source grouped. -/
def cyclicShiftBCSevenA (R R' S S' : B) :
    cyclicShiftBCFive₂ R R' S S' ≫ cyclicShiftBCSuf₆ R R' S S' ≅ cyclicShiftBCSeven₁ R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftBCSeven R R' S S'

/-- `cyclicShiftBCNine` with its target grouped as prefix, the two letters of the far move, `a•_{R'⊗R,S,S'}`. -/
def cyclicShiftBCNineA (R R' S S' : B) :
    cyclicShiftBCLeft₈ R R' S S' ≫ cyclicShiftBCMid R R' S S' ≅
      cyclicShiftBCPre₉ R R' S S' ≫ cyclicShiftBCFar₀ R R' S S' ≫ assocInv (R' ⊗ R) S S' :=
  cyclicShiftBCNine R R' S S' ≪⊗≫ Iso.refl _

/-- `cyclicShiftBCTen` with its source grouped. -/
def cyclicShiftBCTenA (R R' S S' : B) :
    cyclicShiftBCPre₉ R R' S S' ≫ (braid R R' ⊗ₘ 𝟙 (S' ⊗ S)) ≫ assoc R' R (S' ⊗ S) ≫ cyclicShiftBCFive₁ R R' S S' ≫ cyclicShiftBCSeven₁ R R' S S' ≅
      cyclicShiftOpenWord₅ R R' S S' :=
  Iso.refl _ ≪⊗≫ cyclicShiftBCTen R R' S S'

/-- A window cell `S'×S · a · (R×S · R×S' · S×S') ≅ a · (R×S' · R×S)` with its target grouped. -/
def cyclicShiftBCWinA (R R' S S' : B)
    (W : (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S' ≅ assoc R' R (S' ⊗ S) ≫ cyclicShiftBWin₁₁Five R R' S S') :
    (𝟙 (R' ⊗ R) ⊗ₘ braid S' S) ≫ assoc R' R (S ⊗ S') ≫ cyclicShiftBWin₁₁Yb R R' S S' ≅
      assoc R' R (S' ⊗ S) ≫ cyclicShiftBCFive₁ R R' S S' ≫ cyclicShiftBCFive₂ R R' S S' :=
  W ≪⊗≫ Iso.refl _

/-- The tail of `cyclicShiftBHead₁` = the cores in the order of Steps 6–10 (`blockReorderSrc`). -/
theorem bhTail_eq_src (R R' S S' : B) :
    cyclicShiftBHStep₆ R R' S S' ≪≫ cyclicShiftBHStep₇ R R' S S' ≪≫ cyclicShiftBHStep₈ R R' S S' ≪≫ cyclicShiftBHStep₉ R R' S S' ≪≫
        cyclicShiftBHStep₁₀ R R' S S' =
      Iso.refl _ ≪⊗≫
        blockReorderSrc (cyclicShiftBCSixA R R' S S') (cyclicShiftBCYbA R R' S S') (cyclicShiftBCSevenA R R' S S') (cyclicShiftBCEight R R' S S')
          (cyclicShiftBCNineA R R' S S') (assocCounit (R' ⊗ R) S S') (braidInterchange R S' R' S).symm (cyclicShiftBCKill R R' S S')
          (cyclicShiftBCTenA R R' S S') ≪⊗≫
        Iso.refl _ := by
  rw [bhStep₆_eq_core, bhStep₇_eq_core, bhStep₈_eq_core, bhStep₉_eq_core, bhStep₁₀_eq_core]
  ext
  simp only [blockReorderSrc, cyclicShiftBCSixA, cyclicShiftBCYbA, cyclicShiftBCSevenA, cyclicShiftBCNineA, cyclicShiftBCTenA,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end BraidedMonoidalBicategory
end Cattrace
