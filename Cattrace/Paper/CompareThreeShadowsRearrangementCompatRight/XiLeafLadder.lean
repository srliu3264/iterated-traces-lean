import Mathlib.CategoryTheory.Iso

/-!
# The right xi leaf: the abstract 12-rung ladder

`rcR_xi_leaf` by the direct route (`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §3, §7): two paths from `X` to `Y` in a category,
each alternating twelve passes `S_k` (resp. `T_k`) with cast segments `L_k` (resp. `R_k`), are equal once (i) every pass square
`S_k ≫ c'_k = c_k ≫ T_k` commutes for rung isos `c_k` (before the pass) and `c'_k` (after it), (ii) every rung identity
`L_k ≫ c_{k+1} = c'_k ≫ R_k` holds, with `c_1 = R₀` at the start (`L₀ = 𝟙`) and `L₁₂ = c'_12` at the end (`R₁₂ = 𝟙`). Pure category theory
(hom-level, in `B(I, I)` for the leaf); the one-rung step `rcRxl_step` and the twelve-rung glue `rcRxl_ladder12`. G3, right residue worker, 2026-10-31.
-/

universe v u

open CategoryTheory

namespace Cattrace

variable {D : Type u} [Category.{v} D]

/-- One rung: a pass square and a rung identity move the rung iso one rung to the right past a tail `T`. -/
theorem rcRxl_step {UA VA UA₂ UB VB UB₂ Y : D} {S : UA ⟶ VA} {Sp : UB ⟶ VB} {L : VA ⟶ UA₂} {R : VB ⟶ UB₂}
    {c : UA ⟶ UB} {c' : VA ⟶ VB} {c₂ : UA₂ ⟶ UB₂} (sq : S ≫ c' = c ≫ Sp) (rung : L ≫ c₂ = c' ≫ R) (T : UB₂ ⟶ Y) :
    S ≫ L ≫ c₂ ≫ T = c ≫ Sp ≫ R ≫ T := by
  rw [← Category.assoc L, rung, Category.assoc, ← Category.assoc S, sq]; simp only [Category.assoc]

/-- The twelve-rung ladder: `S₁ ≫ L₁ ≫ S₂ ≫ L₂ ≫ … ≫ S₁₂ ≫ L₁₂ = R₀ ≫ T₁ ≫ R₁ ≫ … ≫ T₁₂` given the twelve pass squares `sq_k`, the eleven rung
identities `r_k`, the start `c₁ = R₀` and the end `L₁₂ = c'₁₂`. -/
theorem rcRxl_ladder12
    {A₁ A₁' A₂ A₂' A₃ A₃' A₄ A₄' A₅ A₅' A₆ A₆' A₇ A₇' A₈ A₈' A₉ A₉' A₁₀ A₁₀' A₁₁ A₁₁' A₁₂ A₁₂' : D}
    {B₁ B₁' B₂ B₂' B₃ B₃' B₄ B₄' B₅ B₅' B₆ B₆' B₇ B₇' B₈ B₈' B₉ B₉' B₁₀ B₁₀' B₁₁ B₁₁' B₁₂ B₁₂' : D}
    {S₁ : A₁ ⟶ A₁'} {S₂ : A₂ ⟶ A₂'} {S₃ : A₃ ⟶ A₃'} {S₄ : A₄ ⟶ A₄'} {S₅ : A₅ ⟶ A₅'} {S₆ : A₆ ⟶ A₆'}
    {S₇ : A₇ ⟶ A₇'} {S₈ : A₈ ⟶ A₈'} {S₉ : A₉ ⟶ A₉'} {S₁₀ : A₁₀ ⟶ A₁₀'} {S₁₁ : A₁₁ ⟶ A₁₁'} {S₁₂ : A₁₂ ⟶ A₁₂'}
    {L₁ : A₁' ⟶ A₂} {L₂ : A₂' ⟶ A₃} {L₃ : A₃' ⟶ A₄} {L₄ : A₄' ⟶ A₅} {L₅ : A₅' ⟶ A₆} {L₆ : A₆' ⟶ A₇}
    {L₇ : A₇' ⟶ A₈} {L₈ : A₈' ⟶ A₉} {L₉ : A₉' ⟶ A₁₀} {L₁₀ : A₁₀' ⟶ A₁₁} {L₁₁ : A₁₁' ⟶ A₁₂} {L₁₂ : A₁₂' ⟶ B₁₂'}
    {T₁ : B₁ ⟶ B₁'} {T₂ : B₂ ⟶ B₂'} {T₃ : B₃ ⟶ B₃'} {T₄ : B₄ ⟶ B₄'} {T₅ : B₅ ⟶ B₅'} {T₆ : B₆ ⟶ B₆'}
    {T₇ : B₇ ⟶ B₇'} {T₈ : B₈ ⟶ B₈'} {T₉ : B₉ ⟶ B₉'} {T₁₀ : B₁₀ ⟶ B₁₀'} {T₁₁ : B₁₁ ⟶ B₁₁'} {T₁₂ : B₁₂ ⟶ B₁₂'}
    {R₀ : A₁ ⟶ B₁} {R₁ : B₁' ⟶ B₂} {R₂ : B₂' ⟶ B₃} {R₃ : B₃' ⟶ B₄} {R₄ : B₄' ⟶ B₅} {R₅ : B₅' ⟶ B₆} {R₆ : B₆' ⟶ B₇}
    {R₇ : B₇' ⟶ B₈} {R₈ : B₈' ⟶ B₉} {R₉ : B₉' ⟶ B₁₀} {R₁₀ : B₁₀' ⟶ B₁₁} {R₁₁ : B₁₁' ⟶ B₁₂}
    {c₁ : A₁ ⟶ B₁} {c₂ : A₂ ⟶ B₂} {c₃ : A₃ ⟶ B₃} {c₄ : A₄ ⟶ B₄} {c₅ : A₅ ⟶ B₅} {c₆ : A₆ ⟶ B₆}
    {c₇ : A₇ ⟶ B₇} {c₈ : A₈ ⟶ B₈} {c₉ : A₉ ⟶ B₉} {c₁₀ : A₁₀ ⟶ B₁₀} {c₁₁ : A₁₁ ⟶ B₁₁} {c₁₂ : A₁₂ ⟶ B₁₂}
    {c'₁ : A₁' ⟶ B₁'} {c'₂ : A₂' ⟶ B₂'} {c'₃ : A₃' ⟶ B₃'} {c'₄ : A₄' ⟶ B₄'} {c'₅ : A₅' ⟶ B₅'} {c'₆ : A₆' ⟶ B₆'}
    {c'₇ : A₇' ⟶ B₇'} {c'₈ : A₈' ⟶ B₈'} {c'₉ : A₉' ⟶ B₉'} {c'₁₀ : A₁₀' ⟶ B₁₀'} {c'₁₁ : A₁₁' ⟶ B₁₁'} {c'₁₂ : A₁₂' ⟶ B₁₂'}
    (h₀ : c₁ = R₀)
    (sq₁ : S₁ ≫ c'₁ = c₁ ≫ T₁) (sq₂ : S₂ ≫ c'₂ = c₂ ≫ T₂) (sq₃ : S₃ ≫ c'₃ = c₃ ≫ T₃) (sq₄ : S₄ ≫ c'₄ = c₄ ≫ T₄)
    (sq₅ : S₅ ≫ c'₅ = c₅ ≫ T₅) (sq₆ : S₆ ≫ c'₆ = c₆ ≫ T₆) (sq₇ : S₇ ≫ c'₇ = c₇ ≫ T₇) (sq₈ : S₈ ≫ c'₈ = c₈ ≫ T₈)
    (sq₉ : S₉ ≫ c'₉ = c₉ ≫ T₉) (sq₁₀ : S₁₀ ≫ c'₁₀ = c₁₀ ≫ T₁₀) (sq₁₁ : S₁₁ ≫ c'₁₁ = c₁₁ ≫ T₁₁) (sq₁₂ : S₁₂ ≫ c'₁₂ = c₁₂ ≫ T₁₂)
    (r₁ : L₁ ≫ c₂ = c'₁ ≫ R₁) (r₂ : L₂ ≫ c₃ = c'₂ ≫ R₂) (r₃ : L₃ ≫ c₄ = c'₃ ≫ R₃) (r₄ : L₄ ≫ c₅ = c'₄ ≫ R₄)
    (r₅ : L₅ ≫ c₆ = c'₅ ≫ R₅) (r₆ : L₆ ≫ c₇ = c'₆ ≫ R₆) (r₇ : L₇ ≫ c₈ = c'₇ ≫ R₇) (r₈ : L₈ ≫ c₉ = c'₈ ≫ R₈)
    (r₉ : L₉ ≫ c₁₀ = c'₉ ≫ R₉) (r₁₀ : L₁₀ ≫ c₁₁ = c'₁₀ ≫ R₁₀) (r₁₁ : L₁₁ ≫ c₁₂ = c'₁₁ ≫ R₁₁)
    (hend : L₁₂ = c'₁₂) :
    S₁ ≫ L₁ ≫ S₂ ≫ L₂ ≫ S₃ ≫ L₃ ≫ S₄ ≫ L₄ ≫ S₅ ≫ L₅ ≫ S₆ ≫ L₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      R₀ ≫ T₁ ≫ R₁ ≫ T₂ ≫ R₂ ≫ T₃ ≫ R₃ ≫ T₄ ≫ R₄ ≫ T₅ ≫ R₅ ≫ T₆ ≫ R₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
  subst h₀ hend
  -- peel the rungs from the right: at the last rung `S₁₂ ≫ c'₁₂ = c₁₂ ≫ T₁₂`
  have e12 : S₁₂ ≫ L₁₂ = c₁₂ ≫ T₁₂ := sq₁₂
  have e11 : S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ = c₁₁ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e12, ← Category.assoc L₁₁, r₁₁, Category.assoc, ← Category.assoc S₁₁, sq₁₁]; simp only [Category.assoc]
  have e10 : S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ = c₁₀ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e11, ← Category.assoc L₁₀, r₁₀, Category.assoc, ← Category.assoc S₁₀, sq₁₀]; simp only [Category.assoc]
  have e9 : S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ = c₉ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e10, ← Category.assoc L₉, r₉, Category.assoc, ← Category.assoc S₉, sq₉]; simp only [Category.assoc]
  have e8 : S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₈ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e9, ← Category.assoc L₈, r₈, Category.assoc, ← Category.assoc S₈, sq₈]; simp only [Category.assoc]
  have e7 : S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₇ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e8, ← Category.assoc L₇, r₇, Category.assoc, ← Category.assoc S₇, sq₇]; simp only [Category.assoc]
  have e6 : S₆ ≫ L₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₆ ≫ T₆ ≫ R₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e7, ← Category.assoc L₆, r₆, Category.assoc, ← Category.assoc S₆, sq₆]; simp only [Category.assoc]
  have e5 : S₅ ≫ L₅ ≫ S₆ ≫ L₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₅ ≫ T₅ ≫ R₅ ≫ T₆ ≫ R₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e6, ← Category.assoc L₅, r₅, Category.assoc, ← Category.assoc S₅, sq₅]; simp only [Category.assoc]
  have e4 : S₄ ≫ L₄ ≫ S₅ ≫ L₅ ≫ S₆ ≫ L₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₄ ≫ T₄ ≫ R₄ ≫ T₅ ≫ R₅ ≫ T₆ ≫ R₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e5, ← Category.assoc L₄, r₄, Category.assoc, ← Category.assoc S₄, sq₄]; simp only [Category.assoc]
  have e3 : S₃ ≫ L₃ ≫ S₄ ≫ L₄ ≫ S₅ ≫ L₅ ≫ S₆ ≫ L₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₃ ≫ T₃ ≫ R₃ ≫ T₄ ≫ R₄ ≫ T₅ ≫ R₅ ≫ T₆ ≫ R₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e4, ← Category.assoc L₃, r₃, Category.assoc, ← Category.assoc S₃, sq₃]; simp only [Category.assoc]
  have e2 : S₂ ≫ L₂ ≫ S₃ ≫ L₃ ≫ S₄ ≫ L₄ ≫ S₅ ≫ L₅ ≫ S₆ ≫ L₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ L₉ ≫ S₁₀ ≫ L₁₀ ≫ S₁₁ ≫ L₁₁ ≫ S₁₂ ≫ L₁₂ =
      c₂ ≫ T₂ ≫ R₂ ≫ T₃ ≫ R₃ ≫ T₄ ≫ R₄ ≫ T₅ ≫ R₅ ≫ T₆ ≫ R₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ R₉ ≫ T₁₀ ≫ R₁₀ ≫ T₁₁ ≫ R₁₁ ≫ T₁₂ := by
    rw [e3, ← Category.assoc L₂, r₂, Category.assoc, ← Category.assoc S₂, sq₂]; simp only [Category.assoc]
  rw [e2, ← Category.assoc L₁, r₁, Category.assoc, ← Category.assoc S₁, sq₁]; simp only [Category.assoc]

/-- The ladder in the shape of the right xi leaf: cast segments only after the passes 1 (`L₁`, `R₁`), 4 (`L₄`; the B side has none), 7 (`L₇`, `R₇`:
the end of the slot stages and the braid-block casts) and 8 (`L₈`, `R₈`: the pentagon stages' casts), the start `R₀` (Ξ_slot) and the end `L₁₂`
(Ξ_pent); the passes 2, 3, 4 and 5, 6, 7 and 9, 10, 11, 12 are consecutive, so the rung iso after one is the rung iso before the next. -/
theorem rcRxl_ladderXi
    {A₁ A₁' A₂ A₂' A₃' A₄' A₅ A₅' A₆' A₇' A₈ A₈' A₉ A₉' A₁₀' A₁₁' A₁₂' : D}
    {B₁ B₁' B₂ B₂' B₃' B₄' B₅' B₆' B₇' B₈ B₈' B₉ B₉' B₁₀' B₁₁' B₁₂' : D}
    {S₁ : A₁ ⟶ A₁'} {S₂ : A₂ ⟶ A₂'} {S₃ : A₂' ⟶ A₃'} {S₄ : A₃' ⟶ A₄'} {S₅ : A₅ ⟶ A₅'} {S₆ : A₅' ⟶ A₆'}
    {S₇ : A₆' ⟶ A₇'} {S₈ : A₈ ⟶ A₈'} {S₉ : A₉ ⟶ A₉'} {S₁₀ : A₉' ⟶ A₁₀'} {S₁₁ : A₁₀' ⟶ A₁₁'} {S₁₂ : A₁₁' ⟶ A₁₂'}
    {L₁ : A₁' ⟶ A₂} {L₄ : A₄' ⟶ A₅} {L₇ : A₇' ⟶ A₈} {L₈ : A₈' ⟶ A₉} {L₁₂ : A₁₂' ⟶ B₁₂'}
    {T₁ : B₁ ⟶ B₁'} {T₂ : B₂ ⟶ B₂'} {T₃ : B₂' ⟶ B₃'} {T₄ : B₃' ⟶ B₄'} {T₅ : B₄' ⟶ B₅'} {T₆ : B₅' ⟶ B₆'}
    {T₇ : B₆' ⟶ B₇'} {T₈ : B₈ ⟶ B₈'} {T₉ : B₉ ⟶ B₉'} {T₁₀ : B₉' ⟶ B₁₀'} {T₁₁ : B₁₀' ⟶ B₁₁'} {T₁₂ : B₁₁' ⟶ B₁₂'}
    {R₀ : A₁ ⟶ B₁} {R₁ : B₁' ⟶ B₂} {R₇ : B₇' ⟶ B₈} {R₈ : B₈' ⟶ B₉}
    {c₁ : A₁ ⟶ B₁} {c₁' : A₁' ⟶ B₁'} {c₂ : A₂ ⟶ B₂} {c₂' : A₂' ⟶ B₂'} {c₃' : A₃' ⟶ B₃'} {c₄' : A₄' ⟶ B₄'}
    {c₅ : A₅ ⟶ B₄'} {c₅' : A₅' ⟶ B₅'} {c₆' : A₆' ⟶ B₆'} {c₇' : A₇' ⟶ B₇'} {c₈ : A₈ ⟶ B₈} {c₈' : A₈' ⟶ B₈'}
    {c₉ : A₉ ⟶ B₉} {c₉' : A₉' ⟶ B₉'} {c₁₀' : A₁₀' ⟶ B₁₀'} {c₁₁' : A₁₁' ⟶ B₁₁'} {c₁₂' : A₁₂' ⟶ B₁₂'}
    (h₀ : c₁ = R₀)
    (sq₁ : S₁ ≫ c₁' = c₁ ≫ T₁) (sq₂ : S₂ ≫ c₂' = c₂ ≫ T₂) (sq₃ : S₃ ≫ c₃' = c₂' ≫ T₃) (sq₄ : S₄ ≫ c₄' = c₃' ≫ T₄)
    (sq₅ : S₅ ≫ c₅' = c₅ ≫ T₅) (sq₆ : S₆ ≫ c₆' = c₅' ≫ T₆) (sq₇ : S₇ ≫ c₇' = c₆' ≫ T₇) (sq₈ : S₈ ≫ c₈' = c₈ ≫ T₈)
    (sq₉ : S₉ ≫ c₉' = c₉ ≫ T₉) (sq₁₀ : S₁₀ ≫ c₁₀' = c₉' ≫ T₁₀) (sq₁₁ : S₁₁ ≫ c₁₁' = c₁₀' ≫ T₁₁) (sq₁₂ : S₁₂ ≫ c₁₂' = c₁₁' ≫ T₁₂)
    (r₁ : L₁ ≫ c₂ = c₁' ≫ R₁) (r₄ : L₄ ≫ c₅ = c₄') (r₇ : L₇ ≫ c₈ = c₇' ≫ R₇) (r₈ : L₈ ≫ c₉ = c₈' ≫ R₈) (hend : L₁₂ = c₁₂') :
    S₁ ≫ L₁ ≫ S₂ ≫ S₃ ≫ S₄ ≫ L₄ ≫ S₅ ≫ S₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ =
      R₀ ≫ T₁ ≫ R₁ ≫ T₂ ≫ T₃ ≫ T₄ ≫ T₅ ≫ T₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
  subst h₀ hend
  have e12 : S₁₂ ≫ L₁₂ = c₁₁' ≫ T₁₂ := sq₁₂
  have e11 : S₁₁ ≫ S₁₂ ≫ L₁₂ = c₁₀' ≫ T₁₁ ≫ T₁₂ := by rw [e12, ← Category.assoc, sq₁₁, Category.assoc]
  have e10 : S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₉' ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by rw [e11, ← Category.assoc, sq₁₀, Category.assoc]
  have e9 : S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₉ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by rw [e10, ← Category.assoc, sq₉, Category.assoc]
  have e8 : S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₈ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e9, ← Category.assoc L₈, r₈, Category.assoc, ← Category.assoc S₈, sq₈]; simp only [Category.assoc]
  have e7 : S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₆' ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e8, ← Category.assoc L₇, r₇, Category.assoc, ← Category.assoc S₇, sq₇]; simp only [Category.assoc]
  have e6 : S₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₅' ≫ T₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e7, ← Category.assoc, sq₆, Category.assoc]
  have e5 : S₅ ≫ S₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₅ ≫ T₅ ≫ T₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e6, ← Category.assoc, sq₅, Category.assoc]
  have e4 : S₄ ≫ L₄ ≫ S₅ ≫ S₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₃' ≫ T₄ ≫ T₅ ≫ T₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e5, ← Category.assoc L₄, r₄, ← Category.assoc, sq₄, Category.assoc]
  have e3 : S₃ ≫ S₄ ≫ L₄ ≫ S₅ ≫ S₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₂' ≫ T₃ ≫ T₄ ≫ T₅ ≫ T₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e4, ← Category.assoc, sq₃, Category.assoc]
  have e2 : S₂ ≫ S₃ ≫ S₄ ≫ L₄ ≫ S₅ ≫ S₆ ≫ S₇ ≫ L₇ ≫ S₈ ≫ L₈ ≫ S₉ ≫ S₁₀ ≫ S₁₁ ≫ S₁₂ ≫ L₁₂ = c₂ ≫ T₂ ≫ T₃ ≫ T₄ ≫ T₅ ≫ T₆ ≫ T₇ ≫ R₇ ≫ T₈ ≫ R₈ ≫ T₉ ≫ T₁₀ ≫ T₁₁ ≫ T₁₂ := by
    rw [e3, ← Category.assoc, sq₂, Category.assoc]
  rw [e2, ← Category.assoc L₁, r₁, Category.assoc, ← Category.assoc S₁, sq₁]; simp only [Category.assoc]

end Cattrace
