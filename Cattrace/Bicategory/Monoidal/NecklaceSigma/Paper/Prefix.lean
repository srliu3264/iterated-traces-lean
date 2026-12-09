import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KitWindows

/-!
# The core-instance encoding kit, layer W (module 4f): the prefix letters as nested whiskers

The cores whisker a Σ step by its prefix letters one at a time, `whiskerLeftIso f₁ (whiskerLeftIso f₂ (…))` (the K rows' convention), while the
kit's per-kind lemmas whisker once by the prefix word's 1-cell `p.eval = f₁ ≫ (f₂ ≫ 𝟙 _)`. `PWord.whiskerLeftCell p θ` is the nested form and
`PWord.heq_whiskerLeft p θ : HEq (p.eval ◁ θ) (p.whiskerLeftCell θ)` bridges the two under `HEq`, uniformly for every step (G3 LB's question,
2026-11-18 04:15Z). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A word's letters composed in front of a 1-cell, letter by letter (right-nested, no trailing identity). -/
def PWord.evalComp {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)}, PWord J σ τ → ∀ {W : B}, (paperObj J.obj τ ⟶ W) → (paperObj J.obj σ ⟶ W)
  | _, _, .nil _, _, u => u
  | _, _, .ev _ l w, _, u => l.eval ≫ w.evalComp u
  | _, _, .brd f _ w, _, u => f ≫ w.evalComp u

/-- A 2-cell whiskered by a word's letters one at a time (the cores' `whiskerLeftIso` chains). -/
def PWord.whiskerLeftCell {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)} (p : PWord J σ τ) {W : B} {u v : paperObj J.obj τ ⟶ W},
    (u ⟶ v) → (p.evalComp u ⟶ p.evalComp v)
  | _, _, .nil _, _, _, _, θ => θ
  | _, _, .ev _ l w, _, _, _, θ => l.eval ◁ w.whiskerLeftCell θ
  | _, _, .brd f _ w, _, _, _, θ => f ◁ w.whiskerLeftCell θ

/-- The identity whisker is invisible to `HEq`. -/
theorem heq_id_whiskerLeft_cells {X Y : B} {u v : X ⟶ Y} (θ : u ⟶ v) : HEq (𝟙 X ◁ θ) θ := by
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_eqToHom_conj_cells _ _ θ

/-- `p.eval ≫ u` is the letter-by-letter composite under `HEq` (strictness). -/
theorem PWord.evalComp_heq {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)} (p : PWord J σ τ) {W : B} (u : paperObj J.obj τ ⟶ W),
    HEq (p.eval ≫ u) (p.evalComp u)
  | _, _, .nil _, _, u => by rw [PWord.eval_nil, PWord.evalComp, Bicategory.Strict.id_comp]
  | _, _, .ev e l w, _, u => by
    rw [PWord.eval_ev, PWord.evalComp, Bicategory.Strict.assoc]
    exact heq_comp_congr rfl rfl rfl HEq.rfl (PWord.evalComp_heq w u)
  | _, _, .brd f hf w, _, u => by
    rw [PWord.eval_brd, PWord.evalComp, Bicategory.Strict.assoc]
    exact heq_comp_congr rfl rfl rfl HEq.rfl (PWord.evalComp_heq w u)

/-- **The prefix bridge**: whiskering by the prefix word's 1-cell is whiskering by its letters one at a time, under `HEq`. -/
theorem PWord.heq_whiskerLeft {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)} (p : PWord J σ τ) {W : B} {u v : paperObj J.obj τ ⟶ W}
    (θ : u ⟶ v), HEq (p.eval ◁ θ) (p.whiskerLeftCell θ)
  | _, _, .nil _, _, _, _, θ => by
    rw [PWord.eval_nil, PWord.whiskerLeftCell]
    exact heq_id_whiskerLeft_cells θ
  | _, _, .ev e l w, _, _, _, θ => by
    rw [PWord.eval_ev, PWord.whiskerLeftCell]
    exact (heq_comp_whiskerLeft_cells _ _ θ).trans
      (heq_whiskerLeft_congr rfl rfl rfl HEq.rfl (PWord.evalComp_heq w _) (PWord.evalComp_heq w _) (PWord.heq_whiskerLeft w θ))
  | _, _, .brd f hf w, _, _, _, θ => by
    rw [PWord.eval_brd, PWord.whiskerLeftCell]
    exact (heq_comp_whiskerLeft_cells _ _ θ).trans
      (heq_whiskerLeft_congr rfl rfl rfl HEq.rfl (PWord.evalComp_heq w _) (PWord.evalComp_heq w _) (PWord.heq_whiskerLeft w θ))

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
