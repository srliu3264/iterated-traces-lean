import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.Prefix

/-!
# The core-instance encoding kit, layer W (module 4k): the suffix word without its trailing identity

`PWord.eval` of a word ends in `≫ 𝟙 _` (the `nil`); the cores' suffix 1-cells do not. `PWord.evalBare` is the word's 1-cell with the last
letter bare, equal to `eval` (`PWord.eval_eq_evalBare`), and the per-kind lemmas are read with it: `blockInterchange_inv_std_heq_bare` is the
landed standard-layout lemma with `q.evalBare` in the cell (G3 LB's finding, 2026-11-18 04:55Z). Also the left-nested strict associators of
`Iso.trans`'s `.inv`. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `f` composed with the bare 1-cell of the rest, `f` itself when the rest is empty. -/
def PWord.evalBareCons {J : PaperInterp r B} {σ τ : List (Strand m)} (f : paperObj J.obj σ ⟶ paperObj J.obj τ) :
    ∀ {υ : List (Strand m)}, PWord J τ υ → (paperObj J.obj σ ⟶ paperObj J.obj υ)
  | _, .nil _ => f
  | _, .ev _ l w => f ≫ PWord.evalBareCons l.eval w
  | _, .brd g _ w => f ≫ PWord.evalBareCons g w

/-- A word's 1-cell with the last letter bare (no trailing identity): the cores' suffix 1-cells. -/
def PWord.evalBare {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)}, PWord J σ τ → (paperObj J.obj σ ⟶ paperObj J.obj τ)
  | _, _, .nil _ => 𝟙 _
  | _, _, .ev _ l w => PWord.evalBareCons l.eval w
  | _, _, .brd f _ w => PWord.evalBareCons f w

theorem PWord.evalBareCons_eq {J : PaperInterp r B} {σ τ : List (Strand m)} (f : paperObj J.obj σ ⟶ paperObj J.obj τ) :
    ∀ {υ : List (Strand m)} (w : PWord J τ υ), PWord.evalBareCons f w = f ≫ w.eval
  | _, .nil _ => by rw [PWord.evalBareCons, PWord.eval_nil, Bicategory.Strict.comp_id]
  | _, .ev e l w => by rw [PWord.evalBareCons, PWord.eval_ev, PWord.evalBareCons_eq l.eval w]
  | _, .brd g hg w => by rw [PWord.evalBareCons, PWord.eval_brd, PWord.evalBareCons_eq g w]

/-- The bare 1-cell is the word's 1-cell. -/
theorem PWord.eval_eq_evalBare {J : PaperInterp r B} : ∀ {σ τ : List (Strand m)} (w : PWord J σ τ), w.eval = w.evalBare
  | _, _, .nil _ => rfl
  | _, _, .ev _ l w => by rw [PWord.evalBare, PWord.eval_ev, PWord.evalBareCons_eq]
  | _, _, .brd f _ w => by rw [PWord.evalBare, PWord.eval_brd, PWord.evalBareCons_eq]

/-- The strict associators around a 2-cell, LEFT-nested as `Iso.trans` nests the `.inv` of `α⁻¹ ≪≫ (Σ ▷ᵢ q) ≪≫ α`. -/
theorem heq_assoc_conj_cells' {X Y Z W Y' Z' : B} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {f' : X ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ W}
    (θ : (f ≫ g) ≫ h ⟶ (f' ≫ g') ≫ h') : HEq (((α_ f g h).inv ≫ θ) ≫ (α_ f' g' h').hom) θ := by
  rw [Category.assoc]; exact heq_assoc_conj_cells θ

/-- A Σ cell's suffix 1-cell replaced by an equal one (the suffix word's `eval` by its `evalBare`). -/
theorem heq_sigma_suffix {A A' : B} {X Y Y' Z : B} (P : X ⟶ A) {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'}
    (θ : a ≫ b ⟶ a' ≫ b') {Q Q' : A' ⟶ Z} (h : Q = Q') :
    HEq (P ◁ ((α_ a b Q).inv ≫ (θ ▷ Q) ≫ (α_ a' b' Q).hom)) (P ◁ ((α_ a b Q').inv ≫ (θ ▷ Q') ≫ (α_ a' b' Q').hom)) :=
  congr_arg_heq (fun R : A' ⟶ Z => P ◁ ((α_ a b R).inv ≫ (θ ▷ R) ≫ (α_ a' b' R).hom)) h

/-- The standard-layout blockInterchange lemma read with the suffix word's bare 1-cell (the cores' form). -/
theorem blockInterchange_inv_std_heq_bare {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' r₁ r' : Strand m}
    {ρ₁ ρ' : List (Strand m)} (p : PWord J r.wordIn (x :: r₁ :: ρ₁))
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) (x :: r₁ :: ρ₁) (x' :: r₁ :: ρ₁))
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) (x' :: r₁ :: ρ₁) (x' :: r' :: ρ'))
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) (x :: r₁ :: ρ₁) (x :: r' :: ρ'))
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) (x :: r' :: ρ') (x' :: r' :: ρ'))
    (q : PWord J (x' :: r' :: ρ') r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hs : x :: r₁ :: ρ₁ = windowIn (r := r) e₁ e₂ ρ) (ht : x' :: r' :: ρ' = windowOut (r := r) e₁ e₂ ρ)
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (c₁ : J.obj x ⟶ J.obj x') (g : paperObj J.obj (r₁ :: ρ₁) ⟶ paperObj J.obj (r' :: ρ'))
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x'])
    (hc : HEq c₁ (J.toInterp.cell e₁)) (hg : HEq g (placed J.toInterp e₂ ρ)) :
    HEq (p.eval ◁ ((α_ _ _ _).inv ≫ ((blockInterchange c₁ g).inv ▷ q.evalBare) ≫ (α_ _ _ _).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hs ▸ List.Perm.refl _) (ht ▸ List.Perm.refl _) hin hout
        disj₁ disj₂)) :=
  (heq_sigma_suffix p.eval (blockInterchange c₁ g).inv (PWord.eval_eq_evalBare q)).symm.trans
    (blockInterchange_inv_std_heq p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hs ht hin hout disj₁ disj₂ c₁ g hx hx' hc hg)

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
