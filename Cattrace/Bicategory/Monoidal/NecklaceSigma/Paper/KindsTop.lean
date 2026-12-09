import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KindsBottom

/-!
# The core-instance encoding kit, layer W (module 4q): the top kinds — sinkTopEmptyPast and srcEmptyPast (W4q)

The upper letter is BARE (a sink `R ⟶ unitObj B`, a source `unitObj B ⟶ Z`): no gap, no rest, and the kind's text carries it as a top idiom
on the other letter's strand (`(𝟙 y₂ ⊗ₘ k) ≫ runit y₂`, `runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S)`). G2's `bss_castConj_sinkTopEmptyPast` /
`bss_castConj_srcEmptyPast` (BlockSwapSortRows) give the K rows as `CastConj`; the per-kind lemmas follow the bottom kinds' recipe with the
engine at `G = ρ₀ = []` and the upper cell on its own objects (`hY₀`/`hZ₀`). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### A top idiom's unitor under the strand's whisker -/

/-- `𝟙 X ⊗ₘ (u ≫ g)` with `g` a cast is `𝟙 X ⊗ₘ u` under `HEq` (`runit` of a top sink). -/
theorem heq_id_tensorHom_comp_cast (X : B) {Y Y' Y'' : B} (u : Y ⟶ Y') {g : Y' ⟶ Y''} {q : Y' = Y''} (hg : g = eqToHom q) :
    HEq (𝟙 X ⊗ₘ (u ≫ g)) (𝟙 X ⊗ₘ u) := by
  subst hg; rw [id_tensorHom_comp, id_tensorHom_eqToHom]
  exact (heq_comp_eqToHom_hom rfl rfl _ (HEq.refl (𝟙 X ⊗ₘ u))).symm

/-- `𝟙 X ⊗ₘ (f ≫ u)` with `f` a cast is `𝟙 X ⊗ₘ u` under `HEq` (`runitInv` of a top source). -/
theorem heq_id_tensorHom_cast_comp (X : B) {Y Y' Y'' : B} {f : Y ⟶ Y'} {p : Y = Y'} (hf : f = eqToHom p) (u : Y' ⟶ Y'') :
    HEq (𝟙 X ⊗ₘ (f ≫ u)) (𝟙 X ⊗ₘ u) := by
  subst hf; rw [id_tensorHom_comp, id_tensorHom_eqToHom]
  exact (heq_eqToHom_comp_hom rfl rfl _ (HEq.refl (𝟙 X ⊗ₘ u))).symm

/-! ### The K rows as `HEqCell` -/

theorem sinkTopEmptyPast_hom_cell {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    HEqCell (sinkTopEmptyPast F E).hom (blockInterchange F E).hom :=
  (HEqCell.of_castConj (bss_castConj_sinkTopEmptyPast F E)).trans
    (HEqCell.strip_whisker_of_eq (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)

theorem sinkTopEmptyPast_inv_cell {y₁ y₂ R : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ unitObj B) :
    HEqCell (sinkTopEmptyPast F E).inv (blockInterchange F E).inv :=
  (HEqCell.of_castConj (CastConj.inv
    (W := whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F E) (lunit (unitObj B))))
    (e := sinkTopEmptyPast F E) (bss_castConj_sinkTopEmptyPast F E))).trans
    (HEqCell.strip_whisker_of_eq (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)

theorem srcEmptyPast_hom_cell {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (srcEmptyPast S S').hom (blockInterchange S' S).hom :=
  (HEqCell.of_castConj (bss_castConj_srcEmptyPast S S')).trans
    (HEqCell.strip_whisker_of_eq (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)

theorem srcEmptyPast_inv_cell {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (srcEmptyPast S S').inv (blockInterchange S' S).inv :=
  (HEqCell.of_castConj (CastConj.inv
    (W := whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (blockInterchange S' S) (assoc z₁ z₂ Z)))
    (e := srcEmptyPast S S') (bss_castConj_srcEmptyPast S S'))).trans
    (HEqCell.strip_whisker_of_eq (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)

/-! ### The per-kind lemmas -/

/-- **sinkTopEmptyPast, `.hom`** (the upper sink `k : Y ⟶ unitObj B` first, as a top sink under `y₁`; then the sink `F` on `(y₁, y₂)`; no gap, no rest:
`G = ρ₀ = []`, `hY₀ : Y = tS (inputs e₂)`, `hout₂ : outputs e₂ = []`, `hk : HEq k (gapForm J.obj [] (pcell e₂) [])` = `Letter.heq_gapForm` of the
bare sink letter; the window's first event `e₂`). -/
theorem sinkTopEmptyPast_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₁) (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₁ ω)
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₂) (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (hf : ℓ i.castSucc = e₂) (hsnd : ℓ i.succ = e₁)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl [])
    (hα : α.Perm (windowIn (r := r) e₂ e₁ ρ)) (hω : ω.Perm (windowOut (r := r) e₂ e₁ ρ))
    (hin : (windowIn (r := r) e₂ e₁ ρ).Nodup) (hout : (windowOut (r := r) e₂ e₁ ρ).Nodup)
    (d₁ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) (d₂ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂)
    (hs : α = Wl ++ r.inputs e₁ ++ r.inputs e₂) (ht : ω = Wl ++ r.outputs e₁ ++ r.outputs e₂)
    {y₁ y₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) {Y : B} (k : Y ⟶ unitObj B)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkTopEmptyPast F k)).hom)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = []) (hY₀ : Y = tensorStrands J.obj (r.inputs e₂)) (hout₂ : r.outputs e₂ = [])
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) F k θ
    (hθ.trans (wrapIso_hom_cell_congr J.obj Wl (tensorObj_assoc _ _ _).symm (tensorObj_unit _).symm (unit_tensorObj _).symm (unit_tensorObj _).symm
      ((heq_id_tensorHom_comp_cast _ _ (runit_eqToHom _)).trans
        (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _)))
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
      (heq_cast_conj_1cell (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)) (sinkTopEmptyPast_hom_cell F k).hθ))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; exact paperObj_eq_tensorStrands J.obj [])
    (hY₀.trans (congrArg _ (by simp))) (by rw [hout₂]; rfl) hc hk

/-- **sinkTopEmptyPast, `.inv`** (the sink `F` first; the window's first event `e₁`). -/
theorem sinkTopEmptyPast_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl [])
    (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (hs : α = Wl ++ r.inputs e₁ ++ r.inputs e₂) (ht : ω = Wl ++ r.outputs e₁ ++ r.outputs e₂)
    {y₁ y₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) {Y : B} (k : Y ⟶ unitObj B)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkTopEmptyPast F k)).inv)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = []) (hY₀ : Y = tensorStrands J.obj (r.inputs e₂)) (hout₂ : r.outputs e₂ = [])
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) F k θ
    (hθ.trans (wrapIso_inv_cell_congr J.obj Wl (tensorObj_assoc _ _ _).symm (tensorObj_unit _).symm (unit_tensorObj _).symm (unit_tensorObj _).symm
      ((heq_id_tensorHom_comp_cast _ _ (runit_eqToHom _)).trans
        (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _)))
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
      (heq_cast_conj_1cell (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)) (sinkTopEmptyPast_inv_cell F k).hθ))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; exact paperObj_eq_tensorStrands J.obj [])
    (hY₀.trans (congrArg _ (by simp))) (by rw [hout₂]; rfl) hc hk

/-- **srcEmptyPast, `.hom`** (the bare source `S : unitObj B ⟶ Z` first, then the bottom source `S'` inserted below it, after which `S` is a top
source under `z₁`; `G = ρ₀ = []`, `hin₂ : inputs e₂ = []`, `hZ₀ : Z = tS (outputs e₂)`; the brick is `Σ_{S', S}`; the window's first event `e₂`). -/
theorem srcEmptyPast_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₁) (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₁ ω)
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₂) (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (hf : ℓ i.castSucc = e₂) (hsnd : ℓ i.succ = e₁)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl [])
    (hα : α.Perm (windowIn (r := r) e₂ e₁ ρ)) (hω : ω.Perm (windowOut (r := r) e₂ e₁ ρ))
    (hin : (windowIn (r := r) e₂ e₁ ρ).Nodup) (hout : (windowOut (r := r) e₂ e₁ ρ).Nodup)
    (d₁ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) (d₂ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂)
    (hs : α = Wl ++ r.inputs e₁ ++ r.inputs e₂) (ht : ω = Wl ++ r.outputs e₁ ++ r.outputs e₂)
    {z₁ z₂ : Strand m} (S' : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂) {Z : B} (S : unitObj B ⟶ Z)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (srcEmptyPast S S')).hom)
    (hz : r.inputs e₁ = []) (hz' : r.outputs e₁ = [z₁, z₂]) (hin₂ : r.inputs e₂ = []) (hZ₀ : Z = tensorStrands J.obj (r.outputs e₂))
    (hc : HEq S' (J.toInterp.cell e₁)) (hk : HEq S (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) S' S θ
    (hθ.trans (wrapIso_hom_cell_congr J.obj Wl (unit_tensorObj _).symm (unit_tensorObj _).symm (tensorObj_unit _).symm (tensorObj_assoc _ _ _).symm
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _))
      (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
      ((heq_id_tensorHom_cast_comp _ (runitInv_eqToHom _) _).trans
        (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _))) (srcEmptyPast_hom_cell S S').hθ))
    (by rw [hz]; exact paperObj_eq_tensorStrands J.obj []) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂])
    (by rw [hin₂]; rfl) (hZ₀.trans (congrArg _ (by simp))) hc hk

/-- **srcEmptyPast, `.inv`** (the bottom source `S'` first; the window's first event `e₁`). -/
theorem srcEmptyPast_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl [])
    (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (hs : α = Wl ++ r.inputs e₁ ++ r.inputs e₂) (ht : ω = Wl ++ r.outputs e₁ ++ r.outputs e₂)
    {z₁ z₂ : Strand m} (S' : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂) {Z : B} (S : unitObj B ⟶ Z)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (srcEmptyPast S S')).inv)
    (hz : r.inputs e₁ = []) (hz' : r.outputs e₁ = [z₁, z₂]) (hin₂ : r.inputs e₂ = []) (hZ₀ : Z = tensorStrands J.obj (r.outputs e₂))
    (hc : HEq S' (J.toInterp.cell e₁)) (hk : HEq S (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) S' S θ
    (hθ.trans (wrapIso_inv_cell_congr J.obj Wl (unit_tensorObj _).symm (unit_tensorObj _).symm (tensorObj_unit _).symm (tensorObj_assoc _ _ _).symm
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _))
      (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
      ((heq_id_tensorHom_cast_comp _ (runitInv_eqToHom _) _).trans
        (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _))) (srcEmptyPast_inv_cell S S').hθ))
    (by rw [hz]; exact paperObj_eq_tensorStrands J.obj []) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂])
    (by rw [hin₂]; rfl) (hZ₀.trans (congrArg _ (by simp))) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
