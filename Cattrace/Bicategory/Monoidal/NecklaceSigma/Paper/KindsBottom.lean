import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.SigmaBrickGen
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortRows

/-!
# The core-instance encoding kit, layer W (module 4p): the bottom kinds — sinkBottomPast and srcBottomPast (W4p)

Each kind's brick is one `Σ` between casts (its K row, Swaps.lean; G2's `bss_castConj_sinkBottomPast` / `bss_castConj_srcBottomPast`,
BlockSwapSortRows): `HEqCell` with the whiskering unitors stripped. The per-kind lemmas carry the `HEqCell` through the nest (`wrapIso_hom_cell_congr`/`wrapIso_inv_cell_congr`, with the four
boundary 1-cells: the sink's/source's letter against `F ⊗ 𝟙`/`S ⊗ 𝟙` (`heq_cast_conj_1cell`), the upper letter under two strands against
`𝟙 (y₁ ⊗ y₂) ⊗ k` (R1) and bare against `𝟙 unit ⊗ k`) and
apply the engine `sigmaBrick_hom_heq`/`sigmaBrick_inv_heq`. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### 1-cell bookkeeping: casts around a 1-cell. The unit whisker `HEq k (𝟙 unit ⊗ₘ k)` is the library's `heq_unit_tensorHom`
(NecklaceSigma/BraidFaces) and the two-strand whisker `HEq (𝟙 (P ⊗ S) ⊗ₘ ψ) (𝟙 P ⊗ₘ (𝟙 S ⊗ₘ ψ))` the library's `heq_id_id_tensorHom`
(ThreeFoldBraidCompat/TransportCast); both are used below as the one-line terms `heq_of_eq_conj_hom … (id_tensorHom_unit _)` /
`… (id_id_tensorHom_eq _ _ _)` rather than imported (rule 5: no restatement). -/

/-- Casts around a 1-cell are invisible to `HEq` (the unitors and associators of a letter's text). -/
theorem heq_cast_conj_1cell {X X' Y Y' : B} {p : X' = X} {q : Y = Y'} {f : X' ⟶ X} {g : Y ⟶ Y'} (hf : f = eqToHom p) (hg : g = eqToHom q)
    (u : X ⟶ Y) : HEq (f ≫ u ≫ g) u := by
  subst hf hg; exact (heq_of_eq_conj_hom p q rfl).symm

/-- Object-cast whiskers given by equations (`assocInv_eqToHom`, `lunit_eqToHom`, …) stripped. -/
theorem HEqCell.strip_whisker_of_eq {X Y Z W : B} {p : X = Y} {q : Z = W} {f : X ⟶ Y} {g : Z ⟶ W} (hf : f = eqToHom p) (hg : g = eqToHom q)
    {u v : Y ⟶ Z} (θ : u ⟶ v) : HEqCell (f ◁ (θ ▷ g)) θ := by
  subst hf hg; exact HEqCell.strip_whisker p q θ

/-! ### The K rows as `CastConj`, then `HEqCell` -/

/-! The K rows as `CastConj` are G2's `bss_castConj_sinkBottomPast` / `bss_castConj_srcBottomPast` (Paper/CompareThreeShadowsRearrangementCompat/
BlockSwapSortRows, from `sinkBottomPast_hom_eq_sigma` / `srcBottomPast_hom_eq_sigma` by `cast_conj`); cited, not restated (rule 5). -/

theorem sinkBottomPast_hom_cell {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    HEqCell (sinkBottomPast F E).hom (blockInterchange F E).hom :=
  (HEqCell.of_castConj (bss_castConj_sinkBottomPast F E)).trans
    (HEqCell.strip_whisker_of_eq (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)

theorem sinkBottomPast_inv_cell {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    HEqCell (sinkBottomPast F E).inv (blockInterchange F E).inv :=
  (HEqCell.of_castConj (CastConj.inv (W := whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F E) (lunit R')))
    (e := sinkBottomPast F E) (bss_castConj_sinkBottomPast F E))).trans
    (HEqCell.strip_whisker_of_eq (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)

theorem srcBottomPast_hom_cell {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    HEqCell (srcBottomPast S E).hom (blockInterchange S E).hom :=
  (HEqCell.of_castConj (bss_castConj_srcBottomPast S E)).trans
    (HEqCell.strip_whisker_of_eq (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)

theorem srcBottomPast_inv_cell {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    HEqCell (srcBottomPast S E).inv (blockInterchange S E).inv :=
  (HEqCell.of_castConj (CastConj.inv (W := whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange S E) (assoc z₁ z₂ R')))
    (e := srcBottomPast S E) (bss_castConj_srcBottomPast S E))).trans
    (HEqCell.strip_whisker_of_eq (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)

/-! ### The per-kind lemmas -/

/-- **sinkBottomPast, GENERAL layout, `.hom`** (the upper letter `k` first, under the sink's two strands; the window's first event `e₂`): the
core's brick is `wrapIso Wl (sinkBottomPast F k)`, `F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B` the sink with `hy : inputs e₁ = [y₁, y₂]`,
`hy' : outputs e₁ = []` (both `rfl`); the rest as `blockInterchange_hom_heq`. -/
theorem sinkBottomPast_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl G ρ₀ : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₁) (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₁ ω)
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₂) (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (hf : ℓ i.castSucc = e₂) (hsnd : ℓ i.succ = e₁)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl G ++ ρ₀)
    (hα : α.Perm (windowIn (r := r) e₂ e₁ ρ)) (hω : ω.Perm (windowOut (r := r) e₂ e₁ ρ))
    (hin : (windowIn (r := r) e₂ e₁ ρ).Nodup) (hout : (windowOut (r := r) e₂ e₁ ρ).Nodup)
    (d₁ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) (d₂ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂)
    (hs : α = Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) (ht : ω = Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀))
    {y₁ y₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) (k : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) ⟶ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀))
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkBottomPast F k)).hom)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = [])
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl G ρ₀ p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hρ hα hω hin hout d₁ d₂ hs ht F k θ
    (hθ.trans (wrapIso_hom_cell_congr J.obj Wl (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm (unit_tensorObj _).symm (unit_tensorObj _).symm
      (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _)) (heq_cast_conj_1cell (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)
      (heq_cast_conj_1cell (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _) (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)) (sinkBottomPast_hom_cell F k).hθ))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; exact paperObj_eq_tensorStrands J.obj []) (paperObj_eq_tensorStrands J.obj _) (paperObj_eq_tensorStrands J.obj _) hc hk

/-- **sinkBottomPast, GENERAL layout, `.inv`** (the sink first; the window's first event `e₁`). -/
theorem sinkBottomPast_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl G ρ₀ : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl G ++ ρ₀)
    (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (hs : α = Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) (ht : ω = Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀))
    {y₁ y₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) (k : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) ⟶ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀))
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkBottomPast F k)).inv)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = [])
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl G ρ₀ p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hρ hα hω hin hout disj₁ disj₂ hs ht F k θ
    (hθ.trans (wrapIso_inv_cell_congr J.obj Wl (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm (unit_tensorObj _).symm (unit_tensorObj _).symm
      (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _)) (heq_cast_conj_1cell (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _)
      (heq_cast_conj_1cell (assocInv_eqToHom _ _ _) (lunit_eqToHom _) _) (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)) (sinkBottomPast_inv_cell F k).hθ))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; exact paperObj_eq_tensorStrands J.obj []) (paperObj_eq_tensorStrands J.obj _) (paperObj_eq_tensorStrands J.obj _) hc hk

/-- **srcBottomPast, GENERAL layout, `.hom`** (the upper letter `k` first, then the bottom source `S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂`
inserted below it, `hz : inputs e₁ = []`, `hz' : outputs e₁ = [z₁, z₂]`; the window's first event `e₂`). -/
theorem srcBottomPast_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl G ρ₀ : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₁) (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₁ ω)
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₂) (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (hf : ℓ i.castSucc = e₂) (hsnd : ℓ i.succ = e₁)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl G ++ ρ₀)
    (hα : α.Perm (windowIn (r := r) e₂ e₁ ρ)) (hω : ω.Perm (windowOut (r := r) e₂ e₁ ρ))
    (hin : (windowIn (r := r) e₂ e₁ ρ).Nodup) (hout : (windowOut (r := r) e₂ e₁ ρ).Nodup)
    (d₁ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) (d₂ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂)
    (hs : α = Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) (ht : ω = Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀))
    {z₁ z₂ : Strand m} (S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂) (k : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) ⟶ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀))
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (srcBottomPast S k)).hom)
    (hz : r.inputs e₁ = []) (hz' : r.outputs e₁ = [z₁, z₂])
    (hc : HEq S (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl G ρ₀ p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hρ hα hω hin hout d₁ d₂ hs ht S k θ
    (hθ.trans (wrapIso_hom_cell_congr J.obj Wl (unit_tensorObj _).symm (unit_tensorObj _).symm (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)) (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)
      (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _) (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _)) (srcBottomPast_hom_cell S k).hθ))
    (by rw [hz]; exact paperObj_eq_tensorStrands J.obj []) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂]) (paperObj_eq_tensorStrands J.obj _) (paperObj_eq_tensorStrands J.obj _) hc hk

/-- **srcBottomPast, GENERAL layout, `.inv`** (the source first; the window's first event `e₁`). -/
theorem srcBottomPast_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl G ρ₀ : List (Strand m)) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR Wl G ++ ρ₀)
    (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (hs : α = Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) (ht : ω = Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀))
    {z₁ z₂ : Strand m} (S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂) (k : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) ⟶ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀))
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (srcBottomPast S k)).inv)
    (hz : r.inputs e₁ = []) (hz' : r.outputs e₁ = [z₁, z₂])
    (hc : HEq S (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl G ρ₀ p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hρ hα hω hin hout disj₁ disj₂ hs ht S k θ
    (hθ.trans (wrapIso_inv_cell_congr J.obj Wl (unit_tensorObj _).symm (unit_tensorObj _).symm (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)) (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)
      (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _) (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _)) (srcBottomPast_inv_cell S k).hθ))
    (by rw [hz]; exact paperObj_eq_tensorStrands J.obj []) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂]) (paperObj_eq_tensorStrands J.obj _) (paperObj_eq_tensorStrands J.obj _) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
