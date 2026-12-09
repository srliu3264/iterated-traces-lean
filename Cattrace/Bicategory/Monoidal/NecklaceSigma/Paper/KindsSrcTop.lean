import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KindsSwapBelow
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaHexagonSrcTop

/-!
# The core-instance encoding kit, layer W (module 4s): the top-pair kind srcTopPast (W4s)

`srcTopPast F S : ((𝟙 x ⊗ₘ F) ≫ runit x) ≫ (runitInv x ≫ (𝟙 x ⊗ₘ S)) ≅ (𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) ≫
(𝟙 x ⊗ₘ (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂)))` (NecklaceSrcTop) — a sink `F` on the top pair `(y₁, y₂)`
above the strand `x`, followed by a source `S` inserted at the top above `x`, against the source inserted first above the pair and then the
sink with the new pair as its rest. The brick carries its own strand `x`; it is `Σ_{F, S}` under that strand, read backwards: the landed
`hom` (the sink first) is `(tlComp₂₂ x Σ_{F,S}).inv`, the landed `inv` (the source first) is `(tlComp₂₂ x Σ_{F,S}).hom` — the same flip as
`sinkSrcSwapBelow` (KindsSwapBelow), of which it is the twin under one strand. The K row is the library's
`CastConj.srcTopPast_vs_bottom` (NecklaceSigma/SigmaHexagonSrcTop: the bottom carry `(tlComp₂₂ x (sinkBottomPast F S)).inv` under the
unitor) with `sinkBottomPast_inv_cell` (KindsBottom); cited, not restated (rule 5). The per-kind lemmas follow KindsSwapBelow's recipe with
the engine at the nest `Wl ++ [x]` and `G = ρ₀ = []`. First consumer: `rcRg1rAOpStep30` of the rcR_sideA core (`E_6` past `E*_b`).
Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The K row as `HEqCell`, under the brick's own strand -/

/-- The landed `hom` of `srcTopPast F S` above the strand `x` (the sink first) is `(Σ_{F,S}).inv` under that strand. -/
theorem srcTopPast_hom_cell (obj : Strand m → B) (x : Strand m) {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (srcTopPast (x := obj x) F S).hom (wrapIso obj [x] (blockInterchange F S)).inv :=
  ((HEqCell.of_castConj (CastConj.srcTopPast_vs_bottom (x := obj x) F S)).trans
    (HEqCell.strip_whiskerLeft_of_eq
      (p := congrArg (fun t => obj x ⊗ (y₁ ⊗ t)) (tensorObj_unit y₂).symm)
      (by rw [runitInv_eqToHom, id_tensorHom_eqToHom, id_tensorHom_eqToHom]) _)).trans
    (wrapIso_cell_congr_inv obj [x] (σ := sinkBottomPast F S) (e := blockInterchange F S) (sinkBottomPast_inv_cell F S))

/-- The landed `inv` (the source first) is `(Σ_{F,S}).hom` under the strand. -/
theorem srcTopPast_inv_cell (obj : Strand m → B) (x : Strand m) {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (srcTopPast (x := obj x) F S).inv (wrapIso obj [x] (blockInterchange F S)).hom :=
  HEqCell.iso_inv (σ := srcTopPast (x := obj x) F S) (τ := (wrapIso obj [x] (blockInterchange F S)).symm) (srcTopPast_hom_cell obj x F S)

/-! ### The brick under a nest: its strand joins the nest -/

/-- `wrapIso Wl (srcTopPast F S)` (homs; the sink first) is `(wrapIso (Wl ++ [x]) Σ_{F,S}).inv`. -/
theorem wrapIso_srcTopPast_hom_cell (obj : Strand m → B) (Wl : List (Strand m)) (x : Strand m) {y₁ y₂ z₁ z₂ : B}
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (wrapIso obj Wl (srcTopPast (x := obj x) F S)).hom (wrapIso obj (Wl ++ [x]) (blockInterchange F S)).inv :=
  ((wrapIso_cell_congr obj Wl (σ := srcTopPast (x := obj x) F S) (e := (wrapIso obj [x] (blockInterchange F S)).symm)
      (srcTopPast_hom_cell obj x F S)).trans
    (HEqCell.of_eq (wrapIso_symm_hom obj Wl (wrapIso obj [x] (blockInterchange F S))))).trans
    (HEqCell.iso_inv (σ := wrapIso obj (Wl ++ [x]) (blockInterchange F S)) (τ := wrapIso obj Wl (tlComp₂₂ (obj x) (blockInterchange F S)))
      (wrapIso_append_single_cell obj Wl x (blockInterchange F S))).symm

/-- `wrapIso Wl (srcTopPast F S)` (inverses; the source first) is `(wrapIso (Wl ++ [x]) Σ_{F,S}).hom`. -/
theorem wrapIso_srcTopPast_inv_cell (obj : Strand m → B) (Wl : List (Strand m)) (x : Strand m) {y₁ y₂ z₁ z₂ : B}
    (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (wrapIso obj Wl (srcTopPast (x := obj x) F S)).inv (wrapIso obj (Wl ++ [x]) (blockInterchange F S)).hom :=
  ((wrapIso_cell_congr_inv obj Wl (σ := srcTopPast (x := obj x) F S) (e := (wrapIso obj [x] (blockInterchange F S)).symm)
      (srcTopPast_inv_cell obj x F S)).trans
    (HEqCell.of_eq (wrapIso_symm_inv obj Wl (wrapIso obj [x] (blockInterchange F S))))).trans
    (wrapIso_append_single_cell obj Wl x (blockInterchange F S)).symm

/-! ### The per-kind lemmas -/

/-- **srcTopPast, `.inv` reading** (the sink `F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B` on the top pair above the strand `x` first, then the
source `S` inserted at the top; the landed cell is `(srcTopPast F S).hom` under the nest `Wl`; the window's first event `e₁` = the sink).
The brick is `Σ_{F, S}` at the nest `Wl ++ [x]`: first cell `F` (`hy : inputs e₁ = [y₁, y₂]`, `hy' : outputs e₁ = []`), upper cell
`S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂` (`hz : inputs e₂ = []`, `hz' : outputs e₂ = [z₁, z₂]`; all four `rfl`); `G = ρ₀ = []`; `hc : HEq F (cell e₁)`,
`hk : HEq S (gapForm J.obj [] (pcell e₂) [])` (`Letter.heq_gapForm` of the bare source letter of the event). -/
theorem srcTopPast_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl : List (Strand m)) (x : Strand m) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₁) (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₁ ω)
    (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₂) (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₁ l₁ (.ev e₂ l₂ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₂ l₂' (.ev e₁ l₁' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (he₁ : ℓ i.castSucc = e₁) (he₂ : ℓ i.succ = e₂)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR (Wl ++ [x]) [])
    (hα : α.Perm (windowIn (r := r) e₁ e₂ ρ)) (hω : ω.Perm (windowOut (r := r) e₁ e₂ ρ))
    (hin : (windowIn (r := r) e₁ e₂ ρ).Nodup) (hout : (windowOut (r := r) e₁ e₂ ρ).Nodup)
    (disj₁ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂) (disj₂ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁)
    (hs : α = Wl ++ [x] ++ r.inputs e₁ ++ r.inputs e₂) (ht : ω = Wl ++ [x] ++ r.outputs e₁ ++ r.outputs e₂)
    {y₁ y₂ z₁ z₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) (S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (srcTopPast (x := J.obj x) F S)).hom)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = []) (hz : r.inputs e₂ = []) (hz' : r.outputs e₂ = [z₁, z₂])
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq S (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq (Wl ++ [x]) [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout
    disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) F S θ (hθ.trans (wrapIso_srcTopPast_hom_cell J.obj Wl x F S))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; rfl)
    (by rw [hz]; rfl) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂]) hc hk

/-- **srcTopPast, `.hom` reading** (the source `S` first, inserted above the pair; then the sink `F` with the new pair as its rest; the
landed cell is `(srcTopPast F S).inv` — a core's `(srcTopPast F S).symm` — under the nest `Wl`; the window's first event `e₂` = the
source). -/
theorem srcTopPast_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
    (Wl : List (Strand m)) (x : Strand m) {α τ₁ τ₂ ω : List (Strand m)} (p : PWord J r.wordIn α)
    (l₂ : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) α τ₁) (l₁ : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) τ₁ ω)
    (l₁' : Letter J.obj (r.inputs e₁) (r.outputs e₁) (J.pcell e₁) α τ₂) (l₂' : Letter J.obj (r.inputs e₂) (r.outputs e₂) (J.pcell e₂) τ₂ ω)
    (q : PWord J ω r.wordOut)
    (h : (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).events = orderList ℓ) (hn : ∀ s ∈ (p.append (.ev e₂ l₂ (.ev e₁ l₁ q))).stacks, List.Nodup s)
    (h' : (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).events = orderList (swapPos ℓ i))
    (hn' : ∀ s ∈ (p.append (.ev e₁ l₁' (.ev e₂ l₂' q))).stacks, List.Nodup s)
    (hi : i.val = p.events.length) (hf : ℓ i.castSucc = e₂) (hsnd : ℓ i.succ = e₁)
    (ρ : List (Strand m)) (hρ : ρ = wrapListR (Wl ++ [x]) [])
    (hα : α.Perm (windowIn (r := r) e₂ e₁ ρ)) (hω : ω.Perm (windowOut (r := r) e₂ e₁ ρ))
    (hin : (windowIn (r := r) e₂ e₁ ρ).Nodup) (hout : (windowOut (r := r) e₂ e₁ ρ).Nodup)
    (d₁ : ∀ s ∈ r.outputs e₂, s ∉ r.inputs e₁) (d₂ : ∀ s ∈ r.outputs e₁, s ∉ r.inputs e₂)
    (hs : α = Wl ++ [x] ++ r.inputs e₁ ++ r.inputs e₂) (ht : ω = Wl ++ [x] ++ r.outputs e₁ ++ r.outputs e₂)
    {y₁ y₂ z₁ z₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) (S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (srcTopPast (x := J.obj x) F S)).inv)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = []) (hz : r.inputs e₂ = []) (hz' : r.outputs e₂ = [z₁, z₂])
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq S (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq (Wl ++ [x]) [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout
    d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) F S θ (hθ.trans (wrapIso_srcTopPast_inv_cell J.obj Wl x F S))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; rfl)
    (by rw [hz]; rfl) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂]) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
