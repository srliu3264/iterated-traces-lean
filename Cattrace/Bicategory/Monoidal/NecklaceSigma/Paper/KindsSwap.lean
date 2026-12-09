import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.KindsTop
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSigma

/-!
# The core-instance encoding kit, layer W (module 4r): the empty-stacking kind sinkSrcSwapAbove (W4r)

`sinkSrcSwapAbove F' S : F' ≫ S ≅ srcEv S W ≫ sinkTopEv z₁ z₂ F'` — a bare sink on the whole stacking followed by a bare source; the brick is
`Σ_{S, F'}` (G1 RESIDUE_R's `castConj_sinkSrcSwapAbove` / `_inv`, …CompatRight/BlockSwapSigma). The per-kind lemmas follow the top kinds'
recipe with the engine at `G = ρ₀ = []`. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem sinkSrcSwapAbove_hom_cell {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (sinkSrcSwapAbove F' S).hom (blockInterchange S F').hom :=
  (HEqCell.of_castConj (castConj_sinkSrcSwapAbove F' S)).trans
    (HEqCell.strip_whisker_of_eq (lunitInv_eqToHom _) (runit_eqToHom _) _)

theorem sinkSrcSwapAbove_inv_cell {W z₁ z₂ : B} (F' : W ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEqCell (sinkSrcSwapAbove F' S).inv (blockInterchange S F').inv :=
  (HEqCell.of_castConj (castConj_sinkSrcSwapAbove_inv F' S)).trans
    (HEqCell.strip_whisker_of_eq (lunitInv_eqToHom _) (runit_eqToHom _) _)

/-! ### The per-kind lemmas -/

/-- **sinkSrcSwapAbove, `.hom`** (the bare sink `F' : W ⟶ unitObj B` on the whole stacking `W` first, then the bare source `S`; after the swap
`S` is inserted below `W` (`srcEv S W`) and `F'` is a top sink pair under `z₁` (`sinkTopEv z₁ z₂ F'`). The brick is `Σ_{S, F'}`: first cell `S`
(`hz : inputs e₁ = []`, `hz' : outputs e₁ = [z₁, z₂]`), upper cell `F'` (`hW₀ : W = tS (inputs e₂)`, `hout₂ : outputs e₂ = []`); `G = ρ₀ = []`;
`hc : HEq S (cell e₁)`, `hk : HEq F' (gapForm J.obj [] (pcell e₂) [])`; the window's first event `e₂`. -/
theorem sinkSrcSwapAbove_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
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
    {z₁ z₂ : Strand m} (S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂) {W : B} (F' : W ⟶ unitObj B)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkSrcSwapAbove F' S)).hom)
    (hz : r.inputs e₁ = []) (hz' : r.outputs e₁ = [z₁, z₂]) (hW₀ : W = tensorStrands J.obj (r.inputs e₂)) (hout₂ : r.outputs e₂ = [])
    (hc : HEq S (J.toInterp.cell e₁)) (hk : HEq F' (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) S F' θ
    (hθ.trans (wrapIso_hom_cell_congr J.obj Wl (unit_tensorObj _).symm (unit_tensorObj _).symm (tensorObj_assoc _ _ _).symm (tensorObj_unit _).symm
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _))
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
      (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)
      ((heq_id_tensorHom_comp_cast _ _ (runit_eqToHom _)).trans
        (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _))) (sinkSrcSwapAbove_hom_cell F' S).hθ))
    (by rw [hz]; exact paperObj_eq_tensorStrands J.obj []) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂])
    (hW₀.trans (congrArg _ (by simp))) (by rw [hout₂]; rfl) hc hk

/-- **sinkSrcSwapAbove, `.inv`** (the source `S` first; the window's first event `e₁`). -/
theorem sinkSrcSwapAbove_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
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
    {z₁ z₂ : Strand m} (S : unitObj B ⟶ J.obj z₁ ⊗ J.obj z₂) {W : B} (F' : W ⟶ unitObj B)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkSrcSwapAbove F' S)).inv)
    (hz : r.inputs e₁ = []) (hz' : r.outputs e₁ = [z₁, z₂]) (hW₀ : W = tensorStrands J.obj (r.inputs e₂)) (hout₂ : r.outputs e₂ = [])
    (hc : HEq S (J.toInterp.cell e₁)) (hk : HEq F' (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) S F' θ
    (hθ.trans (wrapIso_inv_cell_congr J.obj Wl (unit_tensorObj _).symm (unit_tensorObj _).symm (tensorObj_assoc _ _ _).symm (tensorObj_unit _).symm
      (heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _))
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
      (heq_cast_conj_1cell (lunitInv_eqToHom _) (assoc_eqToHom _ _ _) _)
      ((heq_id_tensorHom_comp_cast _ _ (runit_eqToHom _)).trans
        (heq_of_eq_conj_hom (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _).symm (id_id_tensorHom_eq _ _ _))) (sinkSrcSwapAbove_inv_cell F' S).hθ))
    (by rw [hz]; exact paperObj_eq_tensorStrands J.obj []) (by rw [hz']; exact paperObj_eq_tensorStrands J.obj [z₁, z₂])
    (hW₀.trans (congrArg _ (by simp))) (by rw [hout₂]; rfl) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
