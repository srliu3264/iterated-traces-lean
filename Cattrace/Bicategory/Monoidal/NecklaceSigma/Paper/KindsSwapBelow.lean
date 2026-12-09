import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.IdiomFirst
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSigma

/-!
# The core-instance encoding kit, layer W (module 4r'): the empty-stacking kind sinkSrcSwapBelow (W4r')

`sinkSrcSwapBelow F S' : F ≫ S' ≅ srcTopEv y₁ y₂ S' ≫ sinkEv F z` — a bare sink `F` on the pair (the whole stacking) followed by a bare
source `S'` into the empty stacking, against the source created above the pair and then the sink with the rest `z`. The brick is
`Σ_{F, S'}` read backwards (G1 RESIDUE_R's `castConj_sinkSrcSwapBelow` / `_inv`, …CompatRight/BlockSwapSigma): the landed `hom` (the sink
first) is `Σ_{F,S'}.inv`, the landed `inv` (the source first) is `Σ_{F,S'}.hom` — the same flip as `boxTopSrcCell`. The per-kind lemmas
follow KindsSwap's recipe with the engine at `G = ρ₀ = []`, the nest congruence by the composite-level `wrapIso_cell_congr`. Twin of
`sinkSrcSwapAbove` (KindsSwap). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The landed `hom` of `sinkSrcSwapBelow F S'` (the sink first) is `(Σ_{F,S'}).inv` under `HEqCell`. -/
theorem sinkSrcSwapBelow_hom_cell {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    HEqCell (sinkSrcSwapBelow F S').hom (blockInterchange F S').inv :=
  (HEqCell.of_castConj (castConj_sinkSrcSwapBelow F S')).trans
    (HEqCell.strip_whisker_of_eq (runitInv_eqToHom _) (lunit_eqToHom _) _)

/-- The landed `inv` (the source first) is `(Σ_{F,S'}).hom`. -/
theorem sinkSrcSwapBelow_inv_cell {y₁ y₂ z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S' : unitObj B ⟶ z) :
    HEqCell (sinkSrcSwapBelow F S').inv (blockInterchange F S').hom :=
  (HEqCell.of_castConj (castConj_sinkSrcSwapBelow_inv F S')).trans
    (HEqCell.strip_whisker_of_eq (runitInv_eqToHom _) (lunit_eqToHom _) _)

/-! ### The per-kind lemmas -/

/-- **sinkSrcSwapBelow, `.inv` reading** (the bare sink `F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B` on the pair first, then the bare source `S'`;
the landed cell is `(sinkSrcSwapBelow F S').hom` under the nest; the window's first event `e₁` = the sink). The brick is `Σ_{F, S'}`: first
cell `F` (`hy : inputs e₁ = [y₁, y₂]`, `hy' : outputs e₁ = []`), upper cell `S'` (`hin₂ : inputs e₂ = []`, `hZ₀ : Z = tS (outputs e₂)`);
`G = ρ₀ = []`; `hc : HEq F (cell e₁)`, `hk : HEq S' (gapForm J.obj [] (pcell e₂) [])`. -/
theorem sinkSrcSwapBelow_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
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
    {y₁ y₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) {Z : B} (S' : unitObj B ⟶ Z)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkSrcSwapBelow F S')).hom)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = []) (hin₂ : r.inputs e₂ = []) (hZ₀ : Z = tensorStrands J.obj (r.outputs e₂))
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq S' (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) F S' θ
    ((hθ.trans (HEqCell.of_eq (wrapIso_symm_inv J.obj Wl (sinkSrcSwapBelow F S')).symm)).trans
      (wrapIso_cell_congr_inv J.obj Wl (σ := (sinkSrcSwapBelow F S').symm) (e := blockInterchange F S') (sinkSrcSwapBelow_hom_cell F S')))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; rfl)
    (by rw [hin₂]; rfl) (hZ₀.trans (congrArg _ (by simp))) hc hk

/-- **sinkSrcSwapBelow, `.hom` reading** (the bare source `S'` first, above the pair; the landed cell is `(sinkSrcSwapBelow F S').inv` under
the nest — LB's B64_3; the window's first event `e₂` = the source). -/
theorem sinkSrcSwapBelow_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n}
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
    {y₁ y₂ : Strand m} (F : J.obj y₁ ⊗ J.obj y₂ ⟶ unitObj B) {Z : B} (S' : unitObj B ⟶ Z)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkSrcSwapBelow F S')).inv)
    (hy : r.inputs e₁ = [y₁, y₂]) (hy' : r.outputs e₁ = []) (hin₂ : r.inputs e₂ = []) (hZ₀ : Z = tensorStrands J.obj (r.outputs e₂))
    (hc : HEq F (J.toInterp.cell e₁)) (hk : HEq S' (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) F S' θ
    ((hθ.trans (HEqCell.of_eq (wrapIso_symm_hom J.obj Wl (sinkSrcSwapBelow F S')).symm)).trans
      (wrapIso_cell_congr J.obj Wl (σ := (sinkSrcSwapBelow F S').symm) (e := blockInterchange F S') (sinkSrcSwapBelow_inv_cell F S')))
    (by rw [hy]; exact paperObj_eq_tensorStrands J.obj [y₁, y₂]) (by rw [hy']; rfl)
    (by rw [hin₂]; rfl) (hZ₀.trans (congrArg _ (by simp))) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
