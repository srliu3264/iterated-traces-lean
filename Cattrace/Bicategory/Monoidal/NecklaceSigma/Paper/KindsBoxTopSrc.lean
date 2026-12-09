import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestUnitor
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1

/-!
# The core-instance encoding kit, layer W (module 4y): the top-source kind boxTopSrc (W4y)

The RES core lands this swap with no named brick (G1 RS, rcl25M4, rcgStep119/120): the inline composite
`α⁻¹ ≪≫ (runitInvNaturality c ▷ (𝟙 x' ⊗ S)) ≪≫ α ≪≫ (runitInv x ◁ (Σ_{c,S}).symm) ≪≫ α⁻¹` — the box `c` first, then the top source `S` on
`x'`, against the top source on `x` then the box with the source's strands as its rest. Named `boxTopSrcCell c S` (definitionally the
cores' literal), its `hom` is `(Σ_{c,S}).inv` under `HEqCell` (the box first = the inv reading) and its `inv` is `(Σ_{c,S}).hom`.
Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The cores' hand brick of the boxTopSrc swap: the box `c` then the top source `S` on `x'`, against the top source on `x` then the box
with the source's strands as its rest. -/
noncomputable def boxTopSrcCell {x x' Y : B} (c : x ⟶ x') (S : unitObj B ⟶ Y) :
    c ≫ (runitInv x' ≫ (𝟙 x' ⊗ₘ S)) ≅ (runitInv x ≫ (𝟙 x ⊗ₘ S)) ≫ (c ⊗ₘ 𝟙 Y) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (runitInvNaturality c) (𝟙 x' ⊗ₘ S) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv x) (blockInterchange c S).symm ≪≫ (α_ _ _ _).symm

/-- `boxTopSrcCell c S` is `(Σ_{c,S}).inv` under `HEqCell` (the casts: associators, `runitInvNaturality`, `runitInv`). -/
theorem boxTopSrcCell_hom_cell {x x' Y : B} (c : x ⟶ x') (S : unitObj B ⟶ Y) :
    HEqCell (boxTopSrcCell c S).hom (blockInterchange c S).inv :=
  (HEqCell.strip_cast_left (IsCastIso.associator _ _ _).inv _).trans
    ((HEqCell.strip_cast_left (IsCast.whiskerRight ⟨_, runitInvNaturality_hom_eqToHom c⟩ _) _).trans
      ((HEqCell.strip_cast_left (IsCastIso.associator _ _ _) _).trans
        ((HEqCell.strip_cast_right _ (IsCastIso.associator _ _ _).inv).trans
          (HEqCell.strip_whiskerLeft_of_eq (runitInv_eqToHom x) _))))

/-- Its inverse is `(Σ_{c,S}).hom`. -/
theorem boxTopSrcCell_inv_cell {x x' Y : B} (c : x ⟶ x') (S : unitObj B ⟶ Y) :
    HEqCell (boxTopSrcCell c S).inv (blockInterchange c S).hom :=
  HEqCell.iso_inv (σ := boxTopSrcCell c S) (τ := (blockInterchange c S).symm) (boxTopSrcCell_hom_cell c S)

/-! ### The kind lemmas (engine instances; `G = ρ₀ = []`, the box `c` on one strand, the top source `S` with no inputs) -/

/-- **boxTopSrc, `.inv`** (the box first; the window's first event `e₁`): the cores' `boxTopSrcCell c S` under the frame whiskers and the
nest `Wl`, against the Σ-standard cell of the window. The brick's `hom` is the `.inv` reading. -/
theorem boxTopSrc_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' : Strand m}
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
    (c : J.obj x ⟶ J.obj x') {Y : B} (S : unitObj B ⟶ Y)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (boxTopSrcCell c S)).hom)
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x']) (hin₂ : r.inputs e₂ = []) (hY₀ : Y = tensorStrands J.obj (r.outputs e₂))
    (hc : HEq c (J.toInterp.cell e₁)) (hk : HEq S (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) c S θ
    ((hθ.trans (HEqCell.of_eq (wrapIso_symm_inv J.obj Wl (boxTopSrcCell c S)).symm)).trans
      (wrapIso_inv_cell_congr J.obj Wl (tensorObj_unit _).symm rfl (tensorObj_unit _).symm rfl
        (heq_cast_comp_1cell (runitInv_eqToHom _) _) HEq.rfl
        (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
        (heq_cast_comp_1cell (runitInv_eqToHom _) _) (boxTopSrcCell_hom_cell c S).hθ))
    (by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]) (by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x'])
    (by rw [hin₂]; rfl) (hY₀.trans (congrArg _ (by simp))) hc hk

/-- **boxTopSrc, `.hom`** (the top source first; the window's first event `e₂`): the brick's `inv` is the `.hom` reading. -/
theorem boxTopSrc_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' : Strand m}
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
    (c : J.obj x ⟶ J.obj x') {Y : B} (S : unitObj B ⟶ Y)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (boxTopSrcCell c S)).inv)
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x']) (hin₂ : r.inputs e₂ = []) (hY₀ : Y = tensorStrands J.obj (r.outputs e₂))
    (hc : HEq c (J.toInterp.cell e₁)) (hk : HEq S (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) c S θ
    ((hθ.trans (HEqCell.of_eq (wrapIso_symm_hom J.obj Wl (boxTopSrcCell c S)).symm)).trans
      (wrapIso_hom_cell_congr J.obj Wl (tensorObj_unit _).symm rfl (tensorObj_unit _).symm rfl
        (heq_cast_comp_1cell (runitInv_eqToHom _) _) HEq.rfl
        (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _))
        (heq_cast_comp_1cell (runitInv_eqToHom _) _) (boxTopSrcCell_inv_cell c S).hθ))
    (by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]) (by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x'])
    (by rw [hin₂]; rfl) (hY₀.trans (congrArg _ (by simp))) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
