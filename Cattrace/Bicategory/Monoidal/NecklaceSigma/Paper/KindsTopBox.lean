import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestTop

/-!
# The core-instance encoding kit, layer W (module 4u): the top-box kind sinkTopBoxTop (W4u)

The cores land this swap with no named brick: the hand composite `α ≪≫ ((𝟙 x ⊗ F) ◁ (runitNat P)⁻¹) ≪≫ α⁻¹ ≪≫ (Σ_{P,F} ▷ runit x') ≪≫ α`
(rcL_sideB step 32, BridgeBSlotSteps3) — `Σ_{P,F}` between the cast `runitNat P` (Quasistrict) and the unitor of `x'`. Named here as
`sinkTopBoxTopCell P F` (definitionally the cores' literal), it is `Σ_{P,F}` under `HEqCell`, and the per-kind lemmas follow the top kinds'
recipe. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The cores' hand brick of the sinkTopBoxTop swap: the top sink `F` on `x` then the box `P`, against the box with the sink's strands as
its rest then the top sink on `x'`. -/
noncomputable def sinkTopBoxTopCell {x x' Y : B} (P : x ⟶ x') (F : Y ⟶ unitObj B) :
    ((𝟙 x ⊗ₘ F) ≫ runit x) ≫ P ≅ (P ⊗ₘ 𝟙 Y) ≫ ((𝟙 x' ⊗ₘ F) ≫ runit x') :=
  α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 x ⊗ₘ F) (runitNat P).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (blockInterchange P F) (runit x') ≪≫ α_ _ _ _

theorem sinkTopBoxTopCell_hom_cell {x x' Y : B} (P : x ⟶ x') (F : Y ⟶ unitObj B) :
    HEqCell (sinkTopBoxTopCell P F).hom (blockInterchange P F).hom :=
  (HEqCell.strip_cast_left (IsCastIso.associator _ _ _) _).trans
    ((HEqCell.strip_cast_left (IsCast.whiskerLeft _ (isCast_runitNat P).inv) _).trans
      ((HEqCell.strip_cast_left (IsCastIso.associator _ _ _).inv _).trans
        ((HEqCell.strip_cast_right _ (IsCastIso.associator _ _ _)).trans
          (HEqCell.strip_whiskerRight_of_eq (runit_eqToHom x') _))))

theorem sinkTopBoxTopCell_inv_cell {x x' Y : B} (P : x ⟶ x') (F : Y ⟶ unitObj B) :
    HEqCell (sinkTopBoxTopCell P F).inv (blockInterchange P F).inv :=
  HEqCell.iso_inv (σ := sinkTopBoxTopCell P F) (τ := blockInterchange P F) (sinkTopBoxTopCell_hom_cell P F)

/-! ### The per-kind lemmas -/

/-- **sinkTopBoxTop, `.hom`** (the top sink `F` on the strand `x` first, then the top box `P` on `x`; after the swap the box acts with the sink's
strands as its rest and the sink is a top sink on `x'`). The brick is the cores' hand composite `sinkTopBoxTopCell P F` = `Σ_{P, F}` between
`runitNat` and the unitor of `x'`; `G = ρ₀ = []`, `hx hx'` the box's strand, `hY₀ : Y = tS (inputs e₂)`, `hout₂ : outputs e₂ = []`,
`hk : HEq F (gapForm J.obj [] (pcell e₂) [])` = `Letter.heq_gapForm` of the bare sink letter; the window's first event `e₂`. -/
theorem sinkTopBoxTop_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' : Strand m}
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
    (P : J.obj x ⟶ J.obj x') {Y : B} (F : Y ⟶ unitObj B)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkTopBoxTopCell P F)).hom)
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x']) (hY₀ : Y = tensorStrands J.obj (r.inputs e₂)) (hout₂ : r.outputs e₂ = [])
    (hc : HEq P (J.toInterp.cell e₁)) (hk : HEq F (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) :=
  sigmaBrick_hom_heq Wl [] [] p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout d₁ d₂ (hs.trans (by simp)) (ht.trans (by simp)) P F θ
    (hθ.trans (wrapIso_hom_cell_congr J.obj Wl rfl (tensorObj_unit _).symm rfl (tensorObj_unit _).symm
      (heq_comp_cast_1cell (runit_eqToHom _) _)
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _)) HEq.rfl
      (heq_comp_cast_1cell (runit_eqToHom _) _) (sinkTopBoxTopCell_hom_cell P F).hθ))
    (by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]) (by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x'])
    (hY₀.trans (congrArg _ (by simp))) (by rw [hout₂]; rfl) hc hk

/-- **sinkTopBoxTop, `.inv`** (the box first; the window's first event `e₁`). -/
theorem sinkTopBoxTop_inv_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' : Strand m}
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
    (P : J.obj x ⟶ J.obj x') {Y : B} (F : Y ⟶ unitObj B)
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (sinkTopBoxTopCell P F)).inv)
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x']) (hY₀ : Y = tensorStrands J.obj (r.inputs e₂)) (hout₂ : r.outputs e₂ = [])
    (hc : HEq P (J.toInterp.cell e₁)) (hk : HEq F (gapForm J.obj [] (J.pcell e₂) [])) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ hα hω hin hout disj₁ disj₂)) :=
  sigmaBrick_inv_heq Wl [] [] p l₁ l₂ l₂' l₁' q h hn h' hn' hi he₁ he₂ ρ (hρ.trans (List.append_nil _).symm) hα hω hin hout disj₁ disj₂ (hs.trans (by simp)) (ht.trans (by simp)) P F θ
    (hθ.trans (wrapIso_inv_cell_congr J.obj Wl rfl (tensorObj_unit _).symm rfl (tensorObj_unit _).symm
      (heq_comp_cast_1cell (runit_eqToHom _) _)
      (heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _)) HEq.rfl
      (heq_comp_cast_1cell (runit_eqToHom _) _) (sinkTopBoxTopCell_inv_cell P F).hθ))
    (by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]) (by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x'])
    (hY₀.trans (congrArg _ (by simp))) (by rw [hout₂]; rfl) hc hk

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
