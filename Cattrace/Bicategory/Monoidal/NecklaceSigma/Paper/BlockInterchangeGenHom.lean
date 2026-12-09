import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.BlockInterchangeGen
import Cattrace.Bicategory.Monoidal.NecklaceSigma.LayoutIndependence

/-!
# The core-instance encoding kit, layer W (module 4n): the blockInterchange kind, GENERAL layout, `.hom` (W4n)

The fwd reading: the UPPER letter first in the route-source word, the core's brick `(wrapIso Wl (Σ c₁ k)).hom`. After the dissolution and the
gap form (as for `.inv`), (Σ-b) `blockInterchange_hom_whiskerRight_braid` turns `Σ_{box, placed}.hom` whiskered by the braid of the box past
the block into the braid whiskering `Σ_{placed, box}.inv`; the placement's casts (`blockInterchange_castConj_cast_fst`), the D-iii move and
the second-argument strand move (`blockInterchange_castConj_strandBelow_snd`, the mirror of the landed first-argument one) bring it to the
window's standard brick `Σ_{cell e₂, placed e₁ ρ}.inv`; the braids are block braid letters (`blockBraidCell_nil_heq`), so Σ-std absorbs
them. Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {n m : ℕ} {r : Routing n m}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Rows: the hom congruence, the bare block braid letter, the second-argument strand move, the cast rows inverted, (Σ-b) -/

/-- Congruence for `(blockInterchange f g).hom`, with the boundaries. -/
theorem blockInterchange_hom_cell_congr {X X₀ X' X₀' Y Y₀ Y' Y₀' : B} (hX : X = X₀) (hX' : X' = X₀') (hY : Y = Y₀) (hY' : Y' = Y₀')
    {f : X ⟶ X'} {f₀ : X₀ ⟶ X₀'} {g : Y ⟶ Y'} {g₀ : Y₀ ⟶ Y₀'} (hf : HEq f f₀) (hg : HEq g g₀) :
    HEqCell (blockInterchange f g).hom (blockInterchange f₀ g₀).hom := by
  subst hX hX' hY hY'; cases eq_of_heq hf; cases eq_of_heq hg; exact HEqCell.refl _

/-- The block braid letter with nothing above is the braid of the two blocks. -/
theorem blockBraidCell_nil_heq (obj : Strand m → B) (σ₁ σ₂ : List (Strand m)) :
    HEq (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂)) (blockBraidCell obj σ₁ σ₂ []) := by
  have s₁ : HEq (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂))
      (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj [])) :=
    heq_of_eq_conj_hom (tensorObj_unit _) (tensorObj_unit _).symm (tensorHom_id_unit_eq _)
  have s₂ : HEq (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj []))
      (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj []))) :=
    heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)
  have s₃ : HEq (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj [])))
      (blockBraidCell obj σ₁ σ₂ []) :=
    heq_of_eq_conj_hom (blockBraid_src_eq obj σ₁ σ₂ []) (blockBraid_tgt_eq obj σ₁ σ₂ []) rfl
  exact s₁.trans (s₂.trans s₃)

/-- The second-argument strand move: `Σ_{f, 𝟙 Z ⊗ k}` is `Σ_{f, k ⊗ 𝟙 Z}` between the braids of `Z` past `k` (QS.3,
`isCast_blockInterchange_braid_snd`; the mirror of `blockInterchange_castConj_strandBelow`). -/
theorem blockInterchange_castConj_strandBelow_snd (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj ((𝟙 X ⊗ₘ braid Z Y) ◁ ((blockInterchange f (k ⊗ₘ 𝟙 Z)).hom ▷ (𝟙 X' ⊗ₘ braid Y' Z)))
      (blockInterchange f (𝟙 Z ⊗ₘ k)).hom :=
  ((blockInterchange_castConj_of_eq_snd f (id_tensorHom_eq_braid_conj Z k)).trans
    (blockInterchange_castConj_comp_snd_right f (braid Z Y) ((k ⊗ₘ 𝟙 Z) ≫ braid Y' Z) (isCast_blockInterchange_braid_snd f))).trans
    ((blockInterchange_castConj_comp_snd_left f (k ⊗ₘ 𝟙 Z) (braid Y' Z) (isCast_blockInterchange_braid_snd f)).whiskerLeft _)

/-- The second-argument strand move, inverses, with the boundaries. -/
theorem blockInterchange_strandBelow_snd_cell_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEqCell (blockInterchange f (𝟙 Z ⊗ₘ k)).inv
      ((𝟙 X ⊗ₘ braid Z Y) ◁ ((blockInterchange f (k ⊗ₘ 𝟙 Z)).inv ▷ (𝟙 X' ⊗ₘ braid Y' Z))) :=
  HEqCell.of_castConj (CastConj.inv
    (W := whiskerLeftIso (𝟙 X ⊗ₘ braid Z Y) (whiskerRightIso (blockInterchange f (k ⊗ₘ 𝟙 Z)) (𝟙 X' ⊗ₘ braid Y' Z)))
    (e := blockInterchange f (𝟙 Z ⊗ₘ k)) (blockInterchange_castConj_strandBelow_snd Z f k))

/-- The first argument's casts vanish, inverses. -/
theorem blockInterchange_cast_fst_cell_inv {X X' Y Y' X₀ X₀' : B} (f : X ⟶ X') (g : Y ⟶ Y') (p : X₀ = X) (q : X' = X₀') :
    HEqCell (blockInterchange (eqToHom p ≫ f ≫ eqToHom q) g).inv (blockInterchange f g).inv :=
  (HEqCell.of_castConj (CastConj.inv
    (W := whiskerRightIso (whiskerLeftIso (eqToHom (congrArg (· ⊗ Y) p)) (blockInterchange f g)) (eqToHom (congrArg (· ⊗ Y') q)))
    (e := blockInterchange (eqToHom p ≫ f ≫ eqToHom q) g) (blockInterchange_castConj_cast_fst f g p q))).trans
    (HEqCell.strip_whisker' _ _ _)

/-- The second argument's casts vanish, inverses. -/
theorem blockInterchange_cast_snd_cell_inv {X X' Y Y' Y₀ Y₀' : B} (f : X ⟶ X') (g : Y ⟶ Y') (p : Y₀ = Y) (q : Y' = Y₀') :
    HEqCell (blockInterchange f (eqToHom p ≫ g ≫ eqToHom q)).inv (blockInterchange f g).inv :=
  (HEqCell.of_castConj (CastConj.inv
    (W := whiskerRightIso (whiskerLeftIso (eqToHom (congrArg (X ⊗ ·) p)) (blockInterchange f g)) (eqToHom (congrArg (X' ⊗ ·) q)))
    (e := blockInterchange f (eqToHom p ≫ g ≫ eqToHom q)) (blockInterchange_castConj_cast_snd f g p q))).trans
    (HEqCell.strip_whisker' _ _ _)

/-- (Σ-b) as cells: `Σ_{f,g}.hom` whiskered by the braid of its outputs is the braid of its inputs whiskering `Σ_{g,f}.inv`
(`blockInterchange_hom_whiskerRight_braid`, LayoutIndependence). -/
theorem blockInterchange_hom_braid_cell {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEqCell ((blockInterchange f g).hom ▷ braid X' Y') (braid X Y ◁ (blockInterchange g f).inv) :=
  (HEqCell.of_eq (blockInterchange_hom_whiskerRight_braid f g)).trans (HEqCell.strip_conj _ _ _)

/-- A braid and its inverse inserted into a right whisker (`braid_braid_eq_id`). -/
theorem HEqCell.whiskerRight_braid_pair {A D X Y : B} {u v : A ⟶ X ⊗ Y} (θ : u ⟶ v) (Q : X ⊗ Y ⟶ D) :
    HEqCell (θ ▷ Q) ((θ ▷ braid X Y) ▷ (braid Y X ≫ Q)) :=
  (HEqCell.whiskerRight rfl
    (heq_of_eq (show Q = braid X Y ≫ (braid Y X ≫ Q) by
      rw [← Bicategory.Strict.assoc, SyllepticMonoidalBicategoryStruct.braid_braid_eq_id, Bicategory.Strict.id_comp])) (HEqCell.refl θ)).trans
    (HEqCell.whiskerRight_comp θ (braid X Y) (braid Y X ≫ Q))

/-! ### The two boundary 1-cells of the hom reading against the braid words -/

/-- The LEFT 1-cell of the hom reading: the inv reading's (`P ≍ P₀ ≫ β₀`), then the braid of the box past the block, the casts, the
braid of the rest past the box, against the braid words. -/
theorem heq_prefix_assembly_hom {A₀ A₀' S₀ S₀' S₁ S₁' S₂ S₃ S₄ S₄' S₅ T W₁ W₂ W₃ W₄ : B}
    {P : A₀ ⟶ S₀} {P₀ : A₀' ⟶ T} {β₀ : T ⟶ S₀'} (hA₀ : A₀ = A₀') (hS₀ : S₀ = S₀') (hP : HEq P (P₀ ≫ β₀))
    {g₁ : S₀ ⟶ S₁} {w₁ : W₁ ⟶ W₂} (e₄ : S₀' = W₁) (e₅ : W₂ = S₁') (hW₁ : S₀ = W₁) (hW₂ : S₁ = W₂) (hg₁ : HEq g₁ w₁)
    (hs₁ : S₁ = S₂) (hs₂ : S₂ = S₃) {g₂ : S₃ ⟶ S₄} {w₂ : W₃ ⟶ W₄} (e₆ : S₁' = W₃) (e₇ : W₄ = S₄') (hW₃ : S₃ = W₃) (hW₄ : S₄ = W₄)
    (hg₂ : HEq g₂ w₂) (hs₃ : S₄ = S₅) :
    HEq (((P ≫ g₁) ≫ (eqToHom hs₁ ≫ eqToHom hs₂)) ≫ (g₂ ≫ eqToHom hs₃))
      (P₀ ≫ (β₀ ≫ ((eqToHom e₄ ≫ (w₁ ≫ eqToHom e₅)) ≫ (eqToHom e₆ ≫ (w₂ ≫ eqToHom e₇))))) := by
  subst hA₀ hS₀ hW₁ hW₂ hs₁ hs₂ hW₃ hW₄ hs₃ e₅ e₇
  cases eq_of_heq hP; cases eq_of_heq hg₁; cases eq_of_heq hg₂
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc, heq_eq_eq]

/-- The RIGHT 1-cell of the hom reading: the braid of the rest back past the box, the casts, the braid of the block back past the box,
then the inv reading's (`Q ≍ β₀ ≫ Q₀`), against the braid words. -/
theorem heq_suffix_assembly_hom {D₀ D₀' S₀ S₀' S₁ S₁' S₂ S₃ S₄ S₅ T T' W₁ W₂ W₃ W₄ : B}
    (ht₃ : S₀ = S₁) {g₂ : S₁ ⟶ S₂} {w₂ : W₃ ⟶ W₄} (e₃ : S₀' = W₃) (e₂ : W₄ = S₁') (hW₃ : S₁ = W₃) (hW₄ : S₂ = W₄) (hg₂ : HEq g₂ w₂)
    (ht₂ : S₂ = S₃) (ht₁ : S₃ = S₄) {g₁ : S₄ ⟶ S₅} {w₁ : W₁ ⟶ W₂} (e₁ : S₁' = W₁) (e₀ : W₂ = T) (hW₁ : S₄ = W₁) (hW₂ : S₅ = W₂)
    (hg₁ : HEq g₁ w₁) {Q : S₅ ⟶ D₀} {β₀ : T ⟶ T'} {Q₀ : T' ⟶ D₀'} (hT : S₅ = T) (hD : D₀ = D₀') (hQ : HEq Q (β₀ ≫ Q₀)) :
    HEq (eqToHom ht₃ ≫ (g₂ ≫ (eqToHom ht₂ ≫ (eqToHom ht₁ ≫ (g₁ ≫ Q)))))
      ((((eqToHom e₃ ≫ (w₂ ≫ eqToHom e₂)) ≫ (eqToHom e₁ ≫ (w₁ ≫ eqToHom e₀))) ≫ β₀) ≫ Q₀) := by
  subst ht₃ hW₃ hW₄ ht₂ ht₁ hW₁ hW₂ hT hD e₃ e₂
  cases eq_of_heq hg₂; cases eq_of_heq hg₁; cases eq_of_heq hQ
  simp only [eqToHom_refl, Bicategory.Strict.id_comp, Bicategory.Strict.comp_id, Bicategory.Strict.assoc, heq_eq_eq]

/-! ### The blockInterchange kind, general layout, `.hom` -/

/-- **blockInterchange, GENERAL layout, `.hom`** (the UPPER letter first in the route-source word). The same data as
`blockInterchange_inv_heq` — nest `Wl`, gap `G`, rest `ρ₀`, the box `c₁` on `x`, the upper letter `k` under the gap's wrappers, the words
`α = Wl ++ [x] ++ (G ++ ins₂ ++ ρ₀)` and `ω`, the window's rest `ρ = wrapListR Wl G ++ ρ₀` — with the letters in the fwd order: `l₂` (the
upper letter, event `e₂`) then `l₁` (the box, event `e₁`) in the source word, `l₁'` then `l₂'` in the target word, so the window's first
event is `e₂` (`hf : ℓ i.castSucc = e₂`, `hsnd : ℓ i.succ = e₁`, `hα : α.Perm (windowIn e₂ e₁ ρ)`, `d₁ : outputs e₂ ∩ inputs e₁ = ∅`,
`d₂` mirror). The core's brick `θ` is the `.hom` of the nest brick (`hθ := HEqCell.refl _`); `hk := Letter.heq_gapForm lG`,
`hc := heq_of_eq_conj_hom _ _ rfl`, `hρ hs ht hx hx' := rfl`. -/
theorem blockInterchange_hom_heq {J : PaperInterp r B} {ℓ : Order n} {i : Pos n} {e₁ e₂ : Ev n} {x x' : Strand m}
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
    (c₁ : J.obj x ⟶ J.obj x') (k : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) ⟶ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀))
    {M M' : B} {a : paperObj J.obj α ⟶ M} {b : M ⟶ paperObj J.obj ω} {a' : paperObj J.obj α ⟶ M'} {b' : M' ⟶ paperObj J.obj ω}
    (θ : a ≫ b ⟶ a' ≫ b') (hθ : HEqCell θ (wrapIso J.obj Wl (blockInterchange c₁ k)).hom)
    (hx : r.inputs e₁ = [x]) (hx' : r.outputs e₁ = [x'])
    (hc : HEq c₁ (J.toInterp.cell e₁)) (hk : HEq k (gapForm J.obj G (J.pcell e₂) ρ₀)) :
    HEq (p.eval ◁ ((α_ a b q.evalBare).inv ≫ (θ ▷ q.evalBare) ≫ (α_ a' b' q.evalBare).hom))
      (swapCellSp (Window.ofWords p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd ρ hα hω hin hout d₁ d₂)) := by
  subst hρ
  -- the objects: paper words against the carrier's arrangements
  have hXin : paperObj J.obj r.wordIn = tensorStrands J.obj r.wordIn := paperObj_eq_tensorStrands J.obj _
  have hXout : paperObj J.obj r.wordOut = tensorStrands J.obj r.wordOut := paperObj_eq_tensorStrands J.obj _
  have hα₀ : paperObj J.obj α = tensorStrands J.obj α := paperObj_eq_tensorStrands J.obj _
  have hω₀ : paperObj J.obj ω = tensorStrands J.obj ω := paperObj_eq_tensorStrands J.obj _
  have hx₀ : J.obj x = tensorStrands J.obj (r.inputs e₁) := by rw [hx]; exact paperObj_eq_tensorStrands J.obj [x]
  have hx₀' : J.obj x' = tensorStrands J.obj (r.outputs e₁) := by rw [hx']; exact paperObj_eq_tensorStrands J.obj [x']
  have hY₀ : paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) = tensorStrands J.obj (G ++ r.inputs e₂ ++ ρ₀) :=
    paperObj_eq_tensorStrands J.obj _
  have hY₀' : paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀) = tensorStrands J.obj (G ++ r.outputs e₂ ++ ρ₀) :=
    paperObj_eq_tensorStrands J.obj _
  have hmidL : wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.inputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hmidR : wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀) = wrapListR Wl G ++ r.outputs e₂ ++ ρ₀ := by
    simp only [wrapListR_eq, List.append_assoc]
  have hYw : wrapObjR J.obj Wl (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hY₀, wrapObjR_tensorStrands, hmidL]
  have hYw' : wrapObjR J.obj Wl (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) := by
    rw [hY₀', wrapObjR_tensorStrands, hmidR]
  have hs₀ : J.obj x ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (r.inputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀) := by
    rw [hx₀, hYw]
  have ht₀ : tensorStrands J.obj (r.outputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀) =
      J.obj x' ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hYw']
  have hsrc : wrapObj J.obj Wl (J.obj x) ⊗ paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) =
      tensorStrands J.obj (Wl ++ r.inputs e₁ ++ (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObj_tensorStrands, ← tensorStrands_append]
  have hsrc' : wrapObj J.obj Wl (J.obj x') ⊗ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀) =
      tensorStrands J.obj (Wl ++ r.outputs e₁ ++ (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObj_tensorStrands, ← tensorStrands_append]
  have htgt : J.obj x ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (r.inputs e₁ ++ wrapListR Wl (G ++ r.inputs e₂ ++ ρ₀)) := by
    rw [hx₀, hY₀, wrapObjR_tensorStrands, ← tensorStrands_append]
  have htgt' : J.obj x' ⊗ wrapObjR J.obj Wl (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)) =
      tensorStrands J.obj (r.outputs e₁ ++ wrapListR Wl (G ++ r.outputs e₂ ++ ρ₀)) := by
    rw [hx₀', hY₀', wrapObjR_tensorStrands, ← tensorStrands_append]
  -- the list equations of the block braid letters (nothing below, nothing above)
  have L₁ : r.inputs e₁ ++ (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) =
      [] ++ (r.inputs e₁ ++ ((r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ [])) := by simp
  have L₂ : [] ++ ((r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.inputs e₁ ++ [])) =
      r.inputs e₂ ++ ((wrapListR Wl G ++ ρ₀) ++ r.inputs e₁) := by simp
  have L₃ : (wrapListR Wl G ++ ρ₀) ++ r.inputs e₁ = [] ++ ((wrapListR Wl G ++ ρ₀) ++ (r.inputs e₁ ++ [])) := by simp
  have L₄ : [] ++ (r.inputs e₁ ++ ((wrapListR Wl G ++ ρ₀) ++ [])) = r.inputs e₁ ++ (wrapListR Wl G ++ ρ₀) := by simp
  have L₅ : r.outputs e₁ ++ (wrapListR Wl G ++ ρ₀) = [] ++ (r.outputs e₁ ++ ((wrapListR Wl G ++ ρ₀) ++ [])) := by simp
  have L₆ : [] ++ ((wrapListR Wl G ++ ρ₀) ++ (r.outputs e₁ ++ [])) = (wrapListR Wl G ++ ρ₀) ++ r.outputs e₁ := by simp
  have L₇ : r.outputs e₂ ++ ((wrapListR Wl G ++ ρ₀) ++ r.outputs e₁) =
      [] ++ ((r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.outputs e₁ ++ [])) := by simp
  have L₈ : [] ++ (r.outputs e₁ ++ ((r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ [])) =
      r.outputs e₁ ++ (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) := by simp
  have L₂' : (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ r.inputs e₁ = [] ++ ((r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.inputs e₁ ++ [])) := by simp
  have L₇' : (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ r.outputs e₁ = [] ++ ((r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ++ (r.outputs e₁ ++ [])) := by simp
  -- Σ-std with the dissolution's braid words, then the box past the block and the rest back past the box
  have hβ₀ := (IsBraidWord.cast J.toInterp.obj hs).comp
    ((gapWordIn_isBraidWord J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)).comp
      ((IsBraidWord.cast J.obj (congrArg (r.inputs e₁ ++ ·) hmidL)).comp
        (IsBraidWord.whiskerLeft_append J.obj (r.inputs e₁) (rotDown_isBraidWord J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀))))
  have hβ₀' := (IsBraidWord.whiskerLeft_append J.obj (r.outputs e₁) (rotUp_isBraidWord J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)).comp
    ((IsBraidWord.cast J.obj (congrArg (r.outputs e₁ ++ ·) hmidR.symm)).comp
      ((gapWordOut_isBraidWord J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀)).comp (IsBraidWord.cast J.toInterp.obj ht.symm)))
  have hγ₂ := (IsBraidWord.cast J.obj L₃).comp
    ((blockBraidCell_isBraidWord J.obj (wrapListR Wl G ++ ρ₀) (r.inputs e₁) []).comp (IsBraidWord.cast J.obj L₄))
  have hγ₂' := (IsBraidWord.cast J.obj L₅).comp
    ((blockBraidCell_isBraidWord J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀) []).comp (IsBraidWord.cast J.obj L₆))
  have hβ := hβ₀.comp (((IsBraidWord.cast J.obj L₁).comp
    ((blockBraidCell_isBraidWord J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) []).comp (IsBraidWord.cast J.obj L₂))).comp
      (IsBraidWord.whiskerLeft_append J.obj (r.inputs e₂) hγ₂))
  have hβ' := ((IsBraidWord.whiskerLeft_append J.obj (r.outputs e₂) hγ₂').comp
    ((IsBraidWord.cast J.obj L₇).comp
      ((blockBraidCell_isBraidWord J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.outputs e₁) []).comp
        (IsBraidWord.cast J.obj L₈)))).comp hβ₀'
  have hW := swapCellSp_ofWords_heq p l₂ l₁ l₁' l₂' q h hn h' hn' hi hf hsnd (wrapListR Wl G ++ ρ₀) hα hω hin hout d₁ d₂ hβ hβ'
  refine ((heq_sigma_suffix p.eval θ (PWord.eval_eq_evalBare q)).symm.trans ?_).trans hW.symm
  -- the brick: dissolved, the wrappers folded into the gap form, the gap form opened between rotDown/rotUp
  have hk' : HEq (wrapHomR J.obj Wl k) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀) :=
    (wrapHomR_heq_congr J.obj Wl hY₀ hY₀' hk).trans (wrapHomR_gapForm_heq J.obj Wl G (J.pcell e₂) ρ₀)
  have hbr : HEqCell (blockInterchange c₁ (wrapHomR J.obj Wl k)).hom
      (blockInterchange (J.toInterp.cell e₁) (gapForm J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)).hom :=
    blockInterchange_hom_cell_congr hx₀ hx₀' hYw hYw' hc hk'
  have hbr₂ := HEqCell.of_castConj
    (blockInterchange_castConj_gapForm (J.toInterp.cell e₁) J.obj (wrapListR Wl G) (J.pcell e₂) ρ₀)
  -- the nest dissolved; the casts inserted at the seam between the cores' objects and the arrangements
  have hD := hθ.trans (wrapIso_dissolve_cell J.obj Wl c₁ k)
  have hA : paperObj J.obj α = wrapObj J.obj Wl (J.obj x) ⊗ paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀) := hD.hA
  have hB : paperObj J.obj ω = wrapObj J.obj Wl (J.obj x') ⊗ paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀) := hD.hB
  have hbrick := hD.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
    (hbr.trans ((HEqCell.strip_whisker hs₀ ht₀ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hbr₂))))))
  -- the step cell against the collapsed form `P'' ◁ (Σ_{box, placed}.hom ▷ Q'')`
  have hcell := (HEqCell.whiskerLeft rfl (heq_comp_eqToHom_hom rfl rfl hA (HEq.refl p.eval))
    ((HEqCell.strip_assoc (θ ▷ q.eval)).trans
      (HEqCell.whiskerRight rfl (heq_eqToHom_comp_hom rfl rfl hB.symm (HEq.refl q.eval)) hbrick))).trans
    ((HEqCell.collapse _ _ _ _ _ _ _).trans (HEqCell.collapse₂ _ _ _ _ _))
  -- the placement's casts, the D-iii move, the rest past the box, the window's placement
  have hs₁ : tensorStrands J.obj (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.inputs e₁) =
      (tensorStrands J.obj (r.inputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.inputs e₁) :=
    congrArg (· ⊗ tensorStrands J.obj (r.inputs e₁)) (tensorStrands_append J.obj _ _)
  have hs₂ : (tensorStrands J.obj (r.inputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.inputs e₁) =
      tensorStrands J.obj (r.inputs e₂) ⊗ (tensorStrands J.obj (wrapListR Wl G ++ ρ₀) ⊗ tensorStrands J.obj (r.inputs e₁)) :=
    tensorObj_assoc _ _ _
  have hs₃ : tensorStrands J.obj (r.inputs e₂) ⊗ (tensorStrands J.obj (r.inputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) =
      tensorStrands J.obj (r.inputs e₂) ⊗ tensorStrands J.obj (r.inputs e₁ ++ (wrapListR Wl G ++ ρ₀)) :=
    congrArg (tensorStrands J.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append J.obj _ _).symm
  have ht₃ : tensorStrands J.obj (r.outputs e₂) ⊗ tensorStrands J.obj (r.outputs e₁ ++ (wrapListR Wl G ++ ρ₀)) =
      tensorStrands J.obj (r.outputs e₂) ⊗ (tensorStrands J.obj (r.outputs e₁) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) :=
    congrArg (tensorStrands J.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append J.obj _ _)
  have ht₂ : tensorStrands J.obj (r.outputs e₂) ⊗ (tensorStrands J.obj (wrapListR Wl G ++ ρ₀) ⊗ tensorStrands J.obj (r.outputs e₁)) =
      (tensorStrands J.obj (r.outputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.outputs e₁) :=
    (tensorObj_assoc _ _ _).symm
  have ht₁ : (tensorStrands J.obj (r.outputs e₂) ⊗ tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.outputs e₁) =
      tensorStrands J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) ⊗ tensorStrands J.obj (r.outputs e₁) :=
    congrArg (· ⊗ tensorStrands J.obj (r.outputs e₁)) (tensorStrands_append J.obj _ _).symm
  have hin₁ := blockInterchange_cast_fst_cell_inv (J.toInterp.cell e₂ ⊗ₘ 𝟙 (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)))
    (J.toInterp.cell e₁) (tensorStrands_append J.obj (r.inputs e₂) (wrapListR Wl G ++ ρ₀)) (tensorStrands_append J.obj (r.outputs e₂) (wrapListR Wl G ++ ρ₀)).symm
  have hin₂ := blockInterchange_tensorHom_id_id_tensorHom_cell_inv (J.toInterp.cell e₂) (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) (J.toInterp.cell e₁)
  have hin₃ := blockInterchange_strandBelow_snd_cell_inv (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) (J.toInterp.cell e₂) (J.toInterp.cell e₁)
  have hin₄ := (blockInterchange_cast_snd_cell_inv (J.toInterp.cell e₂) (J.toInterp.cell e₁ ⊗ₘ 𝟙 (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)))
    (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ ρ₀)) (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀)).symm).symm.trans
    (HEqCell.strip_whisker hs₃ ht₃ _).symm
  have hinner : HEqCell (blockInterchange (placedCell J.obj (J.pcell e₂) (wrapListR Wl G ++ ρ₀)) (J.toInterp.cell e₁)).inv _ :=
    hin₁.trans ((HEqCell.strip_whisker hs₁ ht₁ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
      (hin₂.trans ((HEqCell.strip_whisker hs₂ ht₂ _).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl
        (hin₃.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hin₄))))))))))
  have hstd : HEqCell (blockInterchange (J.toInterp.cell e₂) (placed J.toInterp e₁ (wrapListR Wl G ++ ρ₀))).inv
      (standardSwap J.toInterp e₂ e₁ (wrapListR Wl G ++ ρ₀)) := by
    unfold standardSwap
    exact ((HEqCell.strip_conj _ _ _).trans (HEqCell.strip_whisker _ _ _)).symm
  -- (Σ-b): the box past the block, `Σ_{placed, box}.inv`; the braids and casts collapsed into the boundary 1-cells
  have hcell₂ := hcell.trans (HEqCell.whiskerLeft rfl HEq.rfl ((HEqCell.whiskerRight_braid_pair _ _).trans
    (HEqCell.whiskerRight rfl HEq.rfl (blockInterchange_hom_braid_cell _ _))))
  have hcell₃ := (hcell₂.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whisker_assoc _ _ _))).trans
    (HEqCell.comp_whiskerLeft _ _ _).symm
  have hcell₄ := (hcell₃.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whiskerRight rfl HEq.rfl hinner))).trans
    ((HEqCell.collapse _ _ _ _ _ _ _).trans (HEqCell.collapse _ _ _ _ _ _ _))
  -- the boundary 1-cells of the inv reading
  have hP₀ : HEq p.eval (PWord.toChain p).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval p)
  have hQ₀ : HEq q.eval (PWord.toChain q).eval :=
    heq_of_eq_conj_hom (paperObj_eq_tensorStrands J.obj _).symm (paperObj_eq_tensorStrands J.obj _) (PWord.toChain_eval q)
  have hgIn : HEq (gapBraidIn J.obj Wl (J.obj x) (paperObj J.obj (G ++ r.inputs e₂ ++ ρ₀)))
      (gapWordIn J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀)) :=
    (gapBraidIn_congr J.obj Wl hx₀ hY₀).trans (gapBraidIn_heq J.obj Wl (r.inputs e₁) (G ++ r.inputs e₂ ++ ρ₀))
  have hgOut : HEq (gapBraidOut J.obj Wl (J.obj x') (paperObj J.obj (G ++ r.outputs e₂ ++ ρ₀)))
      (gapWordOut J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀)) :=
    (gapBraidOut_congr J.obj Wl hx₀' hY₀').trans (gapBraidOut_heq J.obj Wl (r.outputs e₁) (G ++ r.outputs e₂ ++ ρ₀))
  have hL₀ := heq_prefix_assembly hXin hα₀ hP₀ hA (congrArg (tensorStrands J.obj) hs) hsrc htgt hgIn hs₀
    (congrArg (tensorStrands J.obj) (congrArg (r.inputs e₁ ++ ·) hmidL))
    (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ r.inputs e₂ ++ ρ₀))
    (𝟙 (tensorStrands J.obj (r.inputs e₁)) ⊗ₘ rotDown J.obj (wrapListR Wl G) (r.inputs e₂) ρ₀)
    (tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm
  have hR₀ := heq_suffix_assembly (tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)))
    (𝟙 (tensorStrands J.obj (r.outputs e₁)) ⊗ₘ rotUp J.obj (wrapListR Wl G) (r.outputs e₂) ρ₀)
    (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ r.outputs e₂ ++ ρ₀)).symm
    (congrArg (tensorStrands J.obj) (congrArg (r.outputs e₁ ++ ·) hmidR.symm)) ht₀ htgt' hsrc' hgOut hB.symm
    (congrArg (tensorStrands J.obj) ht.symm) hω₀ hXout hQ₀
  -- the braids against the block braid letters
  have hg₁ : HEq (braid (tensorStrands J.obj (r.inputs e₁)) (tensorStrands J.obj (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))))
      (blockBraidCell J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) []) :=
    blockBraidCell_nil_heq J.obj _ _
  have hg₁' : HEq (braid (tensorStrands J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀))) (tensorStrands J.obj (r.outputs e₁)))
      (blockBraidCell J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.outputs e₁) []) :=
    blockBraidCell_nil_heq J.obj _ _
  have hγ : HEq (braid (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)) (tensorStrands J.obj (r.inputs e₁)))
      (eqToHom (congrArg (tensorStrands J.obj) L₃) ≫
        (blockBraidCell J.obj (wrapListR Wl G ++ ρ₀) (r.inputs e₁) [] ≫ eqToHom (congrArg (tensorStrands J.obj) L₄))) :=
    heq_eqToHom_comp_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₃))
      (tensorStrands_append J.obj _ _).symm _
      (heq_comp_eqToHom_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₃))
        ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₄.symm)) _ (blockBraidCell_nil_heq J.obj _ _))
  have hγ' : HEq (braid (tensorStrands J.obj (r.outputs e₁)) (tensorStrands J.obj (wrapListR Wl G ++ ρ₀)))
      (eqToHom (congrArg (tensorStrands J.obj) L₅) ≫
        (blockBraidCell J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀) [] ≫ eqToHom (congrArg (tensorStrands J.obj) L₆))) :=
    heq_eqToHom_comp_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₅))
      (tensorStrands_append J.obj _ _).symm _
      (heq_comp_eqToHom_hom ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₅))
        ((tensorStrands_append J.obj _ _).symm.trans (congrArg (tensorStrands J.obj) L₆.symm)) _ (blockBraidCell_nil_heq J.obj _ _))
  have hg₂ := heq_id_tensorHom_congr (tensorStrands J.obj (r.inputs e₂)) (tensorStrands_append J.obj _ _).symm
    (tensorStrands_append J.obj _ _).symm hγ
  have hg₂' := heq_id_tensorHom_congr (tensorStrands J.obj (r.outputs e₂)) (tensorStrands_append J.obj _ _).symm
    (tensorStrands_append J.obj _ _).symm hγ'
  -- assembly
  refine (hcell₄.trans (HEqCell.whiskerLeft hXin ?hL (HEqCell.whiskerRight hXout ?hR hstd))).hθ
  · exact heq_prefix_assembly_hom hXin (tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm hL₀
      (congrArg (tensorStrands J.obj) L₁) (congrArg (tensorStrands J.obj) L₂)
      ((tensorStrands_append J.obj (r.inputs e₁) (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm.trans (congrArg (tensorStrands J.obj) L₁))
      ((tensorStrands_append J.obj (r.inputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.inputs e₁)).symm.trans (congrArg (tensorStrands J.obj) L₂')) hg₁ hs₁ hs₂
      (tensorStrands_append J.obj (r.inputs e₂) ((wrapListR Wl G ++ ρ₀) ++ r.inputs e₁))
      (tensorStrands_append J.obj (r.inputs e₂) (r.inputs e₁ ++ (wrapListR Wl G ++ ρ₀))).symm
      (congrArg (tensorStrands J.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append J.obj (wrapListR Wl G ++ ρ₀) (r.inputs e₁)).symm)
      (congrArg (tensorStrands J.obj (r.inputs e₂) ⊗ ·) (tensorStrands_append J.obj (r.inputs e₁) (wrapListR Wl G ++ ρ₀)).symm) hg₂ hs₃
  · exact heq_suffix_assembly_hom ht₃ (tensorStrands_append J.obj (r.outputs e₂) (r.outputs e₁ ++ (wrapListR Wl G ++ ρ₀)))
      (tensorStrands_append J.obj (r.outputs e₂) ((wrapListR Wl G ++ ρ₀) ++ r.outputs e₁)).symm
      (congrArg (tensorStrands J.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append J.obj (r.outputs e₁) (wrapListR Wl G ++ ρ₀)).symm)
      (congrArg (tensorStrands J.obj (r.outputs e₂) ⊗ ·) (tensorStrands_append J.obj (wrapListR Wl G ++ ρ₀) (r.outputs e₁)).symm) hg₂' ht₂ ht₁
      (congrArg (tensorStrands J.obj) L₇) (congrArg (tensorStrands J.obj) L₈)
      ((tensorStrands_append J.obj (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀)) (r.outputs e₁)).symm.trans (congrArg (tensorStrands J.obj) L₇'))
      ((tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm.trans (congrArg (tensorStrands J.obj) L₈.symm)) hg₁'
      (tensorStrands_append J.obj (r.outputs e₁) (r.outputs e₂ ++ (wrapListR Wl G ++ ρ₀))).symm hXout hR₀

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
