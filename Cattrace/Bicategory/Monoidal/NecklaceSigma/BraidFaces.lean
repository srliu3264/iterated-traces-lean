import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc2
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts

/-!
# The Σ-commutation library, part 9: the other faces of the braid slide (`star_bottom`, `star_in`; the chain of faces)
(G4 hand, 2026-10-31; the design check in `W3_handglue/sigma_pilot2/NOTE.md`, dated section.) `BraidSlide`'s `star_core` is the TOP face of
a braid-separated Σ-step pair: the moved event in the first slot of the Σ, the partner ABOVE both bundles of the crossing, in the second slot.
The partner may also sit BELOW both bundles (BOTTOM) or inside the bundle the moved event passes (IN). This module is the family's other
faces, over the same `nestComp₂₂` / `nestHom` geometry and the same `braidSlide_nest_lift`:

* **BOTTOM** (`star_bottom`): the partner `g : Y ⟶ Y'` is static in the FIRST slot; the moved event's letter is the whole second slot,
  `k₁ : N₁ ⟶ N₁'` before the crossing and `k₂ : N₂ ⟶ N₂'` after it, and the crossing lives INSIDE the second slot: `c₁ : N₁ ⟶ N₂` (before the
  moved letter), `c₂ : N₁' ⟶ N₂'` (after it), the slide `k₁ ≫ c₂ = c₁ ≫ k₂` (QS.2: `Word.transport`'s cast for a box, the jump's cast for a
  source), `Σ_{g,cᵢ}` casts (`isCast_blockInterchange_eval_snd`). The flat core is GM2b on the two factorizations of the slide
  (`braidSlide_flat_core_snd`, the mirror of `braidSlide_flat_core₂`); no strand law: the strands below `g` are the common nesting of the
  crossing letters `nestHom P (𝟙 Y ⊗ₘ c)` and of the atoms, so `braidSlide_nest_lift` finishes. The kind of the moved event does not enter.
* the **chain of faces** (`CastConj.whisker_chain`, and the square's outer glue `CastConj.splice_chain` from the chained faces to the
  engine's spliced cells; `CastConj.id_whiskerLeft_castConj` for a side without crossing letters): a head whose two atoms are separated by several crossing letters is the chain of one face
  per letter through the intermediate atoms (the emitter spells them at the intermediate words); the faces' conclusions
  `CastConj (σ₁ ▷ c₂ᵃ) (c₁ᵃ ◁ σₘ)`, `CastConj (σₘ ▷ c₂ᵇ) (c₁ᵇ ◁ σ₂)` compose to `CastConj (σ₁ ▷ (c₂ᵃ ≫ c₂ᵇ)) ((c₁ᵃ ≫ c₁ᵇ) ◁ σ₂)` by the whisker
  re-associations of `BraidTransport` and `Erase`.
* **IN** (`star_in`): the partner sits inside the bundle the moved event passes; the slots exchange and the Σ flips. The flat core is (F')
  `interchanger_inv_whiskerRight_braid` (`QuasistrictInterchanger`) on the two bundle letters `u : Z ⟶ Z'`, `v : W ⟶ W'` with the passive top
  `T` carried along (`braidSlide_flat_core_in`: `− ⊗ 𝟙 T` on the conjugacy by `map₂_prod_id_castConj`, the whiskers taken out of `map₂` by
  `tensorRight_map₂_whiskerLeft/Right`, the casts stripped by `CastConj.strip`, the strand law `interchanger_tensorHom_id_heq` on both atoms
  and its `inv` form `heq_map₂_interchanger_inv_tensorHom_id`, the braid letter's associator casts `heq_braid_tensorHom_id_assoc`); the depth
  by `sigma_nest_heq` (side 2) and its `inv`-orientation twin `sigma_nest_heq_inv` (side 1, where the engine's cell is `blockInterchange … .hom`),
  the rest as `star_core` (`CastConj.of_heq` transports, `nestComp₂₂_castConj_nestMap₂`, `braidSlide_nest_lift`). No slide hypothesis: (F')
  carries the braid's naturality; the braid letters enter by rows against `a• ⊙ (b_{Z,W} ⊗ 𝟙 T) ⊙ a`.

`SIGMA_LIB.md`; the rows per kind are those of `star_core` (`CELL_NORMALIZE`), the partner's in the first slot here.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

/-! ## §1 The chain of faces (strict bicategories) -/

section Chain

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- **The chain of two faces.** From `CastConj (σ₁ ▷ c₂ᵃ) (c₁ᵃ ◁ σₘ)` and `CastConj (σₘ ▷ c₂ᵇ) (c₁ᵇ ◁ σ₂)` (two braid-separated faces with the
common intermediate atom `σₘ`) to `CastConj (σ₁ ▷ (c₂ᵃ ≫ c₂ᵇ)) ((c₁ᵃ ≫ c₁ᵇ) ◁ σ₂)`: the head across the composite crossing. -/
theorem CastConj.whisker_chain {a a' a'' b c d : B} {s₁ t₁ : a ⟶ b} {σ₁ : s₁ ⟶ t₁} {c₂a : b ⟶ c} {c₁a : a ⟶ a'}
    {sm tm : a' ⟶ c} {σm : sm ⟶ tm} {c₂b : c ⟶ d} {c₁b : a' ⟶ a''} {s₂ t₂ : a'' ⟶ d} {σ₂ : s₂ ⟶ t₂}
    (ha : CastConj (σ₁ ▷ c₂a) (c₁a ◁ σm)) (hb : CastConj (σm ▷ c₂b) (c₁b ◁ σ₂)) :
    CastConj (σ₁ ▷ (c₂a ≫ c₂b)) ((c₁a ≫ c₁b) ◁ σ₂) := by
  have e₁ : CastConj (σ₁ ▷ (c₂a ≫ c₂b)) ((σ₁ ▷ c₂a) ▷ c₂b) := CastConj.whiskerRight_whiskerRight σ₁ c₂a c₂b
  have e₂ : CastConj ((σ₁ ▷ c₂a) ▷ c₂b) ((c₁a ◁ σm) ▷ c₂b) := ha.whiskerRight c₂b
  have e₃ : CastConj ((c₁a ◁ σm) ▷ c₂b) (c₁a ◁ (σm ▷ c₂b)) := CastConj.symm (CastConj.whiskerLeft_whiskerRight c₁a σm c₂b)
  have e₄ : CastConj (c₁a ◁ (σm ▷ c₂b)) (c₁a ◁ (c₁b ◁ σ₂)) := hb.whiskerLeft c₁a
  have e₅ : CastConj (c₁a ◁ (c₁b ◁ σ₂)) ((c₁a ≫ c₁b) ◁ σ₂) := CastConj.symm (CastConj.whiskerLeft_whiskerLeft c₁a c₁b σ₂)
  exact e₅.trans (e₄.trans (e₃.trans (e₂.trans e₁)))

omit [Bicategory.Strict B] in
/-- Casts on both sides of a conjugacy are stripped: `CastConj (e ≫ W ≫ e') (e'' ≫ θ ≫ e''') → CastConj W θ`. -/
theorem CastConj.strip {X Y : B} {s t s' t' s₀ t₀ s₀' t₀' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'}
    {p : s₀ = s} {q : t = t₀} {p' : s₀' = s'} {q' : t' = t₀'}
    (h : CastConj (eqToHom p ≫ W ≫ eqToHom q) (eqToHom p' ≫ θ ≫ eqToHom q')) : CastConj W θ := by
  have h₁ : CastConj W (eqToHom p ≫ W ≫ eqToHom q) :=
    CastConj.comp_left (IsCast.eqToHom _) ((CastConj.refl _).comp_right (IsCast.eqToHom _))
  have h₂ : CastConj θ (eqToHom p' ≫ θ ≫ eqToHom q') :=
    CastConj.comp_left (IsCast.eqToHom _) ((CastConj.refl _).comp_right (IsCast.eqToHom _))
  exact (CastConj.of_both h₂.symm (h.trans h₁).symm).symm

/-- `𝟙 a ◁ θ` is conjugate to `θ` (the unitors are casts). -/
theorem CastConj.id_whiskerLeft_castConj {a b : B} {s t : a ⟶ b} (θ : s ⟶ t) : CastConj ((𝟙 a : a ⟶ a) ◁ θ) θ := by
  rw [Bicategory.id_whiskerLeft]
  exact CastConj.symm (CastConj.comp_left (IsCastIso.leftUnitor _) ((CastConj.refl _).comp_right (IsCastIso.leftUnitor _).inv))

omit [Bicategory.Strict B] in
/-- A cast conjugate of a cast is a cast. -/
theorem isCast_of_castConj {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) (hW : IsCast W) :
    IsCast θ := by
  obtain ⟨p, q, e⟩ := h
  rw [e]
  exact IsCast.comp (IsCast.eqToHom _) (IsCast.comp hW (IsCast.eqToHom _))

/-- **The square's outer glue for a chain of faces.** From `CastConj (σ₁ ▷ c₂) (c₁ ◁ σ₂)` (the chained faces: `c₂` the crossing letters
after the pair on side 1, `c₁` those before the pair on side 2) to the engine's spliced cells `(α_).inv ≫ σ₁ ▷ rest₀ ≫ (α_).hom` with
`rest₀ = c₂ ≫ tail` and `c₁ ◁ ((α_).inv ≫ σ₂ ▷ tail ≫ (α_).hom)`. -/
theorem CastConj.splice_chain {X Y Y' Z X'' m m' n n' : B} {a₁ : X ⟶ m} {b₁ : m ⟶ Y} {a₁' : X ⟶ m'} {b₁' : m' ⟶ Y}
    {σ₁ : a₁ ≫ b₁ ⟶ a₁' ≫ b₁'} {c₂ : Y ⟶ Y'} {c₁ : X ⟶ X''} {a₂ : X'' ⟶ n} {b₂ : n ⟶ Y'} {a₂' : X'' ⟶ n'} {b₂' : n' ⟶ Y'}
    {σ₂ : a₂ ≫ b₂ ⟶ a₂' ≫ b₂'} (tail : Y' ⟶ Z) (rest₀ : Y ⟶ Z) (hr : rest₀ = c₂ ≫ tail) (h : CastConj (σ₁ ▷ c₂) (c₁ ◁ σ₂)) :
    CastConj ((α_ a₁ b₁ rest₀).inv ≫ σ₁ ▷ rest₀ ≫ (α_ a₁' b₁' rest₀).hom)
      (c₁ ◁ ((α_ a₂ b₂ tail).inv ≫ σ₂ ▷ tail ≫ (α_ a₂' b₂' tail).hom)) := by
  subst hr
  have h₀ : CastConj (σ₁ ▷ (c₂ ≫ tail)) ((α_ a₁ b₁ (c₂ ≫ tail)).inv ≫ σ₁ ▷ (c₂ ≫ tail) ≫ (α_ a₁' b₁' (c₂ ≫ tail)).hom) :=
    CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))
  have h₁ : CastConj (σ₁ ▷ (c₂ ≫ tail)) ((σ₁ ▷ c₂) ▷ tail) := CastConj.whiskerRight_whiskerRight σ₁ c₂ tail
  have h₂ : CastConj ((σ₁ ▷ c₂) ▷ tail) ((c₁ ◁ σ₂) ▷ tail) := h.whiskerRight tail
  have h₃ : CastConj ((c₁ ◁ σ₂) ▷ tail) (c₁ ◁ (σ₂ ▷ tail)) := CastConj.symm (CastConj.whiskerLeft_whiskerRight c₁ σ₂ tail)
  have h₄ : CastConj (c₁ ◁ (σ₂ ▷ tail)) (c₁ ◁ ((α_ a₂ b₂ tail).inv ≫ σ₂ ▷ tail ≫ (α_ a₂' b₂' tail).hom)) :=
    CastConj.whiskerLeft c₁
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _)))
  exact CastConj.of_both h₀ (h₄.trans (h₃.trans (h₂.trans h₁)))

end Chain

namespace MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §2 BOTTOM: the partner below both bundles -/

/-- **GM2b on the two factorizations of a slide in the second slot**: for the static `g : Y ⟶ Y'` in the first slot, a letter `k₁ ≫ c₂ = c₁ ≫ k₂`
in the second slot whose crossings `cᵢ` have `Σ_{g,cᵢ}` casts, `Σ_{g,k₁}⁻¹ ▷ (𝟙 Y' ⊗ c₂)` is conjugate to `(𝟙 Y ⊗ c₁) ◁ Σ_{g,k₂}⁻¹`
(the mirror of `braidSlide_flat_core₂`). -/
theorem braidSlide_flat_core_snd {Y Y' N₁ N₂ N₁' N₂' : B} (g : Y ⟶ Y') (c₁ : N₁ ⟶ N₂) (c₂ : N₁' ⟶ N₂') (k₁ : N₁ ⟶ N₁')
    (k₂ : N₂ ⟶ N₂') (hslide : k₁ ≫ c₂ = c₁ ≫ k₂)
    (hc₁ : IsCastIso (blockInterchange g c₁)) (hc₂ : IsCastIso (blockInterchange g c₂)) :
    CastConj ((blockInterchange g k₁).inv ▷ (𝟙 Y' ⊗ₘ c₂)) ((𝟙 Y ⊗ₘ c₁) ◁ (blockInterchange g k₂).inv) := by
  have g1 := blockInterchange_comp_right_castConj g c₁ k₂
  have g2 := blockInterchange_comp_right_castConj g k₁ c₂
  have g3 := blockInterchange_congr (rfl : g = g) hslide
  have a1 : CastConj ((𝟙 Y ⊗ₘ c₁) ◁ (blockInterchange g k₂).hom)
      ((𝟙 Y ⊗ₘ c₁) ◁ (blockInterchange g k₂).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g c₁).hom ▷ (𝟙 Y' ⊗ₘ k₂)) :=
    CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight hc₁ _))
  have a2 : CastConj ((blockInterchange g k₁).hom ▷ (𝟙 Y' ⊗ₘ c₂))
      ((𝟙 Y ⊗ₘ k₁) ◁ (blockInterchange g c₂).hom ≫ (α_ _ _ _).inv ≫ (blockInterchange g k₁).hom ▷ (𝟙 Y' ⊗ₘ c₂)) :=
    CastConj.comp_left (IsCast.whiskerLeft _ hc₂) (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _))
  have h1 := (g1.trans a1).symm
  have h2 := (g3.trans (g2.trans a2)).symm
  exact CastConj.inv (W := whiskerRightIso (blockInterchange g k₁) (𝟙 Y' ⊗ₘ c₂))
    (e := whiskerLeftIso (𝟙 Y ⊗ₘ c₁) (blockInterchange g k₂)) (h2.of_both h1)

/-- **`star_bottom`**: the κ-square of a braid-separated Σ-step pair whose partner `g : Y ⟶ Y'` sits BELOW both bundles of the crossing (the
first slot of both atoms, static), at any depth, under any common nesting `P` (the strands below `g`: the crossing letters are
`nestHom P (𝟙 Y ⊗ₘ cᵢ)` there). The moved event enters only as its letter `k₁`/`k₂` in the second slot with the slide `k₁ ≫ c₂ = c₁ ≫ k₂` and
the casts `Σ_{g,cᵢ}`; the engine's atoms `σᵢ` enter by the five C1 rows against the flat `Σ_{g,kᵢ}` (`hYᵢ`, `hVᵢ`, `hsᵢ`, `htᵢ`, `hσᵢ`), the
engine's crossing letters by `hc₁e`, `hc₂e`. -/
theorem star_bottom (P : List B) {Y Y' : B} (g : Y ⟶ Y') {N₁ N₂ N₁' N₂' : B} (c₁ : N₁ ⟶ N₂) (c₂ : N₁' ⟶ N₂')
    (k₁ : N₁ ⟶ N₁') (k₂ : N₂ ⟶ N₂') (hslide : k₁ ≫ c₂ = c₁ ≫ k₂)
    (hc₁ : IsCastIso (blockInterchange g c₁)) (hc₂ : IsCastIso (blockInterchange g c₂))
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ₁ : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = Y ⊗ N₁) (hV₁ : V₁ = Y' ⊗ N₁')
    (hs₁ : HEq (a₁ ≫ b₁) ((g ⊗ₘ 𝟙 N₁) ≫ (𝟙 Y' ⊗ₘ k₁))) (ht₁ : HEq (a₁' ≫ b₁') ((𝟙 Y ⊗ₘ k₁) ≫ (g ⊗ₘ 𝟙 N₁')))
    (hσ₁ : HEq σ₁.hom (interchanger g k₁).hom)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = Y ⊗ N₂) (hV₂ : V₂ = Y' ⊗ N₂')
    (hs₂ : HEq (a₂ ≫ b₂) ((g ⊗ₘ 𝟙 N₂) ≫ (𝟙 Y' ⊗ₘ k₂))) (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 Y ⊗ₘ k₂) ≫ (g ⊗ₘ 𝟙 N₂')))
    (hσ₂ : HEq σ₂.hom (interchanger g k₂).hom)
    (c₁e : Y₁ ⟶ Y₂) (hc₁e : HEq c₁e (𝟙 Y ⊗ₘ c₁)) (c₂e : V₁ ⟶ V₂) (hc₂e : HEq c₂e (𝟙 Y' ⊗ₘ c₂)) :
    CastConj ((nestComp₂₂ P σ₁).hom ▷ nestHom P c₂e) (nestHom P c₁e ◁ (nestComp₂₂ P σ₂).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  have hW₁ : Y ⊗ N₁ = Y₁ := hY₁.symm
  have hW₂ : Y ⊗ N₂ = Y₂ := hY₂.symm
  have hW₁E : Y' ⊗ N₁' = V₁ := hV₁.symm
  have hW₂E : Y' ⊗ N₂' = V₂ := hV₂.symm
  have hθ₁ : HEq (blockInterchange g k₁).inv σ₁.hom := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact hσ₁.symm
  have hθ₂ : HEq (blockInterchange g k₂).inv σ₂.hom := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact hσ₂.symm
  have TFC := ((braidSlide_flat_core_snd g c₁ c₂ k₁ k₂ hslide hc₁ hc₂).whiskerLeft (eqToHom hW₁.symm)).whiskerRight (eqToHom hW₂E)
  have BR := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₁E hW₂E hs₁.symm hc₂e.symm)
    (heq_comp_congr hW₁ hW₁E hW₂E ht₁.symm hc₂e.symm) (heq_whiskerRight_congr hW₁ hW₁E hW₂E hs₁.symm ht₁.symm hθ₁ hc₂e.symm)
  have BL := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm hs₂.symm)
    (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm ht₂.symm) (heq_whiskerLeft_congr hW₁ hW₂ hW₂E hc₁e.symm hs₂.symm ht₂.symm hθ₂)
  exact BR.of_both (BL.trans TFC)

/-! ## §3 IN: the partner inside the bundle the moved event passes -/

/-- `− ⊗ 𝟙 T` on a conjugacy of 2-cells (the mirror of `map₂_id_prod_castConj`). -/
theorem map₂_prod_id_castConj {Y Z : B} {a a' c c' : Y ⟶ Z} {W : a ⟶ a'} {θ : c ⟶ c'} (h : CastConj W θ) (T : B) :
    CastConj ((tensorFun B).map₂ (W ×ₘ 𝟙 (𝟙 T)) : a ⊗ₘ 𝟙 T ⟶ a' ⊗ₘ 𝟙 T)
      ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T)) : c ⊗ₘ 𝟙 T ⟶ c' ⊗ₘ 𝟙 T) := by
  obtain ⟨p, q, hh⟩ := h
  have e₁ : ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 T)) : c ⊗ₘ 𝟙 T ⟶ c' ⊗ₘ 𝟙 T) =
      (tensorFun B).map₂ (eqToHom p ×ₘ 𝟙 (𝟙 T) : (c ×ₘ 𝟙 T) ⟶ (a ×ₘ 𝟙 T)) ≫ (tensorFun B).map₂ (W ×ₘ 𝟙 (𝟙 T)) ≫
        (tensorFun B).map₂ (eqToHom q ×ₘ 𝟙 (𝟙 T) : (a' ×ₘ 𝟙 T) ⟶ (c' ×ₘ 𝟙 T)) := by
    rw [← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp, hh]
    congr 1
    exact Prod.ext rfl (by simp)
  exact (CastConj.comp_left (IsCast.map₂ _ (isCast_prod_eqToHom_id p T))
    ((CastConj.refl _).comp_right (IsCast.map₂ _ (isCast_prod_eqToHom_id q T)))).of_eq e₁

/-- `Σ_{u,v}⁻¹ ⊗ 𝟙 T` is `Σ_{u, v ⊗ 𝟙 T}⁻¹` (the `inv` form of `interchanger_tensorHom_id_heq`, endpoints carried). -/
theorem heq_map₂_interchanger_inv_tensorHom_id {Z Z' W W' : B} (u : Z ⟶ Z') (v : W ⟶ W') (T : B) :
    HEq ((tensorFun B).map₂ ((interchanger u v).inv ×ₘ 𝟙 (𝟙 T)) :
        ((𝟙 Z ⊗ₘ v) ≫ (u ⊗ₘ 𝟙 W')) ⊗ₘ 𝟙 T ⟶ ((u ⊗ₘ 𝟙 W) ≫ (𝟙 Z' ⊗ₘ v)) ⊗ₘ 𝟙 T)
      (interchanger u (v ⊗ₘ 𝟙 T)).inv :=
  Iso.heq_inv_of_heq_hom (tensorObj_assoc Z W T) (tensorObj_assoc Z' W' T)
    (heq_src_interchanger_tensorHom_id u v T) (heq_tgt_interchanger_tensorHom_id u v T)
    (e := trWhisk (interchanger u v) T) (e' := interchanger u (v ⊗ₘ 𝟙 T)) (interchanger_tensorHom_id_heq u v T)

/-- The braid letter with a passive top strand `T` is `b ⊗ 𝟙 T` between the associator casts. -/
theorem heq_braid_tensorHom_id_assoc (Z W T : B) :
    HEq (braid Z W ⊗ₘ 𝟙 T) (assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T) ≫ assoc W Z T) :=
  heq_of_eq_conj (tensorObj_assoc Z W T) (tensorObj_assoc W Z T) (by rw [assocInv_eqToHom, assoc_eqToHom])

/-- **The IN flat core** ((F') `interchanger_inv_whiskerRight_braid` with a passive top strand `T`): for the bundle letters `u : Z ⟶ Z'`
and `v : W ⟶ W'`, `Σ_{u, v ⊗ 𝟙 T}` (the engine's `blockInterchange`, `u` first) followed by the braid letter `a• ⊙ (b_{Z',W'} ⊗ 𝟙 T) ⊙ a`
is conjugate to the braid letter `a• ⊙ (b_{Z,W} ⊗ 𝟙 T) ⊙ a` followed by `Σ_{v, u ⊗ 𝟙 T}⁻¹` (`v` first): the slots exchange and the Σ flips. -/
theorem braidSlide_flat_core_in {Z Z' W W' : B} (u : Z ⟶ Z') (v : W ⟶ W') (T : B) :
    CastConj ((blockInterchange u (v ⊗ₘ 𝟙 T)).hom ▷ (assocInv Z' W' T ≫ (braid Z' W' ⊗ₘ 𝟙 T) ≫ assoc W' Z' T))
      ((assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T) ≫ assoc W Z T) ◁ (blockInterchange v (u ⊗ₘ 𝟙 T)).inv) := by
  rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_inv_eq_interchanger_hom]
  -- (F') without the passive strand
  have FC0 : CastConj (braid Z W ◁ (interchanger v u).hom) ((interchanger u v).inv ▷ braid Z' W') :=
    ⟨_, _, interchanger_inv_whiskerRight_braid u v⟩
  -- `− ⊗ 𝟙 T`, the whiskers taken out of `map₂` (`tensorRight_map₂_whiskerLeft/Right`, their constraints casts)
  have FC1 := map₂_prod_id_castConj FC0 T
  rw [tensorRight_map₂_whiskerLeft, tensorRight_map₂_whiskerRight] at FC1
  have FC2 := CastConj.strip FC1
  -- back to the engine's objects `Z ⊗ (W ⊗ T)`: the strand law `interchanger_tensorHom_id_heq` on both atoms, the braid letter's casts
  have hX : (Z ⊗ W) ⊗ T = Z ⊗ (W ⊗ T) := tensorObj_assoc Z W T
  have hY : (W' ⊗ Z') ⊗ T = W' ⊗ (Z' ⊗ T) := tensorObj_assoc W' Z' T
  have hM₁ : (Z' ⊗ W') ⊗ T = Z' ⊗ (W' ⊗ T) := tensorObj_assoc Z' W' T
  have hM₂ : (W ⊗ Z) ⊗ T = W ⊗ (Z ⊗ T) := tensorObj_assoc W Z T
  have hb' := heq_braid_tensorHom_id_assoc Z' W' T
  have hb := heq_braid_tensorHom_id_assoc Z W T
  have BR := CastConj.of_heq hX hY
    (heq_comp_congr hX hM₁ hY (heq_tgt_interchanger_tensorHom_id u v T) hb')
    (heq_comp_congr hX hM₁ hY (heq_src_interchanger_tensorHom_id u v T) hb')
    (heq_whiskerRight_congr hX hM₁ hY (heq_tgt_interchanger_tensorHom_id u v T)
      (heq_src_interchanger_tensorHom_id u v T) (heq_map₂_interchanger_inv_tensorHom_id u v T) hb')
  have BL := CastConj.of_heq hX hY
    (heq_comp_congr hX hM₂ hY hb (heq_src_interchanger_tensorHom_id v u T))
    (heq_comp_congr hX hM₂ hY hb (heq_tgt_interchanger_tensorHom_id v u T))
    (heq_whiskerLeft_congr hX hM₂ hY hb (heq_src_interchanger_tensorHom_id v u T)
      (heq_tgt_interchanger_tensorHom_id v u T) (interchanger_tensorHom_id_heq v u T))
  have FC2' := (FC2.whiskerLeft (eqToHom hX.symm)).whiskerRight (eqToHom hY)
  exact BR.of_both (BL.trans FC2'.symm)

/-- **The strand law at depth in the `inv` orientation** (the engine's `blockInterchange … .hom` cells, as on the side of an IN face where the
moved event comes first): a 2-cell heterogeneously equal to `(interchanger f k).inv`, nested under `pre`, is heterogeneously equal to
`(interchanger (nestHom pre f) k).inv`, the endpoints carried; `id_tensorHom_interchanger_heq` per strand, through `Iso.heq_inv_of_heq_hom`
on `tlWhisk`. -/
theorem sigma_nest_heq_inv (pre : List B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') {P Q : B} (hP : P = X ⊗ Y) (hQ : Q = X' ⊗ Y')
    {s t : P ⟶ Q} {θ : t ⟶ s} (hs : HEq s ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k))) (ht : HEq t ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))
    (h : HEq θ (interchanger f k).inv) :
    HEq (nestMap₂ pre θ) (interchanger (nestHom pre f) k).inv ∧
      HEq (nestHom pre s) ((nestHom pre f ⊗ₘ 𝟙 Y) ≫ (𝟙 (nestObj pre X') ⊗ₘ k)) ∧
      HEq (nestHom pre t) ((𝟙 (nestObj pre X) ⊗ₘ k) ≫ (nestHom pre f ⊗ₘ 𝟙 Y')) := by
  induction pre with
  | nil => exact ⟨h, hs, ht⟩
  | cons x xs ih =>
    obtain ⟨h₁, hs₁, ht₁⟩ := ih
    have hA : nestObj xs P = nestObj xs X ⊗ Y := by rw [hP]; exact (nestObj_tensor xs X Y).symm
    have hB : nestObj xs Q = nestObj xs X' ⊗ Y' := by rw [hQ]; exact (nestObj_tensor xs X' Y').symm
    refine ⟨?_, (heq_id_tensorHom_congr x hA hB hs₁).trans (heq_src_id_tensorHom_interchanger x (nestHom xs f) k),
      (heq_id_tensorHom_congr x hA hB ht₁).trans (heq_tgt_id_tensorHom_interchanger x (nestHom xs f) k)⟩
    refine (heq_tlWhisk_congr x hA hB ht₁ hs₁ h₁).trans ?_
    exact Iso.heq_inv_of_heq_hom (tensorObj_assoc x (nestObj xs X) Y).symm (tensorObj_assoc x (nestObj xs X') Y').symm
      (heq_src_id_tensorHom_interchanger x (nestHom xs f) k) (heq_tgt_id_tensorHom_interchanger x (nestHom xs f) k)
      (e := tlWhisk x (interchanger (nestHom xs f) k)) (e' := interchanger (𝟙 x ⊗ₘ nestHom xs f) k)
      (id_tensorHom_interchanger_heq x (nestHom xs f) k)

/-- **`star_in`**: the κ-square of a braid-separated Σ-step pair whose partner sits INSIDE the bundle the moved event passes (the slots
exchange and the Σ flips), at any depth, under any common nesting `P`. Geometry: the moved event `f : X ⟶ X'` at depth `pre₁` inside its
bundle `Z = nestObj pre₁ (X ⊗ R₁)` (`R₁` the bundle's strands above it, as one object), the partner `g : Y ⟶ Y'` at depth `pre₂` inside the
other bundle `W = nestObj pre₂ (Y ⊗ R₂)`, the passive top `T`; side 1 (`Z` below `W`, the Σ-step before the braid letter): the engine's atom
`σ₁` with `f` first in the `hom` orientation of `blockInterchange`, its rows against `Σ_{f ⊗ 𝟙 R₁, v ⊗ 𝟙 T}` with `v := nestHom pre₂ (g ⊗ₘ 𝟙 R₂)`
(`hσ₁` on `σ₁.inv`, so that `braidSlide_rows_of_partner` applies as it stands); side 2 (`W` below `Z`, after the letter): `σ₂` with `g` first in
the `inv` orientation, rows against `Σ_{g ⊗ 𝟙 R₂, u ⊗ 𝟙 T}` with `u := nestHom pre₁ (f ⊗ₘ 𝟙 R₁)`; the braid letters `c₁e` (before both
events) and `c₂e` (after both) against `a• ⊙ (b_{Z,W} ⊗ 𝟙 T) ⊙ a`. No slide hypothesis: (F') carries the braid's naturality. -/
theorem star_in (P pre₁ pre₂ : List B) {X X' : B} (f : X ⟶ X') (R₁ : B) {Y Y' : B} (g : Y ⟶ Y') (R₂ : B) (T : B)
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ₁ : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = (X ⊗ R₁) ⊗ (nestObj pre₂ (Y ⊗ R₂) ⊗ T)) (hV₁ : V₁ = (X' ⊗ R₁) ⊗ (nestObj pre₂ (Y' ⊗ R₂) ⊗ T))
    (hs₁ : HEq (a₁ ≫ b₁) ((𝟙 (X ⊗ R₁) ⊗ₘ (nestHom pre₂ (g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 T)) ≫
      ((f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 (nestObj pre₂ (Y' ⊗ R₂) ⊗ T))))
    (ht₁ : HEq (a₁' ≫ b₁') (((f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 (nestObj pre₂ (Y ⊗ R₂) ⊗ T)) ≫
      (𝟙 (X' ⊗ R₁) ⊗ₘ (nestHom pre₂ (g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 T))))
    (hσ₁ : HEq σ₁.inv (interchanger (f ⊗ₘ 𝟙 R₁) (nestHom pre₂ (g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 T)).hom)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = (Y ⊗ R₂) ⊗ (nestObj pre₁ (X ⊗ R₁) ⊗ T)) (hV₂ : V₂ = (Y' ⊗ R₂) ⊗ (nestObj pre₁ (X' ⊗ R₁) ⊗ T))
    (hs₂ : HEq (a₂ ≫ b₂) (((g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 (nestObj pre₁ (X ⊗ R₁) ⊗ T)) ≫
      (𝟙 (Y' ⊗ R₂) ⊗ₘ (nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 T))))
    (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 (Y ⊗ R₂) ⊗ₘ (nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 T)) ≫
      ((g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 (nestObj pre₁ (X' ⊗ R₁) ⊗ T))))
    (hσ₂ : HEq σ₂.hom (interchanger (g ⊗ₘ 𝟙 R₂) (nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 T)).hom)
    (c₁e : nestObj pre₁ Y₁ ⟶ nestObj pre₂ Y₂)
    (hc₁e : HEq c₁e (assocInv (nestObj pre₁ (X ⊗ R₁)) (nestObj pre₂ (Y ⊗ R₂)) T ≫
      (braid (nestObj pre₁ (X ⊗ R₁)) (nestObj pre₂ (Y ⊗ R₂)) ⊗ₘ 𝟙 T) ≫ assoc (nestObj pre₂ (Y ⊗ R₂)) (nestObj pre₁ (X ⊗ R₁)) T))
    (c₂e : nestObj pre₁ V₁ ⟶ nestObj pre₂ V₂)
    (hc₂e : HEq c₂e (assocInv (nestObj pre₁ (X' ⊗ R₁)) (nestObj pre₂ (Y' ⊗ R₂)) T ≫
      (braid (nestObj pre₁ (X' ⊗ R₁)) (nestObj pre₂ (Y' ⊗ R₂)) ⊗ₘ 𝟙 T) ≫ assoc (nestObj pre₂ (Y' ⊗ R₂)) (nestObj pre₁ (X' ⊗ R₁)) T)) :
    CastConj ((nestComp₂₂ P (nestComp₂₂ pre₁ σ₁)).hom ▷ nestHom P c₂e)
      (nestHom P c₁e ◁ (nestComp₂₂ P (nestComp₂₂ pre₂ σ₂)).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  have hσ₁' : HEq σ₁.hom (interchanger (f ⊗ₘ 𝟙 R₁) (nestHom pre₂ (g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 T)).inv :=
    Iso.heq_inv_of_heq_hom hY₁ hV₁ ht₁ hs₁ (e := σ₁.symm) hσ₁
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq_inv pre₁ (f ⊗ₘ 𝟙 R₁) (nestHom pre₂ (g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 T) hY₁ hV₁ ht₁ hs₁ hσ₁'
  obtain ⟨H₂, Hs₂, Ht₂⟩ := sigma_nest_heq pre₂ (g ⊗ₘ 𝟙 R₂) (nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 T) hY₂ hV₂ hs₂ ht₂ hσ₂
  have hW₁ : nestObj pre₁ (X ⊗ R₁) ⊗ (nestObj pre₂ (Y ⊗ R₂) ⊗ T) = nestObj pre₁ Y₁ :=
    (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hY₁.symm)
  have hW₁E : nestObj pre₁ (X' ⊗ R₁) ⊗ (nestObj pre₂ (Y' ⊗ R₂) ⊗ T) = nestObj pre₁ V₁ :=
    (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hV₁.symm)
  have hW₂ : nestObj pre₂ (Y ⊗ R₂) ⊗ (nestObj pre₁ (X ⊗ R₁) ⊗ T) = nestObj pre₂ Y₂ :=
    (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hY₂.symm)
  have hW₂E : nestObj pre₂ (Y' ⊗ R₂) ⊗ (nestObj pre₁ (X' ⊗ R₁) ⊗ T) = nestObj pre₂ V₂ :=
    (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hV₂.symm)
  have hθ₁ : HEq (blockInterchange (nestHom pre₁ (f ⊗ₘ 𝟙 R₁)) (nestHom pre₂ (g ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 T)).hom (nestMap₂ pre₁ σ₁.hom) := by
    rw [blockInterchange_hom_eq_interchanger_inv]; exact H₁.symm
  have hθ₂ : HEq (blockInterchange (nestHom pre₂ (g ⊗ₘ 𝟙 R₂)) (nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 T)).inv (nestMap₂ pre₂ σ₂.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₂.symm
  have TFC := ((braidSlide_flat_core_in (nestHom pre₁ (f ⊗ₘ 𝟙 R₁)) (nestHom pre₂ (g ⊗ₘ 𝟙 R₂)) T).whiskerLeft
    (eqToHom hW₁.symm)).whiskerRight (eqToHom hW₂E)
  have BR := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₁E hW₂E Ht₁.symm hc₂e.symm)
    (heq_comp_congr hW₁ hW₁E hW₂E Hs₁.symm hc₂e.symm) (heq_whiskerRight_congr hW₁ hW₁E hW₂E Ht₁.symm Hs₁.symm hθ₁ hc₂e.symm)
  have BL := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm)
    (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Ht₂.symm) (heq_whiskerLeft_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm Ht₂.symm hθ₂)
  have P₁ := (nestComp₂₂_castConj_nestMap₂ pre₁ σ₁).whiskerRight c₂e
  have P₂ := (nestComp₂₂_castConj_nestMap₂ pre₂ σ₂).whiskerLeft c₁e
  exact (P₁.trans BR).of_both (P₂.trans (BL.trans TFC))

/-! ## §4 Small rows of the instances: `tlComp₂₂` and `symm`, the braid at a unit-padded argument, unit padding of a first slot -/

/-- `tlComp₂₂ X h.symm` is the inverse of `tlComp₂₂ X h`: the `inv` of the one is the `hom` of the other. -/
theorem tlComp₂₂_symm_inv (X : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a ≫ b ≅ a' ≫ b') : (tlComp₂₂ X h.symm).inv = (tlComp₂₂ X h).hom := by
  simp [tlComp₂₂, tlWhisk]

/-- `b_{X, Y ⊗ 𝟙} = b_{X,Y}` up to the unit casts (`braid_natural_id_fst` at the cast `Y ⊗ 𝟙 = Y`). -/
theorem braid_tensorObj_unit_snd (X Y : B) :
    braid X (Y ⊗ unitObj B) = eqToHom (congrArg (X ⊗ ·) (tensorObj_unit Y)) ≫ braid X Y ≫
      eqToHom (congrArg (· ⊗ X) (tensorObj_unit Y)).symm := by
  have h := braid_natural_id_fst (X := X) (eqToHom (tensorObj_unit Y))
  rw [id_tensorHom_eqToHom, eqToHom_tensorHom_id] at h
  have h2 := congrArg (fun z => z ≫ eqToHom (congrArg (· ⊗ X) (tensorObj_unit Y)).symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
  exact h2.symm

/-- `b_{X ⊗ 𝟙, Y} = b_{X,Y}` up to the unit casts (`braid_natural_id_snd` at the cast `X ⊗ 𝟙 = X`). -/
theorem braid_tensorObj_unit_fst (X Y : B) :
    braid (X ⊗ unitObj B) Y = eqToHom (congrArg (· ⊗ Y) (tensorObj_unit X)) ≫ braid X Y ≫
      eqToHom (congrArg (Y ⊗ ·) (tensorObj_unit X)).symm := by
  have h := braid_natural_id_snd (Y := Y) (eqToHom (tensorObj_unit X))
  rw [eqToHom_tensorHom_id, id_tensorHom_eqToHom] at h
  have h2 := congrArg (fun z => z ≫ eqToHom (congrArg (Y ⊗ ·) (tensorObj_unit X)).symm) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h2
  exact h2.symm

/-- `f ⊗ 𝟙 N ≈ (f ⊗ 𝟙 𝟙) ⊗ 𝟙 N'` when `N = 𝟙 ⊗ N'`: the unit padding of a first slot (a source or a partner with nothing above it). -/
theorem heq_tensorHom_id_unit_pad {X X' : B} (f : X ⟶ X') {N N' : B} (h : N = unitObj B ⊗ N') :
    HEq (f ⊗ₘ 𝟙 N) ((f ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 N') :=
  (heq_tensorHom_congr f h h (by subst h; exact HEq.rfl)).trans (heq_tensorHom_id_id f (unitObj B) N').symm

/-- `f ≈ 𝟙 𝟙 ⊗ f` (`id_tensorHom`). -/
theorem heq_unit_tensorHom {X X' : B} (f : X ⟶ X') : HEq f (𝟙 (unitObj B) ⊗ₘ f) :=
  heq_of_eq_conj (unit_tensorObj _).symm (unit_tensorObj _).symm (id_tensorHom f)

end MonoidalBicategory

end Cattrace
