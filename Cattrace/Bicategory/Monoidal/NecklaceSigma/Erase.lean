import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Cast

/-!
# Erasing the casts of a per-step square (NecklaceSigma.Erase)

The erase+sort emitter (`lean/.sandbox/G4/lem_left_composite_closed_core/W5_prep/erase_sort.py`, conventions C1-C8, SQUARES.md) proves,
for every step `c : w → w'` of a run, a square whose two sides are composites of (a) kit casts (`<cell>_hom_eqToHom`, `IsCast`), (b)
`Σ`-atoms in the engine's spelling `e₁ ◁ (… ((α_ _ _ _).inv ≫ (tlComp₂₂ x₁ (… (brick))).hom ▷ S ≫ (α_ _ _ _).hom))`, `brick` a
`blockInterchange f g` or one of §4's swap cells, and (c) duality cells. No cast is ever pushed across a `Σ` of the OTHER side: each side
is shown conjugate to the same `Σ`-word `W` — `Cattrace.CastConj W θ` (`NecklaceSigma.Tensorator`): `θ = eqToHom p ≫ W ≫ eqToHom q` —
and the sides agree by proof irrelevance (`square_of_castConj` = `CastConj.ext`; for a SIGMA-square the two `Σ`-words differ by a relation
of `NecklaceSigma.Basic`, `square_of_castConj_W_eq`). This module adds what the squares need:

* §1 `CastConj.comp` (the casts between two conjugates cancel), `of_both`, `of_W_eq`, the context congruences `whiskerLeft_congr`,
  `whiskerRight_congr`, `assoc_spelling`/`assoc_spelling'` (the engine's splice), the MERGED-prefix lemmas `whiskerLeft_whiskerLeft`,
  `merge_W`, `merge_θ` (`u ◁ (v ◁ θ)` ~ `(u ≫ v) ◁ θ`: after a cast step respells an event of the prefix — a box past a crossing — the
  `whiskerLeft` layers of the two spellings of a `Σ`-atom no longer match one by one, their TYPES differ; the merged prefixes do),
  `comp_comp_congr_tail` (a brick equation rewritten inside a right-nested word), `blockInterchange_congr`/`_inv_congr`,
  `tlWhisk_congr`, `tlComp₂₂_congr` (the depth wrappers preserve conjugacy), `IsCastIso.tlWhisk`/`tlComp₂₂` (for the kit),
  `tlComp₂₂_src_eq_tgt` (a wrapped brick's endpoint equation from the brick's own);
* §2 the slide facts as `rw` equations (`eqToHom_whiskerLeft_slide`, `eqToHom_whiskerRight_slide`), the shape `eq_cast_comp_cast`;
* §3 `square_of_castConj`, `square_of_castConj_W_eq`;
* §4 the tactic `cast_conj`: structural recursion over a side — `refl`, `comp`, merge the `whiskerLeft` layers (both spellings at once),
  the congruences, the wrappers, and last a cast at the head/tail. It leaves exactly two kinds of goals: `IsCast <cast step>.hom`
  (one per cast step of the side; the kit's `kit_closure`, or the step's `IsCastIso` fact) and, per cast step met INSIDE a Σ-square, one
  prefix equality `P = P'` in merged (left-nested) form, closed by `simp only [Bicategory.Strict.assoc]` then `rw [comp_comp_congr_tail
  (tlComp₂₂_src_eq_tgt x <brick>_src_eq_tgt), …]` (SQUARES.md §6). Verified on the emitted κ-square KapSq2 (`Ed past T` after two
  CAST_SIGMACROSS steps `N past nrmjE8_2/1`), with the two bricks' `IsCastIso` facts as hypotheses.

Cast-free in SIGMA_LIB.md's sense: no quasistrict field is used except through the `IsCast` hypotheses the caller supplies, and
`isCast_tensorLeftComp`/`tensorHom_comp_id_tensorHom` (G1's `Quasistrict`) for the depth wrappers.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory Cattrace.Quasistrict

namespace Cattrace

namespace CastConj

/-! ## §1 Composition and congruences -/

section Bicat

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B}

/-- Two conjugates compose: the casts between them cancel (`W ≫ W'` composable, so the middle cast is an `eqToHom` of `t = t`). -/
theorem comp {s t r s' t' r' : X ⟶ Y} {W : s ⟶ t} {W' : t ⟶ r} {θ : s' ⟶ t'} {θ' : t' ⟶ r'}
    (h : CastConj W θ) (h' : CastConj W' θ') : CastConj (W ≫ W') (θ ≫ θ') := by
  obtain ⟨p, q, rfl⟩ := h; obtain ⟨p', q', rfl⟩ := h'
  refine ⟨p, q', ?_⟩
  have : eqToHom q ≫ eqToHom p' = 𝟙 t := by rw [eqToHom_trans, eqToHom_refl]
  simp only [Category.assoc, ← Category.assoc (eqToHom q) (eqToHom p'), this, Category.id_comp]

/-- Two conjugates of the same `W` are conjugate to each other. -/
theorem of_both {s t s₀ t₀ s' t' : X ⟶ Y} {W : s ⟶ t} {θ₀ : s₀ ⟶ t₀} {θ : s' ⟶ t'} (h₀ : CastConj W θ₀) (h : CastConj W θ) :
    CastConj θ₀ θ := by
  obtain ⟨p₀, q₀, rfl⟩ := h₀; obtain ⟨p, q, rfl⟩ := h
  refine ⟨p.trans p₀.symm, q₀.symm.trans q, ?_⟩
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Rewriting the `Σ`-word by a relation (`sigma_far_comm`, `sigma_hexagon_rest`, `Iso.hom_inv_id`, …). -/
theorem of_W_eq {s t s' t' : X ⟶ Y} {W W' : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) (e : W = W') : CastConj W' θ := e ▸ h

/-- Equal whiskering 1-cells: the context of a `Σ` may be respelled (the crossing letter moved into the prefix, a rest regrouped). -/
theorem whiskerLeft_congr {Z : B} {u u' : Z ⟶ X} (hu : u = u') {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'}
    (h : CastConj W θ) : CastConj (u ◁ W) (u' ◁ θ) := by
  subst hu; exact h.whiskerLeft u

theorem whiskerRight_congr {Z : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) {v v' : Y ⟶ Z}
    (hv : v = v') : CastConj (W ▷ v) (θ ▷ v') := by
  subst hv; exact h.whiskerRight v

/-- The engine's splice `(α_ f₁ f₂ S).inv ≫ − ▷ S ≫ (α_ g₁ g₂ S).hom` around a swap, with equal rests `S = S'`
(`Bicategory.Strict`: the associators are casts): the spliced `Σ`-word and the spliced side are conjugate when the swaps are. -/
theorem assoc_spelling [Bicategory.Strict B] {Z T : B} {f₁ g₁ : X ⟶ Y} {f₂ g₂ : Y ⟶ Z} {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {s' t' : X ⟶ Z} {θ : s' ⟶ t'} (h : CastConj W θ) {S S' : Z ⟶ T} (hS : S = S')
    {a : X ⟶ T} {d : X ⟶ T} {κ : a ⟶ s' ≫ S'} {κ' : t' ≫ S' ⟶ d} (hκ : IsCast κ) (hκ' : IsCast κ') :
    CastConj ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) (κ ≫ θ ▷ S' ≫ κ') := by
  subst hS
  have h₀ : CastConj (W ▷ S) ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) :=
    CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))
  exact h₀.of_both (CastConj.comp_left hκ ((h.whiskerRight S).comp_right hκ'))

/-- The same with the side spelled by the engine too (`(α_).inv ≫ θ ▷ S' ≫ (α_).hom`). -/
theorem assoc_spelling' [Bicategory.Strict B] {Z T : B} {f₁ g₁ : X ⟶ Y} {f₂ g₂ : Y ⟶ Z} {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {f₁' g₁' : X ⟶ Y} {f₂' g₂' : Y ⟶ Z} {θ : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} (h : CastConj W θ) {S S' : Z ⟶ T} (hS : S = S') :
    CastConj ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) ((α_ f₁' f₂' S').inv ≫ θ ▷ S' ≫ (α_ g₁' g₂' S').hom) :=
  assoc_spelling h hS (IsCastIso.associator _ _ _).inv (IsCastIso.associator _ _ _)

/-- Two `whiskerLeft` layers merge into one (`comp_whiskerLeft`; the associators are casts): `u ◁ (v ◁ θ)` is conjugate to
`(u ≫ v) ◁ θ`. The κ-steps are spelled layer by layer (`whiskerLeftIso _ (whiskerLeftIso _ (…))`); after a cast step that
respells an event of the prefix the layers no longer match one by one (their TYPES differ), but the merged prefixes do. -/
theorem whiskerLeft_whiskerLeft [Bicategory.Strict B] {Z Z' : B} (u : Z ⟶ Z') (v : Z' ⟶ X) {s t : X ⟶ Y} (θ : s ⟶ t) :
    CastConj ((u ≫ v) ◁ θ) (u ◁ (v ◁ θ)) := by
  refine ⟨(Bicategory.Strict.assoc u v s).symm, Bicategory.Strict.assoc u v t, ?_⟩
  rw [comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Merge the two outer layers of the `Σ`-word's spelling. -/
theorem merge_W [Bicategory.Strict B] {Z Z' : B} {u : Z ⟶ Z'} {v : Z' ⟶ X} {s t : X ⟶ Y} {W : s ⟶ t} {s' t' : Z ⟶ Y}
    {θ : s' ⟶ t'} (h : CastConj ((u ≫ v) ◁ W) θ) : CastConj (u ◁ (v ◁ W)) θ :=
  (whiskerLeft_whiskerLeft u v W).of_both h

/-- Merge the two outer layers of the side's spelling. -/
theorem merge_θ [Bicategory.Strict B] {Z Z' : B} {u : Z ⟶ Z'} {v : Z' ⟶ X} {s t : X ⟶ Y} {θ : s ⟶ t} {s' t' : Z ⟶ Y}
    {W : s' ⟶ t'} (h : CastConj W ((u ≫ v) ◁ θ)) : CastConj W (u ◁ (v ◁ θ)) :=
  (whiskerLeft_whiskerLeft u v θ).trans h

/-- The prefix equality the emitter proves after merging: a brick's 1-cell equation `Y₁ ≫ Y₂ = Y₁' ≫ Y₂'` inside a right-nested
word, `reassoc`ed. -/
theorem comp_comp_congr_tail [Bicategory.Strict B] {Z Z₁ Z₂ Z'' : B} {Y₁ : Z ⟶ Z₁} {Y₂ : Z₁ ⟶ Z''} {Y₁' : Z ⟶ Z₂} {Y₂' : Z₂ ⟶ Z''}
    (h : Y₁ ≫ Y₂ = Y₁' ≫ Y₂') {T : B} (R : Z'' ⟶ T) : Y₁ ≫ (Y₂ ≫ R) = Y₁' ≫ (Y₂' ≫ R) := by
  rw [← Bicategory.Strict.assoc, h, Bicategory.Strict.assoc]

end Bicat

section Monoidal

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- Equal arguments: the two `Σ`'s are conjugate (`blockInterchange_eqToHom_left/right` of `NecklaceSigma.Cast`, both at once, as a
`CastConj`). -/
theorem blockInterchange_congr {X X' Y Y' : B} {f f' : X ⟶ X'} (p : f = f') {g g' : Y ⟶ Y'} (q : g = g') :
    CastConj (blockInterchange f g).hom (blockInterchange f' g').hom := by
  subst p; subst q; exact CastConj.refl _

theorem blockInterchange_inv_congr {X X' Y Y' : B} {f f' : X ⟶ X'} (p : f = f') {g g' : Y ⟶ Y'} (q : g = g') :
    CastConj (blockInterchange f g).inv (blockInterchange f' g').inv := by
  subst p; subst q; exact CastConj.refl _

omit [MonoidalBicategory B] in
/-- A 2-cell of `B × B` with the identity in the first slot and a cast in the second is a cast. -/
theorem isCast_prod_id_eqToHom {Y W : B} (x : B) {c c' : Y ⟶ W} (p : c = c') :
    @IsCast (B × B) _ (x, Y) (x, W) (𝟙 x ×ₘ c) (𝟙 x ×ₘ c') (𝟙 (𝟙 x) ×ₘ eqToHom p) := by
  subst p; exact ⟨rfl, rfl⟩

/-- The depth wrappers of a cast are casts (for the kit: `kit_closure` reaches `tlWhisk`/`tlComp₂₂` by these). -/
theorem _root_.Cattrace.IsCastIso.tlWhisk (x : B) {Y Z : B} {a a' : Y ⟶ Z} {e : a ≅ a'} (h : IsCastIso e) :
    IsCastIso (tlWhisk x e) :=
  IsCastIso.tensor_map₂_prod (IsCastIso.refl _) h

theorem _root_.Cattrace.IsCastIso.tlComp₂₂ (x : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    {e : a ≫ b ≅ a' ≫ b'} (h : IsCastIso e) : IsCastIso (tlComp₂₂ x e) :=
  (isCast_tensorLeftComp x a b).trans ((IsCastIso.tlWhisk x h).trans (isCast_tensorLeftComp x a' b').symm)

/-- `𝟙 x ⊗ −` on a conjugate: the depth-wrapper `tlWhisk x` of a side is conjugate to `tlWhisk x` of its `Σ`-word
(`(tensorFun B).map₂ (𝟙 ×ₘ −)` preserves `CastConj`). -/
theorem tlWhisk_congr (x : B) {Y Z : B} {a a' c c' : Y ⟶ Z} {σ : a ≅ a'} {e : c ≅ c'} (h : CastConj σ.hom e.hom) :
    CastConj (tlWhisk x σ).hom (tlWhisk x e).hom := by
  obtain ⟨p, q, hh⟩ := h
  have e₁ : (tlWhisk x e).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ eqToHom p : (𝟙 x ×ₘ c) ⟶ (𝟙 x ×ₘ a)) ≫ (tlWhisk x σ).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ eqToHom q : (𝟙 x ×ₘ a') ⟶ (𝟙 x ×ₘ c')) := by
    show (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ e.hom : (𝟙 x ×ₘ c) ⟶ (𝟙 x ×ₘ c')) =
      _ ≫ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ σ.hom : (𝟙 x ×ₘ a) ⟶ (𝟙 x ×ₘ a')) ≫ _
    rw [← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp, hh]
    congr 1
    exact Prod.ext (by simp) rfl
  exact (CastConj.comp_left (IsCast.map₂ _ (isCast_prod_id_eqToHom x p))
    ((CastConj.refl _).comp_right (IsCast.map₂ _ (isCast_prod_id_eqToHom x q)))).of_eq e₁

/-- The engine's depth wrapper `tlComp₂₂ x` of a side is conjugate to `tlComp₂₂ x` of its `Σ`-word: the tensorators
`tensorLeftComp` are casts (`isCast_tensorLeftComp`, the quasistrict cubical field) and `tlWhisk` preserves `CastConj`. -/
theorem tlComp₂₂_congr (x : B) {Y Z Z' W Z₁ Z₁' : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    {c : Y ⟶ Z₁} {d : Z₁ ⟶ W} {c' : Y ⟶ Z₁'} {d' : Z₁' ⟶ W} {σ : a ≫ b ≅ a' ≫ b'} {e : c ≫ d ≅ c' ≫ d'}
    (h : CastConj σ.hom e.hom) : CastConj (tlComp₂₂ x σ).hom (tlComp₂₂ x e).hom := by
  have key : ∀ {Z₂ Z₂' : B} {c₂ : Y ⟶ Z₂} {d₂ : Z₂ ⟶ W} {c₂' : Y ⟶ Z₂'} {d₂' : Z₂' ⟶ W} (e₂ : c₂ ≫ d₂ ≅ c₂' ≫ d₂'),
      CastConj σ.hom e₂.hom → CastConj (tlWhisk x σ).hom (tlComp₂₂ x e₂).hom := fun e₂ h₂ => by
    refine CastConj.of_eq ?_ (show (tlComp₂₂ x e₂).hom = (tensorLeftComp x _ _).hom ≫ (tlWhisk x e₂).hom ≫ (tensorLeftComp x _ _).inv by
      simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom])
    exact CastConj.comp_left (isCast_tensorLeftComp x _ _) ((tlWhisk_congr x h₂).comp_right (isCast_tensorLeftComp x _ _).inv)
  exact (key σ (CastConj.refl _)).of_both (key e h)

/-- **The cocycle as a conjugacy (CAST_SPLIT / C5 / `sigma_split_box`).** `Σ_{f, g₁ ≫ g₂}` — a swap with a COMPOSITE partner (a closed
pair read as one box `T`, or the emitter's `Σ` against a composite event) — is conjugate to the two single swaps in the engine's spelling
`(𝟙 X ⊗ₘ g₁) ◁ Σ_{f,g₂} ≫ (α_).inv ≫ Σ_{f,g₁} ▷ (𝟙 X' ⊗ₘ g₂)` (`blockInterchange_comp_right_hom` with its tensorators and outer
associators erased as casts). With `blockInterchange_congr` (the box `T` equal to `g₁ ≫ g₂` as 1-cells, e.g. the kit's
`lowerTriangleOpen_src_eq_tgt`) this is the square law of a box ↔ pair step. -/
theorem blockInterchange_comp_right_castConj {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') :
    CastConj ((𝟙 X ⊗ₘ g₁) ◁ (blockInterchange f g₂).hom ≫ (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).inv ≫
        (blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂))
      (blockInterchange f (g₁ ≫ g₂)).hom := by
  rw [blockInterchange_comp_right_hom]
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tensorLeftComp X g₁ g₂).inv _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) ?_)
  exact CastConj.comp_right (CastConj.refl _)
    (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_tensorLeftComp X' g₁ g₂)))

/-- The same for a composite BOX `u ≫ v` on the first factor (`blockInterchange_comp_left_hom`): conjugate to
`Σ_{u,G} ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_).hom ≫ (u ⊗ₘ 𝟙 Y) ◁ Σ_{v,G}`. -/
theorem blockInterchange_comp_left_castConj {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    CastConj ((blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).hom)
      (blockInterchange (u ≫ v) G).hom := by
  rw [blockInterchange_comp_left_hom]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (isCast_tensorRightComp u v Y').inv) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) ?_)
  exact CastConj.comp_right (CastConj.refl _)
    (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (isCast_tensorRightComp u v Y) _))

/-- The endpoint equation of a depth-wrapped brick: from the brick's own `a ≫ b = a' ≫ b'` (the kit's `_src_eq_tgt`) to that of
`tlComp₂₂ x brick` in the word (`𝟙 x ⊗ −` is strictly functorial on 1-cells, `tensorHom_comp_id_tensorHom`). The emitter's prefix
equalities `hP_k` are built from these by `comp_comp_congr_tail`. -/
theorem tlComp₂₂_src_eq_tgt (x : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (h : a ≫ b = a' ≫ b') :
    (𝟙 x ⊗ₘ a) ≫ (𝟙 x ⊗ₘ b) = (𝟙 x ⊗ₘ a') ≫ (𝟙 x ⊗ₘ b') := by
  rw [tensorHom_comp_id_tensorHom, tensorHom_comp_id_tensorHom, h]

end Monoidal

/-! ## §2 The same facts as rewrite equations ("a cast slides past a whiskered `Σ`") -/

section Slide

variable {B : Type u} [Bicategory.{w, v} B] {X Y Z : B}

theorem eqToHom_whiskerLeft_slide {u u' : Z ⟶ X} (hu : u = u') {f g : X ⟶ Y} (θ : f ⟶ g) :
    eqToHom (congrArg (· ≫ f) hu) ≫ u' ◁ θ = u ◁ θ ≫ eqToHom (congrArg (· ≫ g) hu) := by
  subst hu; simp

theorem eqToHom_whiskerRight_slide {f g : X ⟶ Y} (θ : f ⟶ g) {v v' : Y ⟶ Z} (hv : v = v') :
    eqToHom (congrArg (f ≫ ·) hv) ≫ θ ▷ v' = θ ▷ v ≫ eqToHom (congrArg (g ≫ ·) hv) := by
  subst hv; simp

/-- The shape of any conjugate: `θ = eqToHom p ≫ W ≫ eqToHom q` (the `p, q` chosen from the proof). -/
theorem eq_cast_comp_cast {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) :
    θ = eqToHom h.choose ≫ W ≫ eqToHom h.choose_spec.choose :=
  h.choose_spec.choose_spec

end Slide

/-! ## §3 The squares -/

section Square

variable {B : Type u} [Bicategory.{w, v} B] {X Y : B}

/-- A CAST-step square: both sides conjugate to the same `Σ`-word (`CastConj.ext`). -/
theorem square_of_castConj {s t s' t' : X ⟶ Y} {W : s ⟶ t} {L R : s' ⟶ t'} (hL : CastConj W L) (hR : CastConj W R) : L = R :=
  hL.ext hR

/-- A SIGMA-step square: the two `Σ`-words differ by a relation of `NecklaceSigma.Basic` (`sigma_far_comm`, `sigma_hexagon_rest`,
`Iso.hom_inv_id`, …), given as `e`. -/
theorem square_of_castConj_W_eq {s t s' t' : X ⟶ Y} {W W' : s ⟶ t} {L R : s' ⟶ t'} (hL : CastConj W L) (hR : CastConj W' R)
    (e : W = W') : L = R :=
  (hL.of_W_eq e).ext hR

end Square

end CastConj

/-! ## §4 The tactic `cast_conj`

Structural recursion over a side: `refl`; `comp` (the `Σ`-word and the side both split at their first factor); the context congruences
`whiskerLeft_congr`, `whiskerRight_congr`, `assoc_spelling'`, `tlComp₂₂_congr`, `tlWhisk_congr`, `blockInterchange_congr`,
`blockInterchange_inv_congr`; and last `comp_left` / `comp_right` (a cast at the head or tail of the side). The side goals left are
`IsCast _` (for the kit's `kit_closure` or `IsCast.eqToHom _`) and `_ = _` between 1-cells (`rfl`, or a kit `_src_eq_tgt` rule). -/
syntax "cast_conj" : tactic
set_option hygiene false in   -- the `case hu`/`case hS` tags must be the lemmas' binder names, not hygienic copies
macro_rules
  | `(tactic| cast_conj) => `(tactic| first
      | apply Cattrace.CastConj.refl
      | (apply Cattrace.CastConj.comp <;> cast_conj)
      | (apply Cattrace.CastConj.merge_W; apply Cattrace.CastConj.merge_θ; cast_conj)
      | (apply Cattrace.CastConj.whiskerLeft_congr; swap; cast_conj; try (case hu => rfl))
      | (apply Cattrace.CastConj.whiskerRight_congr; cast_conj; try (case hv => rfl))
      | (apply Cattrace.CastConj.assoc_spelling'; cast_conj; try (case hS => rfl))
      | (apply Cattrace.CastConj.tlComp₂₂_congr; cast_conj)
      | (apply Cattrace.CastConj.tlWhisk_congr; cast_conj)
      | (apply Cattrace.CastConj.blockInterchange_congr <;> try rfl)
      | (apply Cattrace.CastConj.blockInterchange_inv_congr <;> try rfl)
      | (apply Cattrace.CastConj.comp_left; swap; cast_conj)
      | (apply Cattrace.CastConj.comp_right; cast_conj))

end Cattrace
