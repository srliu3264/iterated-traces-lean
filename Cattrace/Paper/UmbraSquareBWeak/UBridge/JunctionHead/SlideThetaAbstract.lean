import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The slide square at step 3 of the slide core, abstractly: a pseudofunctor on a three-cell pasting, and the assembly

Two definitions and six theorems, proved, no `sorry` (proved by SHEAF G4 hand PS3, 2026-12-02). Arbitrary bicategories `C`, `D` and an
arbitrary pseudofunctor `F : C ⥤ᵖ D`; no monoidal structure. One letter per 1-cell and per 2-isomorphism. The composition of 1-cells
is written `≫`, in diagrammatic order.

## Words and their splittings

* `tailAssoc₃ w₁ w₂ w₃ t y : (w₁ ≫ w₂ ≫ w₃ ≫ t) ≫ y ≅ w₁ ≫ w₂ ≫ w₃ ≫ (t ≫ y)` — one more letter `y` at the end of a right-nested word with
  three prefix letters: three associators.
* `prefixSplit₃ F w₁ w₂ w₃ t : F.map (w₁ ≫ w₂ ≫ w₃ ≫ t) ≅ F.map w₁ ≫ F.map w₂ ≫ F.map w₃ ≫ F.map t` — the image of such a word, split by the
  composition constraint `F.mapComp` three times.
* `prefixSplit₃_natural` (with the step lemma `split_whiskerLeft_step`): the splitting is natural in the tail — for `κ : t ⟶ t'`, the
  image of `w₁ ◁ w₂ ◁ w₃ ◁ κ` between the two splittings is `F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ F.map₂ κ`. By Mathlib's
  `Pseudofunctor.map₂_whisker_left`, once per prefix letter.
* `prefixSplit₃_tailAssoc` (with the step lemma `split_assoc_step`): the image of `tailAssoc₃ w₁ w₂ w₃ t y`, followed by the splitting
  of `w₁ ≫ w₂ ≫ w₃ ≫ (t ≫ y)` and by `F.mapComp t y` behind the three prefix letters, is `F.mapComp (w₁ ≫ w₂ ≫ w₃ ≫ t) y`, the splitting of
  the first word whiskered by `F.map y`, and `tailAssoc₃` of the images. By Mathlib's `Pseudofunctor.map₂_associator`, three times.

## The two statements

* `slot_pasting₃ F s θ τ m hm T₂ hT₂ SSR hSSR ZR hZR SPLIT hSPLIT`. In `C`: three cells `s : u ≫ l ≅ v ≫ g ≫ r`,
  `θ : x ≫ v ≅ w₁ ≫ w₂ ≫ w₃ ≫ w₄`, `τ : w₄ ≫ g ≅ gh`, and a cell `m : x ≫ u ≫ l ≅ w₁ ≫ w₂ ≫ w₃ ≫ gh ≫ r` that is their pasting (hypothesis
  `hm`): `s` behind `x`, then `θ` before `g ≫ r`, then `τ` between `w₁ ≫ w₂ ≫ w₃` and `r`, with the associators written out. In `D`: four
  cells given as LETTERS, each with its text as a hypothesis —
  `T₂`, the image of `m` between the right-nested splittings of its two words (`hT₂`);
  `SSR`, the image of `s` between the splittings of its words (`hSSR`);
  `ZR`, the image of `θ` between the splitting of `x ≫ v` and `prefixSplit₃ F w₁ w₂ w₃ w₄` (`hZR`);
  `SPLIT : F.map gh ≅ F.map w₄ ≫ F.map g`, the image of `τ⁻¹` followed by `F.mapComp w₄ g` (`hSPLIT`).
  Conclusion: `T₂`, followed by `SPLIT ▷ F.map r` behind the three prefix letters, is the pasting of `SSR` behind `F.map x`, `ZR` before
  `F.map g ≫ F.map r`, `tailAssoc₃` of the images and one associator.
  Proof: six auxiliary identities — Mathlib's `Pseudofunctor.map₂_whisker_left`, `Pseudofunctor.map₂_associator_inv`,
  `Pseudofunctor.map₂_whisker_right`, then `prefixSplit₃_tailAssoc`, `prefixSplit₃_natural`, and `τ ≫ τ⁻¹ = 𝟙` under `F` — rewritten in
  turn in a `calc`, one interchange (`whisker_exchange`), and coherence (the tactic `bicategory`).
* `slideTheta_abs T₂ ν SPLIT SB SSR ZR hstar` (in one bicategory; the pseudofunctor does not occur). Cells
  `T₂ : X ≫ U ≫ Λ ≅ W₁ ≫ W₂ ≫ W₃ ≫ GH ≫ Rr`, `ν : f ≅ b ≫ b' ≫ f`, `SPLIT : GH ≅ W₄ ≫ G`, `SB : G ≫ Rr ≫ b ≫ b' ≫ f ≅ CT ≫ SK`,
  `SSR : U ≫ Λ ≅ Bv ≫ G ≫ Rr`, `ZR : X ≫ Bv ≅ W₁ ≫ W₂ ≫ W₃ ≫ W₄`; the hypothesis `hstar` is the conclusion of `slot_pasting₃` in these
  letters. Conclusion: behind a letter `p`, the chain `T₂ ▷ f`, `ν`, `SPLIT`, `SB` (each whiskered into its place) equals the chain
  `SSR ▷ f`, `ν`, `SB`, `ZR`. Proof: two interchanges — `ν` and `SB` act on letters to the right of the other cells — and `hstar`;
  the rest is coherence.

**The application.** `slideThetaSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SlideTheta`), the slide square at
step 3 of the slide core of the junction of two raw upper events with duals `R'`, `S'` and sinks `e_R`, `e_S`. There `F` is the
pseudofunctor `− ⊗ U_{R'}` (`tensorRight`, `Cattrace.Bicategory.Monoidal.TensorWith`), `s = sinkSlideUp e_S R`,
`θ = Cattrace.ZigzagBraided.zbThetaSnk S S' R`, `τ` the tensorator `tensorLeftComp R (braid S' S) e_S`, `m = Cattrace.ZigzagBraided.zbMidSnkGen R e_S`; and in
`slideTheta_abs` the cell `ν` is `nuStep e_R` and `SB` is `sinkBack e_S e_R`.

**Source.** No document states it; it is the bookkeeping of the slide square at step 3 of the slide core, separated from the
monoidal bicategory so that each step elaborates on letters.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.SlideThetaAbstract

section Words

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- One more letter `y` at the end of a right-nested word with three prefix letters: `(w₁ ⊙ w₂ ⊙ w₃ ⊙ t) ⊙ y ≅ w₁ ⊙ w₂ ⊙ w₃ ⊙ (t ⊙ y)`. -/
def tailAssoc₃ {A₀ A₁ A₂ A₃ A₄ A₅ : C} (w₁ : A₀ ⟶ A₁) (w₂ : A₁ ⟶ A₂) (w₃ : A₂ ⟶ A₃) (t : A₃ ⟶ A₄) (y : A₄ ⟶ A₅) :
    (w₁ ≫ w₂ ≫ w₃ ≫ t) ≫ y ≅ w₁ ≫ w₂ ≫ w₃ ≫ (t ≫ y) :=
  α_ w₁ (w₂ ≫ w₃ ≫ t) y ≪≫ whiskerLeftIso w₁ (α_ w₂ (w₃ ≫ t) y ≪≫ whiskerLeftIso w₂ (α_ w₃ t y))

end Words

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- The image of a right-nested word with three prefix letters and a tail `t`, split into `F w₁ ⊙ F w₂ ⊙ F w₃ ⊙ F t`. -/
def prefixSplit₃ {A₀ A₁ A₂ A₃ A₄ : C} (w₁ : A₀ ⟶ A₁) (w₂ : A₁ ⟶ A₂) (w₃ : A₂ ⟶ A₃) (t : A₃ ⟶ A₄) :
    F.map (w₁ ≫ w₂ ≫ w₃ ≫ t) ≅ F.map w₁ ≫ F.map w₂ ≫ F.map w₃ ≫ F.map t :=
  F.mapComp w₁ (w₂ ≫ w₃ ≫ t) ≪≫
    whiskerLeftIso (F.map w₁) (F.mapComp w₂ (w₃ ≫ t) ≪≫ whiskerLeftIso (F.map w₂) (F.mapComp w₃ t))

/-- One more prefix letter `k` in front of a 2-cell between split words. -/
theorem split_whiskerLeft_step {K A A' : C} (k : K ⟶ A) {f g : A ⟶ A'} (η : f ⟶ g) {f' g' : F.obj A ⟶ F.obj A'}
    (σf : F.map f ≅ f') (σg : F.map g ≅ g') (η' : f' ⟶ g') (h : F.map₂ η ≫ σg.hom = σf.hom ≫ η') :
    F.map₂ (k ◁ η) ≫ (F.mapComp k g ≪≫ whiskerLeftIso (F.map k) σg).hom =
      (F.mapComp k f ≪≫ whiskerLeftIso (F.map k) σf).hom ≫ F.map k ◁ η' := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, h, whiskerLeft_comp]

/-- The splitting is natural in the tail. -/
theorem prefixSplit₃_natural {A₀ A₁ A₂ A₃ A₄ : C} (w₁ : A₀ ⟶ A₁) (w₂ : A₁ ⟶ A₂) (w₃ : A₂ ⟶ A₃) {t t' : A₃ ⟶ A₄} (κ : t ⟶ t') :
    F.map₂ (w₁ ◁ w₂ ◁ w₃ ◁ κ) ≫ (prefixSplit₃ F w₁ w₂ w₃ t').hom =
      (prefixSplit₃ F w₁ w₂ w₃ t).hom ≫ F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ F.map₂ κ := by
  have h₃ : F.map₂ (w₃ ◁ κ) ≫ (F.mapComp w₃ t').hom = (F.mapComp w₃ t).hom ≫ F.map w₃ ◁ F.map₂ κ := by
    simp only [Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₂ := split_whiskerLeft_step F w₂ (w₃ ◁ κ) (F.mapComp w₃ t) (F.mapComp w₃ t') (F.map w₃ ◁ F.map₂ κ) h₃
  exact split_whiskerLeft_step F w₁ (w₂ ◁ w₃ ◁ κ) (F.mapComp w₂ (w₃ ≫ t) ≪≫ whiskerLeftIso (F.map w₂) (F.mapComp w₃ t))
    (F.mapComp w₂ (w₃ ≫ t') ≪≫ whiskerLeftIso (F.map w₂) (F.mapComp w₃ t')) (F.map w₂ ◁ F.map w₃ ◁ F.map₂ κ) h₂

/-- One more prefix letter `k`: if the splittings of `W_t ⊙ y` and of `W_{ty}` agree up to `ρ`, `ρ'` (`H`), so do those of
`(k ⊙ W_t) ⊙ y` and `k ⊙ W_{ty}` up to the associator and `k ◁ ρ`. -/
theorem split_assoc_step {K A A₄ A₅ : C} (k : K ⟶ A) {Wt : A ⟶ A₄} (y : A₄ ⟶ A₅) {Wty : A ⟶ A₅} (ρ : Wt ≫ y ≅ Wty)
    {Wt' : F.obj A ⟶ F.obj A₄} {Wty' : F.obj A ⟶ F.obj A₅} (σt : F.map Wt ≅ Wt') (σty : F.map Wty ≅ Wty')
    (ρ' : Wt' ≫ F.map y ≅ Wty')
    (H : F.map₂ ρ.hom ≫ σty.hom = (F.mapComp Wt y).hom ≫ σt.hom ▷ F.map y ≫ ρ'.hom) :
    F.map₂ (α_ k Wt y ≪≫ whiskerLeftIso k ρ).hom ≫ (F.mapComp k Wty ≪≫ whiskerLeftIso (F.map k) σty).hom =
      (F.mapComp (k ≫ Wt) y).hom ≫ (F.mapComp k Wt ≪≫ whiskerLeftIso (F.map k) σt).hom ▷ F.map y ≫
        (α_ (F.map k) Wt' (F.map y) ≪≫ whiskerLeftIso (F.map k) ρ').hom := by
  have H' : (F.mapComp Wt y).inv ≫ F.map₂ ρ.hom ≫ σty.hom = σt.hom ▷ F.map y ≫ ρ'.hom := by
    rw [H, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (F.mapComp (k ≫ Wt) y).hom ⊗≫ (F.mapComp k Wt).hom ▷ F.map y ⊗≫
          F.map k ◁ ((F.mapComp Wt y).inv ≫ F.map₂ ρ.hom ≫ σty.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [H']
        bicategory

/-- **The splitting of a right-nested word against one more letter at its end**: the associativity axiom of the composition
constraint, three times. -/
theorem prefixSplit₃_tailAssoc {A₀ A₁ A₂ A₃ A₄ A₅ : C} (w₁ : A₀ ⟶ A₁) (w₂ : A₁ ⟶ A₂) (w₃ : A₂ ⟶ A₃) (t : A₃ ⟶ A₄)
    (y : A₄ ⟶ A₅) :
    F.map₂ (tailAssoc₃ w₁ w₂ w₃ t y).hom ≫ (prefixSplit₃ F w₁ w₂ w₃ (t ≫ y)).hom ≫
        F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp t y).hom =
      (F.mapComp (w₁ ≫ w₂ ≫ w₃ ≫ t) y).hom ≫ (prefixSplit₃ F w₁ w₂ w₃ t).hom ▷ F.map y ≫
        (tailAssoc₃ (F.map w₁) (F.map w₂) (F.map w₃) (F.map t) (F.map y)).hom := by
  have h₃ : F.map₂ (α_ w₃ t y).hom ≫ (F.mapComp w₃ (t ≫ y) ≪≫ whiskerLeftIso (F.map w₃) (F.mapComp t y)).hom =
      (F.mapComp (w₃ ≫ t) y).hom ≫ (F.mapComp w₃ t).hom ▷ F.map y ≫ (α_ (F.map w₃) (F.map t) (F.map y)).hom := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Pseudofunctor.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_inv_hom, Category.comp_id]
  have h₂ := split_assoc_step F w₂ y (α_ w₃ t y) (F.mapComp w₃ t)
    (F.mapComp w₃ (t ≫ y) ≪≫ whiskerLeftIso (F.map w₃) (F.mapComp t y)) (α_ (F.map w₃) (F.map t) (F.map y)) h₃
  have h₁ := split_assoc_step F w₁ y (α_ w₂ (w₃ ≫ t) y ≪≫ whiskerLeftIso w₂ (α_ w₃ t y))
    (F.mapComp w₂ (w₃ ≫ t) ≪≫ whiskerLeftIso (F.map w₂) (F.mapComp w₃ t))
    (F.mapComp w₂ (w₃ ≫ t ≫ y) ≪≫
      whiskerLeftIso (F.map w₂) (F.mapComp w₃ (t ≫ y) ≪≫ whiskerLeftIso (F.map w₃) (F.mapComp t y)))
    (α_ (F.map w₂) (F.map w₃ ≫ F.map t) (F.map y) ≪≫ whiskerLeftIso (F.map w₂) (α_ (F.map w₃) (F.map t) (F.map y))) h₂
  simp only [tailAssoc₃, prefixSplit₃, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc] at h₁ ⊢
  exact h₁

section Pasting

variable {P Q Q₁ Z Y₁ Y₂ A₁ A₂ A₃ : C}
  {x : P ⟶ Q} {u : Q ⟶ Q₁} {l : Q₁ ⟶ Z} {v : Q ⟶ Y₁} {g : Y₁ ⟶ Y₂} {r : Y₂ ⟶ Z}
  {w₁ : P ⟶ A₁} {w₂ : A₁ ⟶ A₂} {w₃ : A₂ ⟶ A₃} {w₄ : A₃ ⟶ Y₁} {gh : A₃ ⟶ Y₂}

/-- **A pseudofunctor on the three-cell pasting, between the split words** (module docstring). -/
theorem slot_pasting₃ (s : u ≫ l ≅ v ≫ g ≫ r) (θ : x ≫ v ≅ w₁ ≫ w₂ ≫ w₃ ≫ w₄) (τ : w₄ ≫ g ≅ gh)
    (m : x ≫ u ≫ l ≅ w₁ ≫ w₂ ≫ w₃ ≫ gh ≫ r)
    (hm : m.hom = x ◁ s.hom ≫ (α_ x v (g ≫ r)).inv ≫ θ.hom ▷ (g ≫ r) ≫ (tailAssoc₃ w₁ w₂ w₃ w₄ (g ≫ r)).hom ≫
      w₁ ◁ w₂ ◁ w₃ ◁ ((α_ w₄ g r).inv ≫ τ.hom ▷ r))
    (T₂ : F.map x ≫ F.map u ≫ F.map l ≅ F.map w₁ ≫ F.map w₂ ≫ F.map w₃ ≫ F.map gh ≫ F.map r)
    (hT₂ : T₂.hom = (F.map x ◁ (F.mapComp u l).inv ≫ (F.mapComp x (u ≫ l)).inv) ≫ F.map₂ m.hom ≫
      (F.mapComp w₁ (w₂ ≫ w₃ ≫ gh ≫ r)).hom ≫
      F.map w₁ ◁ ((F.mapComp w₂ (w₃ ≫ gh ≫ r)).hom ≫
        F.map w₂ ◁ ((F.mapComp w₃ (gh ≫ r)).hom ≫ F.map w₃ ◁ (F.mapComp gh r).hom)))
    (SSR : F.map u ≫ F.map l ≅ F.map v ≫ F.map g ≫ F.map r)
    (hSSR : SSR.hom = (F.mapComp u l).inv ≫ F.map₂ s.hom ≫ (F.mapComp v (g ≫ r)).hom ≫ F.map v ◁ (F.mapComp g r).hom)
    (ZR : F.map x ≫ F.map v ≅ F.map w₁ ≫ F.map w₂ ≫ F.map w₃ ≫ F.map w₄)
    (hZR : ZR.hom = (F.mapComp x v).inv ≫ F.map₂ θ.hom ≫ (prefixSplit₃ F w₁ w₂ w₃ w₄).hom)
    (SPLIT : F.map gh ≅ F.map w₄ ≫ F.map g)
    (hSPLIT : SPLIT.hom = F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) :
    T₂.hom ≫ F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (SPLIT.hom ▷ F.map r) =
      F.map x ◁ SSR.hom ≫ (α_ (F.map x) (F.map v) (F.map g ≫ F.map r)).inv ≫ ZR.hom ▷ (F.map g ≫ F.map r) ≫
        (tailAssoc₃ (F.map w₁) (F.map w₂) (F.map w₃) (F.map w₄) (F.map g ≫ F.map r)).hom ≫
        F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (α_ (F.map w₄) (F.map g) (F.map r)).inv := by
  -- the four pieces
  have ha : (F.mapComp x (u ≫ l)).inv ≫ F.map₂ (x ◁ s.hom) = F.map x ◁ F.map₂ s.hom ≫ (F.mapComp x (v ≫ g ≫ r)).inv := by
    simp only [Pseudofunctor.map₂_whisker_left, Iso.inv_hom_id_assoc]
  have hb : (F.mapComp x (v ≫ g ≫ r)).inv ≫ F.map₂ (α_ x v (g ≫ r)).inv =
      F.map x ◁ (F.mapComp v (g ≫ r)).hom ≫ (α_ (F.map x) (F.map v) (F.map (g ≫ r))).inv ≫
        (F.mapComp x v).inv ▷ F.map (g ≫ r) ≫ (F.mapComp (x ≫ v) (g ≫ r)).inv := by
    simp only [Pseudofunctor.map₂_associator_inv, Iso.inv_hom_id_assoc]
  have hc : (F.mapComp (x ≫ v) (g ≫ r)).inv ≫ F.map₂ (θ.hom ▷ (g ≫ r)) =
      F.map₂ θ.hom ▷ F.map (g ≫ r) ≫ (F.mapComp (w₁ ≫ w₂ ≫ w₃ ≫ w₄) (g ≫ r)).inv := by
    simp only [Pseudofunctor.map₂_whisker_right, Iso.inv_hom_id_assoc]
  have hd : (F.mapComp (w₁ ≫ w₂ ≫ w₃ ≫ w₄) (g ≫ r)).inv ≫ F.map₂ (tailAssoc₃ w₁ w₂ w₃ w₄ (g ≫ r)).hom ≫
        (prefixSplit₃ F w₁ w₂ w₃ (w₄ ≫ g ≫ r)).hom =
      (prefixSplit₃ F w₁ w₂ w₃ w₄).hom ▷ F.map (g ≫ r) ≫
        (tailAssoc₃ (F.map w₁) (F.map w₂) (F.map w₃) (F.map w₄) (F.map (g ≫ r))).hom ≫
        F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp w₄ (g ≫ r)).inv := by
    have h := prefixSplit₃_tailAssoc F w₁ w₂ w₃ w₄ (g ≫ r)
    rw [← cancel_mono (F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp w₄ (g ≫ r)).hom)]
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    rw [h, Iso.inv_hom_id_assoc]
  have he := prefixSplit₃_natural F w₁ w₂ w₃ ((α_ w₄ g r).inv ≫ τ.hom ▷ r)
  have hf : (F.mapComp w₄ (g ≫ r)).inv ≫ F.map₂ ((α_ w₄ g r).inv ≫ τ.hom ▷ r) ≫ (F.mapComp gh r).hom ≫
        (F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) ▷ F.map r =
      F.map w₄ ◁ (F.mapComp g r).hom ≫ (α_ (F.map w₄) (F.map g) (F.map r)).inv := by
    have hτ : F.map₂ τ.hom ▷ F.map r ≫ F.map₂ τ.inv ▷ F.map r = 𝟙 _ := by
      rw [← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id, id_whiskerRight]
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator_inv, Pseudofunctor.map₂_whisker_right, Category.assoc,
      Iso.inv_hom_id_assoc, comp_whiskerRight, reassoc_of% hτ, inv_hom_whiskerRight, Category.comp_id]
  rw [hT₂, hSSR, hZR, hSPLIT, hm]
  simp only [PrelaxFunctor.map₂_comp, Category.assoc]
  calc _ = F.map x ◁ (F.mapComp u l).inv ≫ ((F.mapComp x (u ≫ l)).inv ≫ F.map₂ (x ◁ s.hom)) ≫ F.map₂ (α_ x v (g ≫ r)).inv ≫
          F.map₂ (θ.hom ▷ (g ≫ r)) ≫ F.map₂ (tailAssoc₃ w₁ w₂ w₃ w₄ (g ≫ r)).hom ≫
          (F.map₂ (w₁ ◁ w₂ ◁ w₃ ◁ ((α_ w₄ g r).inv ≫ τ.hom ▷ r)) ≫ (prefixSplit₃ F w₁ w₂ w₃ (gh ≫ r)).hom) ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp gh r).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ ((F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) ▷ F.map r) := by
        simp only [prefixSplit₃, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
    _ = F.map x ◁ (F.mapComp u l).inv ≫ F.map x ◁ F.map₂ s.hom ≫
          ((F.mapComp x (v ≫ g ≫ r)).inv ≫ F.map₂ (α_ x v (g ≫ r)).inv) ≫
          F.map₂ (θ.hom ▷ (g ≫ r)) ≫ F.map₂ (tailAssoc₃ w₁ w₂ w₃ w₄ (g ≫ r)).hom ≫
          (prefixSplit₃ F w₁ w₂ w₃ (w₄ ≫ g ≫ r)).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ F.map₂ ((α_ w₄ g r).inv ≫ τ.hom ▷ r) ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp gh r).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ ((F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) ▷ F.map r) := by
        rw [ha, he]
        simp only [Category.assoc]
    _ = F.map x ◁ (F.mapComp u l).inv ≫ F.map x ◁ F.map₂ s.hom ≫
          F.map x ◁ (F.mapComp v (g ≫ r)).hom ≫ (α_ (F.map x) (F.map v) (F.map (g ≫ r))).inv ≫
          (F.mapComp x v).inv ▷ F.map (g ≫ r) ≫
          ((F.mapComp (x ≫ v) (g ≫ r)).inv ≫ F.map₂ (θ.hom ▷ (g ≫ r))) ≫ F.map₂ (tailAssoc₃ w₁ w₂ w₃ w₄ (g ≫ r)).hom ≫
          (prefixSplit₃ F w₁ w₂ w₃ (w₄ ≫ g ≫ r)).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ F.map₂ ((α_ w₄ g r).inv ≫ τ.hom ▷ r) ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp gh r).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ ((F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) ▷ F.map r) := by
        rw [hb]
        simp only [Category.assoc]
    _ = F.map x ◁ (F.mapComp u l).inv ≫ F.map x ◁ F.map₂ s.hom ≫
          F.map x ◁ (F.mapComp v (g ≫ r)).hom ≫ (α_ (F.map x) (F.map v) (F.map (g ≫ r))).inv ≫
          (F.mapComp x v).inv ▷ F.map (g ≫ r) ≫ F.map₂ θ.hom ▷ F.map (g ≫ r) ≫
          ((F.mapComp (w₁ ≫ w₂ ≫ w₃ ≫ w₄) (g ≫ r)).inv ≫ F.map₂ (tailAssoc₃ w₁ w₂ w₃ w₄ (g ≫ r)).hom ≫
            (prefixSplit₃ F w₁ w₂ w₃ (w₄ ≫ g ≫ r)).hom) ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ F.map₂ ((α_ w₄ g r).inv ≫ τ.hom ▷ r) ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (F.mapComp gh r).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ ((F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) ▷ F.map r) := by
        rw [hc]
        simp only [Category.assoc]
    _ = F.map x ◁ (F.mapComp u l).inv ≫ F.map x ◁ F.map₂ s.hom ≫
          F.map x ◁ (F.mapComp v (g ≫ r)).hom ≫ (α_ (F.map x) (F.map v) (F.map (g ≫ r))).inv ≫
          (F.mapComp x v).inv ▷ F.map (g ≫ r) ≫ F.map₂ θ.hom ▷ F.map (g ≫ r) ≫
          (prefixSplit₃ F w₁ w₂ w₃ w₄).hom ▷ F.map (g ≫ r) ≫
          (tailAssoc₃ (F.map w₁) (F.map w₂) (F.map w₃) (F.map w₄) (F.map (g ≫ r))).hom ≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ ((F.mapComp w₄ (g ≫ r)).inv ≫ F.map₂ ((α_ w₄ g r).inv ≫ τ.hom ▷ r) ≫
            (F.mapComp gh r).hom ≫ (F.map₂ τ.inv ≫ (F.mapComp w₄ g).hom) ▷ F.map r) := by
        rw [hd]
        simp only [Category.assoc, whiskerLeft_comp]
    _ = 𝟙 _ ⊗≫ F.map x ◁ ((F.mapComp u l).inv ≫ F.map₂ s.hom ≫ (F.mapComp v (g ≫ r)).hom) ⊗≫
          (((F.mapComp x v).inv ≫ F.map₂ θ.hom ≫ (prefixSplit₃ F w₁ w₂ w₃ w₄).hom) ▷ F.map (g ≫ r) ≫
            (F.map w₁ ≫ F.map w₂ ≫ F.map w₃ ≫ F.map w₄) ◁ (F.mapComp g r).hom) ⊗≫
          (tailAssoc₃ (F.map w₁) (F.map w₂) (F.map w₃) (F.map w₄) (F.map g ≫ F.map r)).hom ⊗≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (α_ (F.map w₄) (F.map g) (F.map r)).inv ⊗≫ 𝟙 _ := by
        rw [hf]
        simp only [tailAssoc₃, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ F.map x ◁ ((F.mapComp u l).inv ≫ F.map₂ s.hom ≫ (F.mapComp v (g ≫ r)).hom) ⊗≫
          ((F.map x ≫ F.map v) ◁ (F.mapComp g r).hom ≫
            ((F.mapComp x v).inv ≫ F.map₂ θ.hom ≫ (prefixSplit₃ F w₁ w₂ w₃ w₄).hom) ▷ (F.map g ≫ F.map r)) ⊗≫
          (tailAssoc₃ (F.map w₁) (F.map w₂) (F.map w₃) (F.map w₄) (F.map g ≫ F.map r)).hom ⊗≫
          F.map w₁ ◁ F.map w₂ ◁ F.map w₃ ◁ (α_ (F.map w₄) (F.map g) (F.map r)).inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [tailAssoc₃, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory

end Pasting

section Assembly

variable {O₀ O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₉ B₁ B₂ B₃ B₄ : D}
  {p : O₀ ⟶ O₁} {X : O₁ ⟶ O₂} {U : O₂ ⟶ O₃} {Λ : O₃ ⟶ O₄} {f : O₄ ⟶ O₉}
  {W₁ : O₁ ⟶ B₁} {W₂ : B₁ ⟶ B₂} {W₃ : B₂ ⟶ B₃} {W₄ : B₃ ⟶ B₄} {GH : B₃ ⟶ O₅} {G : B₄ ⟶ O₅} {Rr : O₅ ⟶ O₄}
  {Bv : O₂ ⟶ B₄} {b : O₄ ⟶ O₆} {b' : O₆ ⟶ O₄} {CT : B₄ ⟶ O₇} {SK : O₇ ⟶ O₉}

/-- **The slide square at step 3 of the core, assembled** (any bicategory): from the identity of the left letters (`hstar`, the
conclusion of `slot_pasting₃`), the cells `T₂` (the second step of the slide chain), `ν` (its third step), `ρ = SPLIT ; SB` compose to
the slide side of the sink square at `χ` (`SSR`, `ν`, `SB`) followed by step 3 of the core (`ZR`). Two interchanges. -/
theorem slideTheta_abs (T₂ : X ≫ U ≫ Λ ≅ W₁ ≫ W₂ ≫ W₃ ≫ GH ≫ Rr) (ν : f ≅ b ≫ b' ≫ f) (SPLIT : GH ≅ W₄ ≫ G)
    (SB : G ≫ Rr ≫ b ≫ b' ≫ f ≅ CT ≫ SK) (SSR : U ≫ Λ ≅ Bv ≫ G ≫ Rr) (ZR : X ≫ Bv ≅ W₁ ≫ W₂ ≫ W₃ ≫ W₄)
    (hstar : T₂.hom ≫ W₁ ◁ W₂ ◁ W₃ ◁ (SPLIT.hom ▷ Rr) =
      X ◁ SSR.hom ≫ (α_ X Bv (G ≫ Rr)).inv ≫ ZR.hom ▷ (G ≫ Rr) ≫ (tailAssoc₃ W₁ W₂ W₃ W₄ (G ≫ Rr)).hom ≫
        W₁ ◁ W₂ ◁ W₃ ◁ (α_ W₄ G Rr).inv) :
    𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ p ◁ (T₂.hom ▷ f) ⊗≫ (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ GH ≫ Rr) ◁ ν.hom ⊗≫
        (p ≫ W₁ ≫ W₂ ≫ W₃) ◁ (SPLIT.hom ▷ (Rr ≫ b ≫ b' ≫ f)) ⊗≫ (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄) ◁ SB.hom ⊗≫
        𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) =
      𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ (p ≫ X) ◁ (SSR.hom ▷ f) ⊗≫ (p ≫ X ≫ Bv ≫ G ≫ Rr) ◁ ν.hom ⊗≫
        (p ≫ X ≫ Bv) ◁ SB.hom ⊗≫ p ◁ (ZR.hom ▷ (CT ≫ SK)) ⊗≫ 𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) := by
  calc _ = 𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ p ◁ (T₂.hom ▷ f) ⊗≫
          (p ≫ W₁ ≫ W₂ ≫ W₃) ◁ ((GH ≫ Rr) ◁ ν.hom ≫ (SPLIT.hom ▷ Rr) ▷ (b ≫ b' ≫ f)) ⊗≫
          (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄) ◁ SB.hom ⊗≫ 𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) := by
        bicategory
    _ = 𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ p ◁ (T₂.hom ▷ f) ⊗≫
          (p ≫ W₁ ≫ W₂ ≫ W₃) ◁ ((SPLIT.hom ▷ Rr) ▷ f ≫ ((W₄ ≫ G) ≫ Rr) ◁ ν.hom) ⊗≫
          (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄) ◁ SB.hom ⊗≫ 𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) := by
        rw [whisker_exchange]
    _ = 𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ p ◁ ((T₂.hom ≫ W₁ ◁ W₂ ◁ W₃ ◁ (SPLIT.hom ▷ Rr)) ▷ f) ⊗≫
          (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄) ◁
            ((α_ G Rr f).inv ≫ (G ≫ Rr) ◁ ν.hom ≫ (α_ G Rr (b ≫ b' ≫ f)).hom ≫ SB.hom) ⊗≫
          𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) := by
        bicategory
    _ = 𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ (p ≫ X) ◁ (SSR.hom ▷ f) ⊗≫
          p ◁ (ZR.hom ▷ (G ≫ Rr ≫ f) ≫
            (W₁ ≫ W₂ ≫ W₃ ≫ W₄) ◁ ((α_ G Rr f).inv ≫ (G ≫ Rr) ◁ ν.hom ≫ (α_ G Rr (b ≫ b' ≫ f)).hom ≫ SB.hom)) ⊗≫
          𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) := by
        rw [hstar]
        simp only [tailAssoc₃, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 (p ≫ X ≫ U ≫ Λ ≫ f) ⊗≫ (p ≫ X) ◁ (SSR.hom ▷ f) ⊗≫
          p ◁ ((X ≫ Bv) ◁ ((α_ G Rr f).inv ≫ (G ≫ Rr) ◁ ν.hom ≫ (α_ G Rr (b ≫ b' ≫ f)).hom ≫ SB.hom) ≫
            ZR.hom ▷ (CT ≫ SK)) ⊗≫
          𝟙 (p ≫ W₁ ≫ W₂ ≫ W₃ ≫ W₄ ≫ CT ≫ SK) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end Assembly

end Cattrace.SlideThetaAbstract
