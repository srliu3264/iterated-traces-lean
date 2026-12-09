import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.WordSplitCell

/-!
# The collected constraints of a pseudofunctor against a cell on a right-nested word

(G2 hand lv; brick for `lem_three_block_openings_sort_bot_levels_coev`, step (B2), and for the top route's B3a.) A chain of cells on a
word, each acting on a few adjacent letters, is lifted into a slot `F(−)` cell by cell (`wordSplitIso_cell`), but the trees of the
split words differ from cell to cell. Here every word is RIGHT-NESTED: `rcons w₁ w₂` conses the letters of `w₁` one at a time in front of
`w₂`, so that the tree of `rcons pre (rcons u post)` depends only on the letters, and the collected constraints of consecutive cells
cancel exactly. A cell `θ : u.eval ⟶ u'.eval` read on the right-nested words is `lwhisker pre (rwhisker θ post)` — `θ ▷ post.eval` between
the re-associations `rconsIso`, then whiskered on the left letter by letter — and `lift_cell` says its image under `F`, between the collected
constraints of the two right-nested words, is `F(pre)-letters ◁ ((split u)⁻¹ ; F(θ) ; split u') ▷ F(post)-letters` between the
re-associations `wordSplitRcons` of the split words (associators of the target bicategory only). `map₂_rconsIso_wordSplitIso` is the
collected constraints against the re-association (`wordSplitIso_assoc` iterated), the two whiskering lemmas are SB's
`wordSplitIso_whiskerLeft` and MS's `wordSplitIso_whiskerRight`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace Cattrace.Pseudofunctor.StrongTrans.Word

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]

/-- Right-nested concatenation: the letters of `w₁` consed in front of `w₂`, one at a time (the tree of the result depends only on the
letters of `w₁` and the tree of `w₂`). -/
def rcons : ∀ {a b c : A}, Word a b → Word b c → Word a c
  | _, _, _, .of f, w => .comp (.of f) w
  | _, _, _, .comp w₁ w₂, w => rcons w₁ (rcons w₂ w)

@[simp] theorem rcons_of {a b c : A} (f : a ⟶ b) (w : Word b c) : rcons (.of f) w = .comp (.of f) w := rfl

@[simp] theorem rcons_comp {a b c d : A} (w₁ : Word a b) (w₂ : Word b c) (w : Word c d) :
    rcons (.comp w₁ w₂) w = rcons w₁ (rcons w₂ w) := rfl

/-- The re-association `w₁.eval ≫ w₂.eval ≅ (rcons w₁ w₂).eval` (associators of `A` only). -/
def rconsIso : ∀ {a b c : A} (w₁ : Word a b) (w₂ : Word b c), w₁.eval ≫ w₂.eval ≅ (rcons w₁ w₂).eval
  | _, _, _, .of _, _ => Iso.refl _
  | _, _, _, .comp w₁ w₂, w =>
      α_ w₁.eval w₂.eval w.eval ≪≫ whiskerLeftIso w₁.eval (rconsIso w₂ w) ≪≫ rconsIso w₁ (rcons w₂ w)

/-- A cell `θ : u.eval ⟶ u'.eval` whiskered on the left by the letters of `pre`, one at a time, on the right-nested words. -/
def lwhisker : ∀ {a b c : A} (pre : Word a b) {u u' : Word b c}, (u.eval ⟶ u'.eval) → ((rcons pre u).eval ⟶ (rcons pre u').eval)
  | _, _, _, .of f, _, _, θ => f ◁ θ
  | _, _, _, .comp w₁ w₂, _, _, θ => lwhisker w₁ (lwhisker w₂ θ)

@[simp] theorem lwhisker_of {a b c : A} (f : a ⟶ b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval) :
    lwhisker (.of f) θ = f ◁ θ := rfl

@[simp] theorem lwhisker_comp {a b c d : A} (w₁ : Word a b) (w₂ : Word b c) {u u' : Word c d} (θ : u.eval ⟶ u'.eval) :
    lwhisker (.comp w₁ w₂) θ = lwhisker w₁ (lwhisker w₂ θ) := rfl

/-- A cell `θ : u.eval ⟶ u'.eval` whiskered on the right by `post`, read on the right-nested words `rcons u post`, `rcons u' post`. -/
def rwhisker {a b c : A} {u u' : Word a b} (θ : u.eval ⟶ u'.eval) (post : Word b c) :
    (rcons u post).eval ⟶ (rcons u' post).eval :=
  (rconsIso u post).inv ≫ θ ▷ post.eval ≫ (rconsIso u' post).hom

end Cattrace.Pseudofunctor.StrongTrans.Word

namespace Cattrace.Pseudofunctor

open CategoryTheory.Pseudofunctor
open Cattrace.Pseudofunctor.StrongTrans (Word)
open Cattrace.Pseudofunctor.StrongTrans.Word (rcons rconsIso lwhisker rwhisker)

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : A ⥤ᵖ C)

/-- The re-association of the split words, `F(w₁)-letters ≫ F(w₂)-letters ≅ F(rcons w₁ w₂)-letters` (associators of `C` only). -/
def wordSplitRcons : ∀ {a b c : A} (w₁ : Word a b) (w₂ : Word b c), wordSplit F w₁ ≫ wordSplit F w₂ ≅ wordSplit F (rcons w₁ w₂)
  | _, _, _, .of _, _ => Iso.refl _
  | _, _, _, .comp w₁ w₂, w =>
      α_ (wordSplit F w₁) (wordSplit F w₂) (wordSplit F w) ≪≫ whiskerLeftIso (wordSplit F w₁) (wordSplitRcons w₂ w) ≪≫
        wordSplitRcons w₁ (rcons w₂ w)

set_option backward.isDefEq.respectTransparency false in
/-- The collected constraints against the re-association: `F(rconsIso w₁ w₂) ; split (rcons w₁ w₂) = split (w₁ ⊙ w₂) ; wordSplitRcons`
(`wordSplitIso_assoc` and `wordSplitIso_whiskerLeft`, by induction on `w₁`). -/
theorem map₂_rconsIso_wordSplitIso : ∀ {a b c : A} (w₁ : Word a b) (w₂ : Word b c),
    F.map₂ (rconsIso w₁ w₂).hom ≫ (wordSplitIso F (rcons w₁ w₂)).hom =
      (wordSplitIso F (.comp w₁ w₂)).hom ≫ (wordSplitRcons F w₁ w₂).hom
  | _, _, _, .of f, w => by
      dsimp only [rconsIso, wordSplitRcons, StrongTrans.Word.rcons_of]
      simp only [Iso.refl_hom, PrelaxFunctor.map₂_id, Category.id_comp]
      exact (Category.comp_id _).symm
  | _, _, _, .comp w₁ w₂, w => by
      have h₂ := map₂_rconsIso_wordSplitIso w₂ w
      have h₁ := map₂_rconsIso_wordSplitIso w₁ (rcons w₂ w)
      dsimp only [rconsIso, wordSplitRcons, StrongTrans.Word.rcons_comp]
      simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂_comp, Category.assoc]
      rw [h₁, reassoc_of% (wordSplitIso_whiskerLeft F w₁ (w₂ := .comp w₂ w) (w₂' := rcons w₂ w) (rconsIso w₂ w).hom
        (wordSplitRcons F w₂ w).hom h₂), reassoc_of% (wordSplitIso_assoc F w₁ w₂ w)]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse form: `split (rcons w₁ w₂)⁻¹ ; F(rconsIso w₁ w₂)⁻¹ ; split (w₁ ⊙ w₂) = wordSplitRcons⁻¹`. -/
theorem wordSplitIso_rcons_inv_map₂ {a b c : A} (w₁ : Word a b) (w₂ : Word b c) :
    (wordSplitIso F (rcons w₁ w₂)).inv ≫ F.map₂ (rconsIso w₁ w₂).inv ≫ (wordSplitIso F (.comp w₁ w₂)).hom =
      (wordSplitRcons F w₁ w₂).inv := by
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc, ← map₂_rconsIso_wordSplitIso, ← Category.assoc,
    ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The lift of a cell whiskered on the right, on the right-nested words: between the collected constraints,
`F(rwhisker θ post) = wordSplitRcons⁻¹ ; ((split u)⁻¹ ; F(θ) ; split u') ▷ F(post)-letters ; wordSplitRcons`. -/
theorem lift_rwhisker {a b c : A} {u u' : Word a b} (θ : u.eval ⟶ u'.eval) (post : Word b c) :
    (wordSplitIso F (rcons u post)).inv ≫ F.map₂ (rwhisker θ post) ≫ (wordSplitIso F (rcons u' post)).hom =
      (wordSplitRcons F u post).inv ≫
        (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post) ≫
        (wordSplitRcons F u' post).hom := by
  have hW := wordSplitIso_whiskerRight F θ ((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom)
    (by simp only [Iso.hom_inv_id_assoc]) post
  rw [rwhisker, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, Category.assoc, Category.assoc,
    map₂_rconsIso_wordSplitIso, reassoc_of% hW, reassoc_of% (wordSplitIso_rcons_inv_map₂ F u post)]

set_option backward.isDefEq.respectTransparency false in
/-- The lift of a cell whiskered on the left by the letters of `pre`, on the right-nested words. -/
theorem lift_lwhisker : ∀ {a b c : A} (pre : Word a b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval),
    (wordSplitIso F (rcons pre u)).inv ≫ F.map₂ (lwhisker pre θ) ≫ (wordSplitIso F (rcons pre u')).hom =
      (wordSplitRcons F pre u).inv ≫
        (wordSplit F pre ◁ ((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom)) ≫
        (wordSplitRcons F pre u').hom
  | _, _, _, .of f, u, u', θ => by
      have h := wordSplitIso_whiskerLeft F (.of f) θ ((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom)
        (by simp only [Iso.hom_inv_id_assoc])
      dsimp only [StrongTrans.Word.lwhisker_of, StrongTrans.Word.rcons_of, wordSplitRcons, Iso.refl_inv, Iso.refl_hom]
      erw [Category.id_comp, Category.comp_id]
      rw [Iso.inv_comp_eq]
      exact h
  | _, _, _, .comp w₁ w₂, u, u', θ => by
      have h₂ := lift_lwhisker w₂ θ
      have h₁ := lift_lwhisker w₁ (lwhisker w₂ θ)
      dsimp only [StrongTrans.Word.lwhisker_comp, StrongTrans.Word.rcons_comp]
      rw [h₁, h₂]
      dsimp only [wordSplitRcons]
      simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, wordSplit_comp, Category.assoc,
        whiskerLeft_comp, comp_whiskerLeft, Iso.inv_hom_id_assoc]

/-- **The lift of a cell on a right-nested word**: `θ : u.eval ⟶ u'.eval`, whiskered by the letters of `pre` on the left and by `post` on the
right, between the collected constraints of the two right-nested words, is `F(pre)-letters ◁ ((split u)⁻¹ ; F(θ) ; split u') ▷
F(post)-letters` between the re-associations of the split words. -/
theorem lift_cell {a b c d : A} (pre : Word a b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval) (post : Word c d) :
    (wordSplitIso F (rcons pre (rcons u post))).inv ≫ F.map₂ (lwhisker pre (rwhisker θ post)) ≫
        (wordSplitIso F (rcons pre (rcons u' post))).hom =
      (wordSplitRcons F pre (rcons u post)).inv ≫
        (wordSplit F pre ◁ ((wordSplitRcons F u post).inv ≫
          (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post) ≫
          (wordSplitRcons F u' post).hom)) ≫
        (wordSplitRcons F pre (rcons u' post)).hom := by
  rw [lift_lwhisker, lift_rwhisker]

/-- `lift_cell` solved for `F(lwhisker pre (rwhisker θ post))`: the form that rewrites a chain of cells, the collected constraints of
consecutive cells cancelling (`Iso.inv_hom_id_assoc`). -/
theorem map₂_lwhisker_rwhisker {a b c d : A} (pre : Word a b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval) (post : Word c d) :
    F.map₂ (lwhisker pre (rwhisker θ post)) =
      (wordSplitIso F (rcons pre (rcons u post))).hom ≫ (wordSplitRcons F pre (rcons u post)).inv ≫
        (wordSplit F pre ◁ ((wordSplitRcons F u post).inv ≫
          (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post) ≫
          (wordSplitRcons F u' post).hom)) ≫
        (wordSplitRcons F pre (rcons u' post)).hom ≫ (wordSplitIso F (rcons pre (rcons u' post))).inv := by
  have h := lift_cell F pre θ post
  rw [Iso.inv_comp_eq] at h
  rw [(Iso.eq_comp_inv _).mpr h]
  simp only [Category.assoc]

/-- `lift_lwhisker` solved for `F(lwhisker pre θ)` (a cell at the end of the word). -/
theorem map₂_lwhisker {a b c : A} (pre : Word a b) {u u' : Word b c} (θ : u.eval ⟶ u'.eval) :
    F.map₂ (lwhisker pre θ) =
      (wordSplitIso F (rcons pre u)).hom ≫ (wordSplitRcons F pre u).inv ≫
        (wordSplit F pre ◁ ((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom)) ≫
        (wordSplitRcons F pre u').hom ≫ (wordSplitIso F (rcons pre u')).inv := by
  have h := lift_lwhisker F pre θ
  rw [Iso.inv_comp_eq] at h
  rw [(Iso.eq_comp_inv _).mpr h]
  simp only [Category.assoc]

/-- `lift_rwhisker` solved for `F(rwhisker θ post)` (a cell at the start of the word). -/
theorem map₂_rwhisker {a b c : A} {u u' : Word a b} (θ : u.eval ⟶ u'.eval) (post : Word b c) :
    F.map₂ (rwhisker θ post) =
      (wordSplitIso F (rcons u post)).hom ≫ (wordSplitRcons F u post).inv ≫
        (((wordSplitIso F u).inv ≫ F.map₂ θ ≫ (wordSplitIso F u').hom) ▷ wordSplit F post) ≫
        (wordSplitRcons F u' post).hom ≫ (wordSplitIso F (rcons u' post)).inv := by
  have h := lift_rwhisker F θ post
  rw [Iso.inv_comp_eq] at h
  rw [(Iso.eq_comp_inv _).mpr h]
  simp only [Category.assoc]

end Cattrace.Pseudofunctor
