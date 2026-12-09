import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor

/-! # `ThreeFoldBraidCompat.TransportSquares`: the square calculus behind `Word.transport`

G2 (p45 hand), 2026-10-30. Internal to P5 (imported by `ThreeFoldBraidCompat.TransportCast`; names not frozen). A *square* is a 2-cell
`θ : v ≫ c' ⟶ c ≫ v'` (`v`, `v'` the vertical 1-cells carried by the strands, `c`, `c'` the horizontal coherence 1-cells);
`Word.transport f w` is a square for every word, built by three operations that are the clauses of `Word.transport`:

- `pasteSq θ₁ θ₂` (the `comp` clause): the horizontal pasting of two squares;
- `tensorSqL u θ` (the `whiskerL` clause): `u ⊗ θ`, the tensorator-conjugate of `⊗(r_u ; l_u⁻¹, θ)`;
- `tensorSqR θ u` (the `whiskerR` clause): `θ ⊗ u`.

The coherence of these operations under the Gray-monoid fields is what the canonical transport needs: the reassociations
`tensorSqL (u₁ ⊗ u₂) θ ≍ tensorSqL u₁ (tensorSqL u₂ θ)`, `tensorSqR θ (u₁ ⊗ u₂) ≍ tensorSqR (tensorSqR θ u₁) u₂`,
`tensorSqL u (tensorSqR θ u') ≍ tensorSqR (tensorSqL u θ) u'` (GM2: `IsGrayMonoid.assocSource_eq` through
`Pseudofunctor.interchangerLike_heq`, as the GM4 lemmas of `Gray/InterchangerTensor`), the unit `tensorSqR θ (𝟙 I) ≍ θ`, and the
compatibility with pasting. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The three operations -/

section Ops

omit [BraidedMonoidalBicategory B] in
/-- The horizontal pasting of two squares (the `comp` clause of `Word.transport`). -/
def pasteSq {V V₁ V₂ Y Y₁ Y₂ : B} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂} {c₂' : Y₁ ⟶ Y₂}
    {v₂ : V₂ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) : v ≫ (c₁' ≫ c₂') ⟶ (c₁ ≫ c₂) ≫ v₂ :=
  (α_ _ _ _).inv ≫ θ₁ ▷ c₂' ≫ (α_ _ _ _).hom ≫ c₁ ◁ θ₂ ≫ (α_ _ _ _).inv

/-- The unitor pair `r_u ; l_u⁻¹ : u ≫ 𝟙 ⟶ 𝟙 ≫ u` (a cast in a 2-category). -/
abbrev unitorPair {P P' : B} (u : P ⟶ P') : u ≫ 𝟙 P' ⟶ 𝟙 P ≫ u := (ρ_ u).hom ≫ (λ_ u).inv

/-- `u ⊗ θ`: the square whiskered on the left by a 1-cell (the `whiskerL` clause of `Word.transport`). -/
def tensorSqL {P P' : B} (u : P ⟶ P') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (θ : v ≫ c' ⟶ c ≫ v') : (u ⊗ₘ v) ≫ (𝟙 P' ⊗ₘ c') ⟶ (𝟙 P ⊗ₘ c) ≫ (u ⊗ₘ v') :=
  ((tensorFun B).mapComp (u ×ₘ v) (𝟙 P' ×ₘ c')).inv ≫ (tensorFun B).map₂ (unitorPair u ×ₘ θ) ≫
    ((tensorFun B).mapComp (𝟙 P ×ₘ c) (u ×ₘ v')).hom

/-- `θ ⊗ u`: the square whiskered on the right by a 1-cell (the `whiskerR` clause of `Word.transport`). -/
def tensorSqR {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v') {Q Q' : B}
    (u : Q ⟶ Q') : (v ⊗ₘ u) ≫ (c' ⊗ₘ 𝟙 Q') ⟶ (c ⊗ₘ 𝟙 Q) ≫ (v' ⊗ₘ u) :=
  ((tensorFun B).mapComp (v ×ₘ u) (c' ×ₘ 𝟙 Q')).inv ≫ (tensorFun B).map₂ (θ ×ₘ unitorPair u) ≫
    ((tensorFun B).mapComp (c ×ₘ 𝟙 Q) (v' ×ₘ u)).hom

end Ops

/-! ### `Word.transport` through the three operations -/

section Transport

variable {X X' : B} (f : X ⟶ X')

theorem Word.transport_comp_hom {s t r : Obj (Option B)} (g : Word s t) (k : Word t r) :
    (Word.transport f (g.comp k)).hom = pasteSq (Word.transport f g).hom (Word.transport f k).hom := rfl

theorem Word.transport_whiskerL_hom (p : Obj (Option B)) {s t : Obj (Option B)} (g : Word s t) :
    (Word.transport f (Word.whiskerL p g)).hom = tensorSqL (p.hom f) (Word.transport f g).hom := rfl

theorem Word.transport_whiskerR_hom {s t : Obj (Option B)} (g : Word s t) (q : Obj (Option B)) :
    (Word.transport f (Word.whiskerR g q)).hom = tensorSqR (Word.transport f g).hom (q.hom f) := rfl

end Transport

/-! ### Reassociation: GM2 through `interchangerLike_heq` -/

section Reassoc

/-- `⊗(x, a ; b ; c) = ⊗(1, a) ; ⊗(x, b) ; ⊗(1, c)` on 2-cells (the pairs compose componentwise). -/
@[reassoc]
theorem tensor_map₂_mk_comp₃_snd {X X' Y Y' : B} {f g : X ⟶ X'} (x : f ⟶ g) {k₁ k₂ k₃ k₄ : Y ⟶ Y'} (a : k₁ ⟶ k₂) (b : k₂ ⟶ k₃)
    (c : k₃ ⟶ k₄) :
    (tensorFun B).map₂ ((x ×ₘ (a ≫ b ≫ c) : (f ×ₘ k₁) ⟶ (g ×ₘ k₄))) =
      (tensorFun B).map₂ ((𝟙 f ×ₘ a : (f ×ₘ k₁) ⟶ (f ×ₘ k₂))) ≫ (tensorFun B).map₂ ((x ×ₘ b : (f ×ₘ k₂) ⟶ (g ×ₘ k₃))) ≫
        (tensorFun B).map₂ ((𝟙 g ×ₘ c : (g ×ₘ k₃) ⟶ (g ×ₘ k₄))) := by
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- `⊗(a ; b ; c, x) = ⊗(a, 1) ; ⊗(b, x) ; ⊗(c, 1)` on 2-cells. -/
@[reassoc]
theorem tensor_map₂_mk_comp₃_fst {X X' Y Y' : B} {k₁ k₂ k₃ k₄ : X ⟶ X'} (a : k₁ ⟶ k₂) (b : k₂ ⟶ k₃) (c : k₃ ⟶ k₄) {f g : Y ⟶ Y'}
    (x : f ⟶ g) :
    (tensorFun B).map₂ (((a ≫ b ≫ c) ×ₘ x : (k₁ ×ₘ f) ⟶ (k₄ ×ₘ g))) =
      (tensorFun B).map₂ ((a ×ₘ 𝟙 f : (k₁ ×ₘ f) ⟶ (k₂ ×ₘ f))) ≫ (tensorFun B).map₂ ((b ×ₘ x : (k₂ ×ₘ f) ⟶ (k₃ ×ₘ g))) ≫
        (tensorFun B).map₂ ((c ×ₘ 𝟙 g : (k₃ ×ₘ g) ⟶ (k₄ ×ₘ g))) := by
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext rfl (by simp)

/-- `tensorSqL u (tensorSqR θ u')` is the `interchangerLike` of `⊗ ∘ (1 × ⊗)` at `(u, v, u')`. -/
theorem tensorSqL_tensorSqR_eq {P P' : B} (u : P ⟶ P') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (θ : v ≫ c' ⟶ c ≫ v') {Q Q' : B} (u' : Q ⟶ Q') :
    tensorSqL u (tensorSqR θ u') =
      ((assocTarget B (tensorFun B)).mapComp (u ×ₘ (v ×ₘ u')) (𝟙 P' ×ₘ (c' ×ₘ 𝟙 Q'))).inv ≫
        (assocTarget B (tensorFun B)).map₂ (unitorPair u ×ₘ (θ ×ₘ unitorPair u')) ≫
        ((assocTarget B (tensorFun B)).mapComp (𝟙 P ×ₘ (c ×ₘ 𝟙 Q)) (u ×ₘ (v' ×ₘ u'))).hom := by
  rw [assocTarget_mapComp_inv, assocTarget_mapComp_hom, assocTarget_map₂]
  simp only [tensorSqL, tensorSqR]
  rw [tensor_map₂_mk_comp₃_snd]
  simp only [Category.assoc]
  erw [Category.assoc]
  rfl

/-- `tensorSqR (tensorSqL u θ) u'` is the `interchangerLike` of `⊗ ∘ (⊗ × 1)` at `(u, v, u')`. -/
theorem tensorSqR_tensorSqL_eq {P P' : B} (u : P ⟶ P') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (θ : v ≫ c' ⟶ c ≫ v') {Q Q' : B} (u' : Q ⟶ Q') :
    tensorSqR (tensorSqL u θ) u' =
      ((assocSource B (tensorFun B)).mapComp (u ×ₘ (v ×ₘ u')) (𝟙 P' ×ₘ (c' ×ₘ 𝟙 Q'))).inv ≫
        (assocSource B (tensorFun B)).map₂ (unitorPair u ×ₘ (θ ×ₘ unitorPair u')) ≫
        ((assocSource B (tensorFun B)).mapComp (𝟙 P ×ₘ (c ×ₘ 𝟙 Q)) (u ×ₘ (v' ×ₘ u'))).hom := by
  rw [assocSource_mapComp_inv, assocSource_mapComp_hom, assocSource_map₂]
  simp only [tensorSqL, tensorSqR]
  rw [tensor_map₂_mk_comp₃_fst]
  simp only [Category.assoc]
  erw [Category.assoc]
  rfl

/-- **Left and right whiskering of squares commute** (GM2). -/
theorem tensorSqL_tensorSqR_heq {P P' : B} (u : P ⟶ P') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (θ : v ≫ c' ⟶ c ≫ v') {Q Q' : B} (u' : Q ⟶ Q') :
    HEq (tensorSqL u (tensorSqR θ u')) (tensorSqR (tensorSqL u θ) u') := by
  rw [tensorSqL_tensorSqR_eq, tensorSqR_tensorSqL_eq]
  exact (Pseudofunctor.interchangerLike_heq (IsGrayMonoid.assocSource_eq (B := B)) (u ×ₘ (v ×ₘ u')) (𝟙 P' ×ₘ (c' ×ₘ 𝟙 Q'))
    (𝟙 P ×ₘ (c ×ₘ 𝟙 Q)) (u ×ₘ (v' ×ₘ u')) (unitorPair u ×ₘ (θ ×ₘ unitorPair u'))).symm

theorem unitorPair_eq {P P' : B} (u : P ⟶ P') :
    unitorPair u = eqToHom ((Bicategory.Strict.comp_id u).trans (Bicategory.Strict.id_comp u).symm) :=
  unitorPair_eqToHom u

/-- `tensorSqL u₁ (tensorSqL u₂ θ)` is the `interchangerLike` of `⊗ ∘ (1 × ⊗)` at `(u₁, u₂, v)`. -/
theorem tensorSqL_tensorSqL_eq {P₁ P₁' P₂ P₂' : B} (u₁ : P₁ ⟶ P₁') (u₂ : P₂ ⟶ P₂') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y}
    {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v') :
    tensorSqL u₁ (tensorSqL u₂ θ) =
      ((assocTarget B (tensorFun B)).mapComp (u₁ ×ₘ (u₂ ×ₘ v)) (𝟙 P₁' ×ₘ (𝟙 P₂' ×ₘ c'))).inv ≫
        (assocTarget B (tensorFun B)).map₂ (unitorPair u₁ ×ₘ (unitorPair u₂ ×ₘ θ)) ≫
        ((assocTarget B (tensorFun B)).mapComp (𝟙 P₁ ×ₘ (𝟙 P₂ ×ₘ c)) (u₁ ×ₘ (u₂ ×ₘ v'))).hom := by
  rw [assocTarget_mapComp_inv, assocTarget_mapComp_hom, assocTarget_map₂]
  simp only [tensorSqL]
  rw [tensor_map₂_mk_comp₃_snd]
  simp only [Category.assoc]
  erw [Category.assoc]
  rfl

/-- **Left whiskering of squares reassociates** (GM2): `(u₁ ⊗ u₂) ⊗ θ ≍ u₁ ⊗ (u₂ ⊗ θ)`. -/
theorem tensorSqL_tensorSqL_heq {P₁ P₁' P₂ P₂' : B} (u₁ : P₁ ⟶ P₁') (u₂ : P₂ ⟶ P₂') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y}
    {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v') :
    HEq (tensorSqL (u₁ ⊗ₘ u₂) θ) (tensorSqL u₁ (tensorSqL u₂ θ)) := by
  have key := Pseudofunctor.interchangerLike_heq (IsGrayMonoid.assocSource_eq (B := B)) (u₁ ×ₘ (u₂ ×ₘ v))
    (𝟙 P₁' ×ₘ (𝟙 P₂' ×ₘ c')) (𝟙 P₁ ×ₘ (𝟙 P₂ ×ₘ c)) (u₁ ×ₘ (u₂ ×ₘ v')) (unitorPair u₁ ×ₘ (unitorPair u₂ ×ₘ θ))
  rw [← tensorSqL_tensorSqL_eq] at key
  refine HEq.trans ?_ key
  rw [assocSource_mapComp_inv, assocSource_mapComp_hom, assocSource_map₂]
  obtain ⟨p₁, hp₁⟩ := (isCast_tensor_mapComp_cubical_fst u₁ u₂ (𝟙 P₂')).symm
  obtain ⟨p₂, hp₂⟩ := isCast_tensor_mapComp_cubical_snd (𝟙 P₁) u₁ u₂
  rw [Iso.symm_hom] at hp₁
  rw [hp₁, hp₂, tensor_map₂_eqToHom_id, tensor_map₂_eqToHom_id]
  simp only [tensorSqL]
  have e₂ : (u₁ ⊗ₘ u₂) ≫ 𝟙 (P₁' ⊗ P₂') = (u₁ ≫ 𝟙 P₁') ⊗ₘ (u₂ ≫ 𝟙 P₂') := by simp only [Category.comp_id]
  have e₃ : 𝟙 (P₁ ⊗ P₂) ≫ (u₁ ⊗ₘ u₂) = (𝟙 P₁ ≫ u₁) ⊗ₘ (𝟙 P₂ ≫ u₂) := by simp only [Category.id_comp]
  refine heq_comp (congrArg (fun g => ((u₁ ⊗ₘ u₂) ⊗ₘ v) ≫ (g ⊗ₘ c')) (id_tensorHom_id P₁' P₂').symm)
    (congrArg (fun g => g ⊗ₘ (v ≫ c')) e₂)
    (congrArg (fun g => (g ⊗ₘ c) ≫ ((u₁ ⊗ₘ u₂) ⊗ₘ v')) (id_tensorHom_id P₁ P₂).symm)
    ((heq_comp_eqToHom_iff _ _ _).2
      (Pseudofunctor.mapComp_inv_heq _ rfl (congrArg (fun g => g ×ₘ c') (id_tensorHom_id P₁' P₂').symm))) ?_
  refine heq_comp (congrArg (fun g => g ⊗ₘ (v ≫ c')) e₂) (congrArg (fun g => g ⊗ₘ (c ≫ v')) e₃)
    (congrArg (fun g => (g ⊗ₘ c) ≫ ((u₁ ⊗ₘ u₂) ⊗ₘ v')) (id_tensorHom_id P₁ P₂).symm) ?_
    ((heq_eqToHom_comp_iff _ _ _).2
      (Pseudofunctor.mapComp_hom_heq _ (congrArg (fun g => g ×ₘ c) (id_tensorHom_id P₁ P₂).symm) rfl))
  refine tensor_map₂_heq_fst θ e₂ e₃ ?_
  rw [unitorPair_eq, unitorPair_eq, unitorPair_eq, tensor_map₂_eqToHom_eqToHom]
  exact heq_eqToHom_eqToHom e₂ _ _

/-- `tensorSqR (tensorSqR θ u₁) u₂` is the `interchangerLike` of `⊗ ∘ (⊗ × 1)` at `(v, u₁, u₂)`. -/
theorem tensorSqR_tensorSqR_eq {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v')
    {Q₁ Q₁' Q₂ Q₂' : B} (u₁ : Q₁ ⟶ Q₁') (u₂ : Q₂ ⟶ Q₂') :
    tensorSqR (tensorSqR θ u₁) u₂ =
      ((assocSource B (tensorFun B)).mapComp (v ×ₘ (u₁ ×ₘ u₂)) (c' ×ₘ (𝟙 Q₁' ×ₘ 𝟙 Q₂'))).inv ≫
        (assocSource B (tensorFun B)).map₂ (θ ×ₘ (unitorPair u₁ ×ₘ unitorPair u₂)) ≫
        ((assocSource B (tensorFun B)).mapComp (c ×ₘ (𝟙 Q₁ ×ₘ 𝟙 Q₂)) (v' ×ₘ (u₁ ×ₘ u₂))).hom := by
  rw [assocSource_mapComp_inv, assocSource_mapComp_hom, assocSource_map₂]
  simp only [tensorSqR]
  rw [tensor_map₂_mk_comp₃_fst]
  simp only [Category.assoc]
  erw [Category.assoc]
  rfl

/-- **Right whiskering of squares reassociates** (GM2): `θ ⊗ (u₁ ⊗ u₂) ≍ (θ ⊗ u₁) ⊗ u₂`. -/
theorem tensorSqR_tensorSqR_heq {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v')
    {Q₁ Q₁' Q₂ Q₂' : B} (u₁ : Q₁ ⟶ Q₁') (u₂ : Q₂ ⟶ Q₂') :
    HEq (tensorSqR θ (u₁ ⊗ₘ u₂)) (tensorSqR (tensorSqR θ u₁) u₂) := by
  have key := Pseudofunctor.interchangerLike_heq (IsGrayMonoid.assocSource_eq (B := B)) (v ×ₘ (u₁ ×ₘ u₂))
    (c' ×ₘ (𝟙 Q₁' ×ₘ 𝟙 Q₂')) (c ×ₘ (𝟙 Q₁ ×ₘ 𝟙 Q₂)) (v' ×ₘ (u₁ ×ₘ u₂)) (θ ×ₘ (unitorPair u₁ ×ₘ unitorPair u₂))
  rw [← tensorSqR_tensorSqR_eq] at key
  refine HEq.trans ?_ key.symm
  rw [assocTarget_mapComp_inv, assocTarget_mapComp_hom, assocTarget_map₂]
  obtain ⟨p₁, hp₁⟩ := (isCast_tensor_mapComp_cubical_fst u₁ u₂ (𝟙 Q₂')).symm
  obtain ⟨p₂, hp₂⟩ := isCast_tensor_mapComp_cubical_snd (𝟙 Q₁) u₁ u₂
  rw [Iso.symm_hom] at hp₁
  rw [hp₁, hp₂, tensor_map₂_id_eqToHom, tensor_map₂_id_eqToHom]
  simp only [tensorSqR]
  have e₂ : (u₁ ⊗ₘ u₂) ≫ 𝟙 (Q₁' ⊗ Q₂') = (u₁ ≫ 𝟙 Q₁') ⊗ₘ (u₂ ≫ 𝟙 Q₂') := by simp only [Category.comp_id]
  have e₃ : 𝟙 (Q₁ ⊗ Q₂) ≫ (u₁ ⊗ₘ u₂) = (𝟙 Q₁ ≫ u₁) ⊗ₘ (𝟙 Q₂ ≫ u₂) := by simp only [Category.id_comp]
  refine heq_comp (congrArg (fun g => (v ⊗ₘ (u₁ ⊗ₘ u₂)) ≫ (c' ⊗ₘ g)) (id_tensorHom_id Q₁' Q₂').symm)
    (congrArg (fun g => (v ≫ c') ⊗ₘ g) e₂)
    (congrArg (fun g => (c ⊗ₘ g) ≫ (v' ⊗ₘ (u₁ ⊗ₘ u₂))) (id_tensorHom_id Q₁ Q₂).symm)
    ((heq_comp_eqToHom_iff _ _ _).2
      (Pseudofunctor.mapComp_inv_heq _ rfl (congrArg (fun g => c' ×ₘ g) (id_tensorHom_id Q₁' Q₂').symm))) ?_
  refine heq_comp (congrArg (fun g => (v ≫ c') ⊗ₘ g) e₂) (congrArg (fun g => (c ≫ v') ⊗ₘ g) e₃)
    (congrArg (fun g => (c ⊗ₘ g) ≫ (v' ⊗ₘ (u₁ ⊗ₘ u₂))) (id_tensorHom_id Q₁ Q₂).symm) ?_
    ((heq_eqToHom_comp_iff _ _ _).2
      (Pseudofunctor.mapComp_hom_heq _ (congrArg (fun g => c ×ₘ g) (id_tensorHom_id Q₁ Q₂).symm) rfl))
  refine tensor_map₂_heq_snd θ e₂ e₃ ?_
  rw [unitorPair_eq, unitorPair_eq, unitorPair_eq, tensor_map₂_eqToHom_eqToHom]
  exact heq_eqToHom_eqToHom e₂ _ _

/-- `tensorSqR θ (𝟙 I)` is the `interchangerLike` of `⊗ ∘ (1, I)` at `θ`. -/
theorem tensorSqR_unit_eq {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v') :
    tensorSqR θ (𝟙 (unitObj B)) =
      ((rightUnitSource B (tensorFun B) (unitObj B)).mapComp v c').inv ≫
        (rightUnitSource B (tensorFun B) (unitObj B)).map₂ θ ≫
        ((rightUnitSource B (tensorFun B) (unitObj B)).mapComp c v').hom := by
  rw [show ((rightUnitSource B (tensorFun B) (unitObj B)).mapComp v c').inv = _ from tensorRight_mapComp_inv (unitObj B) v c',
    show ((rightUnitSource B (tensorFun B) (unitObj B)).mapComp c v').hom = _ from tensorRight_mapComp_hom (unitObj B) c v',
    show (rightUnitSource B (tensorFun B) (unitObj B)).map₂ θ = _ from tensorRight_map₂ (unitObj B) θ]
  have hu : unitorPair (𝟙 (unitObj B)) =
      (λ_ (𝟙 (unitObj B))).hom ≫ 𝟙 (𝟙 (unitObj B)) ≫ (λ_ (𝟙 (unitObj B))).inv := by
    rw [unitorPair_eq, Bicategory.Strict.leftUnitor_eqToIso]
    simp
  simp only [tensorSqR]
  rw [hu]
  erw [Category.assoc, ← tensor_map₂_mk_comp₃_snd_assoc]
  try rfl

/-- **Whiskering a square by the unit is the square** (strict right unit, `IsGrayMonoid.rightUnitSource_eq`). -/
theorem tensorSqR_unit_heq {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v') :
    HEq (tensorSqR θ (𝟙 (unitObj B))) θ := by
  rw [tensorSqR_unit_eq]
  refine (Pseudofunctor.interchangerLike_heq (IsGrayMonoid.rightUnitSource_eq (B := B)) v c' c v' θ).trans ?_
  refine heq_of_eq ?_
  show 𝟙 _ ≫ θ ≫ 𝟙 _ = θ
  simp

end Reassoc

/-! ### A pseudofunctor applied to a pasting of squares -/

section Pasting

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : CategoryTheory.Pseudofunctor J C)

/-- `F` applied to a square, conjugated by the composition constraints (the shape of `Pseudofunctor.interchangerLike_heq`). -/
def pfSq {a b c d : J} {x : a ⟶ b} {y : b ⟶ d} {x' : a ⟶ c} {y' : c ⟶ d} (ξ : x ≫ y ⟶ x' ≫ y') :
    F.map x ≫ F.map y ⟶ F.map x' ≫ F.map y' :=
  (F.mapComp x y).inv ≫ F.map₂ ξ ≫ (F.mapComp x' y').hom

/-- **A pseudofunctor preserves pastings of squares**, up to its composition constraints on the two composite horizontals. -/
theorem pfSq_pasteSq {a b₀ b₁ b₂ c₁ c₂ : J} {x : a ⟶ b₀} {y₁ : b₀ ⟶ b₁} {x₁ : a ⟶ c₁} {z₁ : c₁ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    {x₂ : c₁ ⟶ c₂} {z₂ : c₂ ⟶ b₂} (ξ₁ : x ≫ y₁ ⟶ x₁ ≫ z₁) (ξ₂ : z₁ ≫ y₂ ⟶ x₂ ≫ z₂) :
    pfSq F (pasteSq ξ₁ ξ₂) =
      F.map x ◁ (F.mapComp y₁ y₂).hom ≫ pasteSq (pfSq F ξ₁) (pfSq F ξ₂) ≫ (F.mapComp x₁ x₂).inv ▷ F.map z₂ := by
  simp only [pfSq, pasteSq, PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_associator,
    Pseudofunctor.map₂_associator_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]

/-- `pfSq` respects heterogeneous equality of the square over equal 1-cells. -/
theorem pfSq_heq {a b c d : J} {x x₂ : a ⟶ b} {y y₂ : b ⟶ d} {x' x₂' : a ⟶ c} {y' y₂' : c ⟶ d} (hx : x = x₂) (hy : y = y₂)
    (hx' : x' = x₂') (hy' : y' = y₂') {ξ : x ≫ y ⟶ x' ≫ y'} {ξ₂ : x₂ ≫ y₂ ⟶ x₂' ≫ y₂'} (h : HEq ξ ξ₂) :
    HEq (pfSq F ξ) (pfSq F ξ₂) := by
  subst hx hy hx' hy'; cases h; rfl

end Pasting

/-! ### Whiskering commutes with pasting -/

section WhiskerPaste

/-- `(𝟙 Z, a ≫ b) = (𝟙 Z, a) ≫ (𝟙 Z, b)` for 1-cells of the product bicategory (strict `B`). -/
theorem id_mkHom_comp_one (Z : B) {Y Y' Y'' : B} (a : Y ⟶ Y') (b : Y' ⟶ Y'') :
    (𝟙 Z ×ₘ (a ≫ b) : (Z, Y) ⟶ (Z, Y'')) = (𝟙 Z ×ₘ a) ≫ (𝟙 Z ×ₘ b) :=
  Prod.ext (by simp) rfl

/-- `(a ≫ b, 𝟙 Z) = (a, 𝟙 Z) ≫ (b, 𝟙 Z)` for 1-cells of the product bicategory (strict `B`). -/
theorem comp_mkHom_id_one {Y Y' Y'' : B} (a : Y ⟶ Y') (b : Y' ⟶ Y'') (Z : B) :
    ((a ≫ b) ×ₘ 𝟙 Z : (Y, Z) ⟶ (Y'', Z)) = (a ×ₘ 𝟙 Z) ≫ (b ×ₘ 𝟙 Z) :=
  Prod.ext rfl (by simp)

omit [BraidedMonoidalBicategory B] in
/-- A pasting of squares in the product bicategory is the pair of the pastings. -/
theorem pasteSq_prod {V V₁ V₂ Y Y₁ Y₂ : B} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂}
    {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂)
    {W W₁ W₂ Z Z₁ Z₂ : B} {w : W ⟶ Z} {d₁ : W ⟶ W₁} {d₁' : Z ⟶ Z₁} {w₁ : W₁ ⟶ Z₁} {d₂ : W₁ ⟶ W₂} {d₂' : Z₁ ⟶ Z₂}
    {w₂ : W₂ ⟶ Z₂} (η₁ : w ≫ d₁' ⟶ d₁ ≫ w₁) (η₂ : w₁ ≫ d₂' ⟶ d₂ ≫ w₂) :
    pasteSq (v := v ×ₘ w) (c₁ := c₁ ×ₘ d₁) (c₁' := c₁' ×ₘ d₁') (v₁ := v₁ ×ₘ w₁) (c₂ := c₂ ×ₘ d₂) (c₂' := c₂' ×ₘ d₂')
        (v₂ := v₂ ×ₘ w₂) (θ₁ ×ₘ η₁) (θ₂ ×ₘ η₂) =
      ((pasteSq θ₁ θ₂ ×ₘ pasteSq η₁ η₂ :
        (v ×ₘ w) ≫ ((c₁' ×ₘ d₁') ≫ (c₂' ×ₘ d₂')) ⟶ ((c₁ ×ₘ d₁) ≫ (c₂ ×ₘ d₂)) ≫ (v₂ ×ₘ w₂))) :=
  Prod.ext rfl rfl

omit [BraidedMonoidalBicategory B] in
/-- Pairs of 2-cells with heterogeneously equal first components (over equal 1-cells) are heterogeneously equal. -/
theorem heq_mkHom_fst {X X' Y Y' : B} {a a' b b' : X ⟶ X'} {x : a ⟶ b} {x' : a' ⟶ b'} {k k' : Y ⟶ Y'} (y : k ⟶ k')
    (ha : a = a') (hb : b = b') (h : HEq x x') :
    HEq ((x ×ₘ y : (a ×ₘ k) ⟶ (b ×ₘ k'))) ((x' ×ₘ y : (a' ×ₘ k) ⟶ (b' ×ₘ k'))) := by
  subst ha hb; cases h; rfl

omit [BraidedMonoidalBicategory B] in
/-- Pairs of 2-cells with heterogeneously equal second components (over equal 1-cells) are heterogeneously equal. -/
theorem heq_mkHom_snd {X X' Y Y' : B} {k k' : X ⟶ X'} (y : k ⟶ k') {a a' b b' : Y ⟶ Y'} {x : a ⟶ b} {x' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (h : HEq x x') :
    HEq ((y ×ₘ x : (k ×ₘ a) ⟶ (k' ×ₘ b))) ((y ×ₘ x' : (k ×ₘ a') ⟶ (k' ×ₘ b'))) := by
  subst ha hb; cases h; rfl

theorem unitorPair_isCast {P P' : B} (u : P ⟶ P') : IsCast (unitorPair u) := by
  rw [unitorPair_eq]; exact IsCast.eqToHom _

/-- A pasting of two cast squares is a cast. -/
theorem pasteSq_isCast {V V₁ V₂ Y Y₁ Y₂ : B} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂}
    {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁} {θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂} (h₁ : IsCast θ₁) (h₂ : IsCast θ₂) :
    IsCast (pasteSq θ₁ θ₂) := by
  unfold pasteSq
  exact IsCast.comp (IsCastIso.associator _ _ _).symm (IsCast.comp (IsCast.whiskerRight h₁ _)
    (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp (IsCast.whiskerLeft _ h₂) (IsCastIso.associator _ _ _).symm)))

/-- **Left whiskering commutes with pasting**: `u ⊗ (θ₁ ∗ θ₂) ≍ (u ⊗ θ₁) ∗ (u ⊗ θ₂)` (GM3 cubical casts absorb the constraints). -/
theorem tensorSqL_pasteSq_heq {P P' : B} (u : P ⟶ P') {V V₁ V₂ Y Y₁ Y₂ : B} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁}
    {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂} {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) :
    HEq (tensorSqL u (pasteSq θ₁ θ₂)) (pasteSq (tensorSqL u θ₁) (tensorSqL u θ₂)) := by
  have hA : HEq (pfSq (tensorFun B)
        ((unitorPair u ×ₘ pasteSq θ₁ θ₂ : (u ×ₘ v) ≫ (𝟙 P' ×ₘ (c₁' ≫ c₂')) ⟶ (𝟙 P ×ₘ (c₁ ≫ c₂)) ≫ (u ×ₘ v₂))))
      (pfSq (tensorFun B) (pasteSq ((unitorPair u ×ₘ θ₁ : (u ×ₘ v) ≫ (𝟙 P' ×ₘ c₁') ⟶ (𝟙 P ×ₘ c₁) ≫ (u ×ₘ v₁)))
        ((unitorPair u ×ₘ θ₂ : (u ×ₘ v₁) ≫ (𝟙 P' ×ₘ c₂') ⟶ (𝟙 P ×ₘ c₂) ≫ (u ×ₘ v₂))))) := by
    rw [pasteSq_prod]
    refine pfSq_heq _ rfl (id_mkHom_comp_one _ _ _) (id_mkHom_comp_one _ _ _) rfl ?_
    obtain ⟨p, hp⟩ := pasteSq_isCast (unitorPair_isCast u) (unitorPair_isCast u)
    rw [hp, unitorPair_eq]
    exact heq_mkHom_fst _ (by simp) (by simp) (heq_eqToHom_eqToHom (by simp) _ _)
  refine hA.trans ?_
  rw [pfSq_pasteSq, IsGrayMonoid.tensor_mapComp_id_left, IsGrayMonoid.tensor_mapComp_id_left, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- **Right whiskering commutes with pasting**: `(θ₁ ∗ θ₂) ⊗ u ≍ (θ₁ ⊗ u) ∗ (θ₂ ⊗ u)`. -/
theorem tensorSqR_pasteSq_heq {V V₁ V₂ Y Y₁ Y₂ : B} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂}
    {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁) (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) {Q Q' : B} (u : Q ⟶ Q') :
    HEq (tensorSqR (pasteSq θ₁ θ₂) u) (pasteSq (tensorSqR θ₁ u) (tensorSqR θ₂ u)) := by
  have hA : HEq (pfSq (tensorFun B)
        ((pasteSq θ₁ θ₂ ×ₘ unitorPair u : (v ×ₘ u) ≫ ((c₁' ≫ c₂') ×ₘ 𝟙 Q') ⟶ ((c₁ ≫ c₂) ×ₘ 𝟙 Q) ≫ (v₂ ×ₘ u))))
      (pfSq (tensorFun B) (pasteSq ((θ₁ ×ₘ unitorPair u : (v ×ₘ u) ≫ (c₁' ×ₘ 𝟙 Q') ⟶ (c₁ ×ₘ 𝟙 Q) ≫ (v₁ ×ₘ u)))
        ((θ₂ ×ₘ unitorPair u : (v₁ ×ₘ u) ≫ (c₂' ×ₘ 𝟙 Q') ⟶ (c₂ ×ₘ 𝟙 Q) ≫ (v₂ ×ₘ u))))) := by
    rw [pasteSq_prod]
    refine pfSq_heq _ rfl (comp_mkHom_id_one _ _ _) (comp_mkHom_id_one _ _ _) rfl ?_
    obtain ⟨p, hp⟩ := pasteSq_isCast (unitorPair_isCast u) (unitorPair_isCast u)
    rw [hp, unitorPair_eq]
    exact heq_mkHom_snd _ (by simp) (by simp) (heq_eqToHom_eqToHom (by simp) _ _)
  refine hA.trans ?_
  rw [pfSq_pasteSq, IsGrayMonoid.tensor_mapComp_id_right, IsGrayMonoid.tensor_mapComp_id_right, eqToIso.hom, eqToIso.inv,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

end WhiskerPaste



end Cattrace.BraidedMonoidalBicategory
