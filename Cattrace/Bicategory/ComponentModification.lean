import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.StrongTransWhisker
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The modification axiom at one 1-cell, and its calculus

DAG node `lem_component_modification_calculus`. A modification `Γ : σ ⇛ τ` between pseudonatural
transformations `σ, τ : F ⇒ G` is a family of 2-cells `Γ_X : σ_X ⇒ τ_X` with, for every 1-cell
`f : X → Y`, `(F f ◁ Γ_Y) ; τ_f = σ_f ; (Γ_X ▷ G f)` (Johnson–Yau, Definition `def:modification`,
`functors.tex` line 1267, axiom line 1270; Mathlib's `Pseudofunctor.StrongTrans.Modification`). This
module isolates the axiom **at one 1-cell**: `IsModif n n' θ θ'` says that the 2-cells `θ : s ⇒ s'`
(the component at the target of `f`) and `θ' : t ⇒ t'` (the component at its source) satisfy
`(x ◁ θ) ; n' = n ; (θ' ▷ y)` for two "naturality squares" `n : x ⊙ s ≅ t ⊙ y`, `n' : x ⊙ s' ≅ t' ⊙ y`
(the naturality 2-cells of `σ` and `τ` at `f`, with `x = F f`, `y = G f`), and proves that this
predicate is preserved by everything the bicategory `Bicat_ps(J, C)` of pseudofunctors,
transformations and modifications does with modifications (Johnson–Yau, Corollary
`subbicat-pseudofunctor`, `functors.tex` line 1490; Mathlib's
`Pseudofunctor.StrongTrans.instBicategory`, `FunctorBicategory/Pseudo.lean`), read one 1-cell at a time:

* vertical composition, identities and inverses (`IsModif.comp`, `IsModif.id`, `IsModif.symm`);
* whiskering by a 1-cell with its own naturality square, the naturality squares being composed by
  `Cattrace.MonoidalBicategory.compNat` (the naturality of a vertical composite of transformations,
  Mathlib's `StrongTrans.vcomp`): `IsModif.whiskerLeft`, `IsModif.whiskerRight`;
* the associator and unitors of `C`, between the correspondingly nested `compNat`s, with
  `idNat x := r°_x ; l°⁻¹_x` the naturality square of an identity transformation (`IsModif.associator`,
  `IsModif.leftUnitor`, `IsModif.rightUnitor` and their inverses), and the structural 2-cell that
  `≪⊗≫` inserts between two factors (`IsModif.bicategoricalIsoComp`, whose junction hypothesis the
  `bicategory` tactic closes, `mathlib_bicategory_coherence`);
* the left and right cancellation along an equivalence 1-cell of `Cattrace.Bicategory.EquivalenceCancel`
  (`lem_whisker_cancel_equivalence`), when the counit, resp. the unit, satisfies the axiom
  (`IsModif.leftCancel`, `IsModif.rightCancel`);
* a pseudofunctor `H`: `postNat H m := H⁻¹_{a,g'} ; H(m) ; H_{g,b}` carries a square through `H` (the
  naturality of the post-whiskering `H ∘ σ`, `def_pseudonatural_transformation_whisker`), `H.map₂`
  preserves the axiom (`IsModif.map₂`), and the unit and composition constraints of `H` satisfy it
  (`IsModif.mapId`, `IsModif.mapComp`: the component form of `lem_post_whisker_compositor_modification`);
* the interchanger of a pseudonatural transformation `θ : H ⇒ K` with a square `m : a ⊙ g' ≅ g ⊙ b`:
  `θ_{g'}` and `θ_g` satisfy the axiom between `compNat (postNat H m) θ_b` and `compNat θ_a (postNat K m)`
  (`IsModif.interchange`, the component form of `lem_pseudonaturality_interchanger_modification`, for
  a square that need not come from a transformation);
* the instances: Mathlib's modification axiom (`Modification.isModif`), the naturality of a vertical
  composite and of an identity transformation (`StrongTrans.comp_naturality_eq_compNat`,
  `id_naturality_eq_idNat`, both `rfl`), and the unit and counit of a pseudonatural adjoint equivalence
  at a 1-cell (`AdjEquiv.unitApp_isModif`, `AdjEquiv.counitApp_isModif`).

## Why at one 1-cell

The library writes its modification axioms by components, "as the 2-unitor axioms of
`Cattrace.MonoidalBicategory` are": a family of 2-cells together with the equation above at every
`f`, with the naturality squares of the source and target transformations written out by `compNat`,
`whiskerNatLeft`, `whiskerNatRight`. It cannot form the transformations as Mathlib `StrongTrans` terms
when they are vertical composites whose endpoint pseudofunctors are only propositionally equal (the
"Design" sections of `Cattrace.Bicategory.Monoidal.Basic` and `Cattrace.Bicategory.Monoidal.BraidingUnit`),
so Mathlib's bicategory of pseudofunctors cannot be used to compose such modifications. This module is
the same calculus with every transformation replaced by its naturality square at the one 1-cell `f`
under consideration: no pseudofunctor, no transformation, only 1-cells and 2-cells of `C`, so there is
nothing to typecheck across. Every lemma is a few lines, and together they let the modification axiom of
a long composite like `lem_braiding_unit`'s `Φ` be proved factor by factor.

## Conventions

Composition of 1-cells is diagrammatic, `f ≫ g` = "`f` then `g`" (the paper's `f ⊙ g`); `◁`, `▷` are the
whiskerings, `α_`, `λ_`, `ρ_` the associator and unitors of `C`. In `IsModif n n' θ θ'`, `θ` is the
component at the target `Y` of `f` and `θ'` the component at its source `X`, as in Mathlib's axiom
`F.map f ◁ Γ.app Y ≫ (τ.naturality f).hom = (σ.naturality f).hom ≫ Γ.app X ▷ G.map f`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory (compNat)

section Calculus

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The modification axiom at one 1-cell (DAG node `lem_component_modification_calculus`): for the
naturality squares `n : x ≫ s ≅ t ≫ y` and `n' : x ≫ s' ≅ t' ≫ y` (those of a source and a target
transformation at the same 1-cell `f`, with `x = F f`, `y = G f`), the 2-cells `θ : s ⟶ s'` (the
component at the target of `f`) and `θ' : t ⟶ t'` (the component at its source) satisfy
`x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y` (Johnson–Yau `functors.tex` line 1270; Mathlib's
`Modification.naturality`). -/
def IsModif {P Q R S : C} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    (n : x ≫ s ≅ t ≫ y) (n' : x ≫ s' ≅ t' ≫ y) (θ : s ⟶ s') (θ' : t ⟶ t') : Prop :=
  x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y

/-- The naturality square of the identity transformation at `x`: `r°_x ; l°⁻¹_x : x ≫ 𝟙 ≅ 𝟙 ≫ x`
(Mathlib's `StrongTrans.id`, whose naturality is `ρ_ ≪≫ (λ_).symm`). -/
def idNat {P Q : C} (x : P ⟶ Q) : x ≫ 𝟙 Q ≅ 𝟙 P ≫ x := ρ_ x ≪≫ (λ_ x).symm

@[simp] theorem idNat_hom {P Q : C} (x : P ⟶ Q) : (idNat x).hom = (ρ_ x).hom ≫ (λ_ x).inv := rfl

@[simp] theorem idNat_inv {P Q : C} (x : P ⟶ Q) : (idNat x).inv = (λ_ x).hom ≫ (ρ_ x).inv := rfl

/-- The `hom` of `compNat n₁ n₂`, the naturality square of a vertical composite
(`Cattrace.MonoidalBicategory.compNat`), written out: `a°⁻¹ ; (n₁ ▷ s₂) ; a° ; (t₁ ◁ n₂) ; a°⁻¹`. -/
theorem compNat_hom {P Q R S T U : C} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).hom =
      (α_ x s₁ s₂).inv ≫ n₁.hom ▷ s₂ ≫ (α_ t₁ y₁ s₂).hom ≫ t₁ ◁ n₂.hom ≫ (α_ t₁ t₂ y).inv := rfl

namespace IsModif

variable {P Q R S : C} {x : P ⟶ Q} {y : S ⟶ R}

/-- The equation an `IsModif` stands for. -/
theorem eq {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'}
    {θ' : t ⟶ t'} (h : IsModif n n' θ θ') : x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y := h

/-- The identity 2-cells satisfy the axiom (the identity modification, Johnson–Yau `functors.tex`
line 1313). -/
theorem id {s : Q ⟶ R} {t : P ⟶ S} (n : x ≫ s ≅ t ≫ y) : IsModif n n (𝟙 s) (𝟙 t) := by
  simp [IsModif]

/-- Vertical composition preserves the axiom (the vertical composite of modifications, Johnson–Yau
`functors.tex` line 1315; Mathlib's `Modification.vcomp`). -/
theorem comp {s s' s'' : Q ⟶ R} {t t' t'' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {n'' : x ≫ s'' ≅ t'' ≫ y} {θ₁ : s ⟶ s'} {θ₁' : t ⟶ t'} {θ₂ : s' ⟶ s''} {θ₂' : t' ⟶ t''}
    (h₁ : IsModif n n' θ₁ θ₁') (h₂ : IsModif n' n'' θ₂ θ₂') :
    IsModif n n'' (θ₁ ≫ θ₂) (θ₁' ≫ θ₂') := by
  unfold IsModif at *
  rw [whiskerLeft_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, comp_whiskerRight]

/-- The inverses of invertible 2-cells satisfying the axiom satisfy it with the squares exchanged
(Johnson–Yau, Lemma `invertible-modification`, `functors.tex` line 1425; Mathlib's `isoMk`). -/
theorem symm {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'}
    {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) : IsModif n' n θ.inv θ'.inv := by
  unfold IsModif at *
  rw [← cancel_mono (θ'.hom ▷ y), Category.assoc, ← h, Category.assoc, inv_hom_whiskerRight,
    Category.comp_id, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Whiskering on the left by a 1-cell with naturality square `n₁` preserves the axiom, the squares
being composed by `compNat` (Mathlib's `StrongTrans.whiskerLeft` of a modification,
`FunctorBicategory/Pseudo.lean`, componentwise; by `whisker_exchange` and the naturality of the
associator). -/
theorem whiskerLeft {T U : C} {s₁ : Q ⟶ T} {s₂ s₂' : T ⟶ R} {t₁ : P ⟶ U} {y₁ : U ⟶ T}
    {t₂ t₂' : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) {n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y} {n₂' : y₁ ≫ s₂' ≅ t₂' ≫ y}
    {θ : s₂ ⟶ s₂'} {θ' : t₂ ⟶ t₂'} (h : IsModif n₂ n₂' θ θ') :
    IsModif (compNat n₁ n₂) (compNat n₁ n₂') (s₁ ◁ θ) (t₁ ◁ θ') := by
  unfold IsModif at *
  simp only [compNat_hom]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, associator_naturality_right_assoc, h]
  simp

/-- Whiskering on the right by a 1-cell with naturality square `n₂` preserves the axiom (Mathlib's
`StrongTrans.whiskerRight` of a modification, componentwise). -/
theorem whiskerRight {T U : C} {s₁ s₁' : Q ⟶ T} {s₂ : T ⟶ R} {t₁ t₁' : P ⟶ U} {y₁ : U ⟶ T}
    {t₂ : U ⟶ S} {n₁ : x ≫ s₁ ≅ t₁ ≫ y₁} {n₁' : x ≫ s₁' ≅ t₁' ≫ y₁} {θ : s₁ ⟶ s₁'} {θ' : t₁ ⟶ t₁'}
    (h : IsModif n₁ n₁' θ θ') (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    IsModif (compNat n₁ n₂) (compNat n₁' n₂) (θ ▷ s₂) (θ' ▷ t₂) := by
  unfold IsModif at *
  simp only [compNat_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight,
    Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The associator of `C` satisfies the axiom between the two nestings of `compNat` (the associator of
`Bicat_ps(J, C)`, Mathlib's `StrongTrans.associator`, componentwise; by coherence). -/
theorem associator {T U V W : C} {s₁ : Q ⟶ T} {s₂ : T ⟶ U} {s₃ : U ⟶ R} {t₁ : P ⟶ V} {y₁ : V ⟶ T}
    {t₂ : V ⟶ W} {y₂ : W ⟶ U} {t₃ : W ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂)
    (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y) :
    IsModif (compNat (compNat n₁ n₂) n₃) (compNat n₁ (compNat n₂ n₃)) (α_ s₁ s₂ s₃).hom
      (α_ t₁ t₂ t₃).hom := by
  unfold IsModif
  simp only [compNat_hom]
  bicategory

/-- The inverse associator of `C` satisfies the axiom. -/
theorem associator_inv {T U V W : C} {s₁ : Q ⟶ T} {s₂ : T ⟶ U} {s₃ : U ⟶ R} {t₁ : P ⟶ V}
    {y₁ : V ⟶ T} {t₂ : V ⟶ W} {y₂ : W ⟶ U} {t₃ : W ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁)
    (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y₂) (n₃ : y₂ ≫ s₃ ≅ t₃ ≫ y) :
    IsModif (compNat n₁ (compNat n₂ n₃)) (compNat (compNat n₁ n₂) n₃) (α_ s₁ s₂ s₃).inv
      (α_ t₁ t₂ t₃).inv :=
  (associator n₁ n₂ n₃).symm

/-- The left unitor of `C` satisfies the axiom from `compNat (idNat x) n` to `n` (the left unitor of
`Bicat_ps(J, C)`, componentwise). -/
theorem leftUnitor {s : Q ⟶ R} {t : P ⟶ S} (n : x ≫ s ≅ t ≫ y) :
    IsModif (compNat (idNat x) n) n (λ_ s).hom (λ_ t).hom := by
  unfold IsModif
  simp only [compNat_hom, idNat_hom]
  bicategory

/-- The inverse left unitor of `C` satisfies the axiom. -/
theorem leftUnitor_inv {s : Q ⟶ R} {t : P ⟶ S} (n : x ≫ s ≅ t ≫ y) :
    IsModif n (compNat (idNat x) n) (λ_ s).inv (λ_ t).inv :=
  (leftUnitor n).symm

/-- The right unitor of `C` satisfies the axiom from `compNat n (idNat y)` to `n`. -/
theorem rightUnitor {s : Q ⟶ R} {t : P ⟶ S} (n : x ≫ s ≅ t ≫ y) :
    IsModif (compNat n (idNat y)) n (ρ_ s).hom (ρ_ t).hom := by
  unfold IsModif
  simp only [compNat_hom, idNat_hom]
  bicategory

/-- The inverse right unitor of `C` satisfies the axiom. -/
theorem rightUnitor_inv {s : Q ⟶ R} {t : P ⟶ S} (n : x ≫ s ≅ t ≫ y) :
    IsModif n (compNat n (idNat y)) (ρ_ s).inv (ρ_ t).inv :=
  (rightUnitor n).symm

/-- `IsModif.comp` for the `hom`s of a composite of isomorphisms `A ≪≫ B`. -/
theorem trans {s s' s'' : Q ⟶ R} {t t' t'' : P ⟶ S} {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y}
    {n'' : x ≫ s'' ≅ t'' ≫ y} {A : s ≅ s'} {A' : t ≅ t'} {B : s' ≅ s''} {B' : t' ≅ t''}
    (h₁ : IsModif n n' A.hom A'.hom) (h₂ : IsModif n' n'' B.hom B'.hom) :
    IsModif n n'' (A ≪≫ B).hom (A' ≪≫ B').hom :=
  h₁.comp h₂

/-- Gluing by `≪⊗≫`: `A ≪⊗≫ B` is `A ≪≫ ⊗𝟙 ≪≫ B` with `⊗𝟙` the structural isomorphism bicategorical
coherence inserts, so its `hom`s satisfy the axiom as soon as the two factors do and the structural
cell does (the hypothesis `hj`, an equation between structural 2-cells and the same whiskered
squares in the same order, which the `bicategory` tactic closes once `compNat_hom` and `idNat_hom`
are unfolded: `mathlib_bicategory_coherence`). -/
theorem bicategoricalIsoComp {s s' s'' s''' : Q ⟶ R} {t t' t'' t''' : P ⟶ S} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {n'' : x ≫ s'' ≅ t'' ≫ y} {n''' : x ≫ s''' ≅ t''' ≫ y} {A : s ≅ s'}
    {A' : t ≅ t'} {B : s'' ≅ s'''} {B' : t'' ≅ t'''} [BicategoricalCoherence s' s'']
    [BicategoricalCoherence t' t''] (h₁ : IsModif n n' A.hom A'.hom)
    (hj : IsModif n' n'' (⊗𝟙 : s' ≅ s'').hom (⊗𝟙 : t' ≅ t'').hom)
    (h₂ : IsModif n'' n''' B.hom B'.hom) :
    IsModif n n''' (A ≪⊗≫ B).hom (A' ≪⊗≫ B').hom :=
  h₁.comp (hj.comp h₂)

end IsModif

end Calculus

section Cancel

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {A A₁ Y Y₁ W W₁ : C} {a : A ⟶ A₁} {yf : Y ⟶ Y₁}
  {wf : W ⟶ W₁}

/-- Left cancellation along an equivalence preserves the axiom (DAG node
`lem_component_modification_calculus` (b)): for the 1-cells `e : A → Y`, `e₁ : A₁ → Y₁` (the
components of an equivalence at the source and target of `f`, with adjoint inverses `e'`, `e₁'` and
counits `ε`, `ε₁`), naturality squares `eN : a ≫ e₁ ≅ e ≫ yf`, `e'N : yf ≫ e₁' ≅ e' ≫ a`, if the counits
satisfy the axiom from `compNat e'N eN` to `idNat yf` and `θ`, `θ'` satisfy it from `compNat eN n` to
`compNat eN n'`, then `leftCancel ε₁ θ` and `leftCancel ε θ'` (`Cattrace.Bicategory.EquivalenceCancel`,
`lem_whisker_cancel_equivalence` (a)) satisfy it from `n` to `n'`.

**Proof.** `leftCancel ε θ = l°⁻¹ ; (ε⁻¹ ▷ g) ; a° ; (e' ◁ θ) ; a°⁻¹ ; (ε ▷ h) ; l°`, and each of the seven
factors satisfies the axiom between the corresponding squares: `leftUnitor_inv`, `whiskerRight` of
`hε.symm`, `associator`, `whiskerLeft` of `hθ`, `associator_inv`, `whiskerRight` of `hε`, `leftUnitor`;
compose by `IsModif.comp`. ∎ -/
theorem IsModif.leftCancel {e : A ⟶ Y} {e₁ : A₁ ⟶ Y₁} {e' : Y ⟶ A} {e₁' : Y₁ ⟶ A₁}
    {ε : e' ≫ e ≅ 𝟙 Y} {ε₁ : e₁' ≫ e₁ ≅ 𝟙 Y₁} (eN : a ≫ e₁ ≅ e ≫ yf) (e'N : yf ≫ e₁' ≅ e' ≫ a)
    (hε : IsModif (compNat e'N eN) (idNat yf) ε₁.hom ε.hom) {g h : Y ⟶ W} {g₁ h₁ : Y₁ ⟶ W₁}
    {n : yf ≫ g₁ ≅ g ≫ wf} {n' : yf ≫ h₁ ≅ h ≫ wf} {θ : e₁ ≫ g₁ ⟶ e₁ ≫ h₁} {θ' : e ≫ g ⟶ e ≫ h}
    (hθ : IsModif (compNat eN n) (compNat eN n') θ θ') :
    IsModif n n' (Bicategory.leftCancel ε₁ θ) (Bicategory.leftCancel ε θ') := by
  unfold Bicategory.leftCancel
  exact (leftUnitor_inv n).comp ((hε.symm.whiskerRight n).comp ((associator e'N eN n).comp
    ((hθ.whiskerLeft e'N).comp ((associator_inv e'N eN n').comp
      ((hε.whiskerRight n').comp (leftUnitor n'))))))

/-- Right cancellation along an equivalence preserves the axiom (the mirror of `IsModif.leftCancel`,
for `rightCancel` of `lem_whisker_cancel_equivalence` (b), with the units `η`, `η₁` satisfying the
axiom from `idNat yf` to `compNat eN e'N`). The proof is the mirror: `rightUnitor_inv`, `whiskerLeft`
of `hη`, `associator_inv`, `whiskerRight` of `hθ`, `associator`, `whiskerLeft` of `hη.symm`,
`rightUnitor`. -/
theorem IsModif.rightCancel {e : Y ⟶ A} {e₁ : Y₁ ⟶ A₁} {e' : A ⟶ Y} {e₁' : A₁ ⟶ Y₁}
    {η : 𝟙 Y ≅ e ≫ e'} {η₁ : 𝟙 Y₁ ≅ e₁ ≫ e₁'} (eN : yf ≫ e₁ ≅ e ≫ a) (e'N : a ≫ e₁' ≅ e' ≫ yf)
    (hη : IsModif (idNat yf) (compNat eN e'N) η₁.hom η.hom) {g h : W ⟶ Y} {g₁ h₁ : W₁ ⟶ Y₁}
    {n : wf ≫ g₁ ≅ g ≫ yf} {n' : wf ≫ h₁ ≅ h ≫ yf} {θ : g₁ ≫ e₁ ⟶ h₁ ≫ e₁} {θ' : g ≫ e ⟶ h ≫ e}
    (hθ : IsModif (compNat n eN) (compNat n' eN) θ θ') :
    IsModif n n' (Bicategory.rightCancel η₁ θ) (Bicategory.rightCancel η θ') := by
  unfold Bicategory.rightCancel
  exact (rightUnitor_inv n).comp ((hη.whiskerLeft n).comp ((associator_inv n eN e'N).comp
    ((hθ.whiskerRight e'N).comp ((associator n' eN e'N).comp
      ((hη.symm.whiskerLeft n').comp (rightUnitor n'))))))

end Cancel

section Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- The square `m : a ≫ g' ≅ g ≫ b` carried through the pseudofunctor `H`:
`H⁻¹_{a,g'} ; H(m) ; H_{g,b} : H a ≫ H g' ≅ H g ≫ H b`. At `m = σ_f` it is the naturality square of the
post-whiskering `H ∘ σ` (`def_pseudonatural_transformation_whisker` (ii),
`Cattrace.Pseudofunctor.StrongTrans.postcompNaturality`). -/
def postNat (H : C ⥤ᵖ D) {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R}
    (m : a ≫ g' ≅ g ≫ b) : H.map a ≫ H.map g' ≅ H.map g ≫ H.map b :=
  (H.mapComp a g').symm ≪≫ H.map₂Iso m ≪≫ H.mapComp g b

theorem postNat_hom (H : C ⥤ᵖ D) {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R}
    (m : a ≫ g' ≅ g ≫ b) :
    (postNat H m).hom = (H.mapComp a g').inv ≫ H.map₂ m.hom ≫ (H.mapComp g b).hom := rfl

/-- The identity pseudofunctor carries a square to itself. -/
@[simp] theorem postNat_id {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R}
    (m : a ≫ g' ≅ g ≫ b) : postNat (Pseudofunctor.id C) m = m :=
  Iso.ext (show (Iso.refl (a ≫ g')).inv ≫ m.hom ≫ (Iso.refl (g ≫ b)).hom = m.hom by simp)

section Map

variable (H : C ⥤ᵖ D)

/-- `H.map₂` preserves the axiom, between the squares carried through `H` (`H ∘ Γ` is a modification,
`lem_modification_whisker_pseudofunctor` (ii), at one 1-cell; by `map₂_whisker_left`,
`map₂_whisker_right` and `map₂_comp`). -/
theorem IsModif.map₂ {P Q R S : C} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') :
    IsModif (postNat H n) (postNat H n') (H.map₂ θ) (H.map₂ θ') := by
  unfold IsModif at *
  have e1 : H.map x ◁ H.map₂ θ = (H.mapComp x s).inv ≫ H.map₂ (x ◁ θ) ≫ (H.mapComp x s').hom := by
    rw [Pseudofunctor.map₂_whisker_left]; simp
  have e2 : H.map₂ θ' ▷ H.map y = (H.mapComp t y).inv ≫ H.map₂ (θ' ▷ y) ≫ (H.mapComp t' y).hom := by
    rw [Pseudofunctor.map₂_whisker_right]; simp
  simp only [postNat_hom, e1, e2, Category.assoc, Iso.hom_inv_id_assoc,
    ← PrelaxFunctor.map₂_comp_assoc, h]

/-- The unit constraints `H_Q : H(𝟙 Q) ≅ 𝟙`, `H_P` of `H` satisfy the axiom from `postNat H (idNat a)`
to `idNat (H a)` (`lem_post_whisker_compositor_modification` (ii) at one 1-cell; by
`map₂_right_unitor` and `map₂_left_unitor_inv`). -/
theorem IsModif.mapId {P Q : C} (a : P ⟶ Q) :
    IsModif (postNat H (idNat a)) (idNat (H.map a)) (H.mapId Q).hom (H.mapId P).hom := by
  unfold IsModif
  simp [postNat_hom, Pseudofunctor.map₂_left_unitor_inv]

/-- The composition constraints `H_{s₁',s₂'}`, `H_{s₁,s₂}` of `H` satisfy the axiom from
`postNat H (compNat m₁ m₂)` to `compNat (postNat H m₁) (postNat H m₂)`
(`lem_post_whisker_compositor_modification` (i) at one 1-cell, for squares `m₁`, `m₂` that need not
come from transformations; by `map₂_associator`, `map₂_associator_inv`, `map₂_whisker_left`,
`map₂_whisker_right`). -/
theorem IsModif.mapComp {P Q R S T U : C} {a : P ⟶ Q} {s₁' : Q ⟶ R} {s₂' : R ⟶ S} {s₁ : P ⟶ T}
    {c : T ⟶ R} {s₂ : T ⟶ U} {b : U ⟶ S} (m₁ : a ≫ s₁' ≅ s₁ ≫ c) (m₂ : c ≫ s₂' ≅ s₂ ≫ b) :
    IsModif (postNat H (compNat m₁ m₂)) (compNat (postNat H m₁) (postNat H m₂))
      (H.mapComp s₁' s₂').hom (H.mapComp s₁ s₂).hom := by
  unfold IsModif
  simp [postNat_hom, compNat_hom, Pseudofunctor.map₂_associator_inv]

end Map

/-- The interchanger at one 1-cell (`lem_pseudonaturality_interchanger_modification` for a square
`m : a ≫ g' ≅ g ≫ b` of the source bicategory that need not be the naturality of a transformation): for
a pseudonatural transformation `θ : H ⇒ K`, the naturality 2-cells `θ_{g'}` and `θ_g` satisfy the axiom
from `compNat (postNat H m) θ_b` to `compNat θ_a (postNat K m)`.

**Proof** (the proof of `Cattrace.Pseudofunctor.StrongTrans.interchanger_naturality`, with `σ_f`
replaced by `m`). By the composition axiom of `θ` at `(a, g')` and at `(g, b)` (`naturality_comp`) and
the naturality of its naturality 2-cells at the 2-cell `m` (`naturality_naturality`),
`H(m) ▷ θ ; θ_{g ⊙ b} = θ_{a ⊙ g'} ; θ ◁ K(m)` with both `θ_{a ⊙ g'}` and `θ_{g ⊙ b}` expanded; cancel the
composition constraints of `K` on the right and of `H` on the left. ∎ -/
theorem IsModif.interchange {H K : C ⥤ᵖ D} (θ : Pseudofunctor.StrongTrans H K) {P Q R S : C}
    {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R} (m : a ≫ g' ≅ g ≫ b) :
    IsModif (compNat (postNat H m) (θ.naturality b)) (compNat (θ.naturality a) (postNat K m))
      (θ.naturality g').hom (θ.naturality g).hom := by
  unfold IsModif
  simp only [postNat_hom, compNat_hom]
  have E := θ.naturality_naturality m.hom
  rw [θ.naturality_comp_hom g b, θ.naturality_comp_hom a g'] at E
  simp only [Category.assoc] at E
  apply (cancel_mono ((α_ (θ.app P) (K.map g) (K.map b)).hom ≫
    θ.app P ◁ (K.mapComp g b).inv)).mp
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [E]
  simp only [inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv, Category.comp_id]

namespace Pseudofunctor.StrongTrans

/-- Mathlib's modification axiom (`Modification.naturality`) at `f`, read as `IsModif`. -/
theorem Modification.isModif {F G : C ⥤ᵖ D} {σ τ : F ⟶ G}
    (Γ : CategoryTheory.Pseudofunctor.StrongTrans.Modification σ τ) {a b : C} (f : a ⟶ b) :
    IsModif (σ.naturality f) (τ.naturality f) (Γ.app b) (Γ.app a) :=
  Γ.naturality f

/-- The naturality square of a vertical composite of transformations (Mathlib's `StrongTrans.vcomp`,
the `≫` of the scoped category structure on `C ⥤ᵖ D`) is `compNat` of the squares, as the same term. -/
theorem comp_naturality_eq_compNat {F G K : C ⥤ᵖ D} (σ : F ⟶ G) (τ : G ⟶ K) {a b : C} (f : a ⟶ b) :
    (σ ≫ τ).naturality f = compNat (σ.naturality f) (τ.naturality f) := rfl

/-- The naturality square of the identity transformation (Mathlib's `StrongTrans.id`) is `idNat`, as
the same term. -/
theorem id_naturality_eq_idNat (F : C ⥤ᵖ D) {a b : C} (f : a ⟶ b) :
    (𝟙 F : F ⟶ F).naturality f = idNat (F.map f) := rfl

end Pseudofunctor.StrongTrans

namespace Pseudofunctor.AdjEquiv

variable {F G : C ⥤ᵖ D} (e : Pseudofunctor.AdjEquiv F G) {a b : C} (f : a ⟶ b)

/-- The counit `ε : e^• ⊙ e ⇛ 1_G` of a pseudonatural adjoint equivalence
(`def_pseudonatural_adjoint_equivalence`) at the 1-cell `f`: its components satisfy the axiom from
`compNat (e^•)_f e_f` to `idNat (G f)`. Mathlib's modification axiom of `e.counit.hom`, the vertical
composite's naturality being `compNat` and the identity's `idNat` by definition. -/
theorem counitApp_isModif :
    IsModif (compNat (e.inv.naturality f) (e.hom.naturality f)) (idNat (G.map f))
      (e.counitApp b).hom (e.counitApp a).hom :=
  e.counit.hom.as.naturality f

/-- The unit `η : 1_F ⇛ e ⊙ e^•` of a pseudonatural adjoint equivalence at the 1-cell `f`: its components
satisfy the axiom from `idNat (F f)` to `compNat e_f (e^•)_f`. -/
theorem unitApp_isModif :
    IsModif (idNat (F.map f)) (compNat (e.hom.naturality f) (e.inv.naturality f))
      (e.unitApp b).hom (e.unitApp a).hom :=
  e.unit.hom.as.naturality f

end Pseudofunctor.AdjEquiv

end Pseudofunctor

end Cattrace
