import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.HandStage
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.StrongTransWhisker

/-!
# The slot bricks at the closed slot, part `UnitMates`: de-mating the inverse-unitor letters

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, 2026-10-26, for the bundle jump `L1` of
`def_3_fold_twisting_gamma1`: the unit letters `lunitInvTensor`, `lunitInvTensor'`, `lunitInvNaturality` and the
naturality of `a` at `L•` are mates of Stay's `λ`, `L_f` and of the naturality of `a` at `L`; this module computes the
mates, so that the equations between the letters follow from the unit axioms of `MonoidalBicategory`).

**Generic mate calculus** (any bicategory, namespace `Cattrace`):
* `whiskerRight_unit_inv_transfer`: for an iso `Θ : E ≅ e` into an adjoint equivalence `e ⊣ e'`,
  `(Θ ▷ e' ≫ η⁻¹) ▷ E ≫ λ = (E ≫ e') ◁ Θ ≫ α ≫ E ◁ ε ≫ ρ` (carrying `Θ` to the other copy of `E`);
  `whiskerLeft_unit_transfer`: the mirror, for `Ψ : S ⊙ e ⟶ e`;
* `mateTail_transfer`, `counit_conj_transfer`: the two conjugations that a mated tail `L' ◁ (… Θ … Z …) ` reduces by;
* `Pseudofunctor.map₂_demate` (with `Pseudofunctor.map₂_associator_inv`): a pseudofunctor carries a de-mating
  identity of the shape `(λ⁻¹ ≫ η ▷ _ ≫ α ≫ p ◁ (α⁻¹ ≫ θ ▷ q ≫ ε) ≫ ρ = D)` to its image (used for `tensorRight T`).

**Component-typed units and counits of the unitors** (`Cattrace.MonoidalBicategory`): `lunitCounit`, `lunitUnit`,
`runitCounit`, `runitUnit`, with the left triangle identities `lunit_left_triangle`, `runit_left_triangle`,
`lunit_right_triangle'`, and `lunit_whiskerLeft_counit_inv`; the `rfl` unfoldings `lunitAssocInv_hom_comp`,
`lunitInvTensor_hom_comp`, `lunitInvTensor'_symm_hom`.

**The de-mated letters:**
* `lunitInvTensor_demate` (D1): `λ•_{X,Y} ▷ (a ⊙ L) ≫ compCounit₂ ε_a ε_L = (L•_X ⊗ U_Y) ◁ λ_{X,Y}⁻¹ ≫ whiskerRightEquivCounit ε_{L_X} Y`;
* `lunitInvTensor'_demate` (D2°) and `lunitInvTensor'_trComp_demate` (D2, carried by `− ⊗ T`): `(λ•'_{u,t})⁻¹` de-mates to `λ_{u,t}⁻¹`;
* `lunitInvTensor_tensor_lhs_demate` (hL): the left side of `lunitInvTensor_tensor` under the reduction `Φ'`;
* `lunitInvNaturality_hom_eq` (D6): `(L•)_E` is `L_E⁻¹` conjugated by the counit at `R` and the unit at `R'`;
* `lunitInvTensor_unit_eq` (D1''): `η_{L_u⊗U_R} ; ((L_u⊗U_R) ◁ λ•_{u,R}) = compUnit₂ η_a η_L ; (λ_{u,R}⁻¹ ▷ _)`;
* `assocNat_lunitInv_demate` (D7'): the naturality square of `a` at `L•_u` is the mate of the square at `L_u`, with the
  bookkeeping `whiskerRightEquivUnit_twice_eq`, `whiskerRightEquivUnit_tensorIdRight_eq`;
* `rhsTail_rotation`: the pentagon part of the right side of `lunitInvTensor_tensor`, rotated through the unit of
  `(U_I ⊗ a_{u,t,T}) ⊙ L_{u⊗(t⊗T)}`.

**Two lessons.** (1) A statement containing `⊗≫` cannot be used with `rw`: the `BicategoricalCoherence` instance terms
synthesized for the abstract statement and for the instantiated goal differ (the latter sees through composite 1-cells),
so the lemmas meant for rewriting (`mateTail_transfer`, `counit_conj_transfer`, `Pseudofunctor.map₂_demate`) are stated with
explicit associators and unitors; `⊗≫` is kept for the `calc` targets that `bicategory` proves. (2) `simp` cannot push
`Iso.trans_hom` through `lunitInvTensor`, `lunitAssocInv` and the unit/counit of `L`, because their hom-category instances
are stated on `(leftUnitSource …).obj _`, `(Pseudofunctor.id B).obj _`: state the cells on the component 1-cells
(`lunitUnit`, `lunitCounit`) and unfold by the `rfl` lemmas `lunitInvTensor_hom_comp`, `lunitAssocInv_hom_comp`. -/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Transport

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)

/-- **Transport of a de-mating identity through a pseudofunctor.** If `θ : p' ⊙ r ⟶ q'` de-mates to `D : r ⊙ q ⟶ p` along
the unit `η` of `p ⊣ p'` and the counit `ε` of `q' ⊣ q` (the shape of `lunitInvTensor'_demate`), then `F.map₂ θ` (with the
composition constraint) de-mates to `F.map₂ D` along the carried unit and counit. -/
theorem Pseudofunctor.map₂_demate {X Y Z : B} {p : X ⟶ Y} {p' : Y ⟶ X} (η : 𝟙 X ≅ p ≫ p') {r : X ⟶ Z} {q : Z ⟶ Y}
    {q' : Y ⟶ Z} (ε : q' ≫ q ≅ 𝟙 Y) (θ : p' ≫ r ⟶ q') (D : r ≫ q ⟶ p)
    (h : (λ_ (r ≫ q)).inv ≫ η.hom ▷ (r ≫ q) ≫ (α_ p p' (r ≫ q)).hom ≫
      p ◁ ((α_ p' r q).inv ≫ θ ▷ q ≫ ε.hom) ≫ (ρ_ p).hom = D) :
    (λ_ (F.map r ≫ F.map q)).inv ≫
      ((F.mapId X).inv ≫ F.map₂ η.hom ≫ (F.mapComp p p').hom) ▷ (F.map r ≫ F.map q) ≫
      (α_ (F.map p) (F.map p') (F.map r ≫ F.map q)).hom ≫
      F.map p ◁ ((α_ (F.map p') (F.map r) (F.map q)).inv ≫ ((F.mapComp p' r).inv ≫ F.map₂ θ) ▷ F.map q ≫
        ((F.mapComp q' q).inv ≫ F.map₂ ε.hom ≫ (F.mapId Y).hom)) ≫
      (ρ_ (F.map p)).hom =
    (F.mapComp r q).inv ≫ F.map₂ D := by
  have h2 : η.hom ▷ (r ≫ q) ≫ (α_ p p' (r ≫ q)).hom ≫ p ◁ ((α_ p' r q).inv ≫ θ ▷ q ≫ ε.hom) ≫ (ρ_ p).hom =
      (λ_ (r ≫ q)).hom ≫ D := by
    rw [← h]; simp
  have h3 := congrArg F.map₂ h2
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, F.map₂_left_unitor,
    F.map₂_right_unitor, Pseudofunctor.map₂_associator_inv, Category.assoc, whiskerLeft_comp,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc] at h3
  rw [cancel_epi] at h3
  set REST := F.map p ◁ (α_ (F.map p') (F.map r) (F.map q)).inv ≫ F.map p ◁ ((F.mapComp p' r).inv ▷ F.map q) ≫
    F.map p ◁ (F.map₂ θ ▷ F.map q) ≫ F.map p ◁ (F.mapComp q' q).inv ≫ F.map p ◁ F.map₂ ε.hom ≫
    F.map p ◁ (F.mapId Y).hom ≫ (ρ_ (F.map p)).hom with hREST
  have key : F.map (𝟙 X) ◁ (F.mapComp r q).inv ≫
      (F.map₂ η.hom ▷ F.map (r ≫ q) ≫ (F.mapComp p p').hom ▷ F.map (r ≫ q) ≫
        (α_ (F.map p) (F.map p') (F.map (r ≫ q))).hom ≫ F.map p ◁ F.map p' ◁ (F.mapComp r q).hom ≫ REST) =
      F.map₂ η.hom ▷ (F.map r ≫ F.map q) ≫ (F.mapComp p p').hom ▷ (F.map r ≫ F.map q) ≫
        (α_ (F.map p) (F.map p') (F.map r ≫ F.map q)).hom ≫ REST := by
    calc _ = (F.map (𝟙 X) ◁ (F.mapComp r q).inv ≫ (F.map₂ η.hom ≫ (F.mapComp p p').hom) ▷ F.map (r ≫ q)) ≫
          (α_ _ _ _).hom ≫ F.map p ◁ F.map p' ◁ (F.mapComp r q).hom ≫ REST := by bicategory
      _ = ((F.map₂ η.hom ≫ (F.mapComp p p').hom) ▷ (F.map r ≫ F.map q) ≫
            (F.map p ≫ F.map p') ◁ (F.mapComp r q).inv) ≫
          (α_ _ _ _).hom ≫ F.map p ◁ F.map p' ◁ (F.mapComp r q).hom ≫ REST := by rw [whisker_exchange]
      _ = (F.map₂ η.hom ≫ (F.mapComp p p').hom) ▷ (F.map r ≫ F.map q) ≫ (α_ _ _ _).hom ≫
          (F.map p ◁ F.map p' ◁ (F.mapComp r q).inv ≫ F.map p ◁ F.map p' ◁ (F.mapComp r q).hom) ≫ REST := by
          bicategory
      _ = _ := by
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id,
            Category.id_comp]
          bicategory
  calc _ = (λ_ (F.map r ≫ F.map q)).inv ≫ (F.mapId X).inv ▷ (F.map r ≫ F.map q) ≫
        (F.map₂ η.hom ▷ (F.map r ≫ F.map q) ≫ (F.mapComp p p').hom ▷ (F.map r ≫ F.map q) ≫
          (α_ (F.map p) (F.map p') (F.map r ≫ F.map q)).hom ≫ REST) := by bicategory
    _ = (λ_ (F.map r ≫ F.map q)).inv ≫ (F.mapId X).inv ▷ (F.map r ≫ F.map q) ≫
        F.map (𝟙 X) ◁ (F.mapComp r q).inv ≫
        ((F.mapId X).hom ▷ F.map (r ≫ q) ≫ (λ_ (F.map (r ≫ q))).hom ≫ F.map₂ D) := by rw [← key, h3]
    _ = (λ_ (F.map r ≫ F.map q)).inv ≫ ((F.mapId X).inv ▷ (F.map r ≫ F.map q) ≫
        F.map (𝟙 X) ◁ (F.mapComp r q).inv ≫ (F.mapId X).hom ▷ F.map (r ≫ q)) ≫
        (λ_ (F.map (r ≫ q))).hom ≫ F.map₂ D := by simp only [Category.assoc]
    _ = (λ_ (F.map r ≫ F.map q)).inv ≫ ((F.mapId X).inv ▷ (F.map r ≫ F.map q) ≫
        (F.mapId X).hom ▷ (F.map r ≫ F.map q) ≫ 𝟙 (F.obj X) ◁ (F.mapComp r q).inv) ≫
        (λ_ (F.map (r ≫ q))).hom ≫ F.map₂ D := by rw [whisker_exchange]
    _ = _ := by rw [inv_hom_whiskerRight_assoc]; bicategory

end Transport

section Transfer

variable {C : Type u} [Bicategory.{w, v} C] {X Y : C} {e : X ⟶ Y} {e' : Y ⟶ X}

/-- An invertible 2-cell `Θ : E ≅ e` into an adjoint equivalence 1-cell `e`, carried from the first copy of `E` in
`(E ⊙ e') ⊙ E` to the second: `(Θ ▷ e' ≫ η⁻¹) ▷ E` equals `(E ⊙ e') ◁ Θ` followed by the counit `ε` (the left
triangle identity of `e`, three interchanges). -/
theorem whiskerRight_unit_inv_transfer (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {E : X ⟶ Y} (Θ : E ≅ e) :
    (Θ.hom ▷ e' ≫ η.inv) ▷ E ≫ (λ_ E).hom =
      (E ≫ e') ◁ Θ.hom ≫ (α_ E e' e).hom ≫ E ◁ ε.hom ≫ (ρ_ E).hom := by
  have h1 : η.inv ▷ e ≫ (λ_ e).hom = (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom := by
    have h := reassoc_of% hLT
    rw [← cancel_epi (η.hom ▷ e), h, ← Category.assoc, hom_inv_whiskerRight, Category.id_comp]
    simp
  rw [← cancel_mono Θ.hom]
  calc ((Θ.hom ▷ e' ≫ η.inv) ▷ E ≫ (λ_ E).hom) ≫ Θ.hom
      = (Θ.hom ▷ e') ▷ E ≫ (η.inv ▷ E ≫ 𝟙 X ◁ Θ.hom) ≫ (λ_ e).hom := by bicategory
    _ = (Θ.hom ▷ e') ▷ E ≫ ((e ≫ e') ◁ Θ.hom ≫ η.inv ▷ e) ≫ (λ_ e).hom := by rw [whisker_exchange]
    _ = (Θ.hom ▷ e') ▷ E ≫ (e ≫ e') ◁ Θ.hom ≫ (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom := by
        simp only [Category.assoc, h1]
    _ = (E ≫ e') ◁ Θ.hom ≫ (Θ.hom ▷ e') ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom := by
        rw [← whisker_exchange_assoc]
    _ = (E ≫ e') ◁ Θ.hom ≫ (α_ E e' e).hom ≫ (Θ.hom ▷ (e' ≫ e) ≫ e ◁ ε.hom) ≫ (ρ_ e).hom := by bicategory
    _ = (E ≫ e') ◁ Θ.hom ≫ (α_ E e' e).hom ≫ (E ◁ ε.hom ≫ Θ.hom ▷ 𝟙 Y) ≫ (ρ_ e).hom := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The mirror transfer: for `Ψ : S ⊙ e ⟶ e`, inserting `e ⊙ e'` by the unit before the last `e`, applying `Ψ` to the first
copy and removing `e ⊙ e'` by the unit again gives back `Ψ` (the left triangle identity twice, one interchange). -/
theorem whiskerLeft_unit_transfer (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {S : X ⟶ X} (Ψ : S ≫ e ⟶ e) :
    S ◁ (η.hom ▷ e) ≫ S ◁ (α_ e e' e).hom ≫ (α_ S e (e' ≫ e)).inv ≫ Ψ ▷ (e' ≫ e) ≫ (α_ e e' e).inv ≫
      η.inv ▷ e ≫ (λ_ e).hom = S ◁ (λ_ e).hom ≫ Ψ := by
  have h1 : η.inv ▷ e ≫ (λ_ e).hom = (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom := by
    have h := reassoc_of% hLT
    rw [← cancel_epi (η.hom ▷ e), h, ← Category.assoc, hom_inv_whiskerRight, Category.id_comp]
    simp
  have h2 : η.hom ▷ e ≫ (α_ e e' e).hom = (λ_ e).hom ≫ (ρ_ e).inv ≫ e ◁ ε.inv := by
    rw [← cancel_mono (e ◁ ε.hom), Category.assoc, Category.assoc, hLT]
    simp
  calc _ = S ◁ (η.hom ▷ e ≫ (α_ e e' e).hom) ≫ (α_ S e (e' ≫ e)).inv ≫ Ψ ▷ (e' ≫ e) ≫ (α_ e e' e).inv ≫
          η.inv ▷ e ≫ (λ_ e).hom := by simp only [whiskerLeft_comp, Category.assoc]
    _ = S ◁ ((λ_ e).hom ≫ (ρ_ e).inv ≫ e ◁ ε.inv) ≫ (α_ S e (e' ≫ e)).inv ≫ Ψ ▷ (e' ≫ e) ≫ (α_ e e' e).inv ≫
          (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom := by rw [h2, h1]
    _ = 𝟙 _ ⊗≫ ((S ≫ e) ◁ ε.inv ≫ Ψ ▷ (e' ≫ e)) ⊗≫ e ◁ ε.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (Ψ ▷ 𝟙 Y ≫ e ◁ ε.inv) ⊗≫ e ◁ ε.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Ψ ▷ 𝟙 Y ⊗≫ (e ◁ ε.inv ≫ e ◁ ε.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whiskerLeft_inv_hom]; bicategory

/-- **The tail transfer (generic).** For adjoint equivalences `e ⊣ e'` (left triangle) and an iso `Θ : L ⊙ A ≅ e`: acting with
`Θ` on the first copy of `L ⊙ A` in `(L ⊙ A) ⊙ W ⊙ (L ⊙ A)`, inserting `e ⊙ e'` by the unit after `W`, killing `W ⊙ e` by `Z`
and `e ⊙ e'` by the unit again, equals acting with `Θ` on the second copy and killing `W ⊙ e` by `Z`
(`whiskerRight_unit_inv_transfer`, the left triangle of `e`, four interchanges). -/
theorem mateTail_transfer {P Q R : C} {L : P ⟶ Q} {A : Q ⟶ R} {e : P ⟶ R} {e' : R ⟶ P}
    (ηe : 𝟙 P ≅ e ≫ e') (εe : e' ≫ e ≅ 𝟙 R)
    (hLT : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {W : R ⟶ P} (Θ : L ≫ A ≅ e) (Z : W ≫ e ⟶ 𝟙 R) :
    Θ.hom ▷ (W ≫ L ≫ A) ≫ (α_ e W (L ≫ A)).inv ≫ (e ≫ W) ◁ (λ_ (L ≫ A)).inv ≫
        (e ≫ W) ◁ (ηe.hom ▷ (L ≫ A)) ≫ (α_ (e ≫ W) (e ≫ e') (L ≫ A)).inv ≫
        ((α_ e W (e ≫ e')).hom ≫ e ◁ (α_ W e e').inv) ▷ (L ≫ A) ≫ (e ◁ (Z ▷ e')) ▷ (L ≫ A) ≫
        (e ◁ (λ_ e').hom) ▷ (L ≫ A) ≫ ηe.inv ▷ (L ≫ A) ≫ (λ_ (L ≫ A)).hom =
      (L ≫ A) ◁ (W ◁ Θ.hom) ≫ (L ≫ A) ◁ Z ≫ (ρ_ (L ≫ A)).hom := by
  have tr := whiskerRight_unit_inv_transfer ηe εe hLT Θ
  calc _ = 𝟙 _ ⊗≫ (Θ.hom ▷ (W ≫ 𝟙 P ≫ L ≫ A) ≫ e ◁ (W ◁ (ηe.hom ▷ (L ≫ A)))) ⊗≫
          e ◁ ((Z ▷ e') ▷ (L ≫ A)) ⊗≫ ηe.inv ▷ (L ≫ A) ⊗≫ 𝟙 (L ≫ A) := by bicategory
    _ = 𝟙 _ ⊗≫ ((L ≫ A) ◁ (W ◁ (ηe.hom ▷ (L ≫ A))) ≫ Θ.hom ▷ (W ≫ (e ≫ e') ≫ L ≫ A)) ⊗≫
          e ◁ ((Z ▷ e') ▷ (L ≫ A)) ⊗≫ ηe.inv ▷ (L ≫ A) ⊗≫ 𝟙 (L ≫ A) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (W ◁ (ηe.hom ▷ (L ≫ A))) ⊗≫
          (Θ.hom ▷ ((W ≫ e) ≫ e' ≫ L ≫ A) ≫ e ◁ (Z ▷ (e' ≫ L ≫ A))) ⊗≫ ηe.inv ▷ (L ≫ A) ⊗≫ 𝟙 (L ≫ A) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (W ◁ (ηe.hom ▷ (L ≫ A))) ⊗≫
          ((L ≫ A) ◁ (Z ▷ (e' ≫ L ≫ A)) ≫ Θ.hom ▷ (𝟙 R ≫ e' ≫ L ≫ A)) ⊗≫ ηe.inv ▷ (L ≫ A) ⊗≫ 𝟙 (L ≫ A) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (W ◁ (ηe.hom ▷ (L ≫ A))) ⊗≫ (L ≫ A) ◁ (Z ▷ (e' ≫ L ≫ A)) ⊗≫
          ((Θ.hom ▷ e' ≫ ηe.inv) ▷ (L ≫ A) ≫ (λ_ (L ≫ A)).hom) := by bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (W ◁ (ηe.hom ▷ (L ≫ A))) ⊗≫ (L ≫ A) ◁ (Z ▷ (e' ≫ L ≫ A)) ⊗≫
          (((L ≫ A) ≫ e') ◁ Θ.hom ≫ (α_ _ _ _).hom ≫ (L ≫ A) ◁ εe.hom ≫ (ρ_ _).hom) := by rw [tr]
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (𝟙 (W ≫ L ≫ A) ⊗≫ W ◁ (ηe.hom ▷ (L ≫ A)) ⊗≫
          (Z ▷ (e' ≫ L ≫ A) ≫ 𝟙 R ◁ (e' ◁ Θ.hom)) ⊗≫ εe.hom) ⊗≫ 𝟙 (L ≫ A) := by bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (𝟙 (W ≫ L ≫ A) ⊗≫ W ◁ (ηe.hom ▷ (L ≫ A)) ⊗≫
          ((W ≫ e) ◁ (e' ◁ Θ.hom) ≫ Z ▷ (e' ≫ e)) ⊗≫ εe.hom) ⊗≫ 𝟙 (L ≫ A) := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (𝟙 (W ≫ L ≫ A) ⊗≫ W ◁ (ηe.hom ▷ (L ≫ A) ≫ (e ≫ e') ◁ Θ.hom) ⊗≫
          (Z ▷ (e' ≫ e) ≫ 𝟙 R ◁ εe.hom) ⊗≫ 𝟙 (𝟙 R)) ⊗≫ 𝟙 (L ≫ A) := by bicategory
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (𝟙 (W ≫ L ≫ A) ⊗≫ W ◁ (𝟙 P ◁ Θ.hom ≫ ηe.hom ▷ e) ⊗≫
          ((W ≫ e) ◁ εe.hom ≫ Z ▷ 𝟙 R) ⊗≫ 𝟙 (𝟙 R)) ⊗≫ 𝟙 (L ≫ A) := by
        rw [← whisker_exchange, ← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (L ≫ A) ◁ (𝟙 (W ≫ L ≫ A) ⊗≫ W ◁ Θ.hom ⊗≫
          W ◁ (ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom) ⊗≫ Z ⊗≫ 𝟙 (𝟙 R)) ⊗≫ 𝟙 (L ≫ A) := by bicategory
    _ = _ := by rw [hLT]; bicategory

/-- The outer conjugation of a tail: a 2-cell `y` acting after `L ⊙ A` in `L' ⊙ L ⊙ A ⊙ X`, with the counit of `L` inserted
before and removed after, is `A ◁ y` (one interchange). -/
theorem counit_conj_transfer {P Q R : C} {L : P ⟶ Q} {L' : Q ⟶ P} (εL : L' ≫ L ≅ 𝟙 Q) {A : Q ⟶ R} {X : R ⟶ R}
    (y : X ⟶ 𝟙 R) :
    (λ_ (A ≫ X)).inv ≫ εL.inv ▷ (A ≫ X) ≫ (α_ L' L (A ≫ X)).hom ≫
        L' ◁ ((α_ L A X).inv ≫ (L ≫ A) ◁ y ≫ (ρ_ (L ≫ A)).hom) ≫ (α_ L' L A).inv ≫ εL.hom ▷ A ≫ (λ_ A).hom =
      A ◁ y ≫ (ρ_ A).hom := by
  calc _ = 𝟙 _ ⊗≫ (εL.inv ▷ (A ≫ X) ≫ (L' ≫ L) ◁ (A ◁ y)) ⊗≫ εL.hom ▷ A ⊗≫ 𝟙 A := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Q ◁ (A ◁ y) ≫ εL.inv ▷ (A ≫ 𝟙 R)) ⊗≫ εL.hom ▷ A ⊗≫ 𝟙 A := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ A ◁ y ⊗≫ (εL.inv ▷ A ≫ εL.hom ▷ A) ⊗≫ 𝟙 A := by bicategory
    _ = _ := by rw [inv_hom_whiskerRight]; bicategory

end Transfer

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The counit `ε^L_X : L•_X ⊙ L_X ≅ 𝟙 X` of the left unitor, typed on the component 1-cells. -/
abbrev lunitCounit (X : B) : lunitInv X ≫ lunit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X

/-- The unit `η^L_X : 𝟙 ≅ L_X ⊙ L•_X` of the left unitor, typed on the component 1-cells. -/
abbrev lunitUnit (X : B) : 𝟙 (unitObj B ⊗ X) ≅ lunit X ≫ lunitInv X :=
  Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X

/-- The counit `ε^R_X : R•_X ⊙ R_X ≅ 𝟙 X` of the right unitor, typed on the component 1-cells. -/
abbrev runitCounit (X : B) : runitInv X ≫ runit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X

/-- The unit `η^R_X : 𝟙 ≅ R_X ⊙ R•_X` of the right unitor, typed on the component 1-cells. -/
abbrev runitUnit (X : B) : 𝟙 (X ⊗ unitObj B) ≅ runit X ≫ runitInv X :=
  Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X

/-- The left triangle identity of `L_X`. -/
theorem lunit_left_triangle (X : B) :
    (lunitUnit X).hom ▷ lunit X ≫ (α_ _ _ _).hom ≫ lunit X ◁ (lunitCounit X).hom =
      (λ_ (lunit X)).hom ≫ (ρ_ (lunit X)).inv :=
  ((lunitEquiv B).app X).adj.left_triangle_explicit

/-- The left triangle identity of `R_X`. -/
theorem runit_left_triangle (X : B) :
    (runitUnit X).hom ▷ runit X ≫ (α_ _ _ _).hom ≫ runit X ◁ (runitCounit X).hom =
      (λ_ (runit X)).hom ≫ (ρ_ (runit X)).inv :=
  ((runitEquiv B).app X).adj.left_triangle_explicit

/-- `Swallowtail.lunitAssocInv` on `hom`, its cells typed on the component 1-cells (`rfl`; the twin of
`Cattrace.TwoDualizableData.lunitAssocInv_hom_comp'` in `Paper/DualTriangleEvents/Counit.lean`, which types the unit as `lunitUnitIso`). -/
theorem lunitAssocInv_hom_comp (X Y : B) :
    (Swallowtail.lunitAssocInv X Y).hom =
      (λ_ (lunit (X ⊗ Y))).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        ((assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y)) ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (assocInv (unitObj B) X Y) (assoc (unitObj B) X Y) (lunit (X ⊗ Y))).hom ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (assocInv (unitObj B) X Y ◁ (leftTwoUnitor X Y).inv) ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (assocInv (unitObj B) X Y) (lunit X ⊗ₘ 𝟙 Y) (lunitInv X ⊗ₘ 𝟙 Y)).hom ≫
        assocInv (unitObj B) X Y ◁ (tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
        assocInv (unitObj B) X Y ◁ (tensorFun B).map₂ ((lunitUnit X).inv ×ₘ 𝟙 (𝟙 Y)) ≫
        assocInv (unitObj B) X Y ◁ ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom ≫
        (ρ_ (assocInv (unitObj B) X Y)).hom := rfl

/-- `lunitInvTensor` on `hom`, its cells typed on the component 1-cells (`rfl`; the twin of
`Cattrace.TwoDualizableData.lunitInvTensor_hom_comp'` in `Paper/DualTriangleEvents/Counit.lean`, with `dtbLunitCounit`). -/
theorem lunitInvTensor_hom_comp (X Y : B) :
    (lunitInvTensor X Y).hom =
      (λ_ (lunitInv X ⊗ₘ 𝟙 Y)).inv ≫ (lunitCounit (X ⊗ Y)).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (lunitInv (X ⊗ Y)) (lunit (X ⊗ Y)) (lunitInv X ⊗ₘ 𝟙 Y)).hom ≫
        lunitInv (X ⊗ Y) ◁ (Swallowtail.lunitAssocInv X Y).hom := rfl

/-- **`lunitInvTensor` de-mated.** `λ•_{X,Y} : L•_X ⊗ U_Y ≅ L•_{X⊗Y} ⊙ a•_{I,X,Y}`, whiskered by `a_{I,X,Y} ⊙ L_{X⊗Y}` and
closed by the counits of `a` and `L`, is `(L•_X ⊗ U_Y) ◁ λ_{X,Y}⁻¹` closed by the whiskered counit of `L_X`
(`whiskerRight_unit_inv_transfer` for `L_X ⊗ U_Y`; the counit insertions cancel). -/
theorem lunitInvTensor_demate (X Y : B) :
    (lunitInvTensor X Y).hom ▷ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫
        (compCounit₂ (assocCounit (unitObj B) X Y) (lunitCounit (X ⊗ Y))).hom =
      (lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (lunitCounit X) Y).hom := by
  have tri := whiskerRightEquiv_left_triangle (lunitUnit X) (lunitCounit X) (lunit_left_triangle X) Y
  have tr : ((leftTwoUnitor X Y).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫ (whiskerRightEquivUnit (lunitUnit X) Y).inv) ▷
        (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫ (λ_ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))).hom =
      ((assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫ (lunitInv X ⊗ₘ 𝟙 Y)) ◁ (leftTwoUnitor X Y).inv ≫
        (α_ _ _ _).hom ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ◁ (whiskerRightEquivCounit (lunitCounit X) Y).hom ≫
        (ρ_ _).hom :=
    whiskerRight_unit_inv_transfer _ _ tri (leftTwoUnitor X Y).symm
  -- the inverse unit of `L_X ⊗ U_Y`, as it appears in `lunitAssocInv`
  have hW : (tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
      (tensorFun B).map₂ ((lunitUnit X).inv ×ₘ 𝟙 (𝟙 Y)) ≫ ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom =
      (whiskerRightEquivUnit (lunitUnit X) Y).inv := by
    simp only [whiskerRightEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
  have hι : ((lunitCounit (X ⊗ Y)).inv ≫
        lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ≫
      (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
        (lunitCounit (X ⊗ Y)).hom) = 𝟙 _ := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  calc (lunitInvTensor X Y).hom ▷ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫
        (compCounit₂ (assocCounit (unitObj B) X Y) (lunitCounit (X ⊗ Y))).hom
      = 𝟙 _ ⊗≫ (lunitCounit (X ⊗ Y)).inv ▷ ((lunitInv X ⊗ₘ 𝟙 Y) ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).inv ▷ (lunit (X ⊗ Y) ≫ (lunitInv X ⊗ₘ 𝟙 Y) ≫
            (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)))) ⊗≫
          (lunitInv (X ⊗ Y) ≫ assocInv (unitObj B) X Y) ◁
            (((leftTwoUnitor X Y).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
                ((tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
                  (tensorFun B).map₂ ((lunitUnit X).inv ×ₘ 𝟙 (𝟙 Y)) ≫
                  ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom)) ▷
                (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫
              (λ_ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))).hom) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y)) ⊗≫ (lunitCounit (X ⊗ Y)).hom := by
        rw [lunitInvTensor_hom_comp, lunitAssocInv_hom_comp]
        simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitCounit (X ⊗ Y)).inv ▷ ((lunitInv X ⊗ₘ 𝟙 Y) ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).inv ▷ (lunit (X ⊗ Y) ≫ (lunitInv X ⊗ₘ 𝟙 Y) ≫
            (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)))) ⊗≫
          (lunitInv (X ⊗ Y) ≫ assocInv (unitObj B) X Y) ◁
            (((assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ≫ (lunitInv X ⊗ₘ 𝟙 Y)) ◁ (leftTwoUnitor X Y).inv ≫
              (α_ _ _ _).hom ≫
              (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y)) ◁ (whiskerRightEquivCounit (lunitCounit X) Y).hom ≫
              (ρ_ _).hom) ⊗≫
          lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y)) ⊗≫ (lunitCounit (X ⊗ Y)).hom := by
        rw [hW, tr]
    _ = 𝟙 _ ⊗≫ (((lunitCounit (X ⊗ Y)).inv ≫
            lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ▷
            ((lunitInv X ⊗ₘ 𝟙 Y) ≫ (assoc (unitObj B) X Y ≫ lunit (X ⊗ Y))) ≫
          (lunitInv (X ⊗ Y) ≫ ((assocInv (unitObj B) X Y ≫ assoc (unitObj B) X Y) ≫ lunit (X ⊗ Y))) ◁
            ((lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (lunitCounit X) Y).hom)) ⊗≫
          (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
            (lunitCounit (X ⊗ Y)).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (lunitCounit X) Y).hom) ≫
          ((lunitCounit (X ⊗ Y)).inv ≫
            lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ▷ 𝟙 _) ⊗≫
          (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
            (lunitCounit (X ⊗ Y)).hom) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((lunitInv X ⊗ₘ 𝟙 Y) ◁ (leftTwoUnitor X Y).inv ≫ (whiskerRightEquivCounit (lunitCounit X) Y).hom) ⊗≫
          (((lunitCounit (X ⊗ Y)).inv ≫
            lunitInv (X ⊗ Y) ◁ ((λ_ _).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y))) ≫
          (lunitInv (X ⊗ Y) ◁ ((assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ _).hom) ≫
            (lunitCounit (X ⊗ Y)).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [hι]; bicategory

/-- `(lunitInvTensor' u t).symm` on `hom` (`rfl`): `λ•_{u,t}` whiskered by `a_{I,u,t}` and closed by the counit of `a`. -/
theorem lunitInvTensor'_symm_hom (u t : B) :
    (lunitInvTensor' u t).symm.hom =
      (lunitInvTensor u t).hom ▷ assoc (unitObj B) u t ≫ (α_ _ _ _).hom ≫
        lunitInv (u ⊗ t) ◁ (assocCounit (unitObj B) u t).hom ≫ (ρ_ _).hom := rfl

/-- **`lunitInvTensor'` de-mated (D2°).** `(λ•'_{u,t})⁻¹ : (L•_u ⊗ U_t) ⊙ a_{I,u,t} ≅ L•_{u⊗t}`, whiskered by `L_{u⊗t}` on the right
and by `L_u ⊗ U_t` on the left, with the unit of `L_u ⊗ U_t` in front and the counit of `L_{u⊗t}` behind, is `λ_{u,t}⁻¹`
(`lunitInvTensor_demate`, one interchange, the left triangle identity of `L_u ⊗ U_t`). -/
theorem lunitInvTensor'_demate (u t : B) :
    (λ_ _).inv ≫ (whiskerRightEquivUnit (lunitUnit u) t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ≫
        (α_ _ _ _).hom ≫
        (lunit u ⊗ₘ 𝟙 t) ◁ ((α_ _ _ _).inv ≫ (lunitInvTensor' u t).symm.hom ▷ lunit (u ⊗ t) ≫
          (lunitCounit (u ⊗ t)).hom) ≫ (ρ_ _).hom =
      (leftTwoUnitor u t).inv := by
  have tri := whiskerRightEquiv_left_triangle (lunitUnit u) (lunitCounit u) (lunit_left_triangle u) t
  have D := lunitInvTensor_demate u t
  calc _ = 𝟙 _ ⊗≫ (whiskerRightEquivUnit (lunitUnit u) t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ⊗≫
          (lunit u ⊗ₘ 𝟙 t) ◁ ((lunitInvTensor u t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ≫
            (compCounit₂ (assocCounit (unitObj B) u t) (lunitCounit (u ⊗ t))).hom) ⊗≫ 𝟙 _ := by
        rw [lunitInvTensor'_symm_hom]
        simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((whiskerRightEquivUnit (lunitUnit u) t).hom ▷ (assoc (unitObj B) u t ≫ lunit (u ⊗ t)) ≫
          ((lunit u ⊗ₘ 𝟙 t) ≫ (lunitInv u ⊗ₘ 𝟙 t)) ◁ (leftTwoUnitor u t).inv) ⊗≫
          (lunit u ⊗ₘ 𝟙 t) ◁ (whiskerRightEquivCounit (lunitCounit u) t).hom ⊗≫ 𝟙 _ := by
        rw [D]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (leftTwoUnitor u t).inv ≫
          (whiskerRightEquivUnit (lunitUnit u) t).hom ▷ (lunit u ⊗ₘ 𝟙 t)) ⊗≫
          (lunit u ⊗ₘ 𝟙 t) ◁ (whiskerRightEquivCounit (lunitCounit u) t).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (leftTwoUnitor u t).inv ⊗≫
          ((whiskerRightEquivUnit (lunitUnit u) t).hom ▷ (lunit u ⊗ₘ 𝟙 t) ≫ (α_ _ _ _).hom ≫
            (lunit u ⊗ₘ 𝟙 t) ◁ (whiskerRightEquivCounit (lunitCounit u) t).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [tri]; bicategory

/-- **D2: `lunitInvTensor'_demate` carried by `− ⊗ T`.** The letter `trComp₂₁ (λ•'_{u,t})⁻¹ T : ((L•_u ⊗ U_t) ⊗ U_T) ⊙ (a_{I,u,t} ⊗ U_T) ≅
L•_{u⊗t} ⊗ U_T`, whiskered by `L_{u⊗t} ⊗ U_T` on the right and by `(L_u ⊗ U_t) ⊗ U_T` on the left, with the carried unit and
counit, is `(trComp₁₂ λ_{u,t} T)⁻¹` (`Pseudofunctor.map₂_demate` for `tensorRight T`). -/
theorem lunitInvTensor'_trComp_demate (u t T : B) :
    (λ_ ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (lunit (u ⊗ t) ⊗ₘ 𝟙 T))).inv ≫
        (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom ▷
          ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (lunit (u ⊗ t) ⊗ₘ 𝟙 T)) ≫
        (α_ _ _ _).hom ≫
        ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((α_ _ _ _).inv ≫
          (trComp₂₁ (lunitInvTensor' u t).symm T).hom ▷ (lunit (u ⊗ t) ⊗ₘ 𝟙 T) ≫
          (whiskerRightEquivCounit (lunitCounit (u ⊗ t)) T).hom) ≫
        (ρ_ _).hom =
      (trComp₁₂ (leftTwoUnitor u t) T).inv := by
  have T1 := Pseudofunctor.map₂_demate (tensorRight T) (whiskerRightEquivUnit (lunitUnit u) t) (lunitCounit (u ⊗ t))
    (lunitInvTensor' u t).symm.hom (leftTwoUnitor u t).inv (lunitInvTensor'_demate u t)
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapId, tensorRight_mapComp_eq, Iso.symm_hom,
    Iso.symm_inv] at T1
  exact T1

/-- **The left side of U1 de-mated (hL).** `Φ'` of `trComp₂₁ (λ•'_{u,t})⁻¹ T ≪≫ λ•_{u⊗t,T}` is `(a_{I,u,t} ⊗ U_T) ◁ λ⁻¹_{u⊗t,T}`
followed by `(trComp₁₂ λ_{u,t} T)⁻¹` (`lunitInvTensor_demate`, `lunitInvTensor'_trComp_demate`, two interchanges). -/
theorem lunitInvTensor_tensor_lhs_demate (u t T : B) :
    (λ_ _).inv ≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom ▷
        ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (assoc (unitObj B) (u ⊗ t) T ≫ lunit ((u ⊗ t) ⊗ T))) ≫
      (α_ _ _ _).hom ≫
      ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((α_ _ _ _).inv ≫
        (trComp₂₁ (lunitInvTensor' u t).symm T ≪≫ lunitInvTensor (u ⊗ t) T).hom ▷
          (assoc (unitObj B) (u ⊗ t) T ≫ lunit ((u ⊗ t) ⊗ T)) ≫
        (compCounit₂ (assocCounit (unitObj B) (u ⊗ t) T) (lunitCounit ((u ⊗ t) ⊗ T))).hom) ≫
      (ρ_ _).hom =
    (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor (u ⊗ t) T).inv ≫ (trComp₁₂ (leftTwoUnitor u t) T).inv := by
  have D1 := lunitInvTensor_demate (u ⊗ t) T
  have D2 := lunitInvTensor'_trComp_demate u t T
  simp only [Iso.trans_hom, comp_whiskerRight, Category.assoc]
  rw [D1, ← whisker_exchange_assoc]
  calc _ = 𝟙 _ ⊗≫ ((whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom ▷
          ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (assoc (unitObj B) (u ⊗ t) T ≫ lunit ((u ⊗ t) ⊗ T))) ≫
          (((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ≫ ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)) ◁
            ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor (u ⊗ t) T).inv)) ⊗≫
          ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((trComp₂₁ (lunitInvTensor' u t).symm T).hom ▷ (lunit (u ⊗ t) ⊗ₘ 𝟙 T) ≫
            (whiskerRightEquivCounit (lunitCounit (u ⊗ t)) T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor (u ⊗ t) T).inv) ≫
          (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom ▷
            ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (lunit (u ⊗ t) ⊗ₘ 𝟙 T))) ⊗≫
          ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((trComp₂₁ (lunitInvTensor' u t).symm T).hom ▷ (lunit (u ⊗ t) ⊗ₘ 𝟙 T) ≫
            (whiskerRightEquivCounit (lunitCounit (u ⊗ t)) T).hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ◁ (leftTwoUnitor (u ⊗ t) T).inv ≫
        ((λ_ ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (lunit (u ⊗ t) ⊗ₘ 𝟙 T))).inv ≫
          (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom ▷
            ((assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ (lunit (u ⊗ t) ⊗ₘ 𝟙 T)) ≫
          (α_ _ _ _).hom ≫
          ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T) ◁ ((α_ _ _ _).inv ≫
            (trComp₂₁ (lunitInvTensor' u t).symm T).hom ▷ (lunit (u ⊗ t) ⊗ₘ 𝟙 T) ≫
            (whiskerRightEquivCounit (lunitCounit (u ⊗ t)) T).hom) ≫
          (ρ_ _).hom) := by
        bicategory
    _ = _ := by rw [D2]

/-- `L_X ◁ ε⁻¹` through the left triangle identity of `L_X` (the `whiskerLeft_counit_inv_of_triangle` of `SlotUnitForms.Jump`,
restated here for `L`). -/
theorem lunit_whiskerLeft_counit_inv (X : B) :
    lunit X ◁ (lunitCounit X).inv =
      (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫ (lunitUnit X).hom ▷ lunit X ≫ (α_ _ _ _).hom := by
  rw [← cancel_mono (lunit X ◁ (lunitCounit X).hom), whiskerLeft_inv_hom]
  have h := lunit_left_triangle X
  calc 𝟙 (lunit X ≫ 𝟙 X) = (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫ ((λ_ (lunit X)).hom ≫ (ρ_ (lunit X)).inv) := by
        simp
    _ = (ρ_ (lunit X)).hom ≫ (λ_ (lunit X)).inv ≫
          ((lunitUnit X).hom ▷ lunit X ≫ (α_ _ _ _).hom ≫ lunit X ◁ (lunitCounit X).hom) := by rw [h]
    _ = _ := by simp

/-- **D6: the naturality of `L•` is the mate of the naturality of `L`.** `(L•)_E : E ⊙ L•_{R'} ≅ L•_R ⊙ (U_I ⊗ E)` is "insert
`L•_R ⊙ L_R` by the counit at `R`, apply `L_E⁻¹ : L_R ⊙ E ⟶ (U_I ⊗ E) ⊙ L_{R'}`, remove `L_{R'} ⊙ L•_{R'}` by the unit at `R'`"
(`lunitUnit_isModif`, the left triangle identity of `L_R`; the twin of `assocInvNat_inv_eq`). -/
theorem lunitInvNaturality_hom_eq {R R' : B} (E : R ⟶ R') :
    (lunitInvNaturality E).hom =
      (λ_ _).inv ≫ (lunitCounit R).inv ▷ (E ≫ lunitInv R') ≫ (α_ _ _ _).hom ≫
        lunitInv R ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
          (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom) := by
  have M : (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').hom ≫ ((α_ _ _ _).inv ≫ (lunitNat E).hom ▷ lunitInv R' ≫
      (α_ _ _ _).hom ≫ lunit R ◁ (lunitInvNaturality E).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (lunitUnit R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E) := (lunitUnit_isModif E).eq
  simp only [Category.assoc] at M
  -- `L_R ◁ (L•)_E`, solved from the modification axiom
  have hX : lunit R ◁ (lunitInvNaturality E).hom =
      (α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (lunitUnit R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').hom ≫ (α_ _ _ _).inv ≫
      (lunitNat E).hom ▷ lunitInv R' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [M]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  -- `L_R ◁ RHS`
  have hR : lunit R ◁ ((λ_ _).inv ≫ (lunitCounit R).inv ▷ (E ≫ lunitInv R') ≫ (α_ _ _ _).hom ≫
        lunitInv R ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
          (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom)) =
      (α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        (lunitUnit R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E) ≫ (α_ _ _ _).hom := by
    calc _ = 𝟙 _ ⊗≫ (lunit R ◁ (lunitCounit R).inv) ▷ (E ≫ lunitInv R') ⊗≫
            (lunit R ≫ lunitInv R) ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ (lunit R)).hom ≫ (λ_ (lunit R)).inv ≫ (lunitUnit R).hom ▷ lunit R ≫ (α_ _ _ _).hom) ▷
              (E ≫ lunitInv R') ⊗≫
            (lunit R ≫ lunitInv R) ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by
          rw [lunit_whiskerLeft_counit_inv]
      _ = 𝟙 _ ⊗≫ ((lunitUnit R).hom ▷ (lunit R ≫ E ≫ lunitInv R') ≫
            (lunit R ≫ lunitInv R) ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ ((α_ _ _ _).inv ≫ (lunitNat E).inv ▷ lunitInv R' ≫ (α_ _ _ _).hom ≫
              (𝟙 (unitObj B) ⊗ₘ E) ◁ (lunitUnit R').inv ≫ (ρ_ _).hom) ≫
            (lunitUnit R).hom ▷ (𝟙 (unitObj B) ⊗ₘ E)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  calc (lunitInvNaturality E).hom = leftCancel (lunitCounit R) (lunit R ◁ (lunitInvNaturality E).hom) :=
        (leftCancel_whiskerLeft _ _).symm
    _ = leftCancel (lunitCounit R) (lunit R ◁ _) := by rw [hX, ← hR]
    _ = _ := leftCancel_whiskerLeft _ _

/-- **D1'': `λ•_{u,R}` behind the unit of `L_u ⊗ U_R` is the unit of `a_{I,u,R} ⊙ L_{u⊗R}` followed by `λ_{u,R}⁻¹`.**
`η_{L_u ⊗ U_R} ; ((L_u ⊗ U_R) ◁ λ•_{u,R}) = η_{a ⊙ L} ; (λ_{u,R}⁻¹ ▷ (L•_{u⊗R} ⊙ a•_{I,u,R}))` as 2-cells `𝟙 ⟶ (L_u ⊗ U_R) ⊙ L•_{u⊗R} ⊙ a•_{I,u,R}`
(the mate characterised by its unit equation: `lunitInvTensor_demate`, the left triangles of `L_u ⊗ U_R` and of `a ⊙ L`). -/
theorem lunitInvTensor_unit_eq (u R : B) :
    (whiskerRightEquivUnit (lunitUnit u) R).hom ≫ (lunit u ⊗ₘ 𝟙 R) ◁ (lunitInvTensor u R).hom =
      (compUnit₂ (assocUnit (unitObj B) u R) (lunitUnit (u ⊗ R))).hom ≫
        (leftTwoUnitor u R).inv ▷ (lunitInv (u ⊗ R) ≫ assocInv (unitObj B) u R) := by
  have tri_e := whiskerRightEquiv_left_triangle (lunitUnit u) (lunitCounit u) (lunit_left_triangle u) R
  have tri_E := compUnit₂_left_triangle (assocUnit (unitObj B) u R) (assocCounit (unitObj B) u R) (lunitUnit (u ⊗ R))
    (lunitCounit (u ⊗ R)) ((assocEquiv B).app (unitObj B, u, R)).adj.left_triangle_explicit (lunit_left_triangle (u ⊗ R))
  have D1 := lunitInvTensor_demate u R
  have hA : ((whiskerRightEquivUnit (lunitUnit u) R).hom ≫ (lunit u ⊗ₘ 𝟙 R) ◁ (lunitInvTensor u R).hom) ▷
        (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
      (λ_ _).hom ≫ (leftTwoUnitor u R).inv ≫ (ρ_ _).inv ≫
        (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ≫ (α_ _ _ _).inv := by
    have D1' : (lunitInvTensor u R).hom ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
        ((lunitInv u ⊗ₘ 𝟙 R) ◁ (leftTwoUnitor u R).inv ≫ (whiskerRightEquivCounit (lunitCounit u) R).hom) ≫
          (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv := by
      rw [← D1]; simp
    calc _ = 𝟙 _ ⊗≫ ((whiskerRightEquivUnit (lunitUnit u) R).hom ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ≫
            ((lunit u ⊗ₘ 𝟙 R) ≫ (lunitInv u ⊗ₘ 𝟙 R)) ◁ (leftTwoUnitor u R).inv) ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (lunitCounit u) R).hom ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ⊗≫ 𝟙 _ := by
          rw [comp_whiskerRight, whisker_assoc, D1']
          bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (leftTwoUnitor u R).inv ≫ (whiskerRightEquivUnit (lunitUnit u) R).hom ▷ (lunit u ⊗ₘ 𝟙 R)) ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (lunitCounit u) R).hom ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (leftTwoUnitor u R).inv ⊗≫
            ((whiskerRightEquivUnit (lunitUnit u) R).hom ▷ (lunit u ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫
              (lunit u ⊗ₘ 𝟙 R) ◁ (whiskerRightEquivCounit (lunitCounit u) R).hom) ⊗≫
            (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [tri_e]; bicategory
  have hB : ((compUnit₂ (assocUnit (unitObj B) u R) (lunitUnit (u ⊗ R))).hom ≫
        (leftTwoUnitor u R).inv ▷ (lunitInv (u ⊗ R) ≫ assocInv (unitObj B) u R)) ▷
        (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
      (λ_ _).hom ≫ (leftTwoUnitor u R).inv ≫ (ρ_ _).inv ≫
        (lunit u ⊗ₘ 𝟙 R) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ≫ (α_ _ _ _).inv := by
    have tri_E' : (compUnit₂ (assocUnit (unitObj B) u R) (lunitUnit (u ⊗ R))).hom ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) =
        (λ_ _).hom ≫ (ρ_ _).inv ≫
          (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ◁ (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ≫
          (α_ _ _ _).inv := by
      rw [← cancel_mono ((α_ _ _ _).hom ≫ (assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ◁
        (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).hom), tri_E]
      simp
    calc _ = 𝟙 _ ⊗≫ ((assoc (unitObj B) u R ≫ lunit (u ⊗ R)) ◁
              (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv ≫
            (leftTwoUnitor u R).inv ▷ ((lunitInv (u ⊗ R) ≫ assocInv (unitObj B) u R) ≫
              (assoc (unitObj B) u R ≫ lunit (u ⊗ R)))) ⊗≫ 𝟙 _ := by
          rw [comp_whiskerRight, tri_E']; bicategory
      _ = 𝟙 _ ⊗≫ ((leftTwoUnitor u R).inv ▷ 𝟙 _ ≫ (lunit u ⊗ₘ 𝟙 R) ◁
              (compCounit₂ (assocCounit (unitObj B) u R) (lunitCounit (u ⊗ R))).inv) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  calc _ = rightCancel (compUnit₂ (assocUnit (unitObj B) u R) (lunitUnit (u ⊗ R))) (_ ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R))) :=
        (rightCancel_whiskerRight _ _).symm
    _ = rightCancel (compUnit₂ (assocUnit (unitObj B) u R) (lunitUnit (u ⊗ R))) (_ ▷ (assoc (unitObj B) u R ≫ lunit (u ⊗ R))) := by
        rw [hA, ← hB]
    _ = _ := rightCancel_whiskerRight _ _

/-- (B1) The doubly whiskered unit of `L_u`, against the tensorator junk of `assocNat_split`. -/
theorem whiskerRightEquivUnit_twice_eq (u t T : B) :
    (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom =
      (tensorIdLeft (unitObj B ⊗ u) t (𝟙 T) ≪≫ (tensorFun B).mapId ((unitObj B ⊗ u) ⊗ t, T)).inv ≫
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (lunitUnit u) (λ_ (𝟙 t)).symm) ≪≫
            (tensorFun B).mapComp (lunit u ×ₘ 𝟙 t) (lunitInv u ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm) ≪≫
          (tensorFun B).mapComp ((lunit u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((lunitInv u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T)).hom := by
  simp only [whiskerRightEquivUnit, tensorRightComp, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : ((lunitUnit u).hom ×ₘ 𝟙 (𝟙 t)) ≫ (𝟙 (lunit u ≫ lunitInv u) ×ₘ (λ_ (𝟙 t)).inv) =
      (lunitUnit u).hom ×ₘ (λ_ (𝟙 t)).inv := Prod.ext (Category.comp_id _) (by simp)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- (B2) The whiskered unit of `L_u` by `t ⊗ T`, against the right tensorator junk of `assocNat_split` and the unit
constraints `tensorIdRight`. -/
theorem whiskerRightEquivUnit_tensorIdRight_eq (u t T : B) :
    (tlWhisk (unitObj B ⊗ u) ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (unitObj B ⊗ u, t ⊗ T)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod (lunitUnit u)
          ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫
            (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))) ≪≫
        (tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).hom =
    (whiskerRightEquivUnit (lunitUnit u) (t ⊗ T)).hom ≫
      (tensorIdRight (lunit u) t T).inv ▷ (lunitInv u ⊗ₘ 𝟙 (t ⊗ T)) ≫
      (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (tensorIdRight (lunitInv u) t T).inv := by
  simp only [whiskerRightEquivUnit, tensorRightComp, tensorIdRight, tlWhisk, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  have n1 : ((tensorFun B).mapComp (lunit u ×ₘ 𝟙 (t ⊗ T)) (lunitInv u ×ₘ 𝟙 (t ⊗ T))).hom ≫
      (tensorFun B).map₂ (𝟙 (lunit u) ×ₘ ((tensorFun B).mapId (t, T)).inv) ▷ (lunitInv u ⊗ₘ 𝟙 (t ⊗ T)) =
      (tensorFun B).map₂ ((𝟙 (lunit u) ×ₘ ((tensorFun B).mapId (t, T)).inv) ▷ (lunitInv u ×ₘ 𝟙 (t ⊗ T))) ≫
      ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ 𝟙 (t ⊗ T))).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have n2 : ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ 𝟙 (t ⊗ T))).hom ≫
      (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (tensorFun B).map₂ (𝟙 (lunitInv u) ×ₘ ((tensorFun B).mapId (t, T)).inv) =
      (tensorFun B).map₂ ((lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) ◁ (𝟙 (lunitInv u) ×ₘ ((tensorFun B).mapId (t, T)).inv)) ≫
      ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T))).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  rw [reassoc_of% n1, n2]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simp
    have ax := (tensorFun B).map₂_right_unitor (𝟙 t ×ₘ 𝟙 T)
    have key : (tensorFun B).map₂ (ρ_ (𝟙 t ×ₘ 𝟙 T)).inv ≫ ((tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 (t, T))).hom =
        (ρ_ ((tensorFun B).map (𝟙 t ×ₘ 𝟙 T))).inv ≫ (tensorFun B).map (𝟙 t ×ₘ 𝟙 T) ◁ ((tensorFun B).mapId (t, T)).inv := by
      rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (𝟙 t ×ₘ 𝟙 T)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id,
        PrelaxFunctor.map₂_id, Category.id_comp, ax]
      simp
    exact key

section AssocNatMate

variable (u t T : B)

set_option hygiene false in
local notation "ι" => (tensorIdLeft (unitObj B ⊗ u) t (𝟙 T) ≪≫ (tensorFun B).mapId ((unitObj B ⊗ u) ⊗ t, T))
set_option hygiene false in
local notation "κ" => (tlWhisk (unitObj B ⊗ u) ((tensorFun B).mapId (t, T)) ≪≫ (tensorFun B).mapId (unitObj B ⊗ u, t ⊗ T))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (lunitUnit u) (λ_ (𝟙 t)).symm) ≪≫
  (tensorFun B).mapComp (lunit u ×ₘ 𝟙 t) (lunitInv u ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm) ≪≫
  (tensorFun B).mapComp ((lunit u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((lunitInv u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂Iso (Iso.prod (lunitUnit u)
  ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫ (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))) ≪≫
  (tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "J₁a" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (lunitUnit u) (λ_ (𝟙 t)).symm) ≪≫
  (tensorFun B).mapComp (lunit u ×ₘ 𝟙 t) (lunitInv u ×ₘ 𝟙 t)) (λ_ (𝟙 T)).symm))
set_option hygiene false in
local notation "J₁b" => ((tensorFun B).mapComp ((lunit u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T) ((lunitInv u ⊗ₘ 𝟙 t) ×ₘ 𝟙 T))
set_option hygiene false in
local notation "J₂a" => ((tensorFun B).map₂Iso (Iso.prod (lunitUnit u)
  ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm) ≪≫ (tensorFun B).mapComp (𝟙 t ×ₘ 𝟙 T) (𝟙 t ×ₘ 𝟙 T))))
set_option hygiene false in
local notation "J₂b" => ((tensorFun B).mapComp (lunit u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)) (lunitInv u ×ₘ (𝟙 t ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId ((unitObj B ⊗ u) ⊗ t, T))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (unitObj B ⊗ u, t ⊗ T))
set_option hygiene false in
local notation "tIL" => (tensorIdLeft (unitObj B ⊗ u) t (𝟙 T))
set_option hygiene false in
local notation "tlW" => (tlWhisk (unitObj B ⊗ u) ((tensorFun B).mapId (t, T)))
set_option hygiene false in
local notation "fM" => ((lunitInv u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₄" => (assoc (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "fP" => ((lunit u ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "sI" => (lunitInv u ⊗ₘ 𝟙 (t ⊗ T))
set_option hygiene false in
local notation "sII" => (lunitInv u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "pII" => (lunit u ⊗ₘ (𝟙 t ⊗ₘ 𝟙 T))

/-- **D7': the naturality square of `a` at `L•_u` is the mate of the square at `L_u`.** With the doubly whiskered unit of `L_u`
in front, `(L_u ⊗ U_t) ⊗ U_T` whiskered on `a_{(L•_u,U_t,U_T)}` followed by the unit constraint `tensorIdRight` equals the unit of
`L_u ⊗ U_{t⊗T}`, the inverse unit constraint, and `a_{(L_u,U_t,U_T)}⁻¹` (`assocNat_split'` at the unit of `L_u`,
`assocNat_id_id_id`, `whiskerRightEquivUnit_twice_eq`, `whiskerRightEquivUnit_tensorIdRight_eq`). -/
theorem assocNat_lunitInv_demate :
    (λ_ a₄).inv ≫ (whiskerRightEquivUnit (whiskerRightEquivUnit (lunitUnit u) t) T).hom ▷ a₄ ≫
        (α_ _ _ _).hom ≫ fP ◁ (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ≫
        fP ◁ (assoc u t T ◁ (tensorIdRight (lunitInv u) t T).hom) =
      (ρ_ a₄).inv ≫ a₄ ◁ (whiskerRightEquivUnit (lunitUnit u) (t ⊗ T)).hom ≫
        a₄ ◁ ((tensorIdRight (lunit u) t T).inv ▷ sI) ≫
        (α_ _ _ _).inv ≫ (assocNat (lunit u) (𝟙 t) (𝟙 T)).inv ▷ sI ≫ (α_ _ _ _).hom := by
  have S := BraidedMonoidalBicategory.assocNat_split (lunitUnit u) (λ_ (𝟙 t)).symm (λ_ (𝟙 T)).symm
  rw [assocNat_id_id_id] at S
  -- `S`, with the inverse right junk moved to the other side
  have S₂ : whiskerRightIso (J₁) a₄ ≪≫ squarePaste (assocNat (lunit u) (𝟙 t) (𝟙 T)) (assocNat (lunitInv u) (𝟙 t) (𝟙 T)) =
      unitSwapIso (ι) (κ) a₄ ≪≫ whiskerLeftIso a₄ (J₂) := by
    generalize (J₂) = J at S ⊢
    rw [S]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.comp_id]
  have S3 := congrArg Iso.hom S₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom, squarePaste_hom,
    Category.assoc] at S3
  have S4 : ((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ≫
      (α_ fP (assoc u t T) sII).inv ≫ (assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ▷ sII ≫ (α_ a₄ pII sII).hom =
      ((tIL).hom ≫ (mI₁).hom) ▷ a₄ ≫ (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ ((mI₂).inv ≫ (tlW).inv) ≫
        a₄ ◁ ((J₂a).hom ≫ (J₂b).hom) := S3
  have B1 := whiskerRightEquivUnit_twice_eq u t T
  have B2 := whiskerRightEquivUnit_tensorIdRight_eq u t T
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at B1 B2
  have hι : ((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom) = 𝟙 _ := by simp
  rw [B1, ← cancel_mono ((α_ _ _ _).inv ≫ (assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ▷ sI ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ a₄ ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ⊗≫
          fP ◁ (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ⊗≫
          ((fP ≫ assoc u t T) ◁ (tensorIdRight (lunitInv u) t T).hom ≫ (assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ▷ sI) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ a₄ ⊗≫ ((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ⊗≫
          fP ◁ (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ⊗≫
          ((assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ▷ sII ≫ (a₄ ≫ pII) ◁ (tensorIdRight (lunitInv u) t T).hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((mI₁).inv ≫ (tIL).inv) ▷ a₄ ⊗≫
          (((J₁a).hom ≫ (J₁b).hom) ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (assocNat (lunitInv u) (𝟙 t) (𝟙 T)).hom ≫
            (α_ fP (assoc u t T) sII).inv ≫ (assocNat (lunit u) (𝟙 t) (𝟙 T)).hom ▷ sII ≫ (α_ a₄ pII sII).hom) ⊗≫
          a₄ ◁ (pII ◁ (tensorIdRight (lunitInv u) t T).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (((mI₁).inv ≫ (tIL).inv) ≫ ((tIL).hom ≫ (mI₁).hom)) ▷ a₄ ⊗≫
          a₄ ◁ (((mI₂).inv ≫ (tlW).inv ≫ (J₂a).hom ≫ (J₂b).hom) ≫ pII ◁ (tensorIdRight (lunitInv u) t T).hom) ⊗≫
          𝟙 _ := by
        rw [S4]; bicategory
    _ = 𝟙 _ ⊗≫ a₄ ◁ (((whiskerRightEquivUnit (lunitUnit u) (t ⊗ T)).hom ≫
          (tensorIdRight (lunit u) t T).inv ▷ sI ≫ pII ◁ (tensorIdRight (lunitInv u) t T).inv) ≫
          pII ◁ (tensorIdRight (lunitInv u) t T).hom) ⊗≫ 𝟙 _ := by
        rw [hι, B2]; bicategory
    _ = _ := by
        simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
        bicategory

end AssocNatMate

section RhsTail

variable (u t T : B)

set_option hygiene false in
local notation "A₁" => (assoc (unitObj B) u t ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "a₂" => (assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "a₂i" => (assocInv (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "a₃" => (assoc u t T)
set_option hygiene false in
local notation "a₄" => (assoc (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₄i" => (assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "a₅" => (assoc (unitObj B) u (t ⊗ T))
set_option hygiene false in
local notation "a₅i" => (assocInv (unitObj B) u (t ⊗ T))
set_option hygiene false in
local notation "L₁" => (lunit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "L₁i" => (lunitInv ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "L₂" => (lunit (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "L₂i" => (lunitInv (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "eA" => (𝟙 (unitObj B) ⊗ₘ assoc u t T)
set_option hygiene false in
local notation "eAi" => (𝟙 (unitObj B) ⊗ₘ assocInv u t T)
set_option hygiene false in
local notation "Gi" => (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T)
set_option hygiene false in
local notation "Wr" => (lunitInv (u ⊗ (t ⊗ T)) ≫ (assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T) ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "Sw" => (((𝟙 (unitObj B) ⊗ₘ assoc u t T) ≫ assocInv (unitObj B) u (t ⊗ T) ≫ assocInv (unitObj B ⊗ u) t T ≫
  (assoc (unitObj B) u t ⊗ₘ 𝟙 T)) ≫ assoc (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "ηe" => (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T))
set_option hygiene false in
local notation "εe" => (whiskerLeftEquivCounit (unitObj B) (assocCounit u t T))
set_option hygiene false in
local notation "ηL₂" => (lunitUnit (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "εL₂" => (lunitCounit (u ⊗ (t ⊗ T)))
set_option hygiene false in
local notation "εL₁" => (lunitCounit ((u ⊗ t) ⊗ T))
set_option hygiene false in
local notation "εa₂" => (assocCounit (unitObj B) (u ⊗ t) T)
set_option hygiene false in
local notation "εG" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T) (assocCounit (unitObj B) u (t ⊗ T)))
set_option hygiene false in
local notation "ε₃" => (compCounit₂ (assocCounit (unitObj B ⊗ u) t T)
  (compCounit₂ (assocCounit (unitObj B) u (t ⊗ T)) (lunitCounit (u ⊗ (t ⊗ T)))))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (whiskerLeftEquivUnit (unitObj B) (assocUnit u t T)) (lunitUnit (u ⊗ (t ⊗ T))))
set_option hygiene false in
local notation "πh" => (pentagonator (unitObj B) u t T).hom
set_option hygiene false in
local notation "Z₂" => (𝟙 (Wr ≫ (eA ≫ L₂)) ⊗≫ (L₂i ≫ Gi) ◁ (πh ▷ L₂) ⊗≫ (ε₃).hom)

/-- The right triangle identity of `L_{u⊗(t⊗T)}`. -/
theorem lunit_right_triangle' :
    L₂i ◁ (ηL₂).hom ⊗≫ (εL₂).hom ▷ L₂i = (ρ_ L₂i).hom ≫ (λ_ L₂i).inv :=
  ((lunitEquiv B).app (u ⊗ (t ⊗ T))).right_triangle_hom

/-- **The rotation of the de-mated `pentMate₃` through the unit of `(U_I ⊗ a_{u,t,T}) ⊙ L_{u⊗(t⊗T)}`.** The tail of Φ'(RHS)
after `L_{a_{u,t,T}}⁻¹` (the unit of `L_{u⊗(t⊗T)}` killed, then `pentMate₃_demate`) is the pentagon `π` on
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ (U_I ⊗ a_{u,t,T})` closed by the counit of `a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}`, conjugated
by the unit of `(U_I ⊗ a_{u,t,T}) ⊙ L_{u⊗(t⊗T)}` (two interchanges and the right triangle identity of `L_{u⊗(t⊗T)}`). -/
theorem rhsTail_rotation :
    𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ (Gi ≫ A₁ ≫ a₂)) ⊗≫ Sw ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
        eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv =
      𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηE).hom ⊗≫ (eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi)) ⊗≫ (ηE).inv := by
  symm
  calc _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ ((A₁ ≫ a₂ ≫ eA) ◁ ((ηL₂).hom ▷ eAi) ≫ πh ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫ (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        simp only [compUnit₂, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ (𝟙 _ ≫ eAi) ≫ (a₄ ≫ a₅) ◁ ((ηL₂).hom ▷ eAi)) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫ (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫ ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((Gi ≫ a₄ ≫ a₅) ◁ ((ηL₂).hom ▷ eAi) ≫ (εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫ eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫ ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ (𝟙 _ ≫ eAi) ≫ 𝟙 _ ◁ ((ηL₂).hom ▷ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫ eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫ ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ eAi) ⊗≫
          (eA ≫ L₂) ◁ ((L₂i ◁ (ηL₂).hom ⊗≫ (εL₂).hom ▷ L₂i) ▷ eAi) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫ (ηe).inv := by
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((L₂ ≫ L₂i) ◁
          (𝟙 ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T))) ⊗≫ (Gi ≫ A₁ ≫ a₂) ◁ (ηe).hom ⊗≫ Gi ◁ (πh ▷ eAi) ⊗≫
            (εG).hom ▷ eAi ⊗≫ 𝟙 (𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ≫ eAi)) ≫
          (ηL₂).inv ▷ (𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ≫ eAi)) ⊗≫ (ηe).inv := by
        rw [lunit_right_triangle' u t T]
        bicategory
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T))) ≫
          𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ◁
          (𝟙 ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 (unitObj B ⊗ ((u ⊗ t) ⊗ T))) ⊗≫ (Gi ≫ A₁ ≫ a₂) ◁ (ηe).hom ⊗≫ Gi ◁ (πh ▷ eAi) ⊗≫
            (εG).hom ▷ eAi ⊗≫ 𝟙 (𝟙 (unitObj B ⊗ (u ⊗ (t ⊗ T))) ≫ eAi))) ⊗≫ (ηe).inv := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end RhsTail

end MonoidalBicategory

end Cattrace
