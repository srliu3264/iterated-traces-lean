import Cattrace.Bicategory.Monoidal.SlotUnitForms.UpperOpenUnnest.Defs

/-! # The square-calculus lemmas of the source-under core (`srcUnder_core`) of the upper opening law

The lemmas module of G1's proof of `srcUnder_core` (`UpperOpenUnnest`, G3's item: the source `S` under the top strand `W`,
`srcRegroupR S W` at the rests `Y`, `Y ⊗ T` against the source half `srcUnderUnnest` of the left unnesting), split off from
the cores' module so that it stays short. Everything is `su_`-prefixed and generic in `[MonoidalBicategory B]`.

**Route** (the mirror of worker B's generic sink core `sinkRegroupR_tensor`, de-mated by conjugation with the counits of `a`):
* the book of a square along `a_{W,Y,T}` (`su_bookOfE`, `su_bookE_eq`; `su_sqOf`, `su_sqOfM` with the merged tail connector
  `Ψ' = a_{W,z₁⊗(z₂⊗Y),T} ⊙ (U_W ⊗ χ)`, `su_ext`);
* the core in square form (`su_core_isModif`): `stageII_unit W Y T` (Stay's U2 for the two unit letters) pasted with
  `stageII_sletter W Y T S` (the pentagonator's modification axiom at `S`) and the composite law of `sqLeft` at the box `Q`
  (`su_sqLeft_comp`), by the `IsModif` calculus;
* the two square identifications: the strand square `su_nP_eq` (`su_assocNat_insY_inv`: `su_assocNat_mid_split` twice, the
  de-mating `su_assocNat_inv_eq`) and the box square `su_nG_eq` (`pentSq'_hom_eq`, the tail move de-mated `su_tailM_demate`
  by the triangle identity of the whiskered equivalence `U_W ⊗ a_{Z,Y,T}`, `nestAssoc`, `slotBoxLower'`);
* the two cell identifications: the strand cell `su_cell_tu` (`srcRegroupR S W (Y ⊗ T)` = the letters of `srcRegroup S Y T`
  undone one by one: `su_interleave`, `su_split_inner`, `su_split_regroup`) and the box cell `su_cell_ut`;
* `su_main_isModif`, from which `srcUnder_core` follows by `IsModif.congr_cell` and the book conversion (in `UpperOpenUnnest`).

Restated here because the originals are stated under a stronger instance or live in modules not imported: FuseCore's
`assocNat_inv_eq` and Hex25Unit's `tlWhisk_leftUnitor_tensorIdIso` (`[BraidedMonoidalBicategory B]`), JumpXiStretch's
`trWhisk_*`, `compNat_conj_top_*`, `IsModif.of_conj_sides`, `sqLeft_comp`, the book tools and JumpStageIII's `tlWhisk_*`
(`[SyllepticMonoidalBicategory B]`); `su_assocNat_first_split`, `su_assocNat_mid_split` are worker B's `assocNat_split`
instances (SinkHCore, not landed). These twins state their instance binders in their own signatures, so
that their statement text differs from the stronger-instance originals (the landing check compares statement texts). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

section SuHelpers

/-- Conjugating a square by isomorphisms of its two horizontal sides is a modification (JumpXiStretch's
`IsModif.of_conj_sides`, restated over `[MonoidalBicategory B]`). -/
theorem su_of_conj_sides {B : Type u} [Bicategory.{w, v} B] {P Q R S' : B} {x : P ⟶ Q} {y : S' ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S'}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} (e : s ≅ s') (e' : t ≅ t')
    (h : n' = whiskerLeftIso x e.symm ≪≫ n ≪≫ whiskerRightIso e' y) : IsModif n n' e.hom e'.hom := by
  subst h; unfold IsModif; simp

/-- `a_{(f ⊙ g, U_T, U_R)}` split at the first letter: the tensorators, the two squares pasted, the unit constraints
`tensorIdRight` of the two letters merged into that of the composite through the tensorator at `T ⊗ R`
(`assocNat_split` at `(Iso.refl (f ≫ g), λ_, λ_)`; the pseudofunctor laws of `⊗`). -/
theorem su_assocNat_first_split {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (T R : B) :
    assocNat (f ≫ g) (𝟙 T) (𝟙 R) =
      whiskerRightIso (trWhisk (tensorRightComp f g T).symm R ≪≫ (tensorRightComp (f ⊗ₘ 𝟙 T) (g ⊗ₘ 𝟙 T) R).symm)
          (assoc X'' T R) ≪≫
        squarePaste (assocNat f (𝟙 T) (𝟙 R)) (assocNat g (𝟙 T) (𝟙 R)) ≪≫
        whiskerLeftIso (assoc X T R)
          (whiskerRightIso (tensorIdRight f T R) (g ⊗ₘ (𝟙 T ⊗ₘ 𝟙 R)) ≪≫
            whiskerLeftIso (f ⊗ₘ 𝟙 (T ⊗ R)) (tensorIdRight g T R) ≪≫ tensorRightComp f g (T ⊗ R) ≪≫
            (tensorIdRight (f ≫ g) T R).symm) := by
  rw [BraidedMonoidalBicategory.assocNat_split (Iso.refl (f ≫ g)) (λ_ (𝟙 T)).symm (λ_ (𝟙 R)).symm]
  congr 1
  · ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
      trWhisk, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
    congr 1
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  · congr 1
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.symm_hom, Iso.refl_hom, tensorIdRight, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_inv, Iso.refl_inv]
    congr 1
    rw [map₂_whiskerRight_eq, whiskerLeft_map₂_eq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    have hu : ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 R) (𝟙 T ×ₘ 𝟙 R)).inv ≫
        (tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 R)).hom) =
          ((tensorFun B).mapId (T, R)).hom ▷ (𝟙 T ⊗ₘ 𝟙 R) ≫ (λ_ (𝟙 T ⊗ₘ 𝟙 R)).hom := by
      have h : ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 R) (𝟙 T ×ₘ 𝟙 R)).hom =
          (tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 R)).hom) ≫ (λ_ (𝟙 T ⊗ₘ 𝟙 R)).inv ≫
            ((tensorFun B).mapId (T, R)).inv ▷ (𝟙 T ⊗ₘ 𝟙 R) :=
        (tensorFun B).mapComp_id_left_hom (𝟙 (T, R))
      rw [Iso.inv_comp_eq, h]
      simp
    apply Prod.ext
    · show 𝟙 (f ≫ g) = 𝟙 f ▷ g ≫ f ◁ 𝟙 g ≫ 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g)
      simp
    · show ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 R) (𝟙 T ×ₘ 𝟙 R)).inv ≫ (tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 R)).hom) =
        ((tensorFun B).mapId (T, R)).hom ▷ (𝟙 T ⊗ₘ 𝟙 R) ≫ 𝟙 (T ⊗ R) ◁ ((tensorFun B).mapId (T, R)).hom ≫
          (λ_ (𝟙 (T ⊗ R))).hom ≫ ((tensorFun B).mapId (T, R)).inv
      rw [hu]
      simp only [leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- An iso on the top edge of the first square of `compNat` comes out in front, whiskered by `x` and the top edge of
the second square (JumpXiStretch's `compNat_conj_top_first`). -/
theorem su_compNat_conj_top_first {B : Type u} [Bicategory.{w, v} B] {P Q R S' T U : B} {x : P ⟶ Q} {s₁ s₁' : Q ⟶ R} {s₂ : R ⟶ S'} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S'} (e : s₁' ≅ s₁) (n : x ≫ s₁ ≅ t₁ ≫ y₁) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat (whiskerLeftIso x e ≪≫ n) m = whiskerLeftIso x (whiskerRightIso e s₂) ≪≫ compNat n m := by
  ext; simp [compNat]

/-- An iso on the top edge of the second square of `compNat` comes out in front, whiskered by `x` and the top edge of
the first square (JumpXiStretch's `compNat_conj_top_second`). -/
theorem su_compNat_conj_top_second {B : Type u} [Bicategory.{w, v} B] {P Q R S' T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ s₂' : R ⟶ S'} {t₁ : P ⟶ T}
    {y₁ : T ⟶ R} {t₂ : T ⟶ U} {y : U ⟶ S'} (n : x ≫ s₁ ≅ t₁ ≫ y₁) (e : s₂' ≅ s₂) (m : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    compNat n (whiskerLeftIso y₁ e ≪≫ m) = whiskerLeftIso x (whiskerLeftIso s₁ e) ≪≫ compNat n m := by
  ext
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    whiskerLeft_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- `sqLeft` of a composite first letter is the pasting of the two squares, the two tensorator splittings being the
modification (JumpXiStretch's `sqLeft_comp`, restated over `[MonoidalBicategory B]`; by `su_assocNat_first_split`). -/
theorem su_sqLeft_comp {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (t T : B) {u u' u'' : B} (X : u ⟶ u') (Y : u' ⟶ u'') :
    IsModif (sqLeft t T (X ≫ Y)) (compNat (sqLeft t T X) (sqLeft t T Y))
      (tensorRightComp X Y (t ⊗ T)).symm.hom
      (trWhisk (tensorRightComp X Y t).symm T ≪≫ (tensorRightComp (X ⊗ₘ 𝟙 t) (Y ⊗ₘ 𝟙 t) T).symm).hom := by
  refine su_of_conj_sides _ _ ?_
  have hc : compNat (assocNat X (𝟙 t) (𝟙 T)).symm (assocNat Y (𝟙 t) (𝟙 T)).symm =
      (squarePaste (assocNat X (𝟙 t) (𝟙 T)) (assocNat Y (𝟙 t) (𝟙 T))).symm := by
    rw [← Iso.symm_symm_eq (compNat _ _), compNat_symm_eq_squarePaste]; simp only [Iso.symm_symm_eq]
  unfold sqLeft
  rw [su_compNat_conj_top_first, su_compNat_conj_top_second, su_assocNat_first_split, hc]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Iso.symm_symm_eq, whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight,
    Category.comp_id]
  rw [← whiskerLeft_comp_assoc, ← whisker_exchange, whiskerLeft_comp_assoc]

/-- The book of a square `a ⊙ s ≅ t ⊙ y` along the equivalence `(a, a•, ε)`: `s ≅ a• ⊙ (t ⊙ y)` (JumpXiStretch's
`bookOfE`). -/
def su_bookOfE {P P' R S' : B} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {s : P' ⟶ R} {t : P ⟶ S'} {y : S' ⟶ R}
    (n : e ≫ s ≅ t ≫ y) : s ≅ e' ≫ (t ≫ y) :=
  (λ_ s).symm ≪≫ whiskerRightIso ε.symm s ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso e' n

omit [MonoidalBicategory B] in
/-- A modification between two squares is an equation between their books (JumpXiStretch's `IsModif.bookE_eq`). -/
theorem su_bookE_eq {P P' R S' : B} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {s s' : P' ⟶ R}
    {t t' : P ⟶ S'} {y : S' ⟶ R} {n : e ≫ s ≅ t ≫ y} {n' : e ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'}
    (h : IsModif n n' θ θ') : (su_bookOfE ε n).hom ≫ e' ◁ (θ' ▷ y) = θ ≫ (su_bookOfE ε n').hom := by
  simp only [su_bookOfE, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whiskerLeft_comp, ← h.eq, whiskerLeft_comp, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]


section SuWhiskDistrib

variable (W : B)

/-- `− ⊗ U_W` on a composite isomorphism (JumpXiStretch's `trWhisk_trans'`). -/
theorem su_trWhisk_trans' {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {Y Z : B} {x y z : Y ⟶ Z} (e : x ≅ y) (f : y ≅ z) :
    trWhisk (e ≪≫ f) W = trWhisk e W ≪≫ trWhisk f W := by
  ext; simp only [trWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_prod_id_comp W e.hom f.hom

/-- `− ⊗ U_W` on an inverse isomorphism. -/
theorem su_trWhisk_symm' {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {Y Z : B} {x y : Y ⟶ Z} (e : x ≅ y) : trWhisk e.symm W = (trWhisk e W).symm :=
  Iso.ext rfl

/-- `− ⊗ U_W` on the identity isomorphism. -/
theorem su_trWhisk_refl {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {Y Z : B} (f : Y ⟶ Z) : trWhisk (Iso.refl f) W = Iso.refl (f ⊗ₘ 𝟙 W) :=
  Iso.ext ((tensorFun B).map₂_id (f ×ₘ 𝟙 W))

/-- `− ⊗ U_W` on a whiskered-right isomorphism, through the tensorators (JumpXiStretch's `trWhisk_whiskerRightIso`). -/
theorem su_trWhisk_whiskerRightIso {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {X' Y' Z : B} {x x' : X' ⟶ Y'} (e : x ≅ x') (y : Y' ⟶ Z) :
    trWhisk (whiskerRightIso e y) W =
      (tensorRightComp x y W).symm ≪≫ whiskerRightIso (trWhisk e W) (y ⊗ₘ 𝟙 W) ≪≫ tensorRightComp x' y W := by
  ext; simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_prod_id_whiskerRight W e.hom y

/-- `− ⊗ U_W` on a whiskered-left isomorphism, through the tensorators (JumpXiStretch's `trWhisk_whiskerLeftIso`). -/
theorem su_trWhisk_whiskerLeftIso {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (e : y ≅ y') :
    trWhisk (whiskerLeftIso x e) W =
      (tensorRightComp x y W).symm ≪≫ whiskerLeftIso (x ⊗ₘ 𝟙 W) (trWhisk e W) ≪≫ tensorRightComp x y' W := by
  ext; simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_prod_id_whiskerLeft W x e.hom

/-- `− ⊗ U_W` on the associator of `B`, through the tensorators (JumpXiStretch's `trWhisk_associator`). -/
theorem su_trWhisk_associator {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    trWhisk (α_ f g h) W =
      (tensorRightComp (f ≫ g) h W).symm ≪≫ whiskerRightIso (tensorRightComp f g W).symm (h ⊗ₘ 𝟙 W) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (f ⊗ₘ 𝟙 W) (tensorRightComp g h W) ≪≫ tensorRightComp f (g ≫ h) W := by
  ext; simp only [trWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_prod_id_associator_hom W f g h

/-- `U_W ⊗ −` on a whiskered-right isomorphism, through the tensorators (JumpStageIII's `tlWhisk_whiskerRightIso`). -/
theorem su_tlWhisk_whiskerRightIso {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {X' Y' Z : B} {x x' : X' ⟶ Y'} (e : x ≅ x') (y : Y' ⟶ Z) :
    tlWhisk W (whiskerRightIso e y) =
      (tensorLeftComp W x y).symm ≪≫ whiskerRightIso (tlWhisk W e) (𝟙 W ⊗ₘ y) ≪≫ tensorLeftComp W x' y := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_id_prod_whiskerRight W e.hom y

/-- `U_W ⊗ −` on a whiskered-left isomorphism, through the tensorators (JumpStageIII's `tlWhisk_whiskerLeftIso`). -/
theorem su_tlWhisk_whiskerLeftIso {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (e : y ≅ y') :
    tlWhisk W (whiskerLeftIso x e) =
      (tensorLeftComp W x y).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ x) (tlWhisk W e) ≪≫ tensorLeftComp W x y' := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_id_prod_whiskerLeft W x e.hom

/-- `U_W ⊗ −` on the associator of `B`, through the tensorators (JumpStageIII's `tlWhisk_associator`). -/
theorem su_tlWhisk_associator {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    tlWhisk W (α_ f g h) =
      (tensorLeftComp W (f ≫ g) h).symm ≪≫ whiskerRightIso (tensorLeftComp W f g).symm (𝟙 W ⊗ₘ h) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ f) (tensorLeftComp W g h) ≪≫ tensorLeftComp W f (g ≫ h) := by
  ext; simp only [tlWhisk, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact BraidedMonoidalBicategory.map₂_id_prod_associator_hom W f g h

/-- `a_{(U_W, u ⊙ v, U_R)}` split at the middle letter: the tensorators, the two squares pasted, the tensorators
(`assocNat_split` at `(λ_, Iso.refl (u ≫ v), λ_)`). -/
theorem su_assocNat_mid_split {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {P Q' S : B} (u : P ⟶ Q') (v : Q' ⟶ S) (R : B) :
    assocNat (𝟙 W) (u ≫ v) (𝟙 R) =
      whiskerRightIso (trWhisk (tensorLeftComp W u v).symm R ≪≫ (tensorRightComp (𝟙 W ⊗ₘ u) (𝟙 W ⊗ₘ v) R).symm)
          (assoc W S R) ≪≫
        squarePaste (assocNat (𝟙 W) u (𝟙 R)) (assocNat (𝟙 W) v (𝟙 R)) ≪≫
        whiskerLeftIso (assoc W P R)
          (tensorLeftComp W (u ⊗ₘ 𝟙 R) (v ⊗ₘ 𝟙 R) ≪≫ tlWhisk W (tensorRightComp u v R)) := by
  rw [BraidedMonoidalBicategory.assocNat_split (λ_ (𝟙 W)).symm (Iso.refl (u ≫ v)) (λ_ (𝟙 R)).symm]
  congr 1
  · ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
      trWhisk, tensorLeftComp, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv]
    congr 1
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  · congr 1
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.symm_hom, Iso.refl_hom,
      tlWhisk, tensorLeftComp, tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
      Iso.refl_inv, Category.assoc]
    congr 2
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)

/-- `U_W ⊗ −` on the left unitor, through the tensorator and the unit constraint of `⊗` (Hex25Unit's
`tlWhisk_leftUnitor_tensorIdIso`, restated over `[MonoidalBicategory B]`). -/
theorem su_tlWhisk_leftUnitor_tensorIdIso {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] (W : B) {Y Z : B} (s : Y ⟶ Z) :
    tlWhisk W (λ_ s) =
      (tensorLeftComp W (𝟙 Y) s).symm ≪≫ whiskerRightIso (tensorIdIso W Y) (𝟙 W ⊗ₘ s) ≪≫ λ_ (𝟙 W ⊗ₘ s) := by
  have e' : tlWhisk W (λ_ s).symm =
      (λ_ (𝟙 W ⊗ₘ s)).symm ≪≫ whiskerRightIso (tensorIdIso W Y).symm (𝟙 W ⊗ₘ s) ≪≫ tensorLeftComp W (𝟙 Y) s := by
    ext
    have e := (Iso.comp_inv_eq _).mp (tensorLeftComp_inv_unit_left W s)
    simpa [tlWhisk, tensorIdIso, Category.assoc] using e
  rw [← Iso.symm_symm_eq (tlWhisk W (λ_ s)), ← tlWhisk_symm, e']
  ext
  simp

end SuWhiskDistrib

/-- The pseudonaturality cell of `a` is the mate of that of `a•`: `a_{(f,g,h)}⁻¹ : a ⊙ (f ⊗ (g ⊗ h)) ≅ ((f ⊗ g) ⊗ h) ⊙ a`
is "insert `a• ⊙ a` by the counit at the target, apply `(a•)_{(f,g,h)}`, remove `a ⊙ a•` by the unit at the source"
(`assocCounit_isModif`, the left triangle identity of `a ⊣ a•`, one interchange): FuseCore's `assocNat_inv_eq`, restated
over `[MonoidalBicategory B]` (FuseCore states it under `[BraidedMonoidalBicategory B]`). -/
theorem su_assocNat_inv_eq {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocNat f g h).inv =
      𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
        assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
        (assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ⊗≫ 𝟙 _ := by
  have E := (assocCounit_isModif f g h).eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at E
  have T : assoc X Y Z ◁ (assocCounit X Y Z).inv ⊗≫ (assocUnit X Y Z).inv ▷ assoc X Y Z =
      (ρ_ (assoc X Y Z)).hom ≫ (λ_ (assoc X Y Z)).inv := by
    have h := congrArg Iso.inv ((assocEquiv B).app (X, Y, Z)).left_triangle
    rw [leftZigzagIso_inv, Iso.trans_inv, Iso.symm_inv] at h
    exact h
  rw [← cancel_mono (assocNat f g h).hom, Iso.inv_hom_id]
  symm
  calc _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
          ((assocUnit X Y Z).inv ▷ (((f ⊗ₘ g) ⊗ₘ h) ≫ assoc X' Y' Z') ≫ 𝟙 _ ◁ (assocNat f g h).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv) ⊗≫
          assoc X Y Z ◁ ((assocInvNat f g h).hom ▷ assoc X' Y' Z') ⊗≫
          ((assoc X Y Z ≫ assocInv X Y Z) ◁ (assocNat f g h).hom ≫
            (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
          ((α_ _ _ _).inv ≫ (assocInvNat f g h).hom ▷ assoc X' Y' Z' ≫ (α_ _ _ _).hom ≫
            assocInv X Y Z ◁ (assocNat f g h).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ (f ⊗ₘ (g ⊗ₘ h))) ≫
          (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
          (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
        bicategory
    _ = 𝟙 _ ⊗≫ assoc X Y Z ◁ ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').inv ≫
          ((f ⊗ₘ (g ⊗ₘ h)) ◁ (assocCounit X' Y' Z').hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫
          (assocCounit X Y Z).inv ▷ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫
          (assocUnit X Y Z).inv ▷ (assoc X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h))) ⊗≫ 𝟙 _ := by
        rw [← E]
    _ = 𝟙 _ ⊗≫ (assoc X Y Z ◁ (assocCounit X Y Z).inv ⊗≫ (assocUnit X Y Z).inv ▷ assoc X Y Z) ▷
          (f ⊗ₘ (g ⊗ₘ h)) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc, whiskerLeft_inv_hom_assoc]
        bicategory
    _ = 𝟙 _ := by
        rw [T]
        bicategory

section SuCore

variable (z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (W Y T : B)

set_option hygiene false in
local notation "Z" => (z₁ ⊗ z₂)
set_option hygiene false in
local notation "sL" => (runitInv W ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "sP" => (assoc W (unitObj B) (Y ⊗ T) ≫ (𝟙 W ⊗ₘ assocInv (unitObj B) Y T))
set_option hygiene false in
local notation "sS" => (𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "sA" => (𝟙 W ⊗ₘ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "sS'" => ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "sP'" => (assoc W (z₁ ⊗ z₂) (Y ⊗ T) ≫ (𝟙 W ⊗ₘ assocInv (z₁ ⊗ z₂) Y T))
set_option hygiene false in
local notation "tL" => ((runitInv W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tP" => (assoc W (unitObj B) Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tS" => ((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tA" => ((𝟙 W ⊗ₘ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tS'" => (((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tP'" => (assoc W (z₁ ⊗ z₂) Y ⊗ₘ 𝟙 T)

/-- The square of the three letters `L•_Y`, `S ⊗ U_Y`, `a_{z₁,z₂,Y}` of `ins_Y` under `W`, stacking `T` (the strand side
of `srcRegroupR`'s square at the bundle). -/
abbrev su_sqP := compNat (sqMid W T (lunitInv Y)) (compNat (sqMid W T (S ⊗ₘ 𝟙 Y)) (sqMid W T (assoc z₁ z₂ Y)))

/-- The square of the box `Q = R•_W ⊙ (U_W ⊗ S)` (`sqLeft`), the pentagon square of `a_{W,Z,Y}` and the square of
`U_W ⊗ a_{z₁,z₂,Y}` (the box side of `srcRegroupR`'s square at the bundle). -/
abbrev su_sqG :=
  compNat (sqLeft Y T (runitInv W ≫ (𝟙 W ⊗ₘ S))) (compNat (pentSq' W (z₁ ⊗ z₂) Y T) (sqMid W T (assoc z₁ z₂ Y)))

/-- The strand-side move of the core: the two unit letters (`stageII_unit`), the `S`-letter (`stageII_sletter`), the
tensorator of `Q`, with the associators of `B` between. -/
def su_moveTu :
    (𝟙 W ⊗ₘ (lunitInv Y ⊗ₘ 𝟙 T)) ≫ (sS ≫ sA) ⟶
      ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 (Y ⊗ T)) ≫ (sP' ≫ sA) :=
  (tlComp₁₂ W (lunitInvTensor Y T) ≪≫
      whiskerRightIso (middleTwoUnitorRev' W (Y ⊗ T)) (𝟙 W ⊗ₘ assocInv (unitObj B) Y T) ≪≫ α_ _ _ _).hom ▷ (sS ≫ sA) ≫
    (α_ sL sP (sS ≫ sA)).hom ≫ sL ◁ (α_ sP sS sA).inv ≫
    sL ◁ ((α_ _ _ _ ≪≫ whiskerLeftIso (assoc W (unitObj B) (Y ⊗ T))
        (tlComp₂₂ W ((assocInvNat S (𝟙 Y) (𝟙 T)).symm ≪≫
          whiskerRightIso (tensorIdRight S Y T) (assocInv (z₁ ⊗ z₂) Y T))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (assocNat (𝟙 W) S (𝟙 (Y ⊗ T))).symm (𝟙 W ⊗ₘ assocInv (z₁ ⊗ z₂) Y T) ≪≫
      α_ _ _ _).hom ▷ sA) ≫
    sL ◁ (α_ sS' sP' sA).hom ≫ (α_ sL sS' (sP' ≫ sA)).inv ≫
    (tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) (Y ⊗ T)).symm.inv ▷ (sP' ≫ sA)

/-- The box-side move of the core: `μ•'_{W,Y} ⊗ U_T`, `a_{(U_W,S,U_Y)}⁻¹ ⊗ U_T`, the tensorator of `Q` whiskered by `U_T`,
with the associators of `B` between. -/
def su_moveUt :
    ((𝟙 W ⊗ₘ lunitInv Y) ⊗ₘ 𝟙 T) ≫ (tS ≫ tA) ⟶
      (((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (tP' ≫ tA) :=
  (trComp₁₂ (middleTwoUnitorRev' W Y) T).hom ▷ (tS ≫ tA) ≫
    (α_ tL tP (tS ≫ tA)).hom ≫ tL ◁ (α_ tP tS tA).inv ≫
    tL ◁ ((trComp₂₂ (assocNat (𝟙 W) S (𝟙 Y)).symm T).hom ▷ tA) ≫
    tL ◁ (α_ tS' tP' tA).hom ≫ (α_ tL tS' (tP' ≫ tA)).inv ≫
    (trWhisk (tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) Y).symm T ≪≫
      (tensorRightComp (runitInv W ⊗ₘ 𝟙 Y) ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 Y) T).symm).inv ▷ (tP' ≫ tA)

/-- **The core of `srcUnder_core` in square form**: along the connector `a_{W,Y,T}`, the strand-side move and the box-side
move are a modification from the square of the letters of `ins_Y` to the square of the box `Q`, the pentagon square and
`U_W ⊗ a_{z₁,z₂,Y}`: `stageII_unit W Y T` (U2, the two unit letters) pasted with `stageII_sletter W Y T S` (the pentagon
modification at `(U_W, S, U_Y, U_T)`) and the composite law of `sqLeft` at `Q` (`su_sqLeft_comp`). -/
theorem su_core_isModif :
    IsModif (su_sqP z₁ z₂ S W Y T) (su_sqG z₁ z₂ S W Y T) (su_moveTu z₁ z₂ S W Y T) (su_moveUt z₁ z₂ S W Y T) :=
  ((stageII_unit W Y T).whiskerRight (compNat (sqMid W T (S ⊗ₘ 𝟙 Y)) (sqMid W T (assoc z₁ z₂ Y)))).comp
    ((IsModif.associator (sqLeft Y T (runitInv W)) (pentSq' W (unitObj B) Y T)
        (compNat (sqMid W T (S ⊗ₘ 𝟙 Y)) (sqMid W T (assoc z₁ z₂ Y)))).comp
    (((IsModif.associator_inv (pentSq' W (unitObj B) Y T) (sqMid W T (S ⊗ₘ 𝟙 Y))
        (sqMid W T (assoc z₁ z₂ Y))).whiskerLeft (sqLeft Y T (runitInv W))).comp
    ((((stageII_sletter W Y T S).whiskerRight (sqMid W T (assoc z₁ z₂ Y))).whiskerLeft
        (sqLeft Y T (runitInv W))).comp
    (((IsModif.associator (sqLeft Y T (𝟙 W ⊗ₘ S)) (pentSq' W (z₁ ⊗ z₂) Y T)
        (sqMid W T (assoc z₁ z₂ Y))).whiskerLeft (sqLeft Y T (runitInv W))).comp
    ((IsModif.associator_inv (sqLeft Y T (runitInv W)) (sqLeft Y T (𝟙 W ⊗ₘ S))
        (compNat (pentSq' W (z₁ ⊗ z₂) Y T) (sqMid W T (assoc z₁ z₂ Y)))).comp
    ((su_sqLeft_comp Y T (runitInv W) (𝟙 W ⊗ₘ S)).symm.whiskerRight
        (compNat (pentSq' W (z₁ ⊗ z₂) Y T) (sqMid W T (assoc z₁ z₂ Y)))))))))

end SuCore


section SuAssembly

variable (z₁ z₂ : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (W Y T : B)

set_option hygiene false in
local notation "Qb" => (runitInv W ≫ (𝟙 W ⊗ₘ S))
set_option hygiene false in
local notation "insY" => (lunitInv Y ≫ (S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y)
set_option hygiene false in
local notation "insYT" => (lunitInv (Y ⊗ T) ≫ (S ⊗ₘ 𝟙 (Y ⊗ T)) ≫ assoc z₁ z₂ (Y ⊗ T))
set_option hygiene false in
local notation "chi" => (assoc z₁ (z₂ ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))
set_option hygiene false in
local notation "Cchi" => (𝟙 W ⊗ₘ (assoc z₁ (z₂ ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))
set_option hygiene false in
local notation "PsiM" => (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ (assoc z₁ (z₂ ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))))
set_option hygiene false in
local notation "tLCab" => (tensorLeftComp W (assoc z₁ (z₂ ⊗ Y) T) (𝟙 z₁ ⊗ₘ assoc z₂ Y T))
set_option hygiene false in
local notation "Psi" => (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T ≫ (𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))
set_option hygiene false in
local notation "aY" => (assoc W Y T)
set_option hygiene false in
local notation "aYi" => (assocInv W Y T)
set_option hygiene false in
local notation "aYp" => (assoc W (z₁ ⊗ (z₂ ⊗ Y)) T)
set_option hygiene false in
local notation "Lt" => ((𝟙 W ⊗ₘ lunitInv Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "St" => ((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "At" => ((𝟙 W ⊗ₘ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "X2t" => (((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ Y)) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "Rt" => ((runitInv W ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "Pt" => (assoc W (unitObj B) Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "Spt" => (((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "Ppt" => (assoc W (z₁ ⊗ z₂) Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "Qt" => (((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "PhiYt" => (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "tLC3T" => (trWhisk (tensorLeftComp₃ W (lunitInv Y) (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y)) T)
set_option hygiene false in
local notation "muT" => (trWhisk (middleTwoUnitorRev' W Y) T)
set_option hygiene false in
local notation "nT" => (trWhisk (assocNat (𝟙 W) S (𝟙 Y)) T)
set_option hygiene false in
local notation "qT" => (trWhisk (tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) Y) T)
set_option hygiene false in
local notation "tRC1" => (tensorRightComp (𝟙 W ⊗ₘ lunitInv Y) ((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ Y)) T)
set_option hygiene false in
local notation "tRC2" => (tensorRightComp (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T)
set_option hygiene false in
local notation "tRCmu" => (tensorRightComp (runitInv W ⊗ₘ 𝟙 Y) (assoc W (unitObj B) Y) T)
set_option hygiene false in
local notation "tRCa" => (tensorRightComp (assoc W (unitObj B) Y) (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) T)
set_option hygiene false in
local notation "tRCb" => (tensorRightComp ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 Y) (assoc W (z₁ ⊗ z₂) Y) T)
set_option hygiene false in
local notation "tRCQ" => (tensorRightComp (runitInv W ⊗ₘ 𝟙 Y) ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 Y) T)
set_option hygiene false in
local notation "tRC3" => (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T)
set_option hygiene false in
local notation "L1" => (𝟙 W ⊗ₘ (lunitInv Y ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "S1" => (𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "A1" => (𝟙 W ⊗ₘ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T))
set_option hygiene false in
local notation "LYT" => (𝟙 W ⊗ₘ lunitInv (Y ⊗ T))
set_option hygiene false in
local notation "SYT" => (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 (Y ⊗ T)))
set_option hygiene false in
local notation "AYT" => (𝟙 W ⊗ₘ assoc z₁ z₂ (Y ⊗ T))
set_option hygiene false in
local notation "aIi" => (𝟙 W ⊗ₘ assocInv (unitObj B) Y T)
set_option hygiene false in
local notation "aZi" => (𝟙 W ⊗ₘ assocInv (z₁ ⊗ z₂) Y T)
set_option hygiene false in
local notation "R1" => (runitInv W ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "aWI" => (assoc W (unitObj B) (Y ⊗ T))
set_option hygiene false in
local notation "Sp1" => ((𝟙 W ⊗ₘ S) ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "aWZ" => (assoc W (z₁ ⊗ z₂) (Y ⊗ T))
set_option hygiene false in
local notation "Q1" => ((runitInv W ≫ (𝟙 W ⊗ₘ S)) ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "moveZ" => (whiskerLeftIso (assocInv (z₁ ⊗ z₂) Y T) (pentagonator z₁ z₂ Y T) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (assocCounit (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T)) ≪≫ λ_ _)
set_option hygiene false in
local notation "tailM" => (whiskerLeftIso (𝟙 W ⊗ₘ assocInv (z₁ ⊗ z₂) Y T)
    (tensorLeftComp W (assoc z₁ z₂ Y ⊗ₘ 𝟙 T) (assoc z₁ (z₂ ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))) ≪≫
  tensorLeftComp W (assocInv (z₁ ⊗ z₂) Y T) _ ≪≫ tlWhisk W moveZ)
set_option hygiene false in
local notation "tailMh" => ((𝟙 W ⊗ₘ assocInv (z₁ ⊗ z₂) Y T) ◁
    (tensorLeftComp W (assoc z₁ z₂ Y ⊗ₘ 𝟙 T) (assoc z₁ (z₂ ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))).hom ≫
  (tensorLeftComp W (assocInv (z₁ ⊗ z₂) Y T) ((assoc z₁ z₂ Y ⊗ₘ 𝟙 T) ≫ assoc z₁ (z₂ ⊗ Y) T ≫ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))).hom ≫
  (tlWhisk W moveZ).hom)
set_option hygiene false in
local notation "mvL" => (tlComp₁₂ W (lunitInvTensor Y T))
set_option hygiene false in
local notation "mvS" => (tlComp₂₂ W ((assocInvNat S (𝟙 Y) (𝟙 T)).symm ≪≫
  whiskerRightIso (tensorIdRight S Y T) (assocInv (z₁ ⊗ z₂) Y T)))
set_option hygiene false in
local notation "muYT" => (middleTwoUnitorRev' W (Y ⊗ T))
set_option hygiene false in
local notation "nWYT" => (assocNat (𝟙 W) S (𝟙 (Y ⊗ T)))
set_option hygiene false in
local notation "tRCQYT" => (tensorRightComp (runitInv W) (𝟙 W ⊗ₘ S) (Y ⊗ T))
set_option hygiene false in
local notation "tLC3YT" => (tensorLeftComp₃ W (lunitInv (Y ⊗ T)) (S ⊗ₘ 𝟙 (Y ⊗ T)) (assoc z₁ z₂ (Y ⊗ T)))
set_option hygiene false in
local notation "x1" => (lunitInv Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "x2" => ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "x3" => (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "aIl" => (assocInv (unitObj B) Y T)
set_option hygiene false in
local notation "aZl" => (assocInv (z₁ ⊗ z₂) Y T)
set_option hygiene false in
local notation "SYl" => (S ⊗ₘ 𝟙 (Y ⊗ T))
set_option hygiene false in
local notation "aYTl" => (assoc z₁ z₂ (Y ⊗ T))
set_option hygiene false in
local notation "rest1" => (x2 ≫ (x3 ≫ chi))
set_option hygiene false in
local notation "rest2" => (x3 ≫ chi)
set_option hygiene false in
local notation "X123" => (x1 ≫ x2 ≫ x3)
set_option hygiene false in
local notation "U4" => (𝟙 W ⊗ₘ (S ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)))
set_option hygiene false in
local notation "Phi1" => ((tensorLeftComp W aIl x2).hom ≫ (tlWhisk W (assocInvNat S (𝟙 Y) (𝟙 T))).inv ≫
  (tensorLeftComp W (S ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) aZl).inv)
set_option hygiene false in
local notation "tIh" => ((tlWhisk W (tensorIdRight S Y T)).hom)
set_option hygiene false in
local notation "Theta" => (S1 ◁ (tensorLeftComp W x3 chi).hom ≫ (tensorLeftComp W x2 rest2).hom)
set_option hygiene false in
local notation "Psi1" => ((tlWhisk W (lunitInvTensor Y T)).hom ≫ (tensorLeftComp W (lunitInv (Y ⊗ T)) aIl).inv)
set_option hygiene false in
local notation "b1" => (assoc (W ⊗ (z₁ ⊗ z₂)) Y T)
set_option hygiene false in
local notation "b1i" => (assocInv (W ⊗ (z₁ ⊗ z₂)) Y T)
set_option hygiene false in
local notation "a2" => (assoc W ((z₁ ⊗ z₂) ⊗ Y) T)
set_option hygiene false in
local notation "a3" => (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T)
set_option hygiene false in
local notation "epsA" => (whiskerLeftEquivCounit W (assocUnit (z₁ ⊗ z₂) Y T).symm)
set_option hygiene false in
local notation "tailMinv" => ((tlWhisk W moveZ).inv ≫ (tensorLeftComp W aZl rest2).inv ≫ aZi ◁ (tensorLeftComp W x3 chi).inv)
set_option hygiene false in
local notation "BLK" => ((tensorLeftComp W (assoc (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T))).hom ≫
  (tlWhisk W (pentagonator z₁ z₂ Y T)).inv ≫ (tensorLeftComp W x3 chi).inv)
set_option hygiene false in
local notation "restT" => ((𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T)))
set_option hygiene false in
local notation "blk2" => (Qt ◁ (Ppt ◁ (assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv) ≫
  Qt ◁ (α_ Ppt ((𝟙 W ⊗ₘ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T) aYp).inv ≫
  Qt ◁ ((tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom ▷ aYp))
set_option hygiene false in
local notation "R2" => ((α_ aIl x2 (x3 ≫ chi)).symm ≪≫
  whiskerRightIso (assocInvNat S (𝟙 Y) (𝟙 T)).symm (x3 ≫ chi) ≪≫ α_ _ _ _ ≪≫
  whiskerRightIso (tensorIdRight S Y T) (aZl ≫ (x3 ≫ chi)) ≪≫ whiskerLeftIso SYl moveZ)

/-- Appending the idle tail `U_W ⊗ χ` (the two associators of `χ` merged under `W`) to a square along `a_{W,Y,T}`: the
connector `a_{W,z₁⊗(z₂⊗Y),T}` becomes `Ψ'`, the merged form of `Ψ`. -/
def su_ext {s : W ⊗ (Y ⊗ T) ⟶ W ⊗ ((z₁ ⊗ (z₂ ⊗ Y)) ⊗ T)} {t : (W ⊗ Y) ⊗ T ⟶ (W ⊗ (z₁ ⊗ (z₂ ⊗ Y))) ⊗ T}
    (m : aY ≫ s ≅ t ≫ aYp) : aY ≫ (s ≫ Cchi) ≅ t ≫ PsiM :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso m Cchi ≪≫ α_ _ _ _

/-- A modification between squares stays one after the idle tail is appended (the strand move whiskered by the tail). -/
theorem su_ext_isModif {s s' : W ⊗ (Y ⊗ T) ⟶ W ⊗ ((z₁ ⊗ (z₂ ⊗ Y)) ⊗ T)}
    {t t' : (W ⊗ Y) ⊗ T ⟶ (W ⊗ (z₁ ⊗ (z₂ ⊗ Y))) ⊗ T} {m : aY ≫ s ≅ t ≫ aYp} {m' : aY ≫ s' ≅ t' ≫ aYp}
    {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif m m' θ θ') :
    IsModif (su_ext z₁ z₂ W Y T m) (su_ext z₁ z₂ W Y T m') (θ ▷ Cchi) θ' := by
  unfold IsModif at *
  simp only [su_ext, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight, Category.assoc,
    associator_naturality_left]

/-- The square of a book `s ≅ a• ⊙ (t ⊙ Ψ)` along `a_{W,Y,T}` (JumpStageIII's `sqOf`, with the connector `Ψ`). -/
def su_sqOf {s : W ⊗ (Y ⊗ T) ⟶ W ⊗ (z₁ ⊗ (z₂ ⊗ (Y ⊗ T)))} {t : (W ⊗ Y) ⊗ T ⟶ (W ⊗ (z₁ ⊗ (z₂ ⊗ Y))) ⊗ T}
    (e : s ≅ aYi ≫ (t ≫ Psi)) : aY ≫ s ≅ t ≫ Psi :=
  whiskerLeftIso aY e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (assocUnit W Y T).symm _ ≪≫ λ_ _

/-- `su_bookOfE` inverts `su_sqOf` (the right triangle identity of `a_{W,Y,T} ⊣ a•`). -/
theorem su_bookOfE_sqOf {s : W ⊗ (Y ⊗ T) ⟶ W ⊗ (z₁ ⊗ (z₂ ⊗ (Y ⊗ T)))}
    {t : (W ⊗ Y) ⊗ T ⟶ (W ⊗ (z₁ ⊗ (z₂ ⊗ Y))) ⊗ T} (e : s ≅ aYi ≫ (t ≫ Psi)) :
    su_bookOfE (assocCounit W Y T) (su_sqOf z₁ z₂ W Y T e) = e := by
  ext
  simp only [su_bookOfE, su_sqOf, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  conv_rhs => rw [← Category.comp_id e.hom]
  congr 1
  have tri := BraidedMonoidalBicategory.assoc_right_triangle' W Y T
  calc _ = (λ_ _).inv ≫ (α_ _ _ _).inv ≫ ((assocCounit W Y T).inv ▷ assocInv W Y T ≫ (α_ _ _ _).hom ≫
        assocInv W Y T ◁ (assocUnit W Y T).inv) ▷ (t ≫ Psi) ≫ (ρ_ _).hom ▷ _ := by bicategory
    _ = 𝟙 _ := by rw [tri]; bicategory

/-- The square of a book along `a_{W,Y,T}` with the tail of its connector merged under `W` (`Ψ'`). -/
def su_sqOfM {s : W ⊗ (Y ⊗ T) ⟶ W ⊗ (z₁ ⊗ (z₂ ⊗ (Y ⊗ T)))} {t : (W ⊗ Y) ⊗ T ⟶ (W ⊗ (z₁ ⊗ (z₂ ⊗ Y))) ⊗ T}
    (e : s ≅ aYi ≫ (t ≫ Psi)) : aY ≫ s ≅ t ≫ PsiM :=
  su_sqOf z₁ z₂ W Y T e ≪≫ whiskerLeftIso t (whiskerLeftIso aYp tLCab)

/-- The book of `su_sqOfM e` is `e` followed by the merging of the tail. -/
theorem su_bookOfE_sqOfM {s : W ⊗ (Y ⊗ T) ⟶ W ⊗ (z₁ ⊗ (z₂ ⊗ (Y ⊗ T)))}
    {t : (W ⊗ Y) ⊗ T ⟶ (W ⊗ (z₁ ⊗ (z₂ ⊗ Y))) ⊗ T} (e : s ≅ aYi ≫ (t ≫ Psi)) :
    su_bookOfE (assocCounit W Y T) (su_sqOfM z₁ z₂ W Y T e) =
      e ≪≫ whiskerLeftIso aYi (whiskerLeftIso t (whiskerLeftIso aYp tLCab)) := by
  have h := su_bookOfE_sqOf z₁ z₂ W Y T e
  ext
  have h' := congrArg Iso.hom h
  simp only [su_bookOfE, su_sqOfM, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp] at h' ⊢
  rw [← h']
  simp only [Category.assoc]

/-- The strand-side tensorators: the three letters of `ins_Y ⊗ U_T` under `W` and the tail `U_W ⊗ χ` merged under `W`
(`tensorLeftComp₃`, `tensorLeftComp`). -/
def su_tensP :
    ((𝟙 W ⊗ₘ (lunitInv Y ⊗ₘ 𝟙 T)) ≫ ((𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (𝟙 W ⊗ₘ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)))) ≫ Cchi ≅
      𝟙 W ⊗ₘ (((lunitInv Y ⊗ₘ 𝟙 T) ≫ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)) ≫ chi) :=
  whiskerRightIso (tensorLeftComp₃ W (lunitInv Y ⊗ₘ 𝟙 T) ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)) Cchi ≪≫
    tensorLeftComp W _ chi

/-- The strand-side tensorators and regroup: `su_tensP`, the letters merged (`tensorRightComp₃`), and `srcRegroup S Y T`
read backwards: `U_W ⊗ ins_{Y⊗T}`. -/
def su_MP :
    ((𝟙 W ⊗ₘ (lunitInv Y ⊗ₘ 𝟙 T)) ≫ ((𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (𝟙 W ⊗ₘ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)))) ≫ Cchi ≅
      𝟙 W ⊗ₘ insYT :=
  su_tensP z₁ z₂ S W Y T ≪≫
    tlWhisk W (whiskerRightIso (tensorRightComp₃ (lunitInv Y) (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T) chi ≪≫
      (srcRegroup S Y T).symm)

/-- The box-side tensorators of the letters of `ins_Y`: `tensorRightComp₃` and `U_W ⊗ −` merged (`tensorLeftComp₃`). -/
def su_NP :
    ((𝟙 W ⊗ₘ lunitInv Y) ⊗ₘ 𝟙 T) ≫ (((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) ⊗ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)) ≅
      (𝟙 W ⊗ₘ insY) ⊗ₘ 𝟙 T :=
  tensorRightComp₃ (𝟙 W ⊗ₘ lunitInv Y) (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T ≪≫
    trWhisk (tensorLeftComp₃ W (lunitInv Y) (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y)) T

/-- The strand-side tail move of the box side: under `(Q ⊗ U_{Y⊗T}) ⊙ a_{W,Z,Y⊗T}`, the letters `U_W ⊗ a•_{Z,Y,T}`,
`U_W ⊗ (a_{z₁,z₂,Y} ⊗ U_T)` and the tail merged under `W`, then `U_W ⊗ (a• ⊙ π_{z₁,z₂,Y,T} ⊙ counit)`: `U_W ⊗ a_{z₁,z₂,Y⊗T}`
(the last two letters of `srcRegroup S Y T`). -/
def su_MG :
    ((Qb ⊗ₘ 𝟙 (Y ⊗ T)) ≫ ((assoc W (z₁ ⊗ z₂) (Y ⊗ T) ≫ (𝟙 W ⊗ₘ assocInv (z₁ ⊗ z₂) Y T)) ≫
        (𝟙 W ⊗ₘ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)))) ≫ Cchi ≅
      (Qb ⊗ₘ 𝟙 (Y ⊗ T)) ≫ srcNest W z₁ z₂ (Y ⊗ T) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (Qb ⊗ₘ 𝟙 (Y ⊗ T)) (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc W (z₁ ⊗ z₂) (Y ⊗ T)) tailM)

/-- The box-side tensorator of the nest `Φ_Y ⊗ U_T` (`tensorRightComp`). -/
def su_NG :
    (((Qb ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ ((assoc W (z₁ ⊗ z₂) Y ⊗ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T))) ≅
      ((Qb ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T) :=
  whiskerLeftIso _ (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T)

/-- The box side of the frozen statement without its last factor: the nest coherence `ν` and the lowering of `Q`. -/
def su_RHS' :
    aYi ≫ ((((Qb ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T) ≫ (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T)) ≫ Psi) ≅
      (Qb ⊗ₘ 𝟙 (Y ⊗ T)) ≫ srcNest W z₁ z₂ (Y ⊗ T) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (aYi ≫ ((Qb ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) (nestAssoc W z₁ z₂ Y T) ≪⊗≫
    whiskerRightIso (slotBoxLower' (y₂ := Y) Qb T) (srcNest W z₁ z₂ (Y ⊗ T)) ≪⊗≫ Iso.refl _

/-- The regroup of the three letters of `ins_Y ⊗ U_T` under `W` with the tail, letter by letter in the order of
`srcRegroup S Y T` (`U_W ⊗ λ•_{Y,T}`, `U_W ⊗ (a•_{(S,U,U)}⁻¹ ⊙ tensorIdRight)`, the tail move): the split form of
`U_W ⊗ srcRegroup⁻¹`. -/
def su_SR :
    ((𝟙 W ⊗ₘ (lunitInv Y ⊗ₘ 𝟙 T)) ≫ ((𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 T)) ≫ (𝟙 W ⊗ₘ (assoc z₁ z₂ Y ⊗ₘ 𝟙 T)))) ≫ Cchi ⟶
      LYT ≫ (SYT ≫ AYT) :=
  𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫ LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫ LYT ◁ (SYT ◁ (tailM).hom) ⊗≫ 𝟙 _

/-- **The interleaving**: the strand-side move of the pasting with the tail move is the letter-wise regroup followed by
the four factors of `srcRegroupR S W (Y ⊗ T)`: the move `μ•'` of the first letter passes the regroup of the second, the
moves `a_{(U_W,S,U_{Y⊗T})}⁻¹`, `tensorRightComp` of the first two letters pass the regroup of the tail (two interchanges). -/
theorem su_interleave :
    (su_moveTu z₁ z₂ S W Y T ▷ Cchi) ≫ (su_MG z₁ z₂ S W Y T).hom =
      su_SR z₁ z₂ S W Y T ≫ (tLC3YT).hom ≫ (srcRegroupR S W (Y ⊗ T)).hom := by
  simp only [su_SR, su_moveTu, su_MG, srcRegroupR, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight,
    id_whiskerRight, Iso.hom_inv_id_assoc, whisker_assoc]
  calc _ = 𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫
          ((muYT).hom ▷ ((aIi ≫ S1) ≫ (A1 ≫ Cchi)) ≫ (R1 ≫ aWI) ◁ ((mvS).hom ▷ (A1 ≫ Cchi))) ⊗≫
          R1 ◁ ((nWYT).inv ▷ (aZi ≫ (A1 ≫ Cchi))) ⊗≫
          ((tRCQYT).hom ▷ (aWZ ≫ (aZi ≫ (A1 ≫ Cchi))) ≫ Q1 ◁ (aWZ ◁ tailMh)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫
          ((muYT).hom ▷ ((aIi ≫ S1) ≫ (A1 ≫ Cchi)) ≫ (R1 ≫ aWI) ◁ ((mvS).hom ▷ (A1 ≫ Cchi))) ⊗≫
          R1 ◁ ((nWYT).inv ▷ (aZi ≫ (A1 ≫ Cchi))) ⊗≫
          ((R1 ≫ Sp1) ◁ (aWZ ◁ tailMh) ≫ (tRCQYT).hom ▷ (aWZ ≫ AYT)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (tRCQYT).hom (aWZ ◁ tailMh)]
    _ = 𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫
          ((muYT).hom ▷ ((aIi ≫ S1) ≫ (A1 ≫ Cchi)) ≫ (R1 ≫ aWI) ◁ ((mvS).hom ▷ (A1 ≫ Cchi))) ⊗≫
          R1 ◁ ((nWYT).inv ▷ (aZi ≫ (A1 ≫ Cchi)) ≫ (Sp1 ≫ aWZ) ◁ tailMh) ⊗≫
          (tRCQYT).hom ▷ (aWZ ≫ AYT) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫
          (LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ≫ (muYT).hom ▷ ((SYT ≫ aZi) ≫ (A1 ≫ Cchi))) ⊗≫
          R1 ◁ ((aWI ≫ SYT) ◁ tailMh ≫ (nWYT).inv ▷ AYT) ⊗≫
          (tRCQYT).hom ▷ (aWZ ≫ AYT) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (nWYT).inv tailMh, whisker_exchange (muYT).hom ((mvS).hom ▷ (A1 ≫ Cchi))]
    _ = 𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫ LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫
          ((muYT).hom ▷ (SYT ≫ (aZi ≫ (A1 ≫ Cchi))) ≫ (R1 ≫ aWI) ◁ (SYT ◁ tailMh)) ⊗≫
          R1 ◁ ((nWYT).inv ▷ AYT) ⊗≫ (tRCQYT).hom ▷ (aWZ ≫ AYT) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (mvL).hom ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫ LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫
          (LYT ◁ (SYT ◁ tailMh) ≫ (muYT).hom ▷ (SYT ≫ AYT)) ⊗≫
          R1 ◁ ((nWYT).inv ▷ AYT) ⊗≫ (tRCQYT).hom ▷ (aWZ ≫ AYT) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (muYT).hom (SYT ◁ tailMh)]
    _ = _ := by bicategory

/-- `srcRegroup S Y T` read backwards, with the letters after `L•_{Y⊗T}` gathered: the tensorator of `ins_Y ⊗ U_T`,
`λ•_{Y,T}` on the first letter, and under `L•_{Y⊗T}` the regroup `R2` of the rest (`a•_{(S,U,U)}⁻¹`, `tensorIdRight`,
`π_{z₁,z₂,Y,T}` with the counit). -/
theorem su_body_eq :
    (srcRegroup S Y T).symm =
      whiskerRightIso (tensorRightComp₃ (lunitInv Y) (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T).symm chi ≪⊗≫
        whiskerRightIso (lunitInvTensor Y T) (x2 ≫ (x3 ≫ chi)) ≪⊗≫ whiskerLeftIso (lunitInv (Y ⊗ T)) R2 ≪⊗≫
        Iso.refl _ := by
  rw [srcRegroup, Iso.symm_symm_eq]
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, id_whiskerRight]

/-- **The split regroup of the letters after `L•_{Y⊗T}`**: `U_W ⊗ R2` is the tensorators splitting the four letters, the move
of the second letter, the tail move under `U_W ⊗ (S ⊗ U_{Y⊗T})`, and the tensorator merging the last two letters. -/
theorem su_split_inner :
    (tlWhisk W R2).hom =
      𝟙 _ ⊗≫ (tensorLeftComp W aIl (x2 ≫ (x3 ≫ chi))).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 (x3 ≫ chi)).inv ⊗≫
        aIi ◁ (S1 ◁ (tensorLeftComp W x3 chi).inv) ⊗≫
        (mvS).hom ▷ (A1 ≫ Cchi) ⊗≫ SYT ◁ tailMh ⊗≫ (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
  generalize hM : (whiskerLeftIso (assocInv (z₁ ⊗ z₂) Y T) (pentagonator z₁ z₂ Y T) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocCounit (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T)) ≪≫ λ_ _) = M
  simp only [tlWhisk_trans, tlWhisk_symm, su_tlWhisk_whiskerRightIso, su_tlWhisk_whiskerLeftIso, su_tlWhisk_associator,
    tlComp₂₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  simp only [Iso.hom_inv_id_assoc,
    Category.comp_id,
    hom_inv_whiskerRight]
  -- the merging of the tail passes the move of the second letter (two interchanges)
  calc _ = 𝟙 _ ⊗≫ (tensorLeftComp W aIl rest1).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 rest2).inv ⊗≫
          Phi1 ▷ (𝟙 W ⊗ₘ rest2) ⊗≫
          (U4 ◁ (tensorLeftComp W aZl rest2).hom ≫ tIh ▷ (𝟙 W ⊗ₘ (aZl ≫ rest2))) ⊗≫
          SYT ◁ (tlWhisk W M).hom ⊗≫ (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W aIl rest1).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 rest2).inv ⊗≫
          Phi1 ▷ (𝟙 W ⊗ₘ rest2) ⊗≫
          (tIh ▷ (aZi ≫ (𝟙 W ⊗ₘ rest2)) ≫ SYT ◁ (tensorLeftComp W aZl rest2).hom) ⊗≫
          SYT ◁ (tlWhisk W M).hom ⊗≫ (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange tIh (tensorLeftComp W aZl rest2).hom]
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W aIl rest1).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 rest2).inv ⊗≫
          ((Phi1 ≫ tIh ▷ aZi) ▷ (𝟙 W ⊗ₘ rest2) ≫ 𝟙 ((SYT ≫ aZi) ≫ (𝟙 W ⊗ₘ rest2))) ⊗≫
          SYT ◁ (tensorLeftComp W aZl rest2).hom ⊗≫ SYT ◁ (tlWhisk W M).hom ⊗≫
          (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W aIl rest1).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 rest2).inv ⊗≫
          ((Phi1 ≫ tIh ▷ aZi) ▷ (𝟙 W ⊗ₘ rest2) ≫
            ((SYT ≫ aZi) ◁ (tensorLeftComp W x3 chi).inv ≫ (SYT ≫ aZi) ◁ (tensorLeftComp W x3 chi).hom)) ⊗≫
          SYT ◁ (tensorLeftComp W aZl rest2).hom ⊗≫ SYT ◁ (tlWhisk W M).hom ⊗≫
          (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_inv_hom]
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W aIl rest1).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 rest2).inv ⊗≫
          ((Phi1 ≫ tIh ▷ aZi) ▷ (𝟙 W ⊗ₘ rest2) ≫ (SYT ≫ aZi) ◁ (tensorLeftComp W x3 chi).inv) ⊗≫
          SYT ◁ (aZi ◁ (tensorLeftComp W x3 chi).hom) ⊗≫
          SYT ◁ (tensorLeftComp W aZl rest2).hom ⊗≫ SYT ◁ (tlWhisk W M).hom ⊗≫
          (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W aIl rest1).inv ⊗≫ aIi ◁ (tensorLeftComp W x2 rest2).inv ⊗≫
          ((aIi ≫ S1) ◁ (tensorLeftComp W x3 chi).inv ≫ (Phi1 ≫ tIh ▷ aZi) ▷ (A1 ≫ Cchi)) ⊗≫
          SYT ◁ (aZi ◁ (tensorLeftComp W x3 chi).hom) ⊗≫
          SYT ◁ (tensorLeftComp W aZl rest2).hom ⊗≫ SYT ◁ (tlWhisk W M).hom ⊗≫
          (tensorLeftComp W SYl aYTl).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (Phi1 ≫ tIh ▷ aZi) (tensorLeftComp W x3 chi).inv]
    _ = _ := by bicategory

/-- **The split regroup**: `U_W ⊗ −` on `tensorRightComp₃ ⊙ srcRegroup⁻¹` is the tensorators, the letter-wise regroup and
the tensorator of the three letters of `ins_{Y⊗T}` (the pseudofunctor laws of `⊗`). -/
theorem su_split_regroup :
    (tlWhisk W (whiskerRightIso (tensorRightComp₃ (lunitInv Y) (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T) chi ≪≫
        (srcRegroup S Y T).symm)).hom =
      (su_tensP z₁ z₂ S W Y T).inv ≫ su_SR z₁ z₂ S W Y T ≫ (tLC3YT).hom := by
  rw [tlWhisk_trans, su_body_eq]
  have hin := su_split_inner z₁ z₂ S W Y T
  generalize hR : ((α_ aIl x2 (x3 ≫ chi)).symm ≪≫
    whiskerRightIso (assocInvNat S (𝟙 Y) (𝟙 T)).symm (x3 ≫ chi) ≪≫ α_ _ _ _ ≪≫
    whiskerRightIso (tensorIdRight S Y T) (aZl ≫ (x3 ≫ chi)) ≪≫ whiskerLeftIso SYl moveZ) = R₂ at hin ⊢
  unfold su_tensP su_SR
  generalize hM : (whiskerLeftIso (assocInv (z₁ ⊗ z₂) Y T) (pentagonator z₁ z₂ Y T) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocCounit (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T)) ≪≫ λ_ _) = M at hin ⊢
  simp only [bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    Iso.trans_refl, whiskerRightIso_refl', tlWhisk_trans, tlWhisk_symm, su_tlWhisk_whiskerRightIso,
    su_tlWhisk_whiskerLeftIso, su_tlWhisk_associator, tensorLeftComp₃, tlComp₁₂,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight, whisker_assoc, hin]
  simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    hom_inv_whiskerRight_assoc]
  -- the merging of the rest passes the move of the first letter (one interchange)
  calc _ = 𝟙 _ ⊗≫ (tensorLeftComp W X123 chi).inv ⊗≫ (tensorLeftComp W x1 (x2 ≫ x3)).inv ▷ Cchi ⊗≫
          L1 ◁ ((tensorLeftComp W x2 x3).inv ▷ Cchi) ⊗≫ (L1 ◁ Theta ≫ Psi1 ▷ (𝟙 W ⊗ₘ rest1)) ⊗≫
          (LYT ◁ (tensorLeftComp W aIl rest1).hom ≫ LYT ◁ (tensorLeftComp W aIl rest1).inv) ⊗≫
          LYT ◁ (aIi ◁ (tensorLeftComp W x2 rest2).inv) ⊗≫ LYT ◁ (aIi ◁ (S1 ◁ (tensorLeftComp W x3 chi).inv)) ⊗≫
          LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫
          LYT ◁ (SYT ◁ (aZi ◁ (tensorLeftComp W x3 chi).hom ≫ (tensorLeftComp W aZl rest2).hom ≫ (tlWhisk W M).hom)) ⊗≫
          LYT ◁ (tensorLeftComp W SYl aYTl).hom ⊗≫ (tensorLeftComp W (lunitInv (Y ⊗ T)) (SYl ≫ aYTl)).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W X123 chi).inv ⊗≫ (tensorLeftComp W x1 (x2 ≫ x3)).inv ▷ Cchi ⊗≫
          L1 ◁ ((tensorLeftComp W x2 x3).inv ▷ Cchi) ⊗≫ (L1 ◁ Theta ≫ Psi1 ▷ (𝟙 W ⊗ₘ rest1)) ⊗≫
          LYT ◁ (aIi ◁ (tensorLeftComp W x2 rest2).inv) ⊗≫ LYT ◁ (aIi ◁ (S1 ◁ (tensorLeftComp W x3 chi).inv)) ⊗≫
          LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫
          LYT ◁ (SYT ◁ (aZi ◁ (tensorLeftComp W x3 chi).hom ≫ (tensorLeftComp W aZl rest2).hom ≫ (tlWhisk W M).hom)) ⊗≫
          LYT ◁ (tensorLeftComp W SYl aYTl).hom ⊗≫ (tensorLeftComp W (lunitInv (Y ⊗ T)) (SYl ≫ aYTl)).hom ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_hom_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W X123 chi).inv ⊗≫ (tensorLeftComp W x1 (x2 ≫ x3)).inv ▷ Cchi ⊗≫
          L1 ◁ ((tensorLeftComp W x2 x3).inv ▷ Cchi) ⊗≫ (Psi1 ▷ (S1 ≫ (A1 ≫ Cchi)) ≫ (LYT ≫ aIi) ◁ Theta) ⊗≫
          LYT ◁ (aIi ◁ (tensorLeftComp W x2 rest2).inv) ⊗≫ LYT ◁ (aIi ◁ (S1 ◁ (tensorLeftComp W x3 chi).inv)) ⊗≫
          LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫
          LYT ◁ (SYT ◁ (aZi ◁ (tensorLeftComp W x3 chi).hom ≫ (tensorLeftComp W aZl rest2).hom ≫ (tlWhisk W M).hom)) ⊗≫
          LYT ◁ (tensorLeftComp W SYl aYTl).hom ⊗≫ (tensorLeftComp W (lunitInv (Y ⊗ T)) (SYl ≫ aYTl)).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange Psi1 Theta]
    _ = 𝟙 _ ⊗≫ (tensorLeftComp W X123 chi).inv ⊗≫ (tensorLeftComp W x1 (x2 ≫ x3)).inv ▷ Cchi ⊗≫
          L1 ◁ ((tensorLeftComp W x2 x3).inv ▷ Cchi) ⊗≫ Psi1 ▷ (S1 ≫ (A1 ≫ Cchi)) ⊗≫
          (LYT ≫ aIi) ◁ (S1 ◁ (tensorLeftComp W x3 chi).hom ≫ (tensorLeftComp W x2 rest2).hom ≫
            (tensorLeftComp W x2 rest2).inv ≫ S1 ◁ (tensorLeftComp W x3 chi).inv) ⊗≫
          LYT ◁ ((mvS).hom ▷ (A1 ≫ Cchi)) ⊗≫
          LYT ◁ (SYT ◁ (aZi ◁ (tensorLeftComp W x3 chi).hom ≫ (tensorLeftComp W aZl rest2).hom ≫ (tlWhisk W M).hom)) ⊗≫
          LYT ◁ (tensorLeftComp W SYl aYTl).hom ⊗≫ (tensorLeftComp W (lunitInv (Y ⊗ T)) (SYl ≫ aYTl)).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv, whiskerLeft_id]
        bicategory

/-- `a_{(U_W, ins_Y, U_T)}` inverted, split at the three letters of `ins_Y` (`su_assocNat_mid_split` twice): the strand-side
tensorators, the three squares `su_sqP`, the box-side tensorators `su_NP`. -/
theorem su_assocNat_insY_inv :
    (assocNat (𝟙 W) insY (𝟙 T)).inv =
      aY ◁ ((tlWhisk W (tensorRightComp (lunitInv Y) ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) T)).inv ≫
          (tensorLeftComp W x1 (((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)).inv ≫
          L1 ◁ ((tlWhisk W (tensorRightComp (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T)).inv ≫ (tensorLeftComp W x2 x3).inv)) ≫
        (su_sqP z₁ z₂ S W Y T).hom ≫ (su_NP z₁ z₂ S W Y T).hom ▷ aYp := by
  rw [su_assocNat_mid_split W (lunitInv Y) ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) T,
    su_assocNat_mid_split W (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T]
  simp only [su_NP, compNat, squarePaste, tensorRightComp₃, tensorLeftComp₃, su_trWhisk_trans',
    su_trWhisk_whiskerLeftIso, su_trWhisk_symm', Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, whisker_assoc]
  simp only [Iso.inv_hom_id_assoc,
    hom_inv_whiskerRight_assoc]
  -- the tensorators of the last two letters pass the square of the first letter (one interchange)
  calc _ = 𝟙 _ ⊗≫ aY ◁ (tlWhisk W (tensorRightComp (lunitInv Y) ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) T)).inv ⊗≫
          aY ◁ (tensorLeftComp W x1 (((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)).inv ⊗≫
          ((assocNat (𝟙 W) (lunitInv Y) (𝟙 T)).inv ▷ (𝟙 W ⊗ₘ (((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)) ≫
            (Lt ≫ assoc W (unitObj B ⊗ Y) T) ◁
              ((tlWhisk W (tensorRightComp (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T)).inv ≫ (tensorLeftComp W x2 x3).inv)) ⊗≫
          Lt ◁ ((assocNat (𝟙 W) (S ⊗ₘ 𝟙 Y) (𝟙 T)).inv ▷ A1) ⊗≫ Lt ◁ (St ◁ (assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv) ⊗≫
          Lt ◁ ((tensorRightComp (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom ▷ aYp) ⊗≫
          Lt ◁ ((trWhisk (tensorLeftComp W (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y)) T).hom ▷ aYp) ⊗≫
          (tensorRightComp (𝟙 W ⊗ₘ lunitInv Y) (𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y)) T).hom ▷ aYp ⊗≫
          (trWhisk (tensorLeftComp W (lunitInv Y) ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y)) T).hom ▷ aYp ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ aY ◁ (tlWhisk W (tensorRightComp (lunitInv Y) ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) T)).inv ⊗≫
          aY ◁ (tensorLeftComp W x1 (((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y) ⊗ₘ 𝟙 T)).inv ⊗≫
          ((aY ≫ L1) ◁
              ((tlWhisk W (tensorRightComp (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y) T)).inv ≫ (tensorLeftComp W x2 x3).inv) ≫
            (assocNat (𝟙 W) (lunitInv Y) (𝟙 T)).inv ▷ (S1 ≫ A1)) ⊗≫
          Lt ◁ ((assocNat (𝟙 W) (S ⊗ₘ 𝟙 Y) (𝟙 T)).inv ▷ A1) ⊗≫ Lt ◁ (St ◁ (assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv) ⊗≫
          Lt ◁ ((tensorRightComp (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 Y)) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom ▷ aYp) ⊗≫
          Lt ◁ ((trWhisk (tensorLeftComp W (S ⊗ₘ 𝟙 Y) (assoc z₁ z₂ Y)) T).hom ▷ aYp) ⊗≫
          (tensorRightComp (𝟙 W ⊗ₘ lunitInv Y) (𝟙 W ⊗ₘ ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y)) T).hom ▷ aYp ⊗≫
          (trWhisk (tensorLeftComp W (lunitInv Y) ((S ⊗ₘ 𝟙 Y) ≫ assoc z₁ z₂ Y)) T).hom ▷ aYp ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **The strand square**: the square of the book `srcUnderUnnest` is the square of the three letters of `ins_Y`
(`su_sqP`) with the tail, conjugated by the tensorators and `srcRegroup S Y T` on the strand side (`su_MP`) and the
tensorators on the box side (`su_NP`). -/
theorem su_nP_eq :
    su_sqOfM z₁ z₂ W Y T (srcUnderUnnest W z₁ z₂ S Y T).symm =
      whiskerLeftIso aY (su_MP z₁ z₂ S W Y T).symm ≪≫ su_ext z₁ z₂ W Y T (su_sqP z₁ z₂ S W Y T) ≪≫
        whiskerRightIso (su_NP z₁ z₂ S W Y T) PsiM := by
  ext
  -- both sides are `U_W ⊗ srcRegroup⁻¹`, the tensorator, and `a_{(U_W, ins_Y, U_T)}⁻¹` whiskered by the tail
  have hR : (whiskerLeftIso aY (su_MP z₁ z₂ S W Y T).symm ≪≫ su_ext z₁ z₂ W Y T (su_sqP z₁ z₂ S W Y T) ≪≫
        whiskerRightIso (su_NP z₁ z₂ S W Y T) PsiM).hom =
      𝟙 _ ⊗≫ aY ◁ (tlWhisk W (srcRegroup S Y T).symm).inv ⊗≫ aY ◁ (tensorLeftComp W (insY ⊗ₘ 𝟙 T) chi).inv ⊗≫
        (assocNat (𝟙 W) insY (𝟙 T)).inv ▷ Cchi ⊗≫ 𝟙 _ := by
    rw [su_assocNat_insY_inv]
    simp only [su_MP, su_tensP, su_ext, tensorRightComp₃, tensorLeftComp₃, tlWhisk_trans, su_tlWhisk_whiskerRightIso,
      su_tlWhisk_whiskerLeftIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight,
      whisker_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      hom_inv_whiskerRight_assoc]
    bicategory
  have hL : (su_sqOfM z₁ z₂ W Y T (srcUnderUnnest W z₁ z₂ S Y T).symm).hom =
      𝟙 _ ⊗≫ aY ◁ (tlWhisk W (srcRegroup S Y T).symm).inv ⊗≫ aY ◁ (tensorLeftComp W (insY ⊗ₘ 𝟙 T) chi).inv ⊗≫
        (assocNat (𝟙 W) insY (𝟙 T)).inv ▷ Cchi ⊗≫ 𝟙 _ := by
    rw [su_assocNat_inv_eq]
    simp only [su_sqOfM, su_sqOf, srcUnderUnnest, tensorLeftComp₃, bicategoricalIsoComp,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.refl_trans,
      whiskerRightIso_refl', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
      whiskerLeft_comp]
    -- the merging of the tail passes the de-mated square (one interchange)
    calc _ = 𝟙 _ ⊗≫ aY ◁ (tlWhisk W (srcRegroup S Y T).symm).inv ⊗≫
            aY ◁ (tensorLeftComp W (insY ⊗ₘ 𝟙 T) chi).inv ⊗≫
            ((aY ≫ (𝟙 W ⊗ₘ (insY ⊗ₘ 𝟙 T))) ◁ (tLCab).inv ≫
              (𝟙 _ ⊗≫ aY ◁ ((𝟙 W ⊗ₘ (insY ⊗ₘ 𝟙 T)) ◁ (assocCounit W (z₁ ⊗ (z₂ ⊗ Y)) T).inv) ⊗≫
                aY ◁ ((assocInvNat (𝟙 W) insY (𝟙 T)).hom ▷ aYp) ⊗≫
                (assocUnit W Y T).inv ▷ (((𝟙 W ⊗ₘ insY) ⊗ₘ 𝟙 T) ≫ aYp) ⊗≫ 𝟙 _) ▷
                  ((𝟙 W ⊗ₘ assoc z₁ (z₂ ⊗ Y) T) ≫ (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ assoc z₂ Y T))) ≫
              (((𝟙 W ⊗ₘ insY) ⊗ₘ 𝟙 T) ≫ aYp) ◁ (tLCab).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [← whisker_exchange, whiskerLeft_inv_hom_assoc]
  rw [hL, hR]

/-- **The tail move de-mated**: `U_W ⊗ a_{Z,Y,T}` whiskered on the tail move `tailM⁻¹` (`U_W ⊗ moveZ⁻¹` and the tensorators),
closed by the whiskered unit of `a_{Z,Y,T}` inverted (the `εA` of `pentSq'`), is the tensorator, `U_W ⊗ π_{z₁,z₂,Y,T}⁻¹` and the
tensorator: the counit of `a_{Z,Y,T}` inside `moveZ` and that unit cancel by the triangle identity of the whiskered equivalence
`U_W ⊗ a_{Z,Y,T}` (`whiskerLeftEquiv_left_triangle`), after one interchange. -/
theorem su_tailM_demate :
    (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ◁
          ((tlWhisk W moveZ).inv ≫ (tensorLeftComp W aZl rest2).inv ≫ aZi ◁ (tensorLeftComp W x3 chi).inv) ≫
        (α_ (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) aZi ((𝟙 W ⊗ₘ x3) ≫ Cchi)).inv ≫
        (whiskerLeftEquivCounit W (assocUnit (z₁ ⊗ z₂) Y T).symm).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi) ≫ (λ_ _).hom =
      (tensorLeftComp W (assoc (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T))).hom ≫
        (tlWhisk W (pentagonator z₁ z₂ Y T)).inv ≫ (tensorLeftComp W x3 chi).inv := by
  have tri : (assocUnit (z₁ ⊗ z₂) Y T).hom ▷ assoc (z₁ ⊗ z₂) Y T ≫ (α_ _ _ _).hom ≫
      assoc (z₁ ⊗ z₂) Y T ◁ (assocCounit (z₁ ⊗ z₂) Y T).hom = (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (z₁ ⊗ z₂, Y, T)).adj.left_triangle_explicit
  have triW := whiskerLeftEquiv_left_triangle W (assocUnit (z₁ ⊗ z₂) Y T) (assocCounit (z₁ ⊗ z₂) Y T) tri
  have hz : (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ◁ (whiskerLeftEquivCounit W (assocCounit (z₁ ⊗ z₂) Y T)).inv ≫
      (α_ _ _ _).inv ≫ (whiskerLeftEquivUnit W (assocUnit (z₁ ⊗ z₂) Y T)).inv ▷ (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi ((whiskerLeftEquivUnit W (assocUnit (z₁ ⊗ z₂) Y T)).hom ▷ (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ≫
      (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ◁ (whiskerLeftEquivCounit W (assocCounit (z₁ ⊗ z₂) Y T)).hom)]
    conv_rhs => rw [triW]
    simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have hε : (whiskerLeftEquivCounit W (assocCounit (z₁ ⊗ z₂) Y T)).inv =
      (tensorIdIso W ((z₁ ⊗ z₂) ⊗ (Y ⊗ T))).inv ≫ (tlWhisk W (assocCounit (z₁ ⊗ z₂) Y T)).inv ≫
        (tensorLeftComp W aZl (assoc (z₁ ⊗ z₂) Y T)).inv := by
    simp only [whiskerLeftEquivCounit, tensorIdIso, Iso.trans_inv, Category.assoc]
  rw [whiskerLeftEquivCounit_symm_unit]
  simp only [tlWhisk_trans, tlWhisk_symm, su_tlWhisk_whiskerLeftIso, su_tlWhisk_associator, su_tlWhisk_whiskerRightIso,
    su_tlWhisk_leftUnitor_tensorIdIso, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    Iso.hom_inv_id_assoc]
  -- the tensorator block on the tail passes the inverted whiskered unit (one interchange), then the triangle identity
  calc _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ◁
            ((whiskerLeftEquivCounit W (assocCounit (z₁ ⊗ z₂) Y T)).inv ▷ (𝟙 W ⊗ₘ assoc z₁ z₂ (Y ⊗ T))) ⊗≫
          (((𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ≫ aZi) ◁
              ((tensorLeftComp W (assoc (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T))).hom ≫
                (tlWhisk W (pentagonator z₁ z₂ Y T)).inv ≫ (tensorLeftComp W x3 chi).inv) ≫
            (whiskerLeftEquivUnit W (assocUnit (z₁ ⊗ z₂) Y T)).inv ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi)) ⊗≫ 𝟙 _ := by
        rw [hε]
        bicategory
    _ = 𝟙 _ ⊗≫
          (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ◁
            ((whiskerLeftEquivCounit W (assocCounit (z₁ ⊗ z₂) Y T)).inv ▷ (𝟙 W ⊗ₘ assoc z₁ z₂ (Y ⊗ T))) ⊗≫
          ((whiskerLeftEquivUnit W (assocUnit (z₁ ⊗ z₂) Y T)).inv ▷
              ((𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ≫ (𝟙 W ⊗ₘ assoc z₁ z₂ (Y ⊗ T))) ≫
            𝟙 _ ◁ ((tensorLeftComp W (assoc (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T))).hom ≫
                (tlWhisk W (pentagonator z₁ z₂ Y T)).inv ≫ (tensorLeftComp W x3 chi).inv)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T) ◁ (whiskerLeftEquivCounit W (assocCounit (z₁ ⊗ z₂) Y T)).inv ≫
            (α_ _ _ _).inv ≫
            (whiskerLeftEquivUnit W (assocUnit (z₁ ⊗ z₂) Y T)).inv ▷ (𝟙 W ⊗ₘ assoc (z₁ ⊗ z₂) Y T)) ▷
              (𝟙 W ⊗ₘ assoc z₁ z₂ (Y ⊗ T)) ⊗≫
          ((tensorLeftComp W (assoc (z₁ ⊗ z₂) Y T) (assoc z₁ z₂ (Y ⊗ T))).hom ≫
            (tlWhisk W (pentagonator z₁ z₂ Y T)).inv ≫ (tensorLeftComp W x3 chi).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hz]
        bicategory

/-- **The box square**: the square of the book `ν ⊙ slotBoxLower' Q T` is `su_sqG` with the tail, conjugated by the
tail move `su_MG` on the strand side and the tensorator `su_NG` on the box side. -/
theorem su_nG_eq :
    su_sqOfM z₁ z₂ W Y T (su_RHS' z₁ z₂ S W Y T).symm =
      whiskerLeftIso aY (su_MG z₁ z₂ S W Y T).symm ≪≫ su_ext z₁ z₂ W Y T (su_sqG z₁ z₂ S W Y T) ≪≫
        whiskerRightIso (su_NG z₁ z₂ S W Y T) PsiM := by
  ext
  -- both sides are the square of the box `Q` de-mated, the tail move, `π⁻¹` with the inverted whiskered unit, the square
  -- of `U_W ⊗ a_{z₁,z₂,Y}` and the tensorator
  have hR : (whiskerLeftIso aY (su_MG z₁ z₂ S W Y T).symm ≪≫ su_ext z₁ z₂ W Y T (su_sqG z₁ z₂ S W Y T) ≪≫
        whiskerRightIso (su_NG z₁ z₂ S W Y T) PsiM).hom =
      𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
        (assocNat Qb (𝟙 Y) (𝟙 T)).inv ▷ (aWZ ≫ AYT) ⊗≫ Qt ◁ (b1 ◁ (aWZ ◁ tailMinv)) ⊗≫
        Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ (aZi ≫ ((𝟙 W ⊗ₘ x3) ≫ Cchi))) ⊗≫
        Qt ◁ (Ppt ◁ (a2 ◁ ((epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi)))) ⊗≫
        Qt ◁ (Ppt ◁ ((assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv ▷ Cchi)) ⊗≫
        (Qt ◁ (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom) ▷ PsiM ⊗≫ 𝟙 _ := by
    simp only [su_MG, su_ext, su_NG, compNat, sqLeft, pentSq'_hom_eq, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight, whisker_assoc]
    -- the tail move passes the square of the box (one interchange)
    calc _ = 𝟙 _ ⊗≫
            ((aY ≫ Q1) ◁ (aWZ ◁ tailMinv) ≫
              (aY ◁ (tensorIdRight Qb Y T).inv ≫ (assocNat Qb (𝟙 Y) (𝟙 T)).inv) ▷
                (aWZ ≫ (aZi ≫ ((𝟙 W ⊗ₘ x3) ≫ Cchi)))) ⊗≫
            Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ (aZi ≫ ((𝟙 W ⊗ₘ x3) ≫ Cchi))) ⊗≫
            Qt ◁ (Ppt ◁ (a2 ◁ ((epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi)))) ⊗≫
            Qt ◁ (Ppt ◁ ((assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv ▷ Cchi)) ⊗≫
            (Qt ◁ (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom) ▷ PsiM ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫
            ((aY ◁ (tensorIdRight Qb Y T).inv ≫ (assocNat Qb (𝟙 Y) (𝟙 T)).inv) ▷ (aWZ ≫ AYT) ≫
              (Qt ≫ b1) ◁ (aWZ ◁ tailMinv)) ⊗≫
            Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ (aZi ≫ ((𝟙 W ⊗ₘ x3) ≫ Cchi))) ⊗≫
            Qt ◁ (Ppt ◁ (a2 ◁ ((epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi)))) ⊗≫
            Qt ◁ (Ppt ◁ ((assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv ▷ Cchi)) ⊗≫
            (Qt ◁ (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom) ▷ PsiM ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  have hL : (su_sqOfM z₁ z₂ W Y T (su_RHS' z₁ z₂ S W Y T).symm).hom =
      𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
        (assocNat Qb (𝟙 Y) (𝟙 T)).inv ▷ (aWZ ≫ AYT) ⊗≫ Qt ◁ (b1 ◁ (aWZ ◁ tailMinv)) ⊗≫
        Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ (aZi ≫ ((𝟙 W ⊗ₘ x3) ≫ Cchi))) ⊗≫
        Qt ◁ (Ppt ◁ (a2 ◁ ((epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi)))) ⊗≫
        Qt ◁ (Ppt ◁ ((assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv ▷ Cchi)) ⊗≫
        (Qt ◁ (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom) ▷ PsiM ⊗≫ 𝟙 _ := by
    rw [su_assocNat_inv_eq Qb (𝟙 Y) (𝟙 T)]
    simp only [su_sqOfM, su_sqOf, su_RHS', slotBoxLower', nestAssoc, tensorLeftComp₃, bicategoricalIsoComp,
      BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.refl_trans, Iso.trans_refl,
      whiskerRightIso_refl', Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
      whiskerLeft_comp, comp_whiskerRight, whisker_assoc]
    -- the unit constraint of `Q` passes the counit of `a_{W⊗Z,Y,T}`; the unit of `a_{W,Y,T}` passes the nest coherence
    calc _ = 𝟙 _ ⊗≫
            aY ◁ ((Q1 ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv ≫ (tensorIdRight Qb Y T).inv ▷ (b1i ≫ b1)) ▷
              srcNest W z₁ z₂ (Y ⊗ T)) ⊗≫
            aY ◁ (((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ▷ srcNest W z₁ z₂ (Y ⊗ T)) ⊗≫
            ((aY ≫ aYi) ◁ (Qt ◁
                (𝟙 (b1 ≫ srcNest W z₁ z₂ (Y ⊗ T)) ⊗≫ (pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ AYT ⊗≫
                  (Ppt ≫ a2) ◁ (BLK ≫ (𝟙 W ⊗ₘ x3) ◁ (tLCab).inv) ⊗≫
                  Ppt ◁ ((assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv ▷ restT) ⊗≫
                  (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom ▷ Psi ⊗≫
                  𝟙 ((srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T) ≫ Psi))) ≫
              (assocUnit W Y T).inv ▷ (Qt ≫ ((srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T) ≫ Psi))) ⊗≫
            ((Qt ≫ (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T)) ≫ aYp) ◁ (tLCab).hom ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫
            aY ◁ (((tensorIdRight Qb Y T).inv ▷ 𝟙 _ ≫ (Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv) ▷
              srcNest W z₁ z₂ (Y ⊗ T)) ⊗≫
            aY ◁ (((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ▷ srcNest W z₁ z₂ (Y ⊗ T)) ⊗≫
            ((assocUnit W Y T).inv ▷ (Qt ≫ (b1 ≫ srcNest W z₁ z₂ (Y ⊗ T))) ≫
              𝟙 _ ◁ (Qt ◁
                (𝟙 (b1 ≫ srcNest W z₁ z₂ (Y ⊗ T)) ⊗≫ (pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ AYT ⊗≫
                  (Ppt ≫ a2) ◁ (BLK ≫ (𝟙 W ⊗ₘ x3) ◁ (tLCab).inv) ⊗≫
                  Ppt ◁ ((assocNat (𝟙 W) (assoc z₁ z₂ Y) (𝟙 T)).inv ▷ restT) ⊗≫
                  (tensorRightComp (assoc W (z₁ ⊗ z₂) Y) (𝟙 W ⊗ₘ assoc z₁ z₂ Y) T).hom ▷ Psi ⊗≫
                  𝟙 ((srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T) ≫ Psi)))) ⊗≫
            ((Qt ≫ (srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T)) ≫ aYp) ◁ (tLCab).hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange (tensorIdRight Qb Y T).inv (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv,
            whisker_exchange (assocUnit W Y T).inv]
      -- the merging of the tail passes the squares of the last letter (one interchange), then cancels
      _ = 𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
            (𝟙 (aY ≫ (Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))) ⊗≫ aY ◁ ((Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv) ⊗≫
              aY ◁ ((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ⊗≫ (assocUnit W Y T).inv ▷ (Qt ≫ b1) ⊗≫ 𝟙 (Qt ≫ b1)) ▷
              (aWZ ≫ AYT) ⊗≫
            Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ AYT) ⊗≫ Qt ◁ ((Ppt ≫ a2) ◁ BLK) ⊗≫
            ((Qt ≫ (Ppt ≫ (a2 ≫ (𝟙 W ⊗ₘ x3)))) ◁ (tLCab).inv ≫ blk2 ▷ restT ≫
              (Qt ≫ ((srcNest W z₁ z₂ Y ⊗ₘ 𝟙 T) ≫ aYp)) ◁ (tLCab).hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
            (𝟙 (aY ≫ (Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))) ⊗≫ aY ◁ ((Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv) ⊗≫
              aY ◁ ((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ⊗≫ (assocUnit W Y T).inv ▷ (Qt ≫ b1) ⊗≫ 𝟙 (Qt ≫ b1)) ▷
              (aWZ ≫ AYT) ⊗≫
            Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ AYT) ⊗≫ Qt ◁ ((Ppt ≫ a2) ◁ BLK) ⊗≫
            blk2 ▷ Cchi ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, whiskerLeft_inv_hom_assoc]
      -- the tail move de-mated (`su_tailM_demate`)
      _ = 𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
            (𝟙 (aY ≫ (Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))) ⊗≫ aY ◁ ((Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv) ⊗≫
              aY ◁ ((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ⊗≫ (assocUnit W Y T).inv ▷ (Qt ≫ b1) ⊗≫ 𝟙 (Qt ≫ b1)) ▷
              (aWZ ≫ AYT) ⊗≫
            Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ AYT) ⊗≫
            Qt ◁ ((Ppt ≫ a2) ◁ (a3 ◁ tailMinv ≫ (α_ a3 aZi ((𝟙 W ⊗ₘ x3) ≫ Cchi)).inv ≫
              (epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi) ≫ (λ_ _).hom)) ⊗≫
            blk2 ▷ Cchi ⊗≫ 𝟙 _ := by
          rw [← su_tailM_demate]
      -- the tail move passes `π⁻¹` (one interchange)
      _ = 𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
            (𝟙 (aY ≫ (Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))) ⊗≫ aY ◁ ((Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv) ⊗≫
              aY ◁ ((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ⊗≫ (assocUnit W Y T).inv ▷ (Qt ≫ b1) ⊗≫ 𝟙 (Qt ≫ b1)) ▷
              (aWZ ≫ AYT) ⊗≫
            Qt ◁ ((pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ AYT ≫ (Ppt ≫ a2 ≫ a3) ◁ tailMinv) ⊗≫
            Qt ◁ ((Ppt ≫ a2) ◁ ((α_ a3 aZi ((𝟙 W ⊗ₘ x3) ≫ Cchi)).inv ≫
              (epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi) ≫ (λ_ _).hom)) ⊗≫
            blk2 ▷ Cchi ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ aY ◁ ((tensorIdRight Qb Y T).inv ▷ (aWZ ≫ AYT)) ⊗≫
            (𝟙 (aY ≫ (Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T))) ⊗≫ aY ◁ ((Qb ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) ◁ (assocCounit (W ⊗ (z₁ ⊗ z₂)) Y T).inv) ⊗≫
              aY ◁ ((assocInvNat Qb (𝟙 Y) (𝟙 T)).hom ▷ b1) ⊗≫ (assocUnit W Y T).inv ▷ (Qt ≫ b1) ⊗≫ 𝟙 (Qt ≫ b1)) ▷
              (aWZ ≫ AYT) ⊗≫
            Qt ◁ ((b1 ≫ aWZ) ◁ tailMinv ≫
              (pentagonator W (z₁ ⊗ z₂) Y T).inv ▷ (aZi ≫ ((𝟙 W ⊗ₘ x3) ≫ Cchi))) ⊗≫
            Qt ◁ ((Ppt ≫ a2) ◁ ((α_ a3 aZi ((𝟙 W ⊗ₘ x3) ≫ Cchi)).inv ≫
              (epsA).hom ▷ ((𝟙 W ⊗ₘ x3) ≫ Cchi) ≫ (λ_ _).hom)) ⊗≫
            blk2 ▷ Cchi ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicategory
  rw [hL, hR]

/-- **The strand cell**: the conjugated strand move is `srcRegroupR S W (Y ⊗ T)` (the strand moves undo the letters of
`srcRegroup S Y T` one by one; the pseudofunctor laws of `⊗`). -/
theorem su_cell_tu :
    (su_MP z₁ z₂ S W Y T).inv ≫ (su_moveTu z₁ z₂ S W Y T ▷ Cchi) ≫ (su_MG z₁ z₂ S W Y T).hom =
      (srcRegroupR S W (Y ⊗ T)).hom := by
  have hB := su_interleave z₁ z₂ S W Y T
  have hA := su_split_regroup z₁ z₂ S W Y T
  rw [hB, su_MP, Iso.trans_inv, Category.assoc, ← reassoc_of% hA, Iso.inv_hom_id_assoc]

/-- **The box cell**: the conjugated box move is `srcRegroupR S W Y ⊗ U_T` followed by the tensorator (`− ⊗ U_T`
distributed over the four factors of `srcRegroupR`). -/
theorem su_cell_ut :
    (su_NP z₁ z₂ S W Y T).inv ≫ su_moveUt z₁ z₂ S W Y T ≫ (su_NG z₁ z₂ S W Y T).hom =
      (trWhisk (srcRegroupR S W Y) T).hom ≫ (tensorRightComp (Qb ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).inv := by
  -- distribute `− ⊗ U_T` over the four factors of `srcRegroupR S W Y` and the associators between them
  simp only [srcRegroupR, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.refl_trans, Iso.trans_refl, whiskerRightIso_refl',
    su_trWhisk_trans', su_trWhisk_symm', su_trWhisk_whiskerRightIso, su_trWhisk_whiskerLeftIso, su_trWhisk_associator]
  simp only [su_NP, su_NG, su_moveUt, trComp₁₂, trComp₂₂, tensorRightComp₃, su_trWhisk_symm', Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id, Category.comp_id]
  -- the two tensorators of the idle letters pass the moves of the other letters (two interchanges)
  calc _ = (tLC3T).inv ⊗≫ (tRC1).inv ⊗≫ (Lt ◁ (tRC2).inv ≫ ((muT).hom ≫ (tRCmu).inv) ▷ (St ≫ At)) ⊗≫
          Rt ◁ ((tRCa).hom ▷ At) ⊗≫ Rt ◁ ((nT).inv ▷ At) ⊗≫ Rt ◁ ((tRCb).inv ▷ At) ⊗≫
          (((tRCQ).hom ≫ (qT).hom) ▷ (Ppt ≫ At) ≫ Qt ◁ (tRC3).hom) := by
        bicategory
    _ = (tLC3T).inv ⊗≫ (tRC1).inv ⊗≫ (((muT).hom ≫ (tRCmu).inv) ▷ X2t ≫ (Rt ≫ Pt) ◁ (tRC2).inv) ⊗≫
          Rt ◁ ((tRCa).hom ▷ At) ⊗≫ Rt ◁ ((nT).inv ▷ At) ⊗≫ Rt ◁ ((tRCb).inv ▷ At) ⊗≫
          ((Rt ≫ Spt) ◁ (tRC3).hom ≫ ((tRCQ).hom ≫ (qT).hom) ▷ PhiYt) := by
        rw [whisker_exchange ((muT).hom ≫ (tRCmu).inv) (tRC2).inv,
          ← whisker_exchange ((tRCQ).hom ≫ (qT).hom) (tRC3).hom]
    _ = _ := by bicategory

/-- **`srcUnder_core` in square form**: `srcRegroupR S W (Y ⊗ T)` and `srcRegroupR S W Y ⊗ U_T` are a modification from
the square of `srcUnderUnnest` to the square of `ν ⊙ slotBoxLower' Q T`. -/
theorem su_main_isModif :
    IsModif (su_sqOfM z₁ z₂ W Y T (srcUnderUnnest W z₁ z₂ S Y T).symm)
      (su_sqOfM z₁ z₂ W Y T (su_RHS' z₁ z₂ S W Y T).symm)
      (srcRegroupR S W (Y ⊗ T)).hom
      ((trWhisk (srcRegroupR S W Y) T).hom ≫ (tensorRightComp (Qb ⊗ₘ 𝟙 Y) (srcNest W z₁ z₂ Y) T).inv) := by
  have hP := su_of_conj_sides (su_MP z₁ z₂ S W Y T) (su_NP z₁ z₂ S W Y T) (su_nP_eq z₁ z₂ S W Y T)
  have hG := su_of_conj_sides (su_MG z₁ z₂ S W Y T) (su_NG z₁ z₂ S W Y T) (su_nG_eq z₁ z₂ S W Y T)
  have hC := su_ext_isModif z₁ z₂ W Y T (su_core_isModif z₁ z₂ S W Y T)
  have h := (IsModif.symm (θ := su_MP z₁ z₂ S W Y T) (θ' := su_NP z₁ z₂ S W Y T) hP).comp (hC.comp hG)
  exact IsModif.congr_cell h (su_cell_tu z₁ z₂ S W Y T) (su_cell_ut z₁ z₂ S W Y T)


end SuAssembly

end SuHelpers

end MonoidalBicategory

end Cattrace
