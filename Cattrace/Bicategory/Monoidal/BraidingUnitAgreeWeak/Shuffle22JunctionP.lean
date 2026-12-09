import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22HWAt
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocEquivTriangles

/-!
# The junction class at `wP` is zero — region B3c, evaluation of (H)'s right side, part 2

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (the lead's split of 2026-11-18 00:50Z). `jP b₂a ε₁ = relClass ε₁ (ρP b₂a) (ρP' b₂a) 𝟙`
compares two references of `wP = (a•⊗U) ⊙ (b₂⊗U) ⊙ a₂ ⊙ (U⊗b₂) ⊙ (U⊗a•)`: the routed one `ρP b₂a = fR1 ≪≫ ρR1 b₂a` (insert the face
R1 = `π₃` at `a₂`, then collapse `(a•⊗U)(b₂⊗U)(a•⊗U)` and `(U⊗a•)(U⊗b₂)(U⊗a•)` through `refSSrc b₂a`) and the factored one `ρP' b₂a`
(`b₂a` on both `b₂` letters, then the pentagonator `π`; `refR₂Tgt b₂a`). They are EQUAL — so the class is zero — by:

* the collapses read letterwise (`mapComp_collapse₃`, a pseudofunctor-axioms lemma for the shape `x ◁ (φ ▷ z ; ε) ; ρ_`, at
  `tensorRight W` / `tensorLeft W`: `tensorRightComp₃_collapse`, `tensorLeftComp₃_collapse`; at the stock: `refSSrcR_eq`, `refSSrcL_eq`,
  and for `wQ` `refRSrcL_eq`, `refRSrcR_eq`);
* `π₃ = pentVar₃` is the (V1)(V3)-variant of `π` (`varSrcFirst` along `a⊗U` with the counit `whiskerRightEquivCounit (assocCounit I I I) I`,
  `varSrcLast` along `U⊗a` with the unit `whiskerLeftEquivUnit I (assocUnit I I I)`): the inserted `(a•⊗U)(a⊗U)` and `(U⊗a)(U⊗a•)` are
  cancelled by the collapses' `εaU`, `εUa` — on the `U⊗a` side a unit against its own inverse (`unit_zigzag`, whisker exchange only), on
  the `a⊗U` side the **left triangle identity of the whiskered equivalence `a⊗U ⊣ a•⊗U`** (`leftZigzag_inv_of_triangle`);
* the generic bicategorical identity **`insertCollapse_eq`** (any bicategory: insert the (V1)(V3)-variant of `θ : e ≫ m ≫ d ≅ n₁ ≫ n₂`
  at `m`, collapse `e' ≫ p ≫ e'` and `d' ≫ q ≫ d'` letterwise = move `p, q` to `e, d` by `φ, ψ` and apply `θ`), proved by whisker exchange
  and the two zigzags; `ρP_eq_ρP'_of_triangle` is its instance at the pentagonator, the rest structural glue (`bicategory`).

Results: **`jP_eq_refl_of_triangle b₂a ε₁ tri : jP b₂a ε₁ = 𝟙`** (hypothesis form, `tri` the left triangle of `a⊗U ⊣ a•⊗U` with unit
`εaU⁻¹` and counit `whiskerRightEquivCounit (assocCounit I I I) I`), **`jP_eq_refl b₂a ε₁`** (the triangle is the landed
`whiskerRightEquiv_assocUnit_assocCounit_left I I I I` of `AssocEquivTriangles`, DS, parent-clean), and at the pinned data of `H_W_at`:
**`jP_at β : jP (b₂aTriv β) εW₁ = 𝟙`**.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22` (generic lemmas in `Cattrace.Bicategory`
and `Cattrace.MonoidalBicategory`). Parent-clean (imports Shuffle22HWAt, TensorWith, AssocEquivTriangles; NL's closure walker).
-/

universe w v u w' v' u'

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]

/-- **Collapsing a three-letter word under a pseudofunctor (hom form):** `F` applied to `x ◁ (φ ▷ z ; ε) ; ρ_` (the middle letter moved by
`φ : y ≅ y'`, then `y' ≫ z` cancelled by `ε`), preceded by the composition constraints, is `F x ◁ (F φ ▷ F z ; χ⁻¹ ; F ε ; ι) ; ρ_`. -/
theorem mapComp_collapse₃_hom (F : B ⥤ᵖ C) {X Y Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} (φ : y ≅ y') {z : Z ⟶ Y} (ε : y' ≫ z ≅ 𝟙 Y) :
    F.map x ◁ (F.mapComp y z).inv ≫ (F.mapComp x (y ≫ z)).inv ≫ F.map₂ (x ◁ (φ.hom ▷ z ≫ ε.hom) ≫ (ρ_ x).hom) =
      F.map x ◁ (F.map₂ φ.hom ▷ F.map z ≫ (F.mapComp y' z).inv ≫ F.map₂ ε.hom ≫ (F.mapId Y).hom) ≫ (ρ_ (F.map x)).hom := by
  rw [Bicategory.whiskerLeft_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_left,
    F.map₂_right_unitor, F.map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_inv_hom_assoc]

/-- **Collapsing a three-letter word under a pseudofunctor (iso form).** -/
theorem mapComp_collapse₃ (F : B ⥤ᵖ C) {X Y Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} (φ : y ≅ y') {z : Z ⟶ Y} (ε : y' ≫ z ≅ 𝟙 Y) :
    whiskerLeftIso (F.map x) (F.mapComp y z).symm ≪≫ (F.mapComp x (y ≫ z)).symm ≪≫
        F.map₂Iso (whiskerLeftIso x (whiskerRightIso φ z ≪≫ ε) ≪≫ ρ_ x) =
      whiskerLeftIso (F.map x)
          (whiskerRightIso (F.map₂Iso φ) (F.map z) ≪≫ (F.mapComp y' z).symm ≪≫ F.map₂Iso ε ≪≫ F.mapId Y) ≪≫
        ρ_ (F.map x) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom]
  exact mapComp_collapse₃_hom F x φ ε

/-- The inverse zigzag of a left triangle identity: from `u'⁻¹ ▷ e ≫ α ≫ e ◁ c = λ ≫ ρ⁻¹` to `e ◁ c⁻¹ ≫ α⁻¹ ≫ u' ▷ e = ρ ≫ λ⁻¹`. -/
theorem leftZigzag_inv_of_triangle {X Y : C} {e : X ⟶ Y} {e' : Y ⟶ X} (u' : e ≫ e' ≅ 𝟙 X) (c : e' ≫ e ≅ 𝟙 Y)
    (tri : u'.inv ▷ e ≫ (α_ e e' e).hom ≫ e ◁ c.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    e ◁ c.inv ≫ (α_ e e' e).inv ≫ u'.hom ▷ e = (ρ_ e).hom ≫ (λ_ e).inv := by
  have h : whiskerRightIso u'.symm e ≪≫ α_ e e' e ≪≫ whiskerLeftIso e c = λ_ e ≪≫ (ρ_ e).symm :=
    Iso.ext (by simpa using tri)
  have h' := congrArg Iso.inv h
  simpa using h'

/-- A unit and its inverse on the same word cancel: `η ▷ w ≫ w ◁ η⁻¹ = λ ≫ ρ⁻¹` (whisker exchange, no triangle identity). -/
theorem unit_zigzag {Q : C} {w : Q ⟶ Q} (η : 𝟙 Q ≅ w) : η.hom ▷ w ≫ w ◁ η.inv = (λ_ w).hom ≫ (ρ_ w).inv := by
  rw [← whisker_exchange]
  simp only [Bicategory.id_whiskerLeft, Bicategory.whiskerRight_id, Category.assoc, unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- **Insert-then-collapse equals trivialise-then-compare.** In any bicategory: for an adjoint equivalence `e ⊣ e\'` (counit `u\'` of
`e\'`, counit `c` of `e`, with the left triangle identity), an iso `η : 𝟙 ≅ d ≫ d\'` with inverse `ε`, a cell `θ : e ≫ m ≫ d ≅ n₁ ≫ n₂`
and trivialisations `φ : p ≅ e`, `ψ : q ≅ d`: inserting the (V1)(V3)-variant of `θ` at `m` in the word `e\' ≫ p ≫ m ≫ q ≫ d\'` and then
collapsing `e\' ≫ p ≫ e\'` and `d\' ≫ q ≫ d\'` letterwise (`φ`, `u\'`; `ψ`, `ε`) is the same as moving `p, q` to `e, d` and applying `θ`.
(The shape of the junction `jP`: `fR1 ≪≫ ρR1 = ρP\'` — `pentVar₃` against `pentagonator` through the `b₂a`-trivialisations.) -/
theorem insertCollapse_eq {A P Q R S : C} {e : P ⟶ A} {e' : A ⟶ P} (u' : e ≫ e' ≅ 𝟙 P) (c : e' ≫ e ≅ 𝟙 A)
    (tri : u'.inv ▷ e ≫ (α_ e e' e).hom ≫ e ◁ c.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {d : Q ⟶ R} {d' : R ⟶ Q} (η : 𝟙 Q ≅ d ≫ d') (ε : d ≫ d' ≅ 𝟙 Q) (hε : ε.hom = η.inv)
    {m : A ⟶ Q} {n₁ : P ⟶ S} {n₂ : S ⟶ R} (θ : e ≫ m ≫ d ≅ n₁ ≫ n₂) {p : P ⟶ A} (φ : p ≅ e) {q : Q ⟶ R} (ψ : q ≅ d) :
    (Iso.refl _ ≪⊗≫
        whiskerLeftIso e' (whiskerLeftIso p
          (whiskerRightIso (varSrcLast η (varSrcFirst c θ) ≪⊗≫ Iso.refl (e' ≫ n₁ ≫ n₂ ≫ d')) (q ≫ d'))) ≪⊗≫
        whiskerRightIso (whiskerLeftIso e' (whiskerRightIso φ e' ≪≫ u') ≪≫ ρ_ e') (n₁ ≫ n₂ ≫ d' ≫ q ≫ d') ≪⊗≫
        whiskerLeftIso (e' ≫ n₁ ≫ n₂) (whiskerLeftIso d' (whiskerRightIso ψ d' ≪≫ ε) ≪≫ ρ_ d') ≪⊗≫ Iso.refl _ :
          e' ≫ p ≫ m ≫ q ≫ d' ≅ e' ≫ n₁ ≫ n₂ ≫ d') =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso e' (whiskerRightIso (whiskerRightIso φ (m ≫ q) ≪≫ whiskerLeftIso e (whiskerLeftIso m ψ) ≪≫ θ) d') ≪⊗≫
        Iso.refl _ := by
  have tri' := leftZigzag_inv_of_triangle u' c tri
  set pi₃ : m ≅ e' ≫ n₁ ≫ n₂ ≫ d' := varSrcLast η (varSrcFirst c θ) ≪⊗≫ Iso.refl (e' ≫ n₁ ≫ n₂ ≫ d') with hpi
  clear_value pi₃
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hε]
  calc _ = e' ◁ (p ◁ (pi₃.hom ▷ (q ≫ d')) ≫ φ.hom ▷ ((e' ≫ n₁ ≫ n₂ ≫ d') ≫ (q ≫ d'))) ⊗≫
          e' ◁ (u'.hom ▷ ((n₁ ≫ n₂ ≫ d') ≫ (q ≫ d'))) ⊗≫ (e' ≫ n₁ ≫ n₂ ≫ d') ◁ (ψ.hom ▷ d' ≫ η.inv) ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d')) ≫ e ◁ (pi₃.hom ▷ (q ≫ d'))) ⊗≫
          e' ◁ (u'.hom ▷ ((n₁ ≫ n₂ ≫ d') ≫ (q ≫ d'))) ⊗≫ (e' ≫ n₁ ≫ n₂ ≫ d') ◁ (ψ.hom ▷ d' ≫ η.inv) ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [whisker_exchange φ.hom (pi₃.hom ▷ (q ≫ d'))]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (pi₃.hom ▷ (q ≫ d'))) ⊗≫
          e' ◁ (u'.hom ▷ ((n₁ ≫ n₂ ≫ d') ≫ (q ≫ d')) ≫ 𝟙 P ◁ ((n₁ ≫ n₂ ≫ d') ◁ (ψ.hom ▷ d'))) ⊗≫
          (e' ≫ n₁ ≫ n₂ ≫ d') ◁ η.inv ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (pi₃.hom ▷ (q ≫ d'))) ⊗≫
          e' ◁ ((e ≫ e') ◁ ((n₁ ≫ n₂ ≫ d') ◁ (ψ.hom ▷ d')) ≫ u'.hom ▷ ((n₁ ≫ n₂ ≫ d') ≫ (d ≫ d'))) ⊗≫
          (e' ≫ n₁ ≫ n₂ ≫ d') ◁ η.inv ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [← whisker_exchange u'.hom ((n₁ ≫ n₂ ≫ d') ◁ (ψ.hom ▷ d'))]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫
          e' ◁ (e ◁ (pi₃.hom ▷ (q ≫ d') ≫ (e' ≫ n₁ ≫ n₂ ≫ d') ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (u'.hom ▷ ((n₁ ≫ n₂ ≫ d') ≫ (d ≫ d'))) ⊗≫ (e' ≫ n₁ ≫ n₂ ≫ d') ◁ η.inv ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d') ≫ pi₃.hom ▷ (d ≫ d'))) ⊗≫
          e' ◁ (u'.hom ▷ ((n₁ ≫ n₂ ≫ d') ≫ (d ≫ d'))) ⊗≫ (e' ≫ n₁ ≫ n₂ ≫ d') ◁ η.inv ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [← whisker_exchange pi₃.hom (ψ.hom ▷ d')]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ ((m ≫ d) ≫ (d' ≫ (d ≫ d'))))) ⊗≫
          e' ◁ ((e ≫ e') ◁ (θ.hom ▷ (d' ≫ (d ≫ d'))) ≫ u'.hom ▷ ((n₁ ≫ n₂) ≫ (d' ≫ (d ≫ d')))) ⊗≫
          (e' ≫ n₁ ≫ n₂ ≫ d') ◁ η.inv ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        simp only [hpi, bicategoricalIsoComp, varSrcFirst, varSrcLast, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ ((m ≫ d) ≫ (d' ≫ (d ≫ d'))))) ⊗≫
          e' ◁ (u'.hom ▷ ((e ≫ m ≫ d) ≫ (d' ≫ (d ≫ d'))) ≫ 𝟙 P ◁ (θ.hom ▷ (d' ≫ (d ≫ d')))) ⊗≫
          (e' ≫ n₁ ≫ n₂ ≫ d') ◁ η.inv ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [whisker_exchange u'.hom (θ.hom ▷ (d' ≫ (d ≫ d')))]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ ((m ≫ d) ≫ (d' ≫ (d ≫ d'))))) ⊗≫
          e' ◁ (u'.hom ▷ ((e ≫ m ≫ d) ≫ (d' ≫ (d ≫ d')))) ⊗≫
          ((e' ◁ (θ.hom ▷ d')) ▷ (d ≫ d') ≫ (e' ≫ (n₁ ≫ n₂) ≫ d') ◁ η.inv) ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ ((m ≫ d) ≫ (d' ≫ (d ≫ d'))))) ⊗≫
          e' ◁ (u'.hom ▷ ((e ≫ m ≫ d) ≫ (d' ≫ (d ≫ d')))) ⊗≫
          ((e' ≫ ((e ≫ m ≫ d) ≫ d')) ◁ η.inv ≫ (e' ◁ (θ.hom ▷ d')) ▷ 𝟙 Q) ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [← whisker_exchange (e' ◁ (θ.hom ▷ d')) η.inv]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ ((m ≫ d) ≫ (d' ≫ (d ≫ d'))))) ⊗≫
          e' ◁ (u'.hom ▷ (((e ≫ m ≫ d) ≫ d') ≫ (d ≫ d')) ≫ 𝟙 P ◁ (((e ≫ m ≫ d) ≫ d') ◁ η.inv)) ⊗≫
          e' ◁ (θ.hom ▷ d') ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ ((m ≫ d) ≫ (d' ≫ (d ≫ d'))))) ⊗≫
          e' ◁ ((e ≫ e') ◁ (((e ≫ m ≫ d) ≫ d') ◁ η.inv) ≫ u'.hom ▷ (((e ≫ m ≫ d) ≫ d') ≫ 𝟙 Q)) ⊗≫
          e' ◁ (θ.hom ▷ d') ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [← whisker_exchange u'.hom (((e ≫ m ≫ d) ≫ d') ◁ η.inv)]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (c.inv ▷ (((m ≫ d) ≫ d') ≫ (d ≫ d')) ≫ (e' ≫ e) ◁ (((m ≫ d) ≫ d') ◁ η.inv))) ⊗≫
          e' ◁ (u'.hom ▷ ((e ≫ m ≫ d) ≫ d')) ⊗≫ e' ◁ (θ.hom ▷ d') ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d')))) ⊗≫
          e' ◁ (e ◁ (𝟙 A ◁ (((m ≫ d) ≫ d') ◁ η.inv) ≫ c.inv ▷ (((m ≫ d) ≫ d') ≫ 𝟙 Q))) ⊗≫
          e' ◁ (u'.hom ▷ ((e ≫ m ≫ d) ≫ d')) ⊗≫ e' ◁ (θ.hom ▷ d') ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [← whisker_exchange c.inv (((m ≫ d) ≫ d') ◁ η.inv)]
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ (η.hom ▷ (d ≫ d') ≫ (d ≫ d') ◁ η.inv))) ⊗≫
          e' ◁ ((e ◁ c.inv ≫ (α_ e e' e).inv ≫ u'.hom ▷ e) ▷ ((m ≫ d) ≫ d')) ⊗≫
          e' ◁ (θ.hom ▷ d') ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        bicategory
    _ = e' ◁ (φ.hom ▷ (m ≫ (q ≫ d'))) ⊗≫ e' ◁ (e ◁ (m ◁ (ψ.hom ▷ d'))) ⊗≫
          e' ◁ (e ◁ (m ◁ ((λ_ (d ≫ d')).hom ≫ (ρ_ (d ≫ d')).inv))) ⊗≫
          e' ◁ (((ρ_ e).hom ≫ (λ_ e).inv) ▷ ((m ≫ d) ≫ d')) ⊗≫
          e' ◁ (θ.hom ▷ d') ⊗≫ 𝟙 (e' ≫ n₁ ≫ n₂ ≫ d') := by
        rw [unit_zigzag η, tri']
    _ = _ := by bicategory

end Cattrace.Bicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **`− ⊗ W`:** the tensorator `tensorRightComp₃` followed by `⊗(x ◁ (φ ▷ z ; ε) ; ρ_, 𝟙)` is `(x⊗U) ◁ (⊗(φ,𝟙) ▷ (z⊗U) ; ε^{⊗U}) ; ρ_`
with `ε^{⊗U} = whiskerRightEquivCounit ε W`. -/
theorem tensorRightComp₃_collapse {X Y Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} (φ : y ≅ y') {z : Z ⟶ Y} (ε : y' ≫ z ≅ 𝟙 Y) (W : B) :
    tensorRightComp₃ x y z W ≪≫
        (tensorFun B).map₂Iso (Iso.prod (whiskerLeftIso x (whiskerRightIso φ z ≪≫ ε) ≪≫ ρ_ x) (Iso.refl (𝟙 W))) =
      whiskerLeftIso (x ⊗ₘ 𝟙 W)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 W)))) (z ⊗ₘ 𝟙 W) ≪≫ whiskerRightEquivCounit ε W) ≪≫
        ρ_ (x ⊗ₘ 𝟙 W) := by
  have h := mapComp_collapse₃_hom (tensorRight W) x φ ε
  simp only [tensorRight_mapId] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, tensorRightComp₃, whiskerRightEquivCounit]
  exact h

/-- **`W ⊗ −`:** the tensorator `tensorLeftComp₃` followed by `⊗(𝟙, x ◁ (φ ▷ z ; ε) ; ρ_)` is `(U⊗x) ◁ (⊗(𝟙,φ) ▷ (U⊗z) ; ε^{U⊗}) ; ρ_`
with `ε^{U⊗} = whiskerLeftEquivCounit W ε`. -/
theorem tensorLeftComp₃_collapse (W : B) {X Y Z : B} (x : X ⟶ Y) {y y' : Y ⟶ Z} (φ : y ≅ y') {z : Z ⟶ Y} (ε : y' ≫ z ≅ 𝟙 Y) :
    tensorLeftComp₃ W x y z ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (whiskerLeftIso x (whiskerRightIso φ z ≪≫ ε) ≪≫ ρ_ x)) =
      whiskerLeftIso (𝟙 W ⊗ₘ x)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) φ)) (𝟙 W ⊗ₘ z) ≪≫ whiskerLeftEquivCounit W ε) ≪≫
        ρ_ (𝟙 W ⊗ₘ x) := by
  have h := mapComp_collapse₃_hom (tensorLeft W) x φ ε
  simp only [tensorLeft_mapComp_inv_eq, tensorLeft_mapId] at h
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, tensorLeftComp₃, whiskerLeftEquivCounit]
  exact h

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `refSSrcR b₂a` (`hexSSrc ⊗ U` gathered, then `refSSrc b₂a ⊗ 𝟙`) read letterwise: `⊗(b₂a,𝟙)` on the middle letter, then `εaU`. -/
theorem refSSrcR_eq (b₂a : Lb₂ B ≅ La B) :
    refSSrcR b₂a =
      whiskerLeftIso (Lā B ⊗ₘ 𝟙 I)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) (Lā B ⊗ₘ 𝟙 I) ≪≫ εaU) ≪≫ ρ_ _ :=
  tensorRightComp₃_collapse (Lā B) b₂a (assocUnit I I I).symm I

/-- `refSSrcL b₂a` (`U ⊗ hexSSrc` gathered, then `𝟙 ⊗ refSSrc b₂a`) read letterwise: `⊗(𝟙,b₂a)`, then `εUa`. -/
theorem refSSrcL_eq (b₂a : Lb₂ B ≅ La B) :
    refSSrcL b₂a =
      whiskerLeftIso (𝟙 I ⊗ₘ Lā B)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)) (𝟙 I ⊗ₘ Lā B) ≪≫ εUa) ≪≫ ρ_ _ :=
  tensorLeftComp₃_collapse I (Lā B) b₂a (assocUnit I I I).symm

/-- `refRSrcL b₂'ā` (`U ⊗ hexRSrc` gathered, then `𝟙 ⊗ refRSrc b₂'ā`) read letterwise: `⊗(𝟙,b₂'ā)`, then `εUā`. -/
theorem refRSrcL_eq (b₂'ā : Lb₂' B ≅ Lā B) :
    refRSrcL b₂'ā =
      whiskerLeftIso (𝟙 I ⊗ₘ La B)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) (𝟙 I ⊗ₘ La B) ≪≫ εUā) ≪≫ ρ_ _ :=
  tensorLeftComp₃_collapse I (La B) b₂'ā (assocCounit I I I)

/-- `refRSrcR b₂'ā` (`hexRSrc ⊗ U` gathered, then `refRSrc b₂'ā ⊗ 𝟙`) read letterwise: `⊗(b₂'ā,𝟙)`, then `εāU`. -/
theorem refRSrcR_eq (b₂'ā : Lb₂' B ≅ Lā B) :
    refRSrcR b₂'ā =
      whiskerLeftIso (La B ⊗ₘ 𝟙 I)
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))) (La B ⊗ₘ 𝟙 I) ≪≫ εāU) ≪≫ ρ_ _ :=
  tensorRightComp₃_collapse (La B) b₂'ā (assocCounit I I I) I

/-! ### The two references of `wP` agree -/

/-- **`ρP b₂a = ρP' b₂a`, given the left triangle identity of the whiskered equivalence `a⊗U ⊣ a•⊗U`** (unit `εaU⁻¹`, counit
`whiskerRightEquivCounit (assocCounit I I I) I`): `fR1 ≪≫ ρR1 b₂a` (insert `π₃`, collapse through `b₂a`) is the `refR₂Tgt`-route
(`b₂a` on both letters, then `π`) — `insertCollapse_eq` at the pentagonator, the rest structural glue. -/
theorem ρP_eq_ρP'_of_triangle (b₂a : Lb₂ B ≅ La B)
    (tri : εaU.inv ▷ (La B ⊗ₘ 𝟙 I) ≫ (α_ (La B ⊗ₘ 𝟙 I) (Lā B ⊗ₘ 𝟙 I) (La B ⊗ₘ 𝟙 I)).hom ≫
        (La B ⊗ₘ 𝟙 I) ◁ (whiskerRightEquivCounit (assocCounit I I I) I).hom =
      (λ_ (La B ⊗ₘ 𝟙 I)).hom ≫ (ρ_ (La B ⊗ₘ 𝟙 I)).inv) :
    ρP b₂a = ρP' b₂a := by
  have hε : εUa.hom = (whiskerLeftEquivUnit I (assocUnit I I I)).inv := by
    simp only [εUa, whiskerLeftEquivCounit, whiskerLeftEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  have h := congrArg Iso.hom (insertCollapse_eq εaU (whiskerRightEquivCounit (assocCounit I I I) I) tri
    (whiskerLeftEquivUnit I (assocUnit I I I)) εUa hε (pentagonator I I I I)
    ((tensorFun B).map₂Iso (Iso.prod b₂a (Iso.refl (𝟙 I)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂a)))
  unfold ρP ρP' fR1 ρR1 pentVar₃ refR₂Tgt σP
  rw [refSSrcR_eq, refSSrcL_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h ⊢
  refine Eq.trans ?_ (Eq.trans h ?_)
  · bicategory
  · bicategory

/-! ### The junction class at `wP` vanishes -/

/-- **`jP = 0`** for any chain data `ε₁`, given the left triangle identity of `a⊗U ⊣ a•⊗U` (hypothesis form). -/
theorem jP_eq_refl_of_triangle (b₂a : Lb₂ B ≅ La B) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _)
    (tri : εaU.inv ▷ (La B ⊗ₘ 𝟙 I) ≫ (α_ (La B ⊗ₘ 𝟙 I) (Lā B ⊗ₘ 𝟙 I) (La B ⊗ₘ 𝟙 I)).hom ≫
        (La B ⊗ₘ 𝟙 I) ◁ (whiskerRightEquivCounit (assocCounit I I I) I).hom =
      (λ_ (La B ⊗ₘ 𝟙 I)).hom ≫ (ρ_ (La B ⊗ₘ 𝟙 I)).inv) :
    jP b₂a ε₁ = Iso.refl _ := by
  unfold jP
  rw [ρP_eq_ρP'_of_triangle b₂a tri]
  exact relClass_refl ε₁ (ρP' b₂a)

/-- **`jP = 0`** for any chain data: the triangle identity is the landed `whiskerRightEquiv_assocUnit_assocCounit_left`
(`AssocEquivTriangles`, DS; unit `whiskerRightEquivUnit (assocUnit I I I) I = εaU⁻¹`, counit `whiskerRightEquivCounit (assocCounit I I I) I`). -/
theorem jP_eq_refl (b₂a : Lb₂ B ≅ La B) {W₁' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) :
    jP b₂a ε₁ = Iso.refl _ := by
  refine jP_eq_refl_of_triangle b₂a ε₁ ?_
  have h := whiskerRightEquiv_assocUnit_assocCounit_left I I I I
  have hu : εaU.inv = (whiskerRightEquivUnit (assocUnit I I I) I).hom := by
    simp only [εaU, whiskerRightEquivCounit, whiskerRightEquivUnit, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  rw [hu]
  exact h

/-- `jP = 0` at the pinned data of `H_W_at` (`b₂aTriv β`, `εW₁`). -/
theorem jP_at (β : Lb B ≅ 𝟙 (I ⊗ I)) : jP (b₂aTriv β) εW₁ = Iso.refl _ := jP_eq_refl (b₂aTriv β) εW₁

end Cattrace.BraidedMonoidalBicategory.Shuffle22
