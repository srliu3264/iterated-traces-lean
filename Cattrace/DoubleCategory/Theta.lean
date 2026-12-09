import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.UnitorsEqual
import Cattrace.DoubleCategory.Functor

/-!
# The canonical isomorphism `θ` between two companions

DAG node `shulman_symmetric_3_8`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.8
(`thm:theta`, statement lines 704-719, proof lines 721-780). Let `f : A ⟶ B` be a vertical
1-morphism of a double category and `(f̂, ε, η)`, `(f̂', ε', η')` two companions of `f`
(`Cattrace.DoubleCategory.Companion`). Then there is a unique globular isomorphism
`θ_{f̂,f̂'} : f̂ ≅ f̂'` such that (3.9), Shulman's (eq:comp-iso), lines 709-718:
`η` then `θ_{f̂,f̂'}` then `ε'` equals the unit square `U_f`. Explicitly (Shulman's (eq:theta),
line 735, with the unit isomorphisms that his strict convention suppresses written out, as the
node states): `θ_{f̂,f̂'} = l_{f̂}⁻¹` then `(η' ⊙ₘ ε)` then `r_{f̂'}`, where `η' ⊙ₘ ε : U_A ⊙ f̂ → f̂' ⊙ U_B`
is the horizontal composite of `η' : U_A → f̂'` (over `(𝟙 A, f)`) and `ε : f̂ → U_B` (over
`(f, 𝟙 B)`), a globular square, and `l_{f̂} : U_A ⊙ f̂ ≅ f̂`, `r_{f̂'} : f̂' ⊙ U_B ≅ f̂'` are the unitors;
its inverse is `θ_{f̂',f̂}`, the same composite with the roles exchanged.

* `Companion.thetaHom c c'` is this composite, a globular square `c.hat → c'.hat`;
  `Companion.theta c c' : GlobularIso c.hat c'.hat` bundles it with `thetaHom c' c` as inverse
  and the two inverse equations (`thetaHom_hom_inv_id`).
* `Companion.thetaHom_spec` is (3.9); `Companion.thetaHom_unique` the uniqueness; the corollaries
  `thetaHom_self` (Shulman Lemma 3.10, `θ_{f̂,f̂} = 1`, node `shulman_symmetric_3_10`) and
  `thetaHom_trans` (Lemma 3.11, `θ_{f̂,f̂''} = θ_{f̂,f̂'}` then `θ_{f̂',f̂''}`, node
  `shulman_symmetric_3_11`) are proved here too, since they fall out of the same two computations.

## The proofs, in the weak setting

Shulman proves the lemma with the unit isomorphisms suppressed. Here they are present, so each
of his equations between pastings becomes a chain of the axioms of `Cattrace.DoubleCategory`:
the interchange law `hcompSq_vcomp`, the naturality of `l` and `r` in all squares, the
companion equations (C1) `vcomp_eq` and (C2) `hcomp_eq`, and one general fact about double
categories that the strict convention hides: the two unitors of the unit 1-cell agree,
`l_{U_A} = r_{U_A}` (`leftUnitor_unit_eq_rightUnitor_unit` of the module
`Cattrace.DoubleCategory.UnitorsEqual`, node `lem_double_category_unitors_equal`, the
double-categorical form of Mathlib's `Bicategory.unitors_equal`; a named `sorry` there). The two rearrangements that carry everything are
`η_vcomp_thetaHom` (`η` then `θ_{f̂,f̂'}` `= l_{U_A}⁻¹` then `(η' ⊙ₘ U_f)` then `r_{f̂'}`) and
`thetaHom_vcomp_ε` (`θ_{f̂,f̂'}` then `ε'` `= l_{f̂}⁻¹` then `(U_f ⊙ₘ ε)` then `r_{U_B}`), both by the
interchange law, one (C1) and one unitor naturality.

Conventions are those of `Cattrace.DoubleCategory.Basic` and `Companion`: `vcomp α β hf hg` is
"`α` then `β`" over the boundary named by the proofs `hf`, `hg`; `gcomp` the same for globular
squares; `α ⊙ₘ β` the horizontal composite of squares, in diagrammatic order.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

section GlobularIsoCalculus

/-! Cancellation of globular isomorphisms against squares of any boundary: the small calculus that
the proofs below use in place of Mathlib's `cancel_epi`/`cancel_mono`, which the witnessed `vcomp`
does not have. -/

variable {A B A' B' : D₀}

/-- `GlobularIso.inv_hom_id` with the composite written as `vcomp`. -/
theorem GlobularIso.inv_hom_id' {M N : Hor A B} (i : GlobularIso M N) :
    vcomp i.inv i.hom (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) = idSq N :=
  i.inv_hom_id

/-- `GlobularIso.hom_inv_id` with the composite written as `vcomp`. -/
theorem GlobularIso.hom_inv_id' {M N : Hor A B} (i : GlobularIso M N) :
    vcomp i.hom i.inv (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) = idSq M :=
  i.hom_inv_id

/-- Left cancellation: `i⁻¹` then `(i` then `x)` is `x`. -/
theorem GlobularIso.inv_vcomp_hom_vcomp {M N : Hor A B} (i : GlobularIso M N) {f : A ⟶ A'}
    {g : B ⟶ B'} {P : Hor A' B'} (x : Sq f g N P) :
    vcomp i.inv (vcomp i.hom x (Category.id_comp f) (Category.id_comp g))
      (Category.id_comp f) (Category.id_comp g) = x := by
  rw [← vcomp_assoc i.inv i.hom x (Category.id_comp _) (Category.id_comp _) (Category.id_comp f)
    (Category.id_comp g) (Category.id_comp f) (Category.id_comp g) (Category.id_comp f)
    (Category.id_comp g), i.inv_hom_id', id_vcomp]

/-- Left cancellation: `i` then `(i⁻¹` then `x)` is `x`. -/
theorem GlobularIso.hom_vcomp_inv_vcomp {M N : Hor A B} (i : GlobularIso M N) {f : A ⟶ A'}
    {g : B ⟶ B'} {P : Hor A' B'} (x : Sq f g M P) :
    vcomp i.hom (vcomp i.inv x (Category.id_comp f) (Category.id_comp g))
      (Category.id_comp f) (Category.id_comp g) = x := by
  rw [← vcomp_assoc i.hom i.inv x (Category.id_comp _) (Category.id_comp _) (Category.id_comp f)
    (Category.id_comp g) (Category.id_comp f) (Category.id_comp g) (Category.id_comp f)
    (Category.id_comp g), i.hom_inv_id', id_vcomp]

/-- Right cancellation: `(x` then `i)` then `i⁻¹` is `x`. -/
theorem GlobularIso.vcomp_hom_vcomp_inv {M N : Hor A' B'} (i : GlobularIso M N) {f : A ⟶ A'}
    {g : B ⟶ B'} {P : Hor A B} (x : Sq f g P M) :
    vcomp (vcomp x i.hom (Category.comp_id f) (Category.comp_id g)) i.inv
      (Category.comp_id f) (Category.comp_id g) = x := by
  rw [vcomp_assoc x i.hom i.inv (Category.comp_id f) (Category.comp_id g) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id f) (Category.comp_id g) (Category.comp_id f)
    (Category.comp_id g), i.hom_inv_id', vcomp_id]

/-- Right cancellation: `(x` then `i⁻¹)` then `i` is `x`. -/
theorem GlobularIso.vcomp_inv_vcomp_hom {M N : Hor A' B'} (i : GlobularIso M N) {f : A ⟶ A'}
    {g : B ⟶ B'} {P : Hor A B} (x : Sq f g P N) :
    vcomp (vcomp x i.inv (Category.comp_id f) (Category.comp_id g)) i.hom
      (Category.comp_id f) (Category.comp_id g) = x := by
  rw [vcomp_assoc x i.inv i.hom (Category.comp_id f) (Category.comp_id g) (Category.id_comp _)
    (Category.id_comp _) (Category.comp_id f) (Category.comp_id g) (Category.comp_id f)
    (Category.comp_id g), i.inv_hom_id', vcomp_id]

/-- The mate of a naturality square: from `x` then `j = i` then `y` (for globular isomorphisms
`i : M ≅ N`, `j : M' ≅ N'` and squares `x : M → M'`, `y : N → N'` over `(f, g)`) follows
`i⁻¹` then `x = y` then `j⁻¹`. -/
theorem GlobularIso.inv_vcomp_eq_vcomp_inv {M N : Hor A B} {M' N' : Hor A' B'}
    (i : GlobularIso M N) (j : GlobularIso M' N') {f : A ⟶ A'} {g : B ⟶ B'} {x : Sq f g M M'}
    {y : Sq f g N N'}
    (h : vcomp x j.hom (Category.comp_id f) (Category.comp_id g) =
      vcomp i.hom y (Category.id_comp f) (Category.id_comp g)) :
    vcomp i.inv x (Category.id_comp f) (Category.id_comp g) =
      vcomp y j.inv (Category.comp_id f) (Category.comp_id g) := by
  rw [← i.inv_vcomp_hom_vcomp (vcomp y j.inv (Category.comp_id f) (Category.comp_id g)),
    ← vcomp_assoc i.hom y j.inv (Category.id_comp f) (Category.id_comp g) (Category.comp_id f)
      (Category.comp_id g) (Category.comp_id f) (Category.comp_id g) (Category.id_comp f)
      (Category.id_comp g), ← h, j.vcomp_hom_vcomp_inv]

end GlobularIsoCalculus

/-- The inverse form of `leftUnitor_unit_eq_rightUnitor_unit`: `l_{U_A}⁻¹ = r_{U_A}⁻¹`. -/
theorem leftUnitor_unit_inv_eq_rightUnitor_unit_inv (A : D₀) :
    (leftUnitor (unit A)).inv = (rightUnitor (unit A)).inv := by
  have h := leftUnitor_unit_eq_rightUnitor_unit A
  rw [← (leftUnitor (unit A)).inv_vcomp_hom_vcomp (rightUnitor (unit A)).inv, h,
    (rightUnitor (unit A)).hom_inv_id', vcomp_id]

section GlobularCalculus

/-! The calculus of globular squares used by the uniqueness proof: cancellation of globular
isomorphisms in `gcomp` form, the interchange law for globular squares, the unitor naturalities
for globular squares, and the two "unitor blocks" that the triangle and `l_{U} = r_{U}` collapse.
General facts about double categories, kept here until a home of their own is landed; the
interchange law for globular squares itself is `hcompSq_gcomp` of `Cattrace.DoubleCategory.Functor`. -/

variable {A B : D₀}

/-- `i⁻¹` then `(i` then `x) = x` for globular squares. -/
theorem GlobularIso.inv_gcomp_hom_gcomp {M N P : Hor A B} (i : GlobularIso M N)
    (x : Sq (𝟙 A) (𝟙 B) N P) : gcomp i.inv (gcomp i.hom x) = x := by
  rw [← gcomp_assoc, i.inv_hom_id, id_gcomp]

/-- `i` then `(i⁻¹` then `x) = x` for globular squares. -/
theorem GlobularIso.hom_gcomp_inv_gcomp {M N P : Hor A B} (i : GlobularIso M N)
    (x : Sq (𝟙 A) (𝟙 B) M P) : gcomp i.hom (gcomp i.inv x) = x := by
  rw [← gcomp_assoc, i.hom_inv_id, id_gcomp]

/-- `(x` then `i)` then `i⁻¹ = x` for globular squares. -/
theorem GlobularIso.gcomp_hom_gcomp_inv {M N P : Hor A B} (i : GlobularIso M N)
    (x : Sq (𝟙 A) (𝟙 B) P M) : gcomp (gcomp x i.hom) i.inv = x := by
  rw [gcomp_assoc, i.hom_inv_id, gcomp_id]

/-- `(x` then `i⁻¹)` then `i = x` for globular squares. -/
theorem GlobularIso.gcomp_inv_gcomp_hom {M N P : Hor A B} (i : GlobularIso M N)
    (x : Sq (𝟙 A) (𝟙 B) P N) : gcomp (gcomp x i.inv) i.hom = x := by
  rw [gcomp_assoc, i.inv_hom_id, gcomp_id]

/-- From `x` then `i = y` follows `x = y` then `i⁻¹`. -/
theorem GlobularIso.eq_gcomp_inv_of_gcomp_hom_eq {M N P : Hor A B} (i : GlobularIso M N)
    {x : Sq (𝟙 A) (𝟙 B) P M} {y : Sq (𝟙 A) (𝟙 B) P N} (h : gcomp x i.hom = y) :
    x = gcomp y i.inv := by
  rw [← h, i.gcomp_hom_gcomp_inv]

/-- From `y = i` then `x` follows `i⁻¹` then `y = x`. -/
theorem GlobularIso.gcomp_inv_eq_of_eq_gcomp_hom {M N P : Hor A B} (i : GlobularIso M N)
    {x : Sq (𝟙 A) (𝟙 B) N P} {y : Sq (𝟙 A) (𝟙 B) M P} (h : y = gcomp i.hom x) :
    gcomp i.inv y = x := by
  rw [h, i.inv_gcomp_hom_gcomp]

/-- The interchange law when the outer boundaries are identities, with the composite written as
`gcomp`: `(α` then `α') ⊙ₘ (β` then `β') = (α ⊙ₘ β)` then `(α' ⊙ₘ β')` for `α : M₁ → N₁` over
`(𝟙 A, g)`, `β : M₂ → N₂` over `(g, 𝟙 C)`, `α'` over `(𝟙 A, g')`, `β'` over `(g', 𝟙 C)`. -/
theorem hcompSq_vcomp_gcomp {B' B'' C : D₀} {g : B ⟶ B'} {g' : B' ⟶ B''} {g'' : B ⟶ B''}
    {M₁ : Hor A B} {N₁ : Hor A B'} {P₁ : Hor A B''} {M₂ : Hor B C} {N₂ : Hor B' C} {P₂ : Hor B'' C}
    (α : Sq (𝟙 A) g M₁ N₁) (β : Sq g (𝟙 C) M₂ N₂) (α' : Sq (𝟙 A) g' N₁ P₁) (β' : Sq g' (𝟙 C) N₂ P₂)
    (hg : g ≫ g' = g'') :
    hcompSq (vcomp α α' (Category.id_comp (𝟙 A)) hg) (vcomp β β' hg (Category.id_comp (𝟙 C))) =
      gcomp (hcompSq α β) (hcompSq α' β') :=
  hcompSq_vcomp α β α' β' (Category.id_comp (𝟙 A)) hg (Category.id_comp (𝟙 C))

/-- The naturality of `r` for a globular square, in `gcomp` form. -/
theorem rightUnitor_naturality_g {M N : Hor A B} (θ : Sq (𝟙 A) (𝟙 B) M N) :
    gcomp (hcompSq θ (unitSq (𝟙 B))) (rightUnitor N).hom = gcomp (rightUnitor M).hom θ :=
  rightUnitor_naturality θ

/-- The naturality of `l` for a globular square, in `gcomp` form. -/
theorem leftUnitor_naturality_g {M N : Hor A B} (θ : Sq (𝟙 A) (𝟙 B) M N) :
    gcomp (hcompSq (unitSq (𝟙 A)) θ) (leftUnitor N).hom = gcomp (leftUnitor M).hom θ :=
  leftUnitor_naturality θ

/-- The triangle solved for `1_M ⊙ₘ l_N`: `a⁻¹` then `(r_M ⊙ₘ 1_N) = 1_M ⊙ₘ l_N`. -/
theorem associator_inv_gcomp_rightUnitor_hcompSq {C : D₀} (M : Hor A B) (N : Hor B C) :
    gcomp (associator M (unit B) N).inv (hcompSq (rightUnitor M).hom (idSq N)) =
      hcompSq (idSq M) (leftUnitor N).hom :=
  (associator M (unit B) N).gcomp_inv_eq_of_eq_gcomp_hom (triangle M N).symm

/-- The left unitor block: `(l_{U_A}⁻¹ ⊙ₘ 1_M)` then `a_{U_A,U_A,M}` then `(1_{U_A} ⊙ₘ l_M)` is the
identity of `U_A ⊙ M` (the triangle for `(U_A, M)` and `l_{U_A} = r_{U_A}`), stated against any
continuation `X`. -/
theorem leftUnitor_block {M N : Hor A B} (X : Sq (𝟙 A) (𝟙 B) (unit A ⊙ M) N) :
    gcomp (hcompSq (leftUnitor (unit A)).inv (idSq M)) (gcomp (associator (unit A) (unit A) M).hom
      (gcomp (hcompSq (idSq (unit A)) (leftUnitor M).hom) X)) = X := by
  rw [← gcomp_assoc (associator (unit A) (unit A) M).hom, triangle, ← gcomp_assoc, ← hcompSq_gcomp,
    ← leftUnitor_unit_eq_rightUnitor_unit, (leftUnitor (unit A)).inv_hom_id, gcomp_id, hcompSq_id,
    id_gcomp]

/-- The right unitor block: `(1_M ⊙ₘ l_{U_B}⁻¹)` then `a_{M,U_B,U_B}⁻¹` then `(r_M ⊙ₘ 1_{U_B})` is the
identity of `M ⊙ U_B` (the triangle for `(M, U_B)`), stated against any continuation `Y`. -/
theorem rightUnitor_block {M N : Hor A B} (Y : Sq (𝟙 A) (𝟙 B) (M ⊙ unit B) N) :
    gcomp (hcompSq (idSq M) (leftUnitor (unit B)).inv) (gcomp (associator M (unit B) (unit B)).inv
      (gcomp (hcompSq (rightUnitor M).hom (idSq (unit B))) Y)) = Y := by
  rw [← gcomp_assoc (associator M (unit B) (unit B)).inv, associator_inv_gcomp_rightUnitor_hcompSq,
    ← gcomp_assoc, ← hcompSq_gcomp, gcomp_id, (leftUnitor (unit B)).inv_hom_id, hcompSq_id, id_gcomp]

end GlobularCalculus

namespace Companion

variable {A B : D₀} {f : A ⟶ B}

/-- The underlying globular square of the canonical isomorphism `θ_{f̂,f̂'} : f̂ → f̂'` between two
companions `c = (f̂, ε, η)` and `c' = (f̂', ε', η')` of `f` (Shulman, Lemma 3.8, the composite
(eq:theta), line 735, with the unitors written out as the node states): `l_{f̂}⁻¹` then `(η' ⊙ₘ ε)`
then `r_{f̂'}`, where `η' ⊙ₘ ε : U_A ⊙ f̂ → f̂' ⊙ U_B` is the horizontal composite of `η' : U_A → f̂'`
(over `(𝟙 A, f)`) and `ε : f̂ → U_B` (over `(f, 𝟙 B)`). It is the `hom` of `Companion.theta c c'`;
its inverse is `thetaHom c' c`. -/
def thetaHom (c c' : Companion f) : Sq (𝟙 A) (𝟙 B) c.hat c'.hat :=
  gcomp (gcomp (leftUnitor c.hat).inv (hcompSq c'.η c.ε)) (rightUnitor c'.hat).hom

/-- Shulman, Lemma 3.10 (`thm:theta-id`, node `shulman_symmetric_3_10`): `θ_{f̂,f̂} = 1_{f̂}`. "This is
the second equation (3.2)": by (C2), `η ⊙ₘ ε = l_{f̂}` then `r_{f̂}⁻¹`, so `θ_{f̂,f̂} = l⁻¹` then `l` then
`r⁻¹` then `r = 1`. -/
theorem thetaHom_self (c : Companion f) : thetaHom c c = idSq c.hat := by
  unfold thetaHom
  rw [c.hcomp_eq]
  simp only [gcomp]
  rw [(leftUnitor c.hat).inv_vcomp_hom_vcomp, (rightUnitor c.hat).inv_hom_id']

/-- The first rearrangement: `η` then `θ_{f̂,f̂'}` equals `l_{U_A}⁻¹` then `(η' ⊙ₘ U_f)` then `r_{f̂'}`, as
squares `U_A → f̂'` over `(𝟙 A, f)`. Proof: `η` then `l_{f̂}⁻¹ = l_{U_A}⁻¹` then `(U_{1_A} ⊙ₘ η)` (the mate
of the naturality of `l` for `η`), and `(U_{1_A} ⊙ₘ η)` then `(η' ⊙ₘ ε) = (U_{1_A}` then `η') ⊙ₘ (η` then
`ε) = η' ⊙ₘ U_f` by the interchange law, `U_{1_A} = 1_{U_A}` and (C1) for `c`. -/
theorem η_vcomp_thetaHom (c c' : Companion f) :
    vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f) =
      vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c'.η (unitSq f))
        (Category.id_comp (𝟙 A)) (Category.id_comp f)) (rightUnitor c'.hat).hom
        (Category.comp_id (𝟙 A)) (Category.comp_id f) := by
  have hl := (leftUnitor (unit A)).inv_vcomp_eq_vcomp_inv (leftUnitor c.hat)
    (x := hcompSq (unitSq (𝟙 A)) c.η) (y := c.η) (leftUnitor_naturality c.η)
  unfold thetaHom
  simp only [gcomp]
  rw [← vcomp_assoc c.η (vcomp (leftUnitor c.hat).inv (hcompSq c'.η c.ε) (Category.id_comp _)
      (Category.id_comp _)) (rightUnitor c'.hat).hom (Category.id_comp (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.comp_id (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.comp_id f),
    ← vcomp_assoc c.η (leftUnitor c.hat).inv (hcompSq c'.η c.ε) (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.comp_id f),
    ← hl,
    vcomp_assoc (leftUnitor (unit A)).inv (hcompSq (unitSq (𝟙 A)) c.η) (hcompSq c'.η c.ε)
      (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp f),
    ← hcompSq_vcomp (unitSq (𝟙 A)) c.η c'.η c.ε (Category.id_comp (𝟙 A)) (Category.id_comp f)
      (Category.comp_id f),
    unitSq_id, id_vcomp, c.vcomp_eq]

/-- The second rearrangement: `θ_{f̂,f̂'}` then `ε'` equals `l_{f̂}⁻¹` then `(U_f ⊙ₘ ε)` then `r_{U_B}`, as
squares `f̂ → U_B` over `(f, 𝟙 B)`. Proof: `r_{f̂'}` then `ε' = (ε' ⊙ₘ U_{1_B})` then `r_{U_B}` (the
naturality of `r` for `ε'`), and `(η' ⊙ₘ ε)` then `(ε' ⊙ₘ U_{1_B}) = (η'` then `ε') ⊙ₘ (ε` then
`U_{1_B}) = U_f ⊙ₘ ε` by the interchange law, (C1) for `c'` and `U_{1_B} = 1_{U_B}`. -/
theorem thetaHom_vcomp_ε (c c' : Companion f) :
    vcomp (thetaHom c c') c'.ε (Category.id_comp f) (Category.comp_id (𝟙 B)) =
      vcomp (vcomp (leftUnitor c.hat).inv (hcompSq (unitSq f) c.ε)
        (Category.id_comp f) (Category.id_comp (𝟙 B))) (rightUnitor (unit B)).hom
        (Category.comp_id f) (Category.comp_id (𝟙 B)) := by
  have hr := rightUnitor_naturality c'.ε
  unfold thetaHom
  simp only [gcomp]
  rw [vcomp_assoc (vcomp (leftUnitor c.hat).inv (hcompSq c'.η c.ε) (Category.id_comp _)
      (Category.id_comp _)) (rightUnitor c'.hat).hom c'.ε (Category.id_comp (𝟙 A))
      (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 B)) (Category.id_comp f)
      (Category.comp_id (𝟙 B)) (Category.id_comp f) (Category.comp_id (𝟙 B)),
    ← hr,
    ← vcomp_assoc (vcomp (leftUnitor c.hat).inv (hcompSq c'.η c.ε) (Category.id_comp _)
      (Category.id_comp _)) (hcompSq c'.ε (unitSq (𝟙 B))) (rightUnitor (unit B)).hom
      (Category.id_comp f) (Category.comp_id (𝟙 B)) (Category.comp_id f) (Category.comp_id (𝟙 B))
      (Category.comp_id f) (Category.comp_id (𝟙 B)) (Category.id_comp f) (Category.comp_id (𝟙 B)),
    vcomp_assoc (leftUnitor c.hat).inv (hcompSq c'.η c.ε) (hcompSq c'.ε (unitSq (𝟙 B)))
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.comp_id (𝟙 B))
      (Category.id_comp f) (Category.comp_id (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 B)),
    ← hcompSq_vcomp c'.η c.ε c'.ε (unitSq (𝟙 B)) (Category.id_comp f) (Category.comp_id f)
      (Category.id_comp (𝟙 B)),
    c'.vcomp_eq, unitSq_id, vcomp_id]

/-- The first rearrangement in general: for a square `φ : U_A → N` over `(𝟙 A, f)` and a square
`ψ : N → U_B` over `(f, 𝟙 B)` with `φ` then `ψ = U_f`, and any companion `c''` of `f`, `φ` then
`(l_N⁻¹` then `(η'' ⊙ₘ ψ)` then `r_{f̂''}) = l_{U_A}⁻¹` then `(η'' ⊙ₘ U_f)` then `r_{f̂''}`. The proof is that
of `η_vcomp_thetaHom` (the case `φ = η`, `ψ = ε`); the uniqueness proof applies it to `φ = η` then
`θ`, `ψ = ε'`. -/
theorem vcomp_gcomp_of_vcomp_eq_unitSq {N : Hor A B} (φ : Sq (𝟙 A) f (unit A) N)
    (ψ : Sq f (𝟙 B) N (unit B))
    (hφψ : vcomp φ ψ (Category.id_comp f) (Category.comp_id f) = unitSq f) (c'' : Companion f) :
    vcomp φ (gcomp (gcomp (leftUnitor N).inv (hcompSq c''.η ψ)) (rightUnitor c''.hat).hom)
      (Category.id_comp (𝟙 A)) (Category.comp_id f) =
      vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c''.η (unitSq f))
        (Category.id_comp (𝟙 A)) (Category.id_comp f)) (rightUnitor c''.hat).hom
        (Category.comp_id (𝟙 A)) (Category.comp_id f) := by
  have hl := (leftUnitor (unit A)).inv_vcomp_eq_vcomp_inv (leftUnitor N)
    (x := hcompSq (unitSq (𝟙 A)) φ) (y := φ) (leftUnitor_naturality φ)
  simp only [gcomp]
  rw [← vcomp_assoc φ (vcomp (leftUnitor N).inv (hcompSq c''.η ψ) (Category.id_comp _)
      (Category.id_comp _)) (rightUnitor c''.hat).hom (Category.id_comp (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.comp_id (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.comp_id f),
    ← vcomp_assoc φ (leftUnitor N).inv (hcompSq c''.η ψ) (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.comp_id f),
    ← hl,
    vcomp_assoc (leftUnitor (unit A)).inv (hcompSq (unitSq (𝟙 A)) φ) (hcompSq c''.η ψ)
      (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp f),
    ← hcompSq_vcomp (unitSq (𝟙 A)) φ c''.η ψ (Category.id_comp (𝟙 A)) (Category.id_comp f)
      (Category.comp_id f),
    unitSq_id, id_vcomp, hφψ]

/-- The key identity behind (3.9), the inverse laws and Lemma 3.11: for three companions `c`, `c'`,
`c''` of `f`, `η` then `(θ_{f̂,f̂'}` then `θ_{f̂',f̂''})` then `ε''` is `U_f`. Proof: by the two
rearrangements, `η` then `θ_{f̂,f̂'} = l_{U_A}⁻¹` then `(η' ⊙ₘ U_f)` then `r_{f̂'} = l_{U_A}⁻¹` then `r_{U_A}`
then `η'` (naturality of `r` for `η'`) `= η'` (`l_{U_A} = r_{U_A}`), and `θ_{f̂',f̂''}` then `ε'' =
l_{f̂'}⁻¹` then `(U_f ⊙ₘ ε')` then `r_{U_B} = ε'` then `l_{U_B}⁻¹` then `r_{U_B}` (the mate of the
naturality of `l` for `ε'`) `= ε'`; and `η'` then `ε' = U_f` is (C1) for `c'`. -/
theorem η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε (c c' c'' : Companion f) :
    vcomp (vcomp c.η (gcomp (thetaHom c c') (thetaHom c' c'')) (Category.id_comp (𝟙 A))
      (Category.comp_id f)) c''.ε (Category.id_comp f) (Category.comp_id f) = unitSq f := by
  have hl' := (leftUnitor c'.hat).inv_vcomp_eq_vcomp_inv (leftUnitor (unit B))
    (x := hcompSq (unitSq f) c'.ε) (y := c'.ε) (leftUnitor_naturality c'.ε)
  simp only [gcomp]
  rw [← vcomp_assoc c.η (thetaHom c c') (thetaHom c' c'') (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.comp_id f),
    vcomp_assoc (vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f))
      (thetaHom c' c'') c''.ε (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.id_comp f)
      (Category.comp_id (𝟙 B)) (Category.id_comp f) (Category.comp_id f) (Category.id_comp f)
      (Category.comp_id f),
    η_vcomp_thetaHom, thetaHom_vcomp_ε,
    vcomp_assoc (leftUnitor (unit A)).inv (hcompSq c'.η (unitSq f)) (rightUnitor c'.hat).hom
      (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.comp_id (𝟙 A)) (Category.comp_id f)
      (Category.comp_id (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp f),
    rightUnitor_naturality c'.η, ← leftUnitor_unit_eq_rightUnitor_unit A,
    (leftUnitor (unit A)).inv_vcomp_hom_vcomp, hl', leftUnitor_unit_inv_eq_rightUnitor_unit_inv B,
    (rightUnitor (unit B)).vcomp_inv_vcomp_hom, c'.vcomp_eq]

/-- Shulman's equation (3.9) (`eq:comp-iso`, lines 709-718): `η` then `θ_{f̂,f̂'}` then `ε'` is the unit
square `U_f`, as squares `U_A → U_B` over `(f, f)`. "Two applications of the first equation (3.2)
shows that this indeed satisfies (3.9)" (lines 747-754); here the case `c'' = c'` of
`η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε` with `θ_{f̂',f̂'} = 1` (Lemma 3.10). -/
theorem thetaHom_spec (c c' : Companion f) :
    vcomp (vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f) (Category.comp_id f) = unitSq f := by
  have h := η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε c c' c'
  simp only [gcomp] at h
  rwa [thetaHom_self, vcomp_id] at h

/-- Uniqueness in Shulman's Lemma 3.8 (lines 721-746): a globular square `θ : f̂ → f̂'` with (3.9),
`η` then `θ` then `ε' = U_f`, is `θ_{f̂,f̂'}`.

Proof (Shulman's, "composing (3.9) on the left with `η'` and on the right with `ε`, and using the
second equation (3.2)", with the unit isomorphisms and associators of the weak setting written
out): (i) by (C2) for `c` and the naturality of `r` for `θ`, `θ = l_{f̂}⁻¹` then `(η ⊙ₘ ε)` then `r_{f̂}`
then `θ = l_{f̂}⁻¹` then `((η` then `θ) ⊙ₘ ε)` then `r_{f̂'}` (interchange law, `ε` then `U_{1_B} = ε`);
(ii) by (C2) for `c'`, the naturality of `l` for the square `η` then `θ : U_A → f̂'` over `(𝟙 A, f)`, the
interchange law and (3.9), `η` then `θ = l_{U_A}⁻¹` then `(η' ⊙ₘ U_f)` then `r_{f̂'}`; (iii) substituting
(ii) into (i) and writing `ε = 1_{f̂}` then `ε` then `1_{U_B}`, the interchange law gives
`θ = l_{f̂}⁻¹` then `(l_{U_A}⁻¹ ⊙ₘ 1_{f̂})` then `((η' ⊙ₘ U_f) ⊙ₘ ε)` then `(r_{f̂'} ⊙ₘ 1_{U_B})` then
`r_{f̂'}`; (iv) by the naturality of the associator `a`, `((η' ⊙ₘ U_f) ⊙ₘ ε)` then `a = a` then
`(η' ⊙ₘ (U_f ⊙ₘ ε))`, and by the naturality of `l` for `ε`, `U_f ⊙ₘ ε = l_{f̂}` then `ε` then `l_{U_B}⁻¹`,
so `η' ⊙ₘ (U_f ⊙ₘ ε) = (1_{U_A} ⊙ₘ l_{f̂})` then `(η' ⊙ₘ ε)` then `(1_{f̂'} ⊙ₘ l_{U_B}⁻¹)`; (v) the unitor
bookkeeping closes: `l_{f̂}⁻¹` then `(l_{U_A}⁻¹ ⊙ₘ 1_{f̂})` then `a_{U_A,U_A,f̂}` then `(1_{U_A} ⊙ₘ l_{f̂}) =
l_{f̂}⁻¹` (the triangle with `M = U_A` gives `a` then `(1 ⊙ₘ l_{f̂}) = r_{U_A} ⊙ₘ 1`, and
`l_{U_A}⁻¹` then `r_{U_A} = 1` by `leftUnitor_unit_eq_rightUnitor_unit`), and `(1_{f̂'} ⊙ₘ l_{U_B}⁻¹)`
then `a⁻¹` then `(r_{f̂'} ⊙ₘ 1_{U_B})` then `r_{f̂'} = r_{f̂'}` (the triangle with `N = U_B`). Hence
`θ = l_{f̂}⁻¹` then `(η' ⊙ₘ ε)` then `r_{f̂'} = θ_{f̂,f̂'}`. The proof below follows (i)-(v) with the
calculus of the section `GlobularCalculus`. -/
theorem thetaHom_unique (c c' : Companion f) (θ : Sq (𝟙 A) (𝟙 B) c.hat c'.hat)
    (hθ : vcomp (vcomp c.η θ (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f) (Category.comp_id f) = unitSq f) :
    θ = thetaHom c c' := by
  -- φ := η then θ, a square `U_A → f̂'` over `(𝟙 A, f)` with φ then ε' = U_f (the hypothesis).
  set φ : Sq (𝟙 A) f (unit A) c'.hat := vcomp c.η θ (Category.id_comp (𝟙 A)) (Category.comp_id f)
    with hφ_def
  -- (ii): φ = l_{U_A}⁻¹ then (η' ⊙ₘ U_f) then r_{f̂'}, from (C2) for c' through θ_{f̂',f̂'} = 1.
  have h2 : φ = vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c'.η (unitSq f))
      (Category.id_comp (𝟙 A)) (Category.id_comp f)) (rightUnitor c'.hat).hom
      (Category.comp_id (𝟙 A)) (Category.comp_id f) := by
    have h := vcomp_gcomp_of_vcomp_eq_unitSq φ c'.ε hθ c'
    rw [show gcomp (gcomp (leftUnitor c'.hat).inv (hcompSq c'.η c'.ε)) (rightUnitor c'.hat).hom =
      idSq c'.hat from thetaHom_self c', vcomp_id] at h
    exact h
  -- (i): θ = l_{f̂}⁻¹ then (φ ⊙ₘ ε) then r_{f̂'}, from (C2) for c and the naturality of r for θ.
  have h1 : θ = gcomp (gcomp (leftUnitor c.hat).inv (hcompSq φ c.ε)) (rightUnitor c'.hat).hom := by
    calc θ = gcomp (thetaHom c c) θ := by rw [thetaHom_self, id_gcomp]
      _ = gcomp (gcomp (leftUnitor c.hat).inv (hcompSq c.η c.ε))
            (gcomp (rightUnitor c.hat).hom θ) := by
          simp only [thetaHom, gcomp_assoc]
      _ = gcomp (gcomp (leftUnitor c.hat).inv (hcompSq c.η c.ε))
            (gcomp (hcompSq θ (unitSq (𝟙 B))) (rightUnitor c'.hat).hom) := by
          rw [rightUnitor_naturality_g θ]
      _ = gcomp (leftUnitor c.hat).inv (gcomp (gcomp (hcompSq c.η c.ε) (hcompSq θ (unitSq (𝟙 B))))
            (rightUnitor c'.hat).hom) := by
          simp only [gcomp_assoc]
      _ = gcomp (gcomp (leftUnitor c.hat).inv (hcompSq φ c.ε)) (rightUnitor c'.hat).hom := by
          rw [hφ_def, ← hcompSq_vcomp_gcomp c.η c.ε θ (unitSq (𝟙 B)) (Category.comp_id f),
            unitSq_id, vcomp_id, gcomp_assoc]
  -- (iii): the threefold interchange, with ε = 1_{f̂} then ε then 1_{U_B}.
  have h4 : hcompSq (vcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c'.η (unitSq f))
      (Category.id_comp (𝟙 A)) (Category.id_comp f)) (rightUnitor c'.hat).hom
      (Category.comp_id (𝟙 A)) (Category.comp_id f)) c.ε =
      gcomp (gcomp (hcompSq (leftUnitor (unit A)).inv (idSq c.hat))
        (hcompSq (hcompSq c'.η (unitSq f)) c.ε)) (hcompSq (rightUnitor c'.hat).hom (idSq (unit B))) := by
    rw [← hcompSq_vcomp_gcomp (leftUnitor (unit A)).inv (idSq c.hat) (hcompSq c'.η (unitSq f)) c.ε
        (Category.id_comp f),
      ← hcompSq_vcomp_gcomp (vcomp (leftUnitor (unit A)).inv (hcompSq c'.η (unitSq f))
        (Category.id_comp (𝟙 A)) (Category.id_comp f))
        (vcomp (idSq c.hat) c.ε (Category.id_comp f) (Category.id_comp (𝟙 B)))
        (rightUnitor c'.hat).hom (idSq (unit B)) (Category.comp_id f),
      id_vcomp, vcomp_id]
  -- (iv): the associator moves ((η' ⊙ₘ U_f) ⊙ₘ ε) to η' ⊙ₘ (U_f ⊙ₘ ε), and U_f ⊙ₘ ε = l_{f̂} then ε then
  -- l_{U_B}⁻¹ by the naturality of l for ε.
  have h5 : hcompSq (hcompSq c'.η (unitSq f)) c.ε =
      gcomp (gcomp (associator (unit A) (unit A) c.hat).hom (hcompSq c'.η (hcompSq (unitSq f) c.ε)))
        (associator c'.hat (unit B) (unit B)).inv :=
    (associator c'.hat (unit B) (unit B)).eq_gcomp_inv_of_gcomp_hom_eq
      (associator_naturality c'.η (unitSq f) c.ε)
  have h6 : hcompSq (unitSq f) c.ε = vcomp (vcomp (leftUnitor c.hat).hom c.ε (Category.id_comp f)
      (Category.id_comp (𝟙 B))) (leftUnitor (unit B)).inv (Category.comp_id f)
      (Category.comp_id (𝟙 B)) := by
    rw [← leftUnitor_naturality c.ε, (leftUnitor (unit B)).vcomp_hom_vcomp_inv]
  have h7 : hcompSq c'.η (hcompSq (unitSq f) c.ε) =
      gcomp (gcomp (hcompSq (idSq (unit A)) (leftUnitor c.hat).hom) (hcompSq c'.η c.ε))
        (hcompSq (idSq c'.hat) (leftUnitor (unit B)).inv) := by
    rw [h6, ← hcompSq_vcomp_gcomp (idSq (unit A)) (leftUnitor c.hat).hom c'.η c.ε
        (Category.id_comp f),
      ← hcompSq_vcomp_gcomp (vcomp (idSq (unit A)) c'.η (Category.id_comp (𝟙 A)) (Category.id_comp f))
        (vcomp (leftUnitor c.hat).hom c.ε (Category.id_comp f) (Category.id_comp (𝟙 B)))
        (idSq c'.hat) (leftUnitor (unit B)).inv (Category.comp_id f),
      id_vcomp, vcomp_id]
  -- (v): assemble and collapse the two unitor blocks.
  rw [h2, h4, h5, h7] at h1
  simp only [gcomp_assoc] at h1
  rw [leftUnitor_block, rightUnitor_block] at h1
  rw [h1]
  simp only [thetaHom, gcomp_assoc]

/-- `θ_{f̂,f̂'}` then `θ_{f̂',f̂} = 1_{f̂}` (Shulman, lines 755-780, "which we verify is an inverse using
(3.2)"): the composite satisfies (3.9) for the pair `(f̂, f̂)` by
`η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε`, so by uniqueness it is `θ_{f̂,f̂} = 1_{f̂}` (Lemma 3.10). -/
theorem thetaHom_hom_inv_id (c c' : Companion f) :
    gcomp (thetaHom c c') (thetaHom c' c) = idSq c.hat := by
  rw [thetaHom_unique c c _ (η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε c c' c), thetaHom_self]

/-- Shulman, Lemma 3.11 (`thm:theta-compose-vert`, node `shulman_symmetric_3_11`): for three
companions of `f`, `θ_{f̂,f̂''} = θ_{f̂,f̂'}` then `θ_{f̂',f̂''}`: the composite satisfies (3.9) for the
pair `(f̂, f̂'')` by `η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε`, so it is `θ_{f̂,f̂''}` by uniqueness. -/
theorem thetaHom_trans (c c' c'' : Companion f) :
    gcomp (thetaHom c c') (thetaHom c' c'') = thetaHom c c'' :=
  thetaHom_unique c c'' _ (η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε c c' c'')

/-- Shulman, Lemma 3.8 (`thm:theta`, lines 704-719): the canonical globular isomorphism
`θ_{f̂,f̂'} : f̂ ≅ f̂'` between two companions `c = (f̂, ε, η)` and `c' = (f̂', ε', η')` of `f`, with
`hom = θ_{f̂,f̂'}` (`thetaHom c c'`, the composite (eq:theta)) and `inv = θ_{f̂',f̂}`; it is the unique
globular isomorphism with (3.9), `η` then `θ` then `ε' = U_f` (`theta_spec`, `theta_unique`). DAG
node `shulman_symmetric_3_8`. -/
def theta (c c' : Companion f) : GlobularIso c.hat c'.hat where
  hom := thetaHom c c'
  inv := thetaHom c' c
  hom_inv_id := thetaHom_hom_inv_id c c'
  inv_hom_id := thetaHom_hom_inv_id c' c

/-- (3.9) for `theta`: `η` then `(θ_{f̂,f̂'}).hom` then `ε' = U_f`. -/
theorem theta_spec (c c' : Companion f) :
    vcomp (vcomp c.η (theta c c').hom (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f) (Category.comp_id f) = unitSq f :=
  thetaHom_spec c c'

/-- Uniqueness for `theta`: a globular isomorphism `i : f̂ ≅ f̂'` whose `hom` satisfies (3.9) is
`theta c c'` (the inverse is then determined too: it is `θ_{f̂',f̂}` since both are inverse to the
same square). -/
theorem theta_unique (c c' : Companion f) (i : GlobularIso c.hat c'.hat)
    (hi : vcomp (vcomp c.η i.hom (Category.id_comp (𝟙 A)) (Category.comp_id f)) c'.ε
      (Category.id_comp f) (Category.comp_id f) = unitSq f) :
    i = theta c c' := by
  have h : i.hom = thetaHom c c' := thetaHom_unique c c' i.hom hi
  have h' : i.inv = thetaHom c' c := by
    have e : vcomp i.inv (vcomp (thetaHom c c') (thetaHom c' c) (Category.id_comp (𝟙 A))
        (Category.id_comp (𝟙 B))) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) =
        thetaHom c' c := by
      rw [← vcomp_assoc i.inv (thetaHom c c') (thetaHom c' c) (Category.id_comp (𝟙 A))
        (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
        (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A))
        (Category.id_comp (𝟙 B)), ← h, i.inv_hom_id', id_vcomp]
    have e2 := thetaHom_hom_inv_id c c'
    simp only [gcomp] at e2
    rw [e2, vcomp_id] at e
    exact e
  cases i
  cases h; cases h'
  rfl

/-- `theta c c` is the identity isomorphism on `f̂` (Lemma 3.10): its `hom` is `1_{f̂}`. -/
theorem theta_self_hom (c : Companion f) : (theta c c).hom = idSq c.hat :=
  thetaHom_self c

end Companion

end Cattrace.DoubleCategory
