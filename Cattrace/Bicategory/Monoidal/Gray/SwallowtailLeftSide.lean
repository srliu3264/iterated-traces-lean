import Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide
import Cattrace.Bicategory.Monoidal.Gray.InterchangerNaturality
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.GraySwallowtailForm
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts

/-!
# The left side of the Swallowtail equation `(★)` through the interchanger

DAG node `lem_gray_swallowtail_left_side` (step 3 of `pstragowski_thm_strictification_gray_case`; the named
Swallowtail step of G3's reduction; the mirror of `lem_gray_swallowtail_right_side`,
`Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide`, the hub whose words, common target `Z` and conventions this
module reuses). Source: P. Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the
Cobordism Hypothesis* (arXiv:1411.6691; `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
proof of strictification for dual pairs in Gray-monoids, lines 1037-1050: "Using the naturality of the
interchanger we can rewrite the left hand side of the equation as" the pasting diagram with `β` on the
right-hand `R`-strand, then `Σ_{e,(Re)(cR)}`, then `Σ_{c,c} ⊗ R`.

## Setting

`B` a Gray monoid (`[MonoidalBicategory B] [IsGrayMonoid B]`, DAG node `def_gray_monoid`,
`Cattrace.Bicategory.Monoidal.Gray`): a 2-category whose tensor is strict on 0-cells and cubical on 1- and 2-cells
((GM0): `comp_tensorHom_id`, `id_tensorHom_comp`, `tensorHom_assoc`, `id_tensorHom`, `tensorHom_id`,
`id_tensorHom_id`, with the casts `eqToHom` of the 0-cell equalities `tensorObj_assoc`, `unit_tensorObj`,
`tensorObj_unit`), whose associator `a = assoc`, unit 1-cells `L = lunit`, `R = runit` and their adjoint inverses
are casts (`assoc_eqToHom`, `lunitInv_eqToHom`, `runit_eqToHom`, …), and whose only non-identity constraint cell
is the interchanger `Σ_{f,k} = (interchanger f k).hom : (f ⊗ Y) ⊙ (X' ⊗ k) ⇒ (X ⊗ k) ⊙ (f ⊗ Y')` for `f : X ⟶ X'`,
`k : Y ⟶ Y'`: natural in both arguments (GM1, `interchanger_naturality_left`, `interchanger_naturality_right`),
compatible with composition (GM2), with units (GM3, `interchanger_id_left_hom`, `interchanger_id_right_hom`) and
with tensoring by a 0-cell (GM4, `interchanger_tensorHom_id_heq`). Composition is diagrammatic (`f ≫ g` is
Pstrągowski's `f ⊙ g`); `X ⊗ k := 𝟙 X ⊗ₘ k`, `f ⊗ Y := f ⊗ₘ 𝟙 Y`; for a 2-cell `φ`,
`φ ⊗ Y := (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y))`.

`p : DualPair L R` is a dual pair (`pstragowski_defn_dual_pair`, `Cattrace.Bicategory.Monoidal.DualPair`): `c = p.coev`,
`e = p.ev`, the cusps `β = p.cuspR.hom : U_R ⇒ g`, `α = p.cuspL.hom`, with
`g = triangleOneCell c e = l•_R ⊙ (c ⊗ R) ⊙ a_{R,L,R} ⊙ (R ⊗ e) ⊙ r_R : R ⟶ R` (`triangleOneCell_eq_word`).

## The words

From the hub: `S = sWord p := c ⊗ R : I ⊗ R ⟶ (R ⊗ L) ⊗ R`, `E₁ = eOne p := R ⊗ e : R ⊗ (L ⊗ R) ⟶ R ⊗ I`,
`aWord p = RL ⊗ c ⊗ R`, the casts `rl_rlr_eq_r_lr_lr`, `r_ii_eq_r_i`, and the common target
`Z p = zWord p = l•_R ⊙ S ⊙ [cast] ⊙ (RL ⊗ c ⊗ R) ⊙ [cast] ⊙ (R ⊗ ((e ⊗ LR) ⊙ (I ⊗ e))) ⊙ [cast] ⊙ r_R : R ⟶ R`, the
node's `S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁` (its `(R ⊗ e ⊗ LR) ⊙ E₁` fused by (GM0) into `R ⊗ ((e ⊗ LR) ⊙ (I ⊗ e))`, as the
right side needs for `R ⊗ Σ_{e,e}`). New here, all in `B(R, R)`, bracketed from the right as there, and taken
from the shape agreed with `lem_gray_swallowtail_coherence_cells` (whose `K_L = K_R` is `kL p = kR p`):

* two 0-cell casts, `ir_eq_i_ir : I ⊗ R = I ⊗ (I ⊗ R)` (before `I ⊗ S`) and `r_i_lr_eq_r_lr : R ⊗ (I ⊗ LR) = R ⊗ LR`
  (after `R ⊗ e ⊗ LR`), and `tensorHom_id_cast`, `f ⊗ U_Y = [cast] ⊙ (f ⊗ U_{Y'}) ⊙ [cast]` for `Y = Y'`;
* `phiTail p := (R ⊗ (e ⊗ LR)) ⊙ [cast] ⊙ E₁ ⊙ r_R : R ⊗ ((L ⊗ R) ⊗ (L ⊗ R)) ⟶ R`, the node's `(R ⊗ e ⊗ LR) ⊙ E₁`;
* `phiIn p := l•_R ⊙ S ⊙ a ⊙ ((U_R ⊗ U_{LR}) ⊙ E₁) ⊙ r_R`, the node's `(S ⊙ U_{RLR}) ⊙ E₁`, the source of the left side of `(★)`
  (`triangleOneCell_eq_phiIn : g = phiIn p`);
* `phiG p := l•_R ⊙ S ⊙ a ⊙ ((g ⊗ LR) ⊙ E₁) ⊙ r_R`, after `β ⊗ LR`;
* `phiSplit p := l•_R ⊙ [cast] ⊙ ((I ⊗ S) ⊙ (c ⊗ RLR)) ⊙ [cast] ⊙ phiTail`, the same word with `g ⊗ LR` split by (GM0)
  into `(c ⊗ RLR) ⊙ (R ⊗ e ⊗ LR)` (`phiG_eq_phiSplit`), the source of `Σ_{c,c⊗R}⁻¹`;
* `phiOut p := l•_R ⊙ [cast] ⊙ (S ⊙ (RL ⊗ c ⊗ R)) ⊙ [cast] ⊙ phiTail`, the target of `Σ_{c,c⊗R}⁻¹`, equal to `Z` by (GM0)
  (`phiOut_eq_zWord`);
* `comp_eq_comp_tensorUnit : g ⊙ g = l•_R ⊙ S ⊙ a ⊙ ((E₁ ⊙ (g ⊗ I)) ⊙ r_R)`, the node's `(S ⊙ E₁) ⊙ g = S ⊙ (E₁ ⊙ g)`, the
  source of `S ◁ Σ_{g,e}⁻¹` (`tensorHom_id_comp_runit`).

The cells: `betaCellL p := l•_R ◁ (S ◁ (a ◁ (((β ⊗ LR) ▷ E₁) ▷ r_R))) : phiIn ⇒ phiG`, the node's `(S ◁ (β ⊗ LR)) ▷ E₁`;
`sigmaCS p := interchanger c S : (c ⊗ (I ⊗ R)) ⊙ (RL ⊗ S) ≅ (I ⊗ S) ⊙ (c ⊗ RLR)`, the node's `Σ_{c,c⊗R}` (Pstrągowski's
`Σ_{c,c} ⊗ R`; `c ⊗ (I ⊗ R)` is `S` up to the cast `tensorHom_id_cast`);
`sigmaCellL p := l•_R ◁ ([cast] ◁ (Σ_{c,c⊗R}⁻¹ ▷ ([cast] ⊙ phiTail))) : phiSplit ⇒ phiOut`, the node's
`(Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁`; `Σ_{g,e} = interchanger g e : (g ⊗ LR) ⊙ (R ⊗ e) ≅ (R ⊗ e) ⊙ (g ⊗ I)`
(Pstrągowski's `Σ_{e,(Re)(cR)}`); and
`K_L = kL p : g ⊙ g ⇒ Z := [cast comp_eq_comp_tensorUnit] ; (l•_R ◁ (S ◁ (a ◁ (Σ_{g,e}⁻¹ ▷ r_R)))) ; [cast phiG_eq_phiSplit] ;
sigmaCellL ; [cast phiOut_eq_zWord]`, the node's `a° ; (S ◁ Σ_{g,e}⁻¹) ; a°⁻¹ ; ((Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁)`, with the
same target `Z p` as `kR p` of the right side.

## `starC`: `Φ` applied to the left side of (C)

`coevLeftCell p` is the left side of the Gray form of the Swallowtail equation (C) (`swallowtail_gray_form`,
`Cattrace.Bicategory.Monoidal.GraySwallowtailForm`): `(c ◁ (β ⊗ L)) ; [cast] ; (r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) ; [cast]`, a
2-cell `c ⊙ U_{RL} ⇒ c ⊙ (U_R ⊗ T_L)` of `B(I, R ⊗ L)`, with `β ⊗ L = p.cuspRTensorL.hom`,
`Σ_{c,c}⁻¹ = p.coevInterchange.hom` (`coevInterchange = (interchanger c c).symm`). Pstrągowski's faithful functor
`Φ = (− ⊗ R) ⊙ (R ⊗ e) = p.tensorRightHomInv I R : B(I, R ⊗ L) → B(I ⊗ R, R)` (Lemma `lem:hom_equivalences`,
`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`) takes it to `B(I ⊗ R, R)`; transported to `B(R, R)` by the cast `l•_R`
and the two 1-cell equalities `triangleOneCell_eq_phiSrc` (`g = l•_R ⊙ Φ(c ⊙ U_{RL})`) and `phiTgt_eq_zWord`
(`l•_R ⊙ Φ(c ⊙ (U_R ⊗ T_L)) = Z`, by (GM0)), this is `starC p : g ⟶ Z p`, the left side of the equation `(★)` of
`lem_gray_swallowtail_coev_through_phi` (`swallowtailCoev p = 𝟙 c ↔ starC p = X p`, `X p` the hub's common cell).

## Statement (`leftSide`)

`starC p = r_g⁻¹ ; (g ◁ β) ; K_L` as 2-cells `g ⇒ Z` of `B(R, R)`: the node's
`[(S ◁ (β ⊗ LR)) ▷ E₁] ; [(Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁] = r_g⁻¹ ; (g ◁ β) ; K_L`, the left side of `(★)` rewritten
(Pstrągowski's picture, lines 1037-1050), with the left side taken as `Φ` of the (C)-left side itself
(`starC`) rather than in the node's rewritten form `leftRewritten p`, so that `lem_gray_swallowtail_coev_through_phi`
needs only the faithfulness of `Φ`; the rewriting `starC p = leftRewritten p` (step 0 below) is thereby part of
this theorem.

## Proof as formalized (stage 3, G1, 2026-10-25; the theorem is proved)

Two parts, assembled by `rw` in `leftSide`. **Part II (step 0)**, `starC_eq_leftRewritten`: `Φ.map θ = (θ ⊗ 1_{U_R}) ▷
evLegRight R` by definition, so `starC` splits along the four factors of `coevLeftCell` (`comp_mkHom_id`, `map₂_comp`;
the two cast factors by `tensor_map₂_eqToHom_id`); the β factor (`starC_betaRegion'`) is `− ⊗ U_R` of a whiskering
(`tensorRight_map₂_whiskerLeft`, the whisker axiom of `− ⊗ R` whose constraints are casts, `tensorRightComp_*_eqToHom`),
then `cuspRTensorL.hom = cast ; (β ⊗ U_L) ; cast` (`cuspRTensorL_hom_eq`), then `(β ⊗ L) ⊗ R = β ⊗ LR` inside the
whiskering context through the casts of `tensorObj_assoc` (`assoc_map₂_conj_ctx`: `Pseudofunctor.map₂_congr_heq` at
`IsGrayMonoid.assocSource_eq`, turned into an equation by `heq_whisker_conj_ctx`), and the rebracketing of the
2-category; the Σ factor (`starC_sigmaRegion'`) is likewise `− ⊗ U_R` of two whiskerings, `coevInterchange = Σ_{c,c}⁻¹`
(`coevInterchange_eq_interchanger_symm`), and (GM4) `Σ_{c,c}⁻¹ ⊗ R = Σ_{c,c⊗R}⁻¹` in context (`sigma_tensor_conj_ctx`:
`interchanger_tensorHom_id_heq` through `heq_inv_of_heq_hom` and `heq_whisker_conj_ctx`), with the (GM0) 1-cell
equalities `betaSrc_eq`, `betaTgt_eq`, `sigmaSrc_eq`, `sigmaTgt_eq`, `wTail_eq`. **Part I (the node's steps 1-6)**,
`leftRewritten_eq_rightUnitorInv_cuspR_kL`, the mirror of G3's `rightSide_eq_leftUnitorInv_cuspR_kR`:
`beta_whiskerRight_eOne` (GM1 (i) `interchanger_naturality_left` at `β`, GM3 `interchanger_id_left_hom`), the β-block
`unitBlock_beta_gen'` (`β ⊗ I = β` through `rightUnitSource_eq`, `unit_map₂_conj'`) applied to the nested whiskering
(`betaBlock_eq`), and cast normalization (`Strict.associator_eqToIso`, `Strict.rightUnitor_eqToIso`, `eqToHom_trans`).
The general lemmas `heq_whisker_conj_ctx`, `heq_inv_of_heq_hom`, `tensorRightComp_hom_eqToHom`,
`tensorRight_map₂_whiskerLeft`, … are kept here as helpers of this proof; `tensorRight_map₂_whiskerLeft` and
`tensorRightComp_*_eqToHom` duplicate (under other names) lemmas of the module `Gray.TensorRightCasts` announced by
G1, to be replaced by an import when it is in the library.

## Proof (step 0, then the node's six steps, as planned in stage 2)

0. `starC p = leftRewritten p := [cast] ; betaCellL ; [cast] ; sigmaCellL ; [cast]`: `Φ(c ◁ (β ⊗ L)) = (c ⊗ R) ◁ ((β ⊗ L) ⊗ R)
   = S ◁ (β ⊗ LR)` and `Φ(r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) = (Σ_{c,c}⁻¹ ⊗ R) ▷ (R ⊗ e ⊗ LR) = Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)`, each whiskered
   by `E₁`, by (GM0) for 2-cells (`Pseudofunctor.map₂_congr_heq` at `IsGrayMonoid.assocSource_eq`, `comp_tensorHom_id`),
   the cubical casts inside `cuspRTensorL` (`tensor_mapComp_id_right`, `tensor_mapId_eqToIso`) and (GM4)
   `interchanger_tensorHom_id_heq` (`lem_gray_interchanger_tensor`), with `coevInterchange = (interchanger c c).symm`;
   the casts `eqToHom` between equal 1-cells compose (`eqToHom_trans`), and between two 1-cells there is one.
1. Naturality of `Σ` in its first argument (GM1 (i), `interchanger_naturality_left`) at `β : U_R ⇒ g` and `k = e`:
   `((β ⊗ LR) ▷ (R ⊗ e)) ; Σ_{g,e} = Σ_{U_R,e} ; ((R ⊗ e) ◁ (β ⊗ I))`, in Lean literally
   `(tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (L ⊗ R))) ▷ (𝟙 R ⊗ₘ e) ≫ (interchanger g e).hom =
   (interchanger (𝟙 R) e).hom ≫ (𝟙 R ⊗ₘ e) ◁ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 I))`.
2. The unit case (GM3, `interchanger_id_left_hom R e`): `Σ_{U_R,e}` is the cast between `(U_R ⊗ U_{LR}) ⊙ (R ⊗ e)` and
   `(R ⊗ e) ⊙ (U_R ⊗ U_I)`; and `β ⊗ I` is `β` conjugated by the casts of `tensorHom_id` (`tensor_map₂` of a cast is a
   cast, `tensor_map₂_id_eqToHom`).
3. `Σ_{g,e}` is invertible: composing step 1 with `Σ_{g,e}⁻¹` on the right (`Iso.comp_inv_eq`),
   `(β ⊗ LR) ▷ (R ⊗ e) = Σ_{U_R,e} ; ((R ⊗ e) ◁ (β ⊗ I)) ; Σ_{g,e}⁻¹`.
4. Whisker with `l•_R ◁ (S ◁ (a ◁ −))` and `− ▷ r_R` (`whiskerLeft_comp`, `comp_whiskerRight`):
   `betaCellL = (… ◁ (Σ_{U_R,e} ▷ r_R)) ; (… ◁ (((R ⊗ e) ◁ (β ⊗ I)) ▷ r_R)) ; (… ◁ (Σ_{g,e}⁻¹ ▷ r_R))`.
5. The structural prefix `[cast] ; (… ◁ (Σ_{U_R,e} ▷ r_R)) ; [cast] : g ⇒ g ⊙ U_R` is a composite of casts
   (`whiskerLeft_eqToHom`, `eqToHom_whiskerRight`, `eqToHom_trans`), hence equals `r_g⁻¹`
   (`Bicategory.Strict.rightUnitor_eqToIso`: between two 1-cells there is one cast); and
   `… ◁ (((R ⊗ e) ◁ (β ⊗ I)) ▷ r_R)` conjugated by the casts of `tensorHom_id` is `g ◁ β` (`comp_whiskerLeft`,
   `whisker_assoc`; the casts commute with `β` by `eqToHom_whiskerRight`, `whiskerLeft_eqToHom`, `Category.assoc`,
   and the associators of the strict `B` are casts, `Bicategory.Strict.associator_eqToIso`).
6. Hence the left side equals `r_g⁻¹ ; (g ◁ β) ; [cast] ; (… ◁ (Σ_{g,e}⁻¹ ▷ r_R)) ; [cast] ; sigmaCellL ; [cast]`, the factor
   `sigmaCellL` being unchanged and the bracket being `K_L` by definition.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]

/-! ### Two 0-cell casts and a 1-cell cast lemma -/

/-- `I ⊗ R = I ⊗ (I ⊗ R)`: before `I ⊗ S`. -/
theorem ir_eq_i_ir (R : B) : unitObj B ⊗ R = unitObj B ⊗ (unitObj B ⊗ R) :=
  congrArg (unitObj B ⊗ ·) (unit_tensorObj R).symm

/-- `R ⊗ (I ⊗ (L ⊗ R)) = R ⊗ (L ⊗ R)`: after `R ⊗ e ⊗ LR`. -/
theorem r_i_lr_eq_r_lr (L R : B) : R ⊗ (unitObj B ⊗ (L ⊗ R)) = R ⊗ (L ⊗ R) :=
  congrArg (R ⊗ ·) (unit_tensorObj (L ⊗ R))

/-- `f ⊗ U_Y = [cast] ⊙ (f ⊗ U_{Y'}) ⊙ [cast]` for equal 0-cells `Y = Y'`. -/
theorem tensorHom_id_cast {X X' : B} (f : X ⟶ X') {Y Y' : B} (h : Y = Y') :
    f ⊗ₘ 𝟙 Y = eqToHom (congrArg (X ⊗ ·) h) ≫ (f ⊗ₘ 𝟙 Y') ≫ eqToHom (congrArg (X' ⊗ ·) h).symm := by
  subst h; simp

variable {L R : B} (p : DualPair L R)

/-! ### The words -/

/-- The tail `(R ⊗ e ⊗ LR) ⊙ E₁ ⊙ r_R` (with its cast) on which `Σ_{c,c⊗R}⁻¹` is whiskered. -/
abbrev phiTail : R ⊗ ((L ⊗ R) ⊗ (L ⊗ R)) ⟶ R :=
  (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 (L ⊗ R))) ≫ (eqToHom (r_i_lr_eq_r_lr L R) ≫ (eOne p ≫ runit R))

/-- `(S ⊙ U_{RLR}) ⊙ E₁`, the source of the left side of `(★)`: `l•_R ⊙ S ⊙ a ⊙ ((U_R ⊗ U_{LR}) ⊙ E₁) ⊙ r_R`. -/
abbrev phiIn : R ⟶ R :=
  lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (((𝟙 R ⊗ₘ 𝟙 (L ⊗ R)) ≫ eOne p) ≫ runit R)))

/-- `S ⊙ (g ⊗ LR) ⊙ E₁`, after `β ⊗ LR`: `l•_R ⊙ S ⊙ a ⊙ ((g ⊗ LR) ⊙ E₁) ⊙ r_R`. -/
abbrev phiG : R ⟶ R :=
  lunitInv R ≫ (sWord p ≫ (assoc R L R ≫
    (((triangleOneCell p.coev p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ eOne p) ≫ runit R)))

/-- `S ⊙ (c ⊗ RLR) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`, the word `phiG` with `g ⊗ LR` split by (GM0): the source of `Σ_{c,c⊗R}⁻¹`,
`l•_R ⊙ [cast] ⊙ ((I ⊗ S) ⊙ (c ⊗ RLR)) ⊙ [cast] ⊙ phiTail`. -/
abbrev phiSplit : R ⟶ R :=
  lunitInv R ≫ (eqToHom (ir_eq_i_ir R) ≫
    (((𝟙 (unitObj B) ⊗ₘ sWord p) ≫ (p.coev ⊗ₘ 𝟙 ((R ⊗ L) ⊗ R))) ≫
      (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫ phiTail p)))

/-- `S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`, the target of `Σ_{c,c⊗R}⁻¹`:
`l•_R ⊙ [cast] ⊙ ((c ⊗ (I ⊗ R)) ⊙ (RL ⊗ c ⊗ R)) ⊙ [cast] ⊙ phiTail`; equal to `Z` by (GM0) (`phiOut_eq_zWord`). -/
abbrev phiOut : R ⟶ R :=
  lunitInv R ≫ (eqToHom (ir_eq_i_ir R) ≫
    (((p.coev ⊗ₘ 𝟙 (unitObj B ⊗ R)) ≫ aWord p) ≫
      (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫ phiTail p)))

/-! ### The identifications "by (GM0)" -/

/-- `g = (S ⊙ U_{RLR}) ⊙ E₁` on the left side (`id_tensorHom_id`). -/
theorem triangleOneCell_eq_phiIn : triangleOneCell p.coev p.ev = phiIn p := by
  simp only [phiIn, sWord, eOne, id_tensorHom_id, Category.id_comp, triangleOneCell_eq_word]

/-- `g ⊙ g = S ⊙ (E₁ ⊙ g)`: the node's `a°` before `S ◁ Σ_{g,e}⁻¹` (a cast; `tensorHom_id_comp_runit`). -/
theorem comp_eq_comp_tensorUnit :
    triangleOneCell p.coev p.ev ≫ triangleOneCell p.coev p.ev =
      lunitInv R ≫ (sWord p ≫ (assoc R L R ≫
        ((eOne p ≫ (triangleOneCell p.coev p.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit R))) := by
  simp only [Category.assoc]
  rw [tensorHom_id_comp_runit]

/-- `S ⊙ (g ⊗ LR) ⊙ E₁ = S ⊙ (c ⊗ RLR) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`: the split of `g ⊗ LR` by (GM0) (`comp_tensorHom_id`,
`tensorHom_assoc`, `id_tensorHom`, the casts). -/
theorem phiG_eq_phiSplit : phiG p = phiSplit p := by
  dsimp only [phiG, phiSplit, phiTail]
  rw [tensorHom_id_cast p.coev (tensorObj_assoc R L R)]
  simp only [triangleOneCell, sWord, eOne, comp_tensorHom_id, tensorHom_assoc, id_tensorHom,
    lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_id,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁ = Z` (`id_tensorHom_comp`, `id_tensorHom`, the casts). -/
theorem phiOut_eq_zWord : phiOut p = zWord p := by
  dsimp only [phiOut, phiTail]
  rw [tensorHom_id_cast p.coev (unit_tensorObj R)]
  simp only [zWord, sWord, aWord, eOne, id_tensorHom_comp, id_tensorHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-! ### The cells -/

/-- `(S ◁ (β ⊗ LR)) ▷ E₁ : (S ⊙ U_{RLR}) ⊙ E₁ ⇒ S ⊙ (g ⊗ LR) ⊙ E₁`, the first factor of the left side of `(★)`. -/
def betaCellL : phiIn p ⟶ phiG p :=
  lunitInv R ◁ (sWord p ◁ (assoc R L R ◁
    (((tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 (L ⊗ R))) ▷ eOne p) ▷ runit R)))

/-- `Σ_{c,c⊗R} : (c ⊗ (I ⊗ R)) ⊙ (RL ⊗ S) ≅ (I ⊗ S) ⊙ (c ⊗ RLR)` (Pstrągowski's `Σ_{c,c} ⊗ R`): the interchanger at `f = c`,
`k = S = c ⊗ R`. -/
abbrev sigmaCS := interchanger p.coev (sWord p)

/-- `(Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁ : phiSplit ⇒ phiOut`, the second factor of the left side of `(★)`. -/
def sigmaCellL : phiSplit p ⟶ phiOut p :=
  lunitInv R ◁ (eqToHom (ir_eq_i_ir R) ◁ ((sigmaCS p).inv ▷
    (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫ phiTail p)))

/-- `K_L := a° ; (S ◁ Σ_{g,e}⁻¹) ; a°⁻¹ ; ((Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁) : g ⊙ g ⇒ Z` (the node's definition; step 3
of `pstragowski_thm_strictification_gray_case`; `lem_gray_swallowtail_coherence_cells` is `kL p = kR p`). The node's
`a°` is the cast `comp_eq_comp_tensorUnit` (`g ⊙ g = S ⊙ (E₁ ⊙ g)`), its `a°⁻¹` the (GM0) cast `phiG_eq_phiSplit`, and
`Σ_{g,e} = interchanger g e` (Pstrągowski's `Σ_{e,(Re)(cR)}`); the last cast `phiOut_eq_zWord` identifies the target with
the common `Z p` of the hub. -/
def kL : triangleOneCell p.coev p.ev ≫ triangleOneCell p.coev p.ev ⟶ Z p :=
  eqToHom (comp_eq_comp_tensorUnit p) ≫
    lunitInv R ◁ (sWord p ◁ (assoc R L R ◁
      ((interchanger (triangleOneCell p.coev p.ev) p.ev).inv ▷ runit R))) ≫
    eqToHom (phiG_eq_phiSplit p) ≫ sigmaCellL p ≫ eqToHom (phiOut_eq_zWord p)

/-- The left side of `(★)` in the node's rewritten form, `[cast] ; [(S ◁ (β ⊗ LR)) ▷ E₁] ; [cast] ;
[(Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁] ; [cast] : g ⇒ Z` (the (GM0) casts written as `eqToHom`s). The proof of `leftSide`
first identifies `starC` with it (step 0), then runs the node's six steps on it. -/
def leftRewritten : triangleOneCell p.coev p.ev ⟶ Z p :=
  eqToHom (triangleOneCell_eq_phiIn p) ≫ betaCellL p ≫ eqToHom (phiG_eq_phiSplit p) ≫
    sigmaCellL p ≫ eqToHom (phiOut_eq_zWord p)

/-! ### `Φ` applied to the left side of the Swallowtail equation (C) -/

/-- The left side of the Gray form of the Swallowtail equation (C) (`swallowtail_gray_form`, second conjunct,
`Cattrace.Bicategory.Monoidal.GraySwallowtailForm`): `(c ◁ (β ⊗ L)) ; [cast] ; (r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) ; [cast]`
as a 2-cell `c ⊙ U_{RL} ⇒ c ⊙ (U_R ⊗ T_L)` of `B(I, R ⊗ L)`, with `β ⊗ L = p.cuspRTensorL.hom`,
`Σ_{c,c}⁻¹ = p.coevInterchange.hom` (`coevInterchange = (interchanger c c).symm`) and `W'` the 1-cell
`a ⊙ (R ⊗ a•) ⊙ (R ⊗ (e ⊗ L)) ⊙ (R ⊗ l_L)`; so `swallowtailCoev p = r°_c⁻¹ ; coevLeftCell p ; (c ◁ (R ⊗ α)⁻¹) ; r°_c`, and (C)
holds iff `coevLeftCell p = c ◁ (R ⊗ α)` (`c ◁ p.tensorRCuspL.hom`). -/
def coevLeftCell :
    p.coev ≫ 𝟙 (R ⊗ L) ⟶
      p.coev ≫ ((𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) :=
  p.coev ◁ p.cuspRTensorL.hom ≫ eqToHom p.coevLegIn_eq_gray ≫
    runitInv (unitObj B) ◁ (p.coevInterchange.hom ▷
      (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
        (𝟙 R ⊗ₘ lunit L))) ≫
    eqToHom p.coevLegOut_eq_gray

/-- `g = l•_R ⊙ Φ(c ⊙ U_{RL})`, with `Φ(x) = (x ⊗ R) ⊙ a ⊙ (R ⊗ e) ⊙ r_R` (`tensorRightHomInv_obj`). -/
theorem triangleOneCell_eq_phiSrc :
    triangleOneCell p.coev p.ev =
      lunitInv R ≫ (((p.coev ≫ 𝟙 (R ⊗ L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight R) := by
  simp only [Category.comp_id, evLegRight, triangleOneCell_eq_word]

/-- `l•_R ⊙ Φ(c ⊙ (U_R ⊗ T_L)) = Z`: the target of `Φ` applied to the (C)-left side is the common target `Z` of `(★)`,
by (GM0) (`comp_tensorHom_id`, `tensorHom_assoc`, `id_tensorHom_comp`, `id_tensorHom`, `id_tensorHom_id_tensorHom_eq`
and the casts). -/
theorem phiTgt_eq_zWord :
    lunitInv R ≫
        (((p.coev ≫ ((𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
          (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ⊗ₘ 𝟙 R) ≫ p.evLegRight R) =
      zWord p := by
  simp only [zWord, aWord, sWord, evLegRight, comp_tensorHom_id, tensorHom_assoc, id_tensorHom_comp,
    id_tensorHom, id_tensorHom_id_tensorHom_eq, lunitInv_eqToHom, runitInv_eqToHom, assoc_eqToHom,
    assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    id_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `starC := [cast] ; (l•_R ◁ Φ(coevLeftCell)) ; [cast] : g ⇒ Z`: Pstrągowski's functor
`Φ = (− ⊗ R) ⊙ (R ⊗ e) = p.tensorRightHomInv I R` (Lemma `lem:hom_equivalences`,
`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`) applied to the left side of the Gray form of (C), transported from
`B(I ⊗ R, R)` to `B(R, R)` by the cast `l•_R`; the left side of the equation `(★)` of
`lem_gray_swallowtail_coev_through_phi` (`swallowtailCoev p = 𝟙 c ↔ starC p = X p`, `Φ` being faithful). -/
def starC : triangleOneCell p.coev p.ev ⟶ Z p :=
  eqToHom (triangleOneCell_eq_phiSrc p) ≫
    lunitInv R ◁ (p.tensorRightHomInv (unitObj B) R).map (coevLeftCell p) ≫
    eqToHom (phiTgt_eq_zWord p)

/-! ## The proof of `leftSide` -/

section HEqCtx
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- The cast of a whiskering context around a 1-cell identification `cast ≫ (u ≫ cast) = u'`. -/
theorem ctx_eq {a a' b b' : C} (ha : a = a') (hb : b = b') {u : a ⟶ b} {u' : a' ⟶ b'}
    (hu : eqToHom ha.symm ≫ (u ≫ eqToHom hb) = u') {P Q : C} (S : P ⟶ a) (V : b' ⟶ Q) :
    S ≫ (u ≫ (eqToHom hb ≫ V)) = (S ≫ eqToHom ha) ≫ (u' ≫ V) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hu ⊢
  rw [hu]

/-- Heterogeneously equal 2-cells of a 2-category, living over equal 0-cells, agree inside a whiskering
context once the casts along the 0-cell equalities are inserted: `S ◁ (f ▷ (cast ≫ V)) = cast ; ((S ≫ cast) ◁ (g ▷ V)) ; cast`. -/
theorem heq_whisker_conj_ctx {a a' b b' : C} (ha : a = a') (hb : b = b') {u v : a ⟶ b} {u' v' : a' ⟶ b'}
    {f : u ⟶ v} {g : u' ⟶ v'} (hfg : HEq f g)
    (hu : eqToHom ha.symm ≫ (u ≫ eqToHom hb) = u') (hv : eqToHom ha.symm ≫ (v ≫ eqToHom hb) = v')
    {P Q : C} (S : P ⟶ a) (V : b' ⟶ Q) :
    S ◁ (f ▷ (eqToHom hb ≫ V)) =
      eqToHom (ctx_eq ha hb hu S V) ≫ (S ≫ eqToHom ha) ◁ (g ▷ V) ≫ eqToHom (ctx_eq ha hb hv S V).symm := by
  subst ha hb
  have hu' : u = u' := by simpa using hu
  have hv' : v = v' := by simpa using hv
  subst hu' hv'
  cases hfg
  simp only [eqToHom_refl]
  rw [whiskerRight_congr' f (Category.id_comp V), whiskerLeft_congr' (Category.comp_id S).symm]
  simp only [Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom', Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]

/-- Isomorphisms with heterogeneously equal `hom`s (over equal 0-cells and 1-cells) have heterogeneously
equal `inv`s. -/
theorem heq_inv_of_heq_hom {a a' b b' : C} (ha : a = a') (hb : b = b') {u v : a ⟶ b} {u' v' : a' ⟶ b'}
    (e : u ≅ v) (e' : u' ≅ v') (hfg : HEq e.hom e'.hom)
    (hu : eqToHom ha.symm ≫ (u ≫ eqToHom hb) = u') (hv : eqToHom ha.symm ≫ (v ≫ eqToHom hb) = v') :
    HEq e.inv e'.inv := by
  subst ha hb
  have hu' : u = u' := by simpa using hu
  have hv' : v = v' := by simpa using hv
  subst hu' hv'
  rw [Iso.ext (eq_of_heq hfg)]

end HEqCtx

/-! ### `− ⊗ W` is strict in a Gray monoid: its constraints and whisker axioms as casts -/

/-- In a Gray monoid `tensorRightComp s₁ s₂ W : (s₁ ⊗ W) ⊙ (s₂ ⊗ W) ≅ (s₁ ⊙ s₂) ⊗ W` is the cast. -/
theorem tensorRightComp_hom_eqToHom {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (tensorRightComp s₁ s₂ W).hom = eqToHom (comp_tensorHom_id s₁ s₂ W).symm := by
  simp only [tensorRightComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, IsGrayMonoid.tensor_mapComp_id_right, eqToIso.inv,
    Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom]
  rw [tensor_map₂_id_eqToHom]
  simp only [eqToHom_trans]

theorem tensorRightComp_inv_eqToHom {X Y Z : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (W : B) :
    (tensorRightComp s₁ s₂ W).inv = eqToHom (comp_tensorHom_id s₁ s₂ W) := by
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, IsGrayMonoid.tensor_mapComp_id_right, eqToIso.hom,
    Bicategory.Strict.leftUnitor_eqToIso, eqToIso.inv]
  rw [tensor_map₂_id_eqToHom]
  simp only [eqToHom_trans]

omit [IsGrayMonoid B] in
/-- `⊗(x, 1_u)` for equal 1-cells `u = u'` agree up to casts. -/
theorem tensor_map₂_mkHom_id_congr {X X' Y Y' : B} {a b : X ⟶ X'} (x : a ⟶ b) {u u' : Y ⟶ Y'}
    (h : u = u') :
    (tensorFun B).map₂ (x ×ₘ 𝟙 u) =
      eqToHom (congrArg (a ⊗ₘ ·) h) ≫ (tensorFun B).map₂ (x ×ₘ 𝟙 u') ≫
        eqToHom (congrArg (b ⊗ₘ ·) h).symm := by
  subst h; simp

/-- `g ⊗ U_L` split into the five whiskered factors (GM0, `comp_tensorHom_id`). -/
theorem triangleOneCell_tensorHom_id_eq :
    triangleOneCell p.coev p.ev ⊗ₘ 𝟙 L =
      (lunitInv R ⊗ₘ 𝟙 L) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L) := by
  simp only [triangleOneCell_eq_word, comp_tensorHom_id]

set_option backward.isDefEq.respectTransparency false in
/-- In a Gray monoid `β ⊗ U_L = cuspRTensorL.hom` is `β ⊗ 1_{U_L}` between two casts (the unit constraint and
the four inverse tensorators `tensorRightComp` are casts). -/
theorem cuspRTensorL_hom_eq :
    p.cuspRTensorL.hom =
      eqToHom (id_tensorHom_id R L).symm ≫ (tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 L)) ≫
        eqToHom (triangleOneCell_tensorHom_id_eq p) := by
  dsimp only [cuspRTensorL, Iso.trans, Iso.symm, whiskerLeftIso]
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, IsGrayMonoid.tensor_mapId_eqToIso,
    eqToIso.inv, tensorRightComp_inv_eqToHom, whiskerLeft_eqToHom, eqToHom_trans]

/-! ### (GM0) and (GM4) for the two cells of the (C)-left side, in whiskering context -/

/-- `(f ⊗ g) ⊗ h = f ⊗ (g ⊗ h)` after the casts, in the form the context lemma takes. -/
theorem tensorHom_assoc' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    eqToHom (tensorObj_assoc X Y Z).symm ≫ (((f ⊗ₘ g) ⊗ₘ h) ≫ eqToHom (tensorObj_assoc X' Y' Z')) =
      f ⊗ₘ (g ⊗ₘ h) := by
  rw [tensorHom_assoc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- (GM0) for 2-cells, heterogeneously: `(α ⊗ U_Y) ⊗ U_Z ≍ α ⊗ (U_Y ⊗ U_Z)` (`Pseudofunctor.map₂_congr_heq` at
`IsGrayMonoid.assocSource_eq`, read through `assocSource_map₂`, `assocTarget_map₂`). -/
theorem assoc_map₂_heq {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') (Y Z : B) :
    HEq ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 Z)) :
        ((a ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ⟶ ((a' ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z))
      ((tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z))) :
        (a ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ⟶ (a' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z))) := by
  have h := Pseudofunctor.map₂_congr_heq (IsGrayMonoid.assocSource_eq (B := B))
    ((α ×ₘ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z)) : (a ×ₘ (𝟙 Y ×ₘ 𝟙 Z)) ⟶ (a' ×ₘ (𝟙 Y ×ₘ 𝟙 Z))))
  rw [assocSource_map₂, assocTarget_map₂] at h
  exact h

/-- (GM0) for 2-cells: `(α ⊗ U_Y) ⊗ U_Z = α ⊗ (U_Y ⊗ U_Z)` inside a whiskering context, through the casts of
`tensorObj_assoc`. -/
theorem assoc_map₂_conj_ctx {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') (Y Z : B) {P Q : B}
    (S : P ⟶ (X ⊗ Y) ⊗ Z) (V : X' ⊗ (Y ⊗ Z) ⟶ Q) :
    S ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 Y)) ×ₘ 𝟙 (𝟙 Z)) ▷
        (eqToHom (tensorObj_assoc X' Y Z) ≫ V)) =
      eqToHom (ctx_eq (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y Z) (tensorHom_assoc' a (𝟙 Y) (𝟙 Z)) S V) ≫
        (S ≫ eqToHom (tensorObj_assoc X Y Z)) ◁
          (((tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z))) :
            (a ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ⟶ (a' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z))) ▷ V) ≫
        eqToHom (ctx_eq (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y Z)
          (tensorHom_assoc' a' (𝟙 Y) (𝟙 Z)) S V).symm :=
  heq_whisker_conj_ctx (tensorObj_assoc X Y Z) (tensorObj_assoc X' Y Z) (assoc_map₂_heq α Y Z)
    (tensorHom_assoc' a (𝟙 Y) (𝟙 Z)) (tensorHom_assoc' a' (𝟙 Y) (𝟙 Z)) S V

/-- `⊗(α, ⊗(1, 1)) = cast ; ⊗(α, 1_{U_{Y ⊗ Z}}) ; cast`. -/
theorem tensor_map₂_mkHom_map₂_id_id {X X' : B} {a a' : X ⟶ X'} (α : a ⟶ a') (Y Z : B) :
    ((tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z))) :
        (a ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ⟶ (a' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z))) =
      eqToHom (congrArg (a ⊗ₘ ·) (id_tensorHom_id Y Z)) ≫
        (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (Y ⊗ Z))) ≫
        eqToHom (congrArg (a' ⊗ₘ ·) (id_tensorHom_id Y Z)).symm := by
  rw [show (𝟙 (𝟙 Y) ×ₘ 𝟙 (𝟙 Z) : (𝟙 Y ×ₘ 𝟙 Z) ⟶ (𝟙 Y ×ₘ 𝟙 Z)) = 𝟙 (𝟙 Y ×ₘ 𝟙 Z) from rfl,
    PrelaxFunctor.map₂_id]
  exact tensor_map₂_mkHom_id_congr α (id_tensorHom_id Y Z)

/-- The source of `Σ_{c,c} ⊗ R` meets the source of `Σ_{c,c⊗R}` (GM0). -/
theorem sigmaSrc_tensor_eq :
    eqToHom (tensorObj_assoc (unitObj B) (unitObj B) R).symm ≫
      ((((p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev)) ⊗ₘ 𝟙 R) ≫
        eqToHom (tensorObj_assoc (R ⊗ L) (R ⊗ L) R)) =
      (p.coev ⊗ₘ 𝟙 (unitObj B ⊗ R)) ≫ (𝟙 (R ⊗ L) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) := by
  simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The target of `Σ_{c,c} ⊗ R` meets the target of `Σ_{c,c⊗R}` (GM0). -/
theorem sigmaTgt_tensor_eq :
    eqToHom (tensorObj_assoc (unitObj B) (unitObj B) R).symm ≫
      ((((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L))) ⊗ₘ 𝟙 R) ≫
        eqToHom (tensorObj_assoc (R ⊗ L) (R ⊗ L) R)) =
      (𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (p.coev ⊗ₘ 𝟙 ((R ⊗ L) ⊗ R)) := by
  simp only [comp_tensorHom_id, tensorHom_assoc, id_tensorHom_id, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- (GM4) in context: `Σ_{c,c}⁻¹ ⊗ R` whiskered equals `Σ_{c,c⊗R}⁻¹ = (sigmaCS p).inv` whiskered, through the
casts of `tensorObj_assoc` (`interchanger_tensorHom_id_heq`). -/
theorem sigma_tensor_conj_ctx {P Q : B} (S : P ⟶ (unitObj B ⊗ unitObj B) ⊗ R)
    (V : (R ⊗ L) ⊗ ((R ⊗ L) ⊗ R) ⟶ Q) :
    S ◁ ((tensorFun B).map₂ ((interchanger p.coev p.coev).inv ×ₘ 𝟙 (𝟙 R)) ▷
        (eqToHom (tensorObj_assoc (R ⊗ L) (R ⊗ L) R) ≫ V)) =
      eqToHom (ctx_eq _ _ (sigmaTgt_tensor_eq p) S V) ≫
        (S ≫ eqToHom (tensorObj_assoc (unitObj B) (unitObj B) R)) ◁ ((sigmaCS p).inv ▷ V) ≫
        eqToHom (ctx_eq _ _ (sigmaSrc_tensor_eq p) S V).symm :=
  heq_whisker_conj_ctx (tensorObj_assoc (unitObj B) (unitObj B) R) (tensorObj_assoc (R ⊗ L) (R ⊗ L) R)
    (heq_inv_of_heq_hom (tensorObj_assoc (unitObj B) (unitObj B) R)
      (tensorObj_assoc (R ⊗ L) (R ⊗ L) R)
      ((tensorFun B).map₂Iso (Iso.prod (interchanger p.coev p.coev) (Iso.refl (𝟙 R)))) (sigmaCS p)
      (interchanger_tensorHom_id_heq p.coev p.coev R) (sigmaSrc_tensor_eq p) (sigmaTgt_tensor_eq p))
    (sigmaTgt_tensor_eq p) (sigmaSrc_tensor_eq p) S V

/-- `evLegRight R = a ⊙ E₁ ⊙ r_R` with `a` the cast. -/
theorem evLegRight_eq :
    p.evLegRight R = eqToHom (tensorObj_assoc R L R) ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R) := by
  simp only [evLegRight, assoc_eqToHom]

/-! ### The β region of `starC`: `Φ(c ◁ (β ⊗ L)) = (S ◁ (β ⊗ LR)) ▷ E₁` up to casts -/

/-- The source of `Φ(c ◁ (β ⊗ L))`, with `l•_R`, is `phiIn`. -/
theorem betaSrc_eq :
    lunitInv R ≫ (((p.coev ≫ 𝟙 (R ⊗ L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight R) = phiIn p := by
  simp only [phiIn, sWord, eOne, evLegRight, Category.comp_id, id_tensorHom_id, Category.id_comp]

/-- The target of `Φ(c ◁ (β ⊗ L))`, with `l•_R`, is `phiG` (GM0). -/
theorem betaTgt_eq :
    phiG p =
      lunitInv R ≫ (((p.coev ≫ ((lunitInv R ⊗ₘ 𝟙 L) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L))) ⊗ₘ 𝟙 R) ≫ p.evLegRight R) := by
  simp only [phiG, sWord, eOne, evLegRight, triangleOneCell_eq_word, comp_tensorHom_id, tensorHom_assoc,
    id_tensorHom_comp, id_tensorHom_id, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom, eqToHom_tensorHom_id,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rw [tensorHom_id_cast p.coev (tensorObj_assoc R L R)]
  simp only [Category.assoc, eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- `l•_R ◁ ((c ◁ (β ⊗ L)) ⊗ R ▷ K') = cast ; betaCellL ; cast` (step 0, first factor, in `⊗ₘ` form): `− ⊗ R` of a
whiskering (GM0 for 2-cells), the casts of `cuspRTensorL`, `(β ⊗ L) ⊗ R = β ⊗ LR` (`assocSource_eq`) and the
rebracketing of the 2-category. -/
theorem starC_betaRegion' :
    lunitInv R ◁ ((tensorFun B).map₂ ((p.coev ◁ p.cuspRTensorL.hom) ×ₘ 𝟙 (𝟙 R)) ▷ p.evLegRight R) =
      eqToHom (betaSrc_eq p) ≫ betaCellL p ≫ eqToHom (betaTgt_eq p) := by
  rw [tensorRight_map₂_whiskerLeft, cuspRTensorL_hom_eq, comp_comp_mkHom_id, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂_comp, tensor_map₂_eqToHom_id, tensor_map₂_eqToHom_id,
    whiskerRight_congr' _ (evLegRight_eq p)]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, eqToHom_whiskerRight',
    whiskerLeft_eqToHom', eqToHom_trans_assoc]
  rw [whisker_assoc (p.coev ⊗ₘ 𝟙 R), assoc_map₂_conj_ctx, tensor_map₂_mkHom_map₂_id_id,
    comp_whiskerLeft (p.coev ⊗ₘ 𝟙 R) (eqToHom (tensorObj_assoc R L R))]
  simp only [betaCellL, sWord, eOne, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    eqToHom_whiskerRight', whiskerLeft_eqToHom', Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_trans_assoc, eqToHom_trans]
  rw [whiskerRight_comp _ (𝟙 R ⊗ₘ p.ev) (runit R), whiskerLeft_congr' (assoc_eqToHom R L R)]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom',
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, eqToHom_trans]

/-! ### The Σ region of `starC`: `Φ(r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) = (Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁` up to casts -/

/-- `W' ⊗ R` split as a cast followed by the rest. -/
theorem wTail_split :
    (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ⊗ₘ 𝟙 R =
      eqToHom (tensorObj_assoc (R ⊗ L) (R ⊗ L) R) ≫ (eqToHom (tensorObj_assoc (R ⊗ L) (R ⊗ L) R).symm ≫
        ((assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ⊗ₘ 𝟙 R)) := by
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `(r•_I ⊗ R) ⊙ a = [cast ir_eq_i_ir]`. -/
theorem srcCast_eq :
    (runitInv (unitObj B) ⊗ₘ 𝟙 R) ≫ eqToHom (tensorObj_assoc (unitObj B) (unitObj B) R) =
      eqToHom (ir_eq_i_ir R) := by
  rw [runitInv_eqToHom, eqToHom_tensorHom_id, eqToHom_trans]

/-- `a⁻¹ ⊙ (W' ⊗ R) ⊙ a ⊙ E₁ ⊙ r_R = [cast] ⊙ phiTail` (GM0), with `a` written as its cast. -/
theorem wTail_eq :
    (eqToHom (tensorObj_assoc (R ⊗ L) (R ⊗ L) R).symm ≫
        ((assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ⊗ₘ 𝟙 R)) ≫
      (eqToHom (tensorObj_assoc R L R) ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) =
      eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫ phiTail p := by
  simp only [phiTail, eOne, comp_tensorHom_id, tensorHom_assoc, id_tensorHom_comp, id_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, eqToHom_tensorHom_id,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The source of `Φ(r•_I ◁ (Σ_{c,c}⁻¹ ▷ W'))`, with `l•_R`, is `phiSplit` (GM0). -/
theorem sigmaSrc_eq :
    lunitInv R ≫ (((runitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L))) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)))) ⊗ₘ 𝟙 R) ≫
      p.evLegRight R) = phiSplit p := by
  simp only [phiSplit, phiTail, sWord, eOne, evLegRight, comp_tensorHom_id, tensorHom_assoc,
    id_tensorHom_comp, id_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom,
    runitInv_eqToHom, lunitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The target of `Φ(r•_I ◁ (Σ_{c,c}⁻¹ ▷ W'))`, with `l•_R`, is `phiOut` (GM0). -/
theorem sigmaTgt_eq :
    phiOut p =
      lunitInv R ≫ (((runitInv (unitObj B) ≫ (((p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev)) ≫
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)))) ⊗ₘ 𝟙 R) ≫
      p.evLegRight R) := by
  simp only [phiOut, phiTail, aWord, eOne, evLegRight, comp_tensorHom_id, tensorHom_assoc,
    id_tensorHom_comp, id_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom,
    runitInv_eqToHom, lunitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- `l•_R ◁ ((r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) ⊗ R ▷ K') = cast ; sigmaCellL ; cast` (step 0, second factor, in `⊗ₘ` form):
`− ⊗ R` of the whiskerings (GM0 for 2-cells), `coevInterchange = Σ_{c,c}⁻¹`, (GM4) `Σ_{c,c}⁻¹ ⊗ R = Σ_{c,c⊗R}⁻¹` in
context, and the rebracketing. -/
theorem starC_sigmaRegion' :
    lunitInv R ◁ ((tensorFun B).map₂ ((runitInv (unitObj B) ◁ (p.coevInterchange.hom ▷
      (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)))) ×ₘ
        𝟙 (𝟙 R)) ▷ p.evLegRight R) =
      eqToHom (sigmaSrc_eq p) ≫ sigmaCellL p ≫ eqToHom (sigmaTgt_eq p) := by
  rw [tensorRight_map₂_whiskerLeft, tensorRight_map₂_whiskerRight, coevInterchange_eq_interchanger_symm,
    Iso.symm_hom, whiskerRight_congr' _ (wTail_split p), whiskerRight_congr' _ (evLegRight_eq p)]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, eqToHom_whiskerRight',
    whiskerLeft_eqToHom', eqToHom_trans_assoc]
  rw [sigma_tensor_conj_ctx, whiskerLeft_congr' (srcCast_eq (R := R))]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, eqToHom_whiskerRight',
    whiskerLeft_eqToHom', eqToHom_trans_assoc]
  rw [whisker_assoc (eqToHom (ir_eq_i_ir R)), whiskerRight_comp_symm (sigmaCS p).inv,
    whiskerRight_congr' _ (wTail_eq p)]
  simp only [sigmaCellL, Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom',
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, eqToHom_trans]

/-! ### Part I: steps 1-6 -/

/-- `U_{RLR} ⊙ E₁ = E₁ ⊙ U_{R ⊗ I}` (the casts of GM0), the proof GM3 needs for `Σ_{U_R,e}`. -/
theorem id_comp_eOne_eq :
    (𝟙 R ⊗ₘ 𝟙 (L ⊗ R)) ≫ eOne p = eOne p ≫ (𝟙 R ⊗ₘ 𝟙 (unitObj B)) := by
  simp only [eOne, id_tensorHom_id, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]

/-- Step 1-3: `(β ⊗ LR) ▷ E₁ = Σ_{U_R,e} ; (E₁ ◁ (β ⊗ I)) ; Σ_{g,e}⁻¹` (GM1 (i), GM3). -/
theorem beta_whiskerRight_eOne :
    (tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 (L ⊗ R))) ▷ eOne p =
      (eqToHom (id_comp_eOne_eq p) ≫
        eOne p ◁ (tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 (unitObj B)))) ≫
        (interchanger (triangleOneCell p.coev p.ev) p.ev).inv := by
  rw [Iso.eq_comp_inv, interchanger_naturality_left p.cuspR.hom p.ev,
    interchanger_id_left_hom R p.ev (id_comp_eOne_eq p)]

/-- `β ⊗ I = β` (GM0), as an equation between 2-cells of `B(X, Y)` after the casts `r•_X`, `r_Y`:
`map₂_congr_conj` at `rightUnitSource_eq`. -/
theorem unit_map₂_conj' {X Y : B} {k k' : X ⟶ Y} (β : k ⟶ k')
    (r₁ : eqToHom (tensorObj_unit X).symm ≫ ((k ⊗ₘ 𝟙 (unitObj B)) ≫ eqToHom (tensorObj_unit Y)) = k)
    (r₂ : eqToHom (tensorObj_unit X).symm ≫ ((k' ⊗ₘ 𝟙 (unitObj B)) ≫ eqToHom (tensorObj_unit Y)) = k') :
    eqToHom (tensorObj_unit X).symm ◁ ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (unitObj B))) ▷
        eqToHom (tensorObj_unit Y)) =
      eqToHom r₁ ≫ β ≫ eqToHom r₂.symm :=
  map₂_congr_conj IsGrayMonoid.rightUnitSource_eq β r₁ r₂

/-- The `β`-block of the left side: `W ◁ ((T ◁ (β ⊗ I)) ▷ r_X) = cast ; (k ◁ β) ; cast` for `W ⊙ T ⊙ r_X = k`
(the mirror of `unitBlock_beta_gen`). -/
theorem unitBlock_beta_gen' {X P : B} (W : X ⟶ P) (T : P ⟶ X ⊗ unitObj B) {k : X ⟶ X} (β : 𝟙 X ⟶ k)
    (hk : W ≫ (T ≫ eqToHom (tensorObj_unit X)) = k)
    (q₁ : W ≫ ((T ≫ (𝟙 X ⊗ₘ 𝟙 (unitObj B))) ≫ runit X) = k ≫ 𝟙 X)
    (q₂ : k ≫ k = W ≫ ((T ≫ (k ⊗ₘ 𝟙 (unitObj B))) ≫ runit X)) :
    W ◁ ((T ◁ (tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 (unitObj B)))) ▷ runit X) =
      eqToHom q₁ ≫ k ◁ β ≫ eqToHom q₂ := by
  have hT : T = (T ≫ eqToHom (tensorObj_unit X)) ≫ eqToHom (tensorObj_unit X).symm := by simp
  rw [whiskerLeft_congr' hT, comp_whiskerLeft (T ≫ eqToHom (tensorObj_unit X))
    (eqToHom (tensorObj_unit X).symm), whiskerRight_congr' _ (runit_eqToHom X)]
  simp only [comp_whiskerRight, Category.assoc, eqToHom_whiskerRight', Bicategory.whiskerLeft_comp,
    whiskerLeft_eqToHom', Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans_assoc]
  have r₁ : eqToHom (tensorObj_unit X).symm ≫ ((𝟙 X ⊗ₘ 𝟙 (unitObj B)) ≫ eqToHom (tensorObj_unit X)) =
      𝟙 X := by
    simp [id_tensorHom_id]
  have r₂ : eqToHom (tensorObj_unit X).symm ≫ ((k ⊗ₘ 𝟙 (unitObj B)) ≫ eqToHom (tensorObj_unit X)) = k := by
    rw [tensorHom_id]; simp
  rw [whisker_assoc, whisker_assoc, unit_map₂_conj' β r₁ r₂]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom',
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
  rw [comp_whiskerLeft_symm, whiskerLeft_congr' hk β]
  simp only [Category.assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans_assoc, eqToHom_trans]

/-- The source of the `β`-block of the left side is `g ⊙ U_R` (with `r_g⁻¹`'s cast). -/
theorem phiIn_unit_eq :
    lunitInv R ≫ (sWord p ≫ (assoc R L R ≫
      ((eOne p ≫ (𝟙 R ⊗ₘ 𝟙 (unitObj B))) ≫ runit R))) = triangleOneCell p.coev p.ev ≫ 𝟙 R := by
  rw [triangleOneCell_eq_word, Bicategory.Strict.comp_id]
  simp only [id_tensorHom_id, Bicategory.Strict.comp_id, sWord, eOne]

/-- The `β`-block in the nested whiskering of `betaCellL`: `l•_R ◁ (S ◁ (a ◁ ((E₁ ◁ (β ⊗ I)) ▷ r_R))) =
cast ; (g ◁ β) ; cast`. -/
theorem betaBlock_eq :
    lunitInv R ◁ (sWord p ◁ (assoc R L R ◁
      ((eOne p ◁ (tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 (unitObj B)))) ▷ runit R))) =
      eqToHom (phiIn_unit_eq p) ≫ triangleOneCell p.coev p.ev ◁ p.cuspR.hom ≫
        eqToHom (comp_eq_comp_tensorUnit p) := by
  have hk : ((lunitInv R ≫ sWord p) ≫ assoc R L R) ≫ (eOne p ≫ eqToHom (tensorObj_unit R)) =
      triangleOneCell p.coev p.ev := by
    rw [triangleOneCell_eq_word, runit_eqToHom]
    simp only [Category.assoc, sWord, eOne]
  have q₁ : ((lunitInv R ≫ sWord p) ≫ assoc R L R) ≫
      ((eOne p ≫ (𝟙 R ⊗ₘ 𝟙 (unitObj B))) ≫ runit R) = triangleOneCell p.coev p.ev ≫ 𝟙 R := by
    rw [← phiIn_unit_eq]; simp only [Category.assoc]
  have q₂ : triangleOneCell p.coev p.ev ≫ triangleOneCell p.coev p.ev =
      ((lunitInv R ≫ sWord p) ≫ assoc R L R) ≫
        ((eOne p ≫ (triangleOneCell p.coev p.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit R) := by
    rw [comp_eq_comp_tensorUnit]; simp only [Category.assoc]
  rw [comp_whiskerLeft_symm (lunitInv R) (sWord p),
    comp_whiskerLeft_symm (lunitInv R ≫ sWord p) (assoc R L R),
    unitBlock_beta_gen' ((lunitInv R ≫ sWord p) ≫ assoc R L R) (eOne p) p.cuspR.hom hk q₁ q₂]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]

/-- Steps 1-6: the node's rewritten left side equals `r_g⁻¹ ; (g ◁ β) ; K_L`. -/
theorem leftRewritten_eq_rightUnitorInv_cuspR_kL :
    leftRewritten p =
      (ρ_ (triangleOneCell p.coev p.ev)).inv ≫ triangleOneCell p.coev p.ev ◁ p.cuspR.hom ≫ kL p := by
  simp only [leftRewritten, kL, betaCellL]
  rw [beta_whiskerRight_eOne]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.inv, eqToHom_whiskerRight', whiskerLeft_eqToHom',
    eqToHom_trans_assoc]
  rw [betaBlock_eq]
  simp only [Category.assoc, eqToHom_trans_assoc]


/-! ### Step 0 and the theorem -/

omit [MonoidalBicategory B] [IsGrayMonoid B] in
/-- `(x ; y, 1_u) = (x, 1_u) ; (y, 1_u)` in the product bicategory (`1_u ; 1_u = 1_u`). -/
theorem comp_mkHom_id {X X' Y : B} {a b c : X ⟶ X'} (x : a ⟶ b) (y : b ⟶ c) {u : Y ⟶ Y} :
    (x ≫ y) ×ₘ 𝟙 u = (x ×ₘ 𝟙 u) ≫ (y ×ₘ 𝟙 u) :=
  Prod.ext rfl (by simp)

/-- Step 0: `starC p = leftRewritten p`. `Φ.map θ = (θ ⊗ 1_{U_R}) ▷ evLegRight R` by definition; `− ⊗ U_R` and the
whiskerings preserve composition and casts (`comp_mkHom_id`, `map₂_comp`, `tensor_map₂_eqToHom_id`,
`comp_whiskerRight`, `whiskerLeft_comp`), the two non-cast factors are `starC_betaRegion'` and `starC_sigmaRegion'`,
and the casts between equal 1-cells compose (`eqToHom_trans`). -/
theorem starC_eq_leftRewritten : starC p = leftRewritten p := by
  show eqToHom (triangleOneCell_eq_phiSrc p) ≫
      lunitInv R ◁ ((tensorFun B).map₂ (coevLeftCell p ×ₘ 𝟙 (𝟙 R)) ▷ p.evLegRight R) ≫
      eqToHom (phiTgt_eq_zWord p) = leftRewritten p
  simp only [coevLeftCell, comp_mkHom_id]
  rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, tensor_map₂_eqToHom_id,
    tensor_map₂_eqToHom_id]
  simp only [leftRewritten, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    eqToHom_whiskerRight', whiskerLeft_eqToHom']
  rw [starC_betaRegion', starC_sigmaRegion']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- **The left side of `(★)` equals `r_g⁻¹ ; (g ◁ β) ; K_L`** (DAG node `lem_gray_swallowtail_left_side`; Pstrągowski,
lines 1037-1050, "Using the naturality of the interchanger we can rewrite the left hand side of the equation as"):
`starC p = r_g⁻¹ ; (g ◁ β) ; K_L` as 2-cells `g ⇒ Z` of `B(R, R)`, with `K_L = kL p`; the node's
`[(S ◁ (β ⊗ LR)) ▷ E₁] ; [(Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁] = r_g⁻¹ ; (g ◁ β) ; K_L` with its left side taken as `Φ` of
the (C)-left side (`starC`), which the node's rewritten form `leftRewritten p` equals by (GM0) and (GM4).

**Proof.** (0) `starC p = leftRewritten p`: `Φ(c ◁ (β ⊗ L)) = (c ⊗ R) ◁ ((β ⊗ L) ⊗ R) = S ◁ (β ⊗ LR)` and
`Φ(r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) = (Σ_{c,c}⁻¹ ⊗ R) ▷ (R ⊗ e ⊗ LR) = Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)`, whiskered by `E₁`, by (GM0) for
2-cells (`Pseudofunctor.map₂_congr_heq` at `assocSource_eq`, `comp_tensorHom_id`), the cubical casts in
`cuspRTensorL` (`tensor_mapComp_id_right`, `tensor_mapId_eqToIso`) and (GM4) `interchanger_tensorHom_id_heq`
(`lem_gray_interchanger_tensor`), `coevInterchange` being `(interchanger c c).symm`. Then the node's six steps
(detailed in the module docstring): (1) (GM1 (i), `interchanger_naturality_left` at `β : U_R ⇒ g`, `k = e`):
`((β ⊗ LR) ▷ (R ⊗ e)) ; Σ_{g,e} = Σ_{U_R,e} ; ((R ⊗ e) ◁ (β ⊗ I))`; (2) (GM3, `interchanger_id_left_hom`): `Σ_{U_R,e}` is a
cast, `β ⊗ I` is `β` between the casts of `tensorHom_id`; (3) `Σ_{g,e}` is invertible:
`(β ⊗ LR) ▷ (R ⊗ e) = Σ_{U_R,e} ; ((R ⊗ e) ◁ (β ⊗ I)) ; Σ_{g,e}⁻¹`; (4) whisker with `l•_R ◁ (S ◁ (a ◁ −))` and `− ▷ r_R`
(`whiskerLeft_comp`, `comp_whiskerRight`); (5) the prefix `[cast] ; (… ◁ (Σ_{U_R,e} ▷ r_R)) ; [cast]`, a composite of
casts from `g` to `g ⊙ U_R`, is `r_g⁻¹` (`eqToHom_trans`, `Strict.rightUnitor_eqToIso`), and the middle factor is
`g ◁ β` up to the associators (`comp_whiskerLeft`, `Strict.associator_eqToIso`); (6) hence the left side is
`r_g⁻¹ ; (g ◁ β) ; [cast] ; (… ◁ (Σ_{g,e}⁻¹ ▷ r_R)) ; [cast] ; sigmaCellL ; [cast] = r_g⁻¹ ; (g ◁ β) ; K_L`, the factor
`sigmaCellL` being unchanged and `K_L` the bracket by definition. -/
theorem leftSide :
    starC p =
      (ρ_ (triangleOneCell p.coev p.ev)).inv ≫ triangleOneCell p.coev p.ev ◁ p.cuspR.hom ≫ kL p := by
  rw [starC_eq_leftRewritten, leftRewritten_eq_rightUnitorInv_cuspR_kL]

end Cattrace.MonoidalBicategory.DualPair
