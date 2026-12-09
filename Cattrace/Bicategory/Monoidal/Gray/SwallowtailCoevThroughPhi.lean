import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.GraySwallowtailForm
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide
import Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts

/-!
# Swallowtail (C) through the faithful functor `Φ = (− ⊗ R) ⊙ (R ⊗ e)` in a Gray monoid

DAG node `lem_gray_swallowtail_coev_through_phi` (stated stage 2 and proved stage 3, G1, 2026-10-25), step 2 of
`pstragowski_thm_strictification_gray_case`, the mirror of `lem_gray_swallowtail_ev_through_psi`
(`Cattrace.Bicategory.Monoidal.Gray.SwallowtailEvThroughPsi`). Source: Pstrągowski, *On dualizable objects in
monoidal bicategories*, `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
'Proof (of strictification for dual pairs in Gray-monoids)', lines 1000-1035: "By Lemma `lem:hom_equivalences`, it
is enough to show that [his first displayed equation] as the functor `(R ⊗ e) ∘ (− ⊗ R)` is an equivalence on the
respective Hom-categories"; the Gray form of (C) at lines 852-860. arXiv:1411.6691.

## Setting and letters

`B` is a Gray monoid (`[MonoidalBicategory B] [IsGrayMonoid B]`, `def_gray_monoid`,
`Cattrace.Bicategory.Monoidal.Gray`), `p : DualPair L R` a dual pair `(L, R, e, c, α, β)`
(`pstragowski_defn_dual_pair`): `e = p.ev : L ⊗ R → I`, `c = p.coev : I → R ⊗ L`,
`α = p.cuspL.hom : U_L ⇒ g' = triangleOneCellDual c e`, `β = p.cuspR.hom : U_R ⇒ g = triangleOneCell c e`.
Composition is diagrammatic (`f ≫ g` = "`f` then `g`"); `X ⊗ k := 𝟙 X ⊗ₘ k`, `f ⊗ Y := f ⊗ₘ 𝟙 Y`; for a 2-cell `φ`,
`φ ⊗ Y := (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y))` and `X ⊗ φ := (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ)`. The words and cells
of (★) are those of the two landed modules of the parent's steps 3 and 5, all inside the hom-category `B(R, R)`
with the (GM0) casts written as `eqToHom`s of 0-cell and 1-cell equalities:

* the hub `Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide` (node `lem_gray_swallowtail_right_side`, G3):
  `S = c ⊗ R` ↦ `sWord p`; `E₁ = R ⊗ e` ↦ `eOne p`; `g = S ⊙ E₁` ↦ `triangleOneCell p.coev p.ev`
  (`= l•_R ⊙ S ⊙ a ⊙ E₁ ⊙ r_R`, `triangleOneCell_eq_word`; `= psiIn p = (S ⊙ U_{RLR}) ⊙ E₁`,
  `triangleOneCell_eq_psiIn`); `tailWord p = a ⊙ E₁ ⊙ r_R`; the common target
  `Z = S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁` ↦ `Z p = zWord p`; the common cell
  `X = (S ◁ (R ⊗ α ⊗ R)) ▷ E₁ : (S ⊙ U_{RLR}) ⊙ E₁ ⇒ Z` ↦ `X p : triangleOneCell p.coev p.ev ⟶ Z p`, with
  `R ⊗ α ⊗ R` read as `(R ⊗ α) ⊗ R = alphaRR p = (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ α) ×ₘ 𝟙 (𝟙 R))`
  (the form `Φ` produces, see step 3 below) and the casts `triangleOneCell_eq_psiIn`, `uRLR_eq`, `xWord_eq_zWord`;
* `Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide` (node `lem_gray_swallowtail_left_side`, G4):
  the left side of the Gray form (C_G) of (C) ↦ `coevLeftCell p : c ⊙ U_{RL} ⟶ c ⊙ (U_R ⊗ T_L)` in `B(I, R ⊗ L)`,
  `(c ◁ (β ⊗ L)) ; [cast coevLegIn_eq_gray] ; (r•_I ◁ (Σ_{c,c}⁻¹ ▷ W')) ; [cast coevLegOut_eq_gray]` with
  `β ⊗ L = p.cuspRTensorL.hom`, `Σ_{c,c}⁻¹ = p.coevInterchange.hom` (`coevInterchange = (interchanger c c).symm`,
  the same composite of a tensorator, `⊗` of a pair of unitors and a tensorator, recorded in
  `Cattrace.Bicategory.Monoidal.GraySwallowtailForm`) and `W' = a ⊙ (R ⊗ a•) ⊙ (R ⊗ (e ⊗ L)) ⊙ (R ⊗ l_L)` the 1-cell
  `R ⊗ e ⊗ L` up to casts; the functor `Φ := (− ⊗ R) ⊙ E₁ : G(I, RL) → G(R, R)` ↦
  `p.tensorRightHomInv (unitObj B) R : (unitObj B ⟶ R ⊗ L) ⥤ (unitObj B ⊗ R ⟶ R)`
  (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`: `Φ.obj x = (x ⊗ₘ 𝟙 R) ≫ p.evLegRight R` with
  `evLegRight R = a ⊙ E₁ ⊙ r_R`, `Φ.map θ = (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 R)) ▷ p.evLegRight R`), the pseudoinverse
  `Ψ` of part (1) of `pstragowski_lem_hom_equivalences` at `X = I`, `Y = R`, i.e. the inverse functor of the
  equivalence `p.tensorRightHomEquiv (unitObj B) R`; it lands in `B(I ⊗ R, R)`, transported to `B(R, R)` by the cast
  `l•_R = lunitInv R` (`lunitInv_eqToHom`); the left side of (★) ↦
  `starC p = eqToHom (triangleOneCell_eq_phiSrc p) ≫ lunitInv R ◁ Φ.map (coevLeftCell p) ≫ eqToHom (phiTgt_eq_zWord p)
  : triangleOneCell p.coev p.ev ⟶ Z p`, `Φ` applied to the (C)-left side itself; its rewritten form
  `[(S ◁ (β ⊗ LR)) ▷ E₁] ; [(Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁]` ↦ `leftRewritten p` (cells `betaCellL p`,
  `sigmaCellL p`, `Σ_{c,c⊗R} = sigmaCS p = interchanger c (sWord p)`).

## Statement

`swallowtailCoev p = 𝟙 c ⟺ (★)`, where `swallowtailCoev p` is the Swallowtail composite (C) of
`pstragowski_defn_coherent_dual_pair` (`Cattrace.Bicategory.Monoidal.CoherentDualPair`) and (★) is
`starC p = X p`, i.e. `Φ(left side of (C_G)) = (S ◁ (R ⊗ α ⊗ R)) ▷ E₁` as 2-cells `g ⇒ Z` in `B(R, R)`. The node
states the equivalence for the Gray form (C_G) of (C), `[c ◁ (β ⊗ L)] ; [Σ_{c,c}⁻¹ ▷ (R ⊗ e ⊗ L)] = c ◁ (R ⊗ α)`,
in the terms of `swallowtail_gray_form`: `coevLeftCell p = p.coev ◁ p.tensorRCuspL.hom` (`tensorRCuspL.hom = R ⊗ α`
up to the cast unit constraint and tensorators); `swallowtailCoev p = 𝟙 c` and (C_G) are equivalent by
`swallowtail_gray_form` (the proved reduction `swallowtailCoev_eq_id_iff_coevLeftCell` below), which is why the
theorem is stated for `swallowtailCoev p = 𝟙 c` directly (the form agreed with the prover of
`pstragowski_thm_strictification_gray_case`, whose step 2 this is, and the exact mirror of
`swallowtailEv_gray_iff_through_psi`). The node's (★) has the rewritten left side `leftRewritten p`; the landed
`SwallowtailLeftSide` takes `starC p` (`Φ` of the (C)-left side) as the left side of (★) and makes the rewriting
`starC p = leftRewritten p` (the node's steps 2 and 3 of this node, `Φ` of the two factors) step 0 of its theorem
`leftSide`, so that this node needs only the faithfulness of `Φ` and `Φ` of the right side.

## The Lean proof

`swallowtailCoev_gray_iff_through_phi` is proved (stage 3, G1). Step 0 is `swallowtailCoev_eq_id_iff_coevLeftCell`;
step 1 is `Equivalence.faithful_inverse` of `p.tensorRightHomEquiv I R` (its inverse functor is `Φ` by definition) with
`Functor.map_injective`, together with `eqToHom_whiskerLeft_injective` for the transport `l•_R ◁ −` (a cast,
`lunitInv_eqToHom`) and `Iso.cancel_iso_hom_left/right` for the two casts of `starC`; step 4 is
`X_eq_phi_tensorRCuspL`, from the per-region cast lemmas `tensorRight_mapComp_hom_eqToHom`,
`tensorRight_mapComp_inv_eqToHom` (the composition constraints of `− ⊗ Z` are casts), `tensorRight_map₂_whiskerLeft`
((GM0) for 2-cells: `(f ◁ η) ⊗ Z` is `(f ⊗ Z) ◁ (η ⊗ Z)` between casts) — these four general lemmas live in
`Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts` (node `lem_gray_tensor_right_casts`) — and `tensorRCuspL_hom_eq`
(`R ⊗ α` with its unit constraint and tensorators erased), followed by one erasing `simp only` (`whisker_assoc`,
`Strict.associator_eqToIso`, `eqToHom_whiskerRight`, `whiskerLeft_eqToHom`, `eqToHom_trans`); step 5 is the
assembly in the main theorem. Steps 2-3 are not needed (see above). No `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`.

## Proof (the node's five steps, with the reduction of `swallowtail_gray_form` in front)

0. (C) ⟺ (C_G): by `swallowtail_gray_form` (second conjunct),
   `swallowtailCoev p = (ρ_ c)⁻¹ ; coevLeftCell p ; (c ◁ tensorRCuspL.inv) ; ρ_ c`, so `swallowtailCoev p = 𝟙 c` iff
   `coevLeftCell p = c ◁ tensorRCuspL.hom` (cancel the unitors, `Iso.inv_comp_eq_id`, `cancel_mono`, and compose
   with the invertible `c ◁ tensorRCuspL.hom`, `Iso.comp_inv_eq_id` for `whiskerLeftIso`): this is
   `swallowtailCoev_eq_id_iff_coevLeftCell`, proved here.
1. `Φ` is faithful (the node's step 1). `Φ = p.tensorRightHomInv I R` is the inverse functor of the equivalence
   `p.tensorRightHomEquiv I R` (`CategoryTheory.Equivalence.mk Φ' Φ _ _`, so `.inverse = Φ` by definition;
   `pstragowski_lem_hom_equivalences`, part (1), `X = I`, `Y = R`, `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`,
   sorry-free), hence faithful (`mathlib_equivalence_fully_faithful`: `Equivalence.faithful_inverse`,
   `Functor.map_injective_iff`). So is the transport to `B(R, R)`: `lunitInv R ◁ −` is injective on 2-cells
   (`lunitInv R` is the cast `eqToHom (unit_tensorObj R).symm`, `lunitInv_eqToHom`, and whiskering with a cast is a
   bijection: `subst`, `id_whiskerLeft`, or `lunit R ◁ −` as a left inverse up to the casts of `Strict`), and
   conjugation by the casts `eqToHom (triangleOneCell_eq_phiSrc p)`, `eqToHom (phiTgt_eq_zWord p)` is injective
   (`cancel_epi`, `cancel_mono`, casts being isomorphisms). Hence (C_G) holds iff
   `starC p = eqToHom (triangleOneCell_eq_phiSrc p) ≫ lunitInv R ◁ Φ.map (c ◁ tensorRCuspL.hom) ≫ eqToHom (phiTgt_eq_zWord p)`.
2. `Φ` of the first factor of (C_G), `Φ(c ◁ (β ⊗ L)) = ((c ◁ (β ⊗ L)) ⊗ R) ▷ E₁ = (S ◁ ((β ⊗ L) ⊗ R)) ▷ E₁ = (S ◁ (β ⊗ LR)) ▷ E₁`
   by (GM0) (the node's step 2): not needed for the theorem as stated, since `starC p` is `Φ` of the whole
   (C)-left side by definition; it is part of step 0 of `leftSide` (`starC p = leftRewritten p`,
   `Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide`), where it reads: `Φ.map (c ◁ cuspRTensorL.hom) =
   [cast] ; betaCellL p ; [cast]` by `(x ◁ φ) ⊗ Z = (x ⊗ Z) ◁ (φ ⊗ Z)` (the naturality of the tensorator,
   `Pseudofunctor.map₂_whisker_left`, with the tensorator at `((c, U_R), (U_{RL}, U_R))` the cast
   `IsGrayMonoid.tensor_mapComp_id_right`), `cuspRTensorL.hom = [cast] ; (β ⊗ L) ; [cast]` (`tensor_mapId_eqToIso`,
   `tensor_mapComp_id_right`, `tensor_map₂_eqToHom_id`) and `(β ⊗ L) ⊗ R = β ⊗ LR` (`⊗ ∘ (⊗ × 1) = ⊗ ∘ (1 × ⊗)` on
   2-cells, `IsGrayMonoid.assocSource_eq` through `Cattrace.Pseudofunctor.map₂_congr_heq`, and `id_tensorHom_id`).
3. `Φ` of the second factor, `Φ(Σ_{c,c}⁻¹ ▷ (R ⊗ e ⊗ L)) = ((Σ_{c,c}⁻¹ ⊗ R) ▷ (R ⊗ e ⊗ LR)) ▷ E₁ =
   (Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁` (the node's step 3): likewise part of step 0 of `leftSide`, where it reads
   `Φ.map (r•_I ◁ (coevInterchange.hom ▷ W')) = [cast] ; sigmaCellL p ; [cast]` by (GM0) for `(φ ▷ y) ⊗ Z` and
   `(x ◁ φ) ⊗ Z` (`map₂_whisker_right`, `map₂_whisker_left`, cast tensorators), `r•_I ⊗ R` a cast, `W' ⊗ R = R ⊗ e ⊗ LR` up
   to casts (`tensorHom_assoc`, the structural factors casts) and (GM4) (i) `Σ_{c,c} ⊗ R = Σ_{c,c⊗R}`
   (`interchanger_tensorHom_id_heq` of `lem_gray_interchanger_tensor` at `f = k = c`, `Z = R`, with
   `coevInterchange = (interchanger c c).symm`; inverses: `− ⊗ R` is a functor on 2-cells).
4. `Φ` of the right side (the node's step 4): `lunitInv R ◁ Φ.map (c ◁ tensorRCuspL.hom) = [cast] ; X p ; [cast]`, i.e.
   `eqToHom (triangleOneCell_eq_phiSrc p) ≫ lunitInv R ◁ Φ.map (c ◁ tensorRCuspL.hom) ≫ eqToHom (phiTgt_eq_zWord p) = X p`.
   `Φ.map (c ◁ tensorRCuspL.hom) = (tensorFun B).map₂ ((c ◁ tensorRCuspL.hom) ×ₘ 𝟙 (𝟙 R)) ▷ evLegRight R`
   (`tensorRightHomInv_map`); by (GM0), `(c ◁ φ) ⊗ R = [cast] ; (S ◁ (φ ⊗ R)) ; [cast]` (`map₂_whisker_left` of `⊗`,
   the tensorator at `((c, U_R), (U_{RL}, U_R))` the cast `tensor_mapComp_id_right`); `tensorRCuspL.hom =
   ι⁻¹ ; (R ⊗ α) ; [four inverse tensorators]` with `ι = mapId` and the tensorators `tensorLeftComp` casts
   (`tensor_mapId_eqToIso`, `tensor_mapComp_id_left`), so `tensorRCuspL.hom ⊗ R = [cast] ; ((R ⊗ α) ⊗ R) ; [cast]`
   (`map₂_comp`, `tensor_map₂_eqToHom_id`), and `(R ⊗ α) ⊗ R` is literally `alphaRR p`; `S ◁ (φ ▷ evLegRight R)`
   is `(S ◁ φ) ▷ tailWord p` up to the associator of the strict `B` (`whisker_assoc`, `Strict.associator_eqToIso`),
   with `evLegRight R = tailWord p` by definition. The source and target casts are the uniqueness of casts between
   equal 1-cells (`eqToHom_trans`, `eqToHom_refl`): the source `l•_R ⊙ Φ(c ⊙ U_{RL}) = g = psiIn p` and `U_{RLR} =
   (U_R ⊗ U_L) ⊗ U_R` (`triangleOneCell_eq_phiSrc`, `triangleOneCell_eq_psiIn`, `uRLR_eq`), the target
   `l•_R ⊙ Φ(c ⊙ (U_R ⊗ T_L)) = S ⊙ (R ⊗ g' ⊗ R) ⊙ E₁ = Z` (`phiTgt_eq_zWord`, `xWord_eq_zWord`).
5. Assembly (the node's step 5): by step 1, (C_G) iff `starC p = [cast] ; lunitInv R ◁ Φ.map (c ◁ tensorRCuspL.hom) ; [cast]`,
   which by step 4 is `starC p = X p`; with step 0, `swallowtailCoev p = 𝟙 c ⟺ starC p = X p`. (Steps 2-3 then give
   the node's literal (★), `leftRewritten p = X p`, through `leftSide`'s step 0.) ∎
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]
variable {L R : B} (p : DualPair L R)

/-- The Swallowtail composite (C) in a Gray monoid is `(ρ_ c)⁻¹ ; coevLeftCell p ; (c ◁ (R ⊗ α)⁻¹) ; ρ_ c`: the second
conjunct of `swallowtail_gray_form` with its middle four regions named `coevLeftCell p`
(`Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide`). -/
theorem swallowtailCoev_eq_coevLeftCell :
    p.swallowtailCoev =
      (ρ_ p.coev).inv ≫ coevLeftCell p ≫ p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom := by
  rw [(swallowtail_gray_form p).2]
  simp only [coevLeftCell, Category.assoc]

/-- **(C) ⟺ (C_G)** (step 0): in a Gray monoid the Swallowtail equation (C), `swallowtailCoev p = 𝟙 c`, holds iff
its Gray form holds, `coevLeftCell p = c ◁ (R ⊗ α)` with `R ⊗ α = p.tensorRCuspL.hom`
(Pstrągowski lines 852-860, the (C) diagram; `swallowtail_gray_form`): cancel the unitors `ρ_ c` and compose with the
invertible last region `c ◁ tensorRCuspL.inv`. -/
theorem swallowtailCoev_eq_id_iff_coevLeftCell :
    p.swallowtailCoev = 𝟙 p.coev ↔ coevLeftCell p = p.coev ◁ p.tensorRCuspL.hom := by
  rw [swallowtailCoev_eq_coevLeftCell]
  constructor
  · intro h
    have h1 := (Iso.inv_comp_eq_id (ρ_ p.coev)).mp h
    rw [← Category.assoc] at h1
    have h2 : coevLeftCell p ≫ p.coev ◁ p.tensorRCuspL.inv = 𝟙 _ :=
      (cancel_mono (ρ_ p.coev).hom).mp (by rw [Category.id_comp]; exact h1)
    rw [← whiskerLeftIso_inv] at h2
    exact (Iso.comp_inv_eq_id _).mp h2
  · intro h
    rw [h, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]

/-! ### Step 1's injectivity and the (GM0) casts met by `Φ` are in `Cattrace.Bicategory.Monoidal.Gray.TensorRightCasts`
(`eqToHom_whiskerLeft_injective`, `tensorRight_mapComp_hom_eqToHom`, `tensorRight_mapComp_inv_eqToHom`,
`tensorRight_map₂_whiskerLeft`, DAG node `lem_gray_tensor_right_casts`); here the cast of `R ⊗ α` and step 4. -/

set_option backward.isDefEq.respectTransparency false in
/-- `R ⊗ α` with its unit constraint and its four tensorators erased (the right side of (C_G) inside
`c ◁ −`): `tensorRCuspL.hom = [cast] ; (U_R ⊗ α) ; [cast]`, the casts being `U_{RL} = U_R ⊗ U_L`
(`id_tensorHom_id`) and `U_R ⊗ T_L = (U_R ⊗ r•_L) ⊙ (U_R ⊗ (L ⊗ c)) ⊙ (U_R ⊗ a•) ⊙ (U_R ⊗ (e ⊗ L)) ⊙ (U_R ⊗ l_L)`
(`id_tensorHom_comp`); the unit constraint is `tensor_mapId_eqToIso`, the tensorators `tensorLeftComp` are
`tensor_mapComp_id_left` with the strict left unitor, and `⊗` of a cast and an identity is a cast
(`tensor_map₂_eqToHom_id`). -/
theorem tensorRCuspL_hom_eq :
    p.tensorRCuspL.hom =
      eqToHom (id_tensorHom_id R L).symm ≫ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.cuspL.hom) ≫
        eqToHom (by
          change 𝟙 R ⊗ₘ (runitInv L ≫ (𝟙 L ⊗ₘ p.coev) ≫ assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L) = _
          simp only [id_tensorHom_comp]) := by
  dsimp only [tensorRCuspL, tensorLeftComp, Iso.trans, Iso.symm, whiskerLeftIso]
  simp only [Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    IsGrayMonoid.tensor_mapId_eqToIso, IsGrayMonoid.tensor_mapComp_id_left, whiskerLeft_eqToHom,
    Category.assoc, Bicategory.whiskerLeft_comp]
  repeat rw [tensor_map₂_eqToHom_id]
  simp only [whiskerLeft_eqToHom, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- **Step 4: `Φ` of the right side of (C_G) is `X`.** `l•_R ◁ Φ(c ◁ (R ⊗ α))`, between the casts of `starC`, is
the hub's `X p = [cast] ; (l•_R ◁ (S ◁ ((R ⊗ α) ⊗ R) ▷ (a ⊙ E₁ ⊙ r_R))) ; [cast]`: `Φ` is `− ⊗ R` followed by
`− ▷ (a ⊙ E₁ ⊙ r_R)` (`tensorRightHomInv_map'`), `− ⊗ R` on a whiskering is `(c ⊗ R) ◁ −` between its
composition constraints (`Pseudofunctor.map₂_whisker_left` of `tensorRight R`), which are casts
(`tensorRight_mapComp_hom_eqToHom`), `tensorRCuspL.hom = [cast] ; (R ⊗ α) ; [cast]` (`tensorRCuspL_hom_eq`) and
`((R ⊗ α) ⊗ R)` is literally `alphaRR p` (`comp_comp_mkHom_id`, `map₂_comp`, `tensor_map₂_eqToHom_id`); then
`(S ◁ θ) ▷ E = a° ; (S ◁ (θ ▷ E)) ; a°⁻¹` (`whisker_assoc`) with `a°` a cast of the strict `B`, the casts whisker to
casts (`eqToHom_whiskerRight`, `whiskerLeft_eqToHom`) and merge (`eqToHom_trans`). -/
theorem X_eq_phi_tensorRCuspL :
    X p = eqToHom (triangleOneCell_eq_phiSrc p) ≫
      lunitInv R ◁ (p.tensorRightHomInv (unitObj B) R).map (p.coev ◁ p.tensorRCuspL.hom) ≫
      eqToHom (phiTgt_eq_zWord p) := by
  rw [tensorRightHomInv_map', tensorRight_map₂_whiskerLeft, tensorRCuspL_hom_eq, comp_comp_mkHom_id,
    (tensorFun B).map₂_comp, (tensorFun B).map₂_comp, tensor_map₂_eqToHom_id, tensor_map₂_eqToHom_id]
  simp only [DualPair.X, alphaRR, sWord, tailWord, eOne, evLegRight, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Bicategory.whisker_assoc,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- **Swallowtail (C) through `Φ`** (DAG node `lem_gray_swallowtail_coev_through_phi`; Pstrągowski lines
1000-1035, "By Lemma `lem:hom_equivalences`, it is enough to show that … as the functor `(R ⊗ e) ∘ (− ⊗ R)` is an
equivalence on the respective Hom-categories"; step 2 of `pstragowski_thm_strictification_gray_case`). In a Gray
monoid, Swallowtail (C) for the dual pair `p`, `swallowtailCoev p = 𝟙 c`, holds if and only if (★) holds:
`Φ(left side of (C_G)) = (S ◁ (R ⊗ α ⊗ R)) ▷ E₁` as 2-cells `g ⇒ Z` in `B(R, R)`, in the words of
`Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide` and of the hub `Gray.SwallowtailRightSide`: `starC p = X p`.
The node's claim is the equivalence of (★) with the Gray form (C_G) of (C),
`[c ◁ (β ⊗ L)] ; [Σ_{c,c}⁻¹ ▷ (R ⊗ e ⊗ L)] = c ◁ (R ⊗ α)`, which `swallowtail_gray_form` makes equivalent to
`swallowtailCoev p = 𝟙 c` (`swallowtailCoev_eq_id_iff_coevLeftCell`); more precisely
`Φ = p.tensorRightHomInv (unitObj B) R`, transported to `B(R, R)` by the cast `l•_R`, carries the (C_G)-left side
`coevLeftCell p` to `starC p` (by definition), its two factors to `betaCellL p` and `sigmaCellL p` (step 0 of
`leftSide`) and the right side `c ◁ (R ⊗ α)` to `X p`, each up to the (GM0) casts, and `Φ` is faithful.

**Proof** (the module docstring has the details). (0) `swallowtailCoev_eq_id_iff_coevLeftCell`: (C) iff
`coevLeftCell p = c ◁ tensorRCuspL.hom`. (1) `Φ` is the inverse functor of the equivalence
`p.tensorRightHomEquiv I R` (`pstragowski_lem_hom_equivalences` (1) at `X = I`, `Y = R`), hence faithful
(`Equivalence.faithful_inverse`, `Functor.map_injective_iff`), and so are `lunitInv R ◁ −` (a cast in a Gray monoid,
`lunitInv_eqToHom`) and the conjugation by the casts of `starC`; so (C_G) iff
`starC p = eqToHom _ ≫ lunitInv R ◁ Φ.map (c ◁ tensorRCuspL.hom) ≫ eqToHom _`. (2)-(3) `Φ` of the two factors of
the left side, `betaCellL p` and `sigmaCellL p` up to casts, by (GM0) and (GM4) `interchanger_tensorHom_id_heq`: not
needed here, `starC p` being `Φ` of the whole left side; they are step 0 of `leftSide`. (4) `Φ` of the right side:
`eqToHom (triangleOneCell_eq_phiSrc p) ≫ lunitInv R ◁ Φ.map (c ◁ tensorRCuspL.hom) ≫ eqToHom (phiTgt_eq_zWord p) = X p`
by (GM0) (`map₂_whisker_left` of `⊗` with the cast tensorator `tensor_mapComp_id_right`; `tensorRCuspL.hom =
[cast] ; (R ⊗ α) ; [cast]` by `tensor_mapId_eqToIso`, `tensor_mapComp_id_left`, `tensor_map₂_eqToHom_id`;
`(R ⊗ α) ⊗ R = alphaRR p` literally; `whisker_assoc` with the associator of the strict `B` a cast; the casts merge by
`eqToHom_trans`). (5) Steps 1 and 4 give (C_G) ⟺ `starC p = X p`; with step 0, the claim. ∎ -/
theorem swallowtailCoev_gray_iff_through_phi :
    p.swallowtailCoev = 𝟙 p.coev ↔ starC p = X p := by
  -- step 1: `Φ` is the inverse functor of the equivalence of `pstragowski_lem_hom_equivalences`, hence faithful
  have : (p.tensorRightHomInv (unitObj B) R).Faithful :=
    (p.tensorRightHomEquiv (unitObj B) R).faithful_inverse
  -- step 0 and step 4: (C) is (C_G); `X p` is `Φ` of the right side of (C_G) between the casts of `starC`
  rw [swallowtailCoev_eq_id_iff_coevLeftCell, X_eq_phi_tensorRCuspL]
  unfold starC
  -- step 5: `Φ` and `l•_R ◁ −` preserve equality, and both are injective (step 1); the casts cancel
  constructor
  · intro h
    rw [h]
  · intro h
    have h₁ := (Iso.cancel_iso_hom_left (eqToIso (triangleOneCell_eq_phiSrc p)) _ _).mp h
    have h₂ := (Iso.cancel_iso_hom_right _ _ (eqToIso (phiTgt_eq_zWord p))).mp h₁
    rw [lunitInv_eqToHom] at h₂
    exact (p.tensorRightHomInv (unitObj B) R).map_injective (eqToHom_whiskerLeft_injective _ h₂)

end Cattrace.MonoidalBicategory.DualPair
