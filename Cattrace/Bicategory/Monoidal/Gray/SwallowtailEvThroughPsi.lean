import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.GraySwallowtailForm
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide

/-!
# Swallowtail (E) through the faithful functor `Ψ = S ⊙ (R ⊗ −)` in a Gray monoid

DAG node `lem_gray_swallowtail_ev_through_psi` (stated with `sorry`, stage 2, G1, 2026-10-25), step 4 of
`pstragowski_thm_strictification_gray_case`, the mirror of `lem_gray_swallowtail_coev_through_phi`. Source:
Pstrągowski, *On dualizable objects in monoidal bicategories*,
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
'Proof (of strictification for dual pairs in Gray-monoids)', lines 1050-1100: the right-hand side is
"rewritten ... by first using the Swallowtail identity (E) to replace RαR by LRβ and some coherence", i.e. (E)
applied under the functor `S ⊙ (R ⊗ −)`, which the paper does not name (the mirror of the reduction of (C) at
lines 1000-1035 through Lemma `lem:hom_equivalences`); the Gray form of (E) at lines 860-870. arXiv:1411.6691.

## Setting and letters

`B` is a Gray monoid (`[MonoidalBicategory B] [IsGrayMonoid B]`, `def_gray_monoid`), `p : DualPair L R` a dual
pair `(L, R, e, c, α, β)` (`pstragowski_defn_dual_pair`): `e = p.ev : L ⊗ R → I`, `c = p.coev : I → R ⊗ L`,
`α = p.cuspL.hom : U_L ⇒ g' = triangleOneCellDual c e`, `β = p.cuspR.hom : U_R ⇒ g = triangleOneCell c e`.
Composition is diagrammatic (`f ≫ g` = "`f` then `g`"); `X ⊗ k := 𝟙 X ⊗ₘ k`, `f ⊗ Y := f ⊗ₘ 𝟙 Y`; for a 2-cell `φ`,
`X ⊗ φ := (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ)`. The words of (★') are those of the landed module
`Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide` (node `lem_gray_swallowtail_right_side`, G3), which
fixes the Lean form of the node's letters, all inside the hom-category `B(R, R)` with the (GM0) casts written:

* `S = c ⊗ R` ↦ `sWord p = p.coev ⊗ₘ 𝟙 R`; `E₁ = R ⊗ e` ↦ `eOne p = 𝟙 R ⊗ₘ p.ev`; `g = S ⊙ E₁` ↦
  `triangleOneCell p.coev p.ev = l•_R ⊙ S ⊙ a ⊙ E₁ ⊙ r_R` (`= psiIn p = (S ⊙ U_{RLR}) ⊙ E₁`,
  `triangleOneCell_eq_psiIn`); `tailWord p = a ⊙ E₁ ⊙ r_R`;
* `Z = S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁` ↦ `Z p = zWord p`;
* `X = (S ◁ (R ⊗ α ⊗ R)) ▷ E₁ : (S ⊙ U_{RLR}) ⊙ E₁ ⇒ Z` ↦ `X p : triangleOneCell p.coev p.ev ⟶ Z p`
  (`R ⊗ α ⊗ R` read as `(R ⊗ α) ⊗ R = alphaRR p`, the form of `lem_gray_swallowtail_coev_through_phi`, with the
  casts `triangleOneCell_eq_psiIn`, `uRLR_eq`, `xWord_eq_zWord`);
* `RL ⊗ β : U_{RLR} ⇒ RL ⊗ g` ↦ `(tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ L)) ×ₘ p.cuspR.hom)`;
  `S ◁ ((RL ⊗ β) ▷ E₁)` ↦ `betaCell p : psiIn p ⟶ psiG p`;
* `Σ_{e,e} = evInterchange` ↦ `p.evInterchange` (`= interchanger p.ev p.ev`, the same composite);
  `R ⊗ Σ_{e,e}⁻¹` ↦ `(tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.evInterchange.inv)`;
  `S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)` ↦ `sigmaCell p : psiSplit p ⟶ zWord p`;
* the right side of (★'), `[S ◁ ((RL ⊗ β) ▷ E₁)] ; [S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)]` ↦
  `starE p = eqToHom (triangleOneCell_eq_psiIn p) ≫ betaCell p ≫ eqToHom (psiG_eq_psiSplit p) ≫ sigmaCell p`;
* `Ψ = S ⊙ (R ⊗ −) : G(LR, I) → G(R, R)` ↦ `p.tensorLeftHomFunctor R (unitObj B)`
  (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`; `Ψ.obj y = p.coevLegLeft R ≫ (𝟙 R ⊗ₘ y)` with
  `coevLegLeft R = l•_R ⊙ S ⊙ a`, `Ψ.map θ = p.coevLegLeft R ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ)`), the functor
  `Φ'` of part (2) of `pstragowski_lem_hom_equivalences` at `X = R`, `Y = I`, an equivalence
  `p.tensorLeftHomEquiv R I`; it lands in `B(R, R ⊗ I)`, and the words of `SwallowtailRightSide` end with
  `r_R : R ⊗ I → R` (a cast), so "`Ψ` applied" below means `Ψ.map (−) ▷ runit R`, transported by casts.

## Statement

`swallowtailEv p = 𝟙 e ⟺ (★')`, where `swallowtailEv p` is the Swallowtail composite (E) of
`pstragowski_defn_coherent_dual_pair` (`Cattrace.Bicategory.Monoidal.CoherentDualPair`) and (★') is `X p = starE p`,
i.e. `X = [S ◁ ((RL ⊗ β) ▷ E₁)] ; [S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)]` as 2-cells `g ⇒ Z` in `B(R, R)`. The node
states the equivalence for the Gray form (E_G) of (E), `[(α ⊗ R) ▷ e] ; [(L ⊗ c ⊗ R) ◁ Σ_{e,e}] = (L ⊗ β) ▷ e`, in the
terms of `swallowtail_gray_form`: `(cuspLTensorR.hom ▷ e) ; [cast evLegIn_eq_gray] ; (W ◁ (evInterchange.hom ▷ l_I)) ;
[cast evLegOut_eq_gray] = tensorLCuspR.hom ▷ e` (`W = (L ⊗ l•_R) ⊙ (L ⊗ (c ⊗ R)) ⊙ (L ⊗ a) ⊙ a•`, the 1-cell
`L ⊗ c ⊗ R` up to casts; `evInterchange = Σ_{e,e} = interchanger e e`, the same composite, to be recorded in
`GraySwallowtailForm`); `swallowtailEv p = 𝟙 e` and (E_G) are equivalent by `swallowtail_gray_form` (step 1), which
is why the theorem is stated for `swallowtailEv p = 𝟙 e` directly (the form agreed with the prover of
`pstragowski_thm_strictification_gray_case`, whose step 4 this is).

## Proof (the node's five steps, with the reduction of step 1 in front)

1. (E) ⟺ (E_G): by `swallowtail_gray_form` (first conjunct), `swallowtailEv p = (λ_ e)⁻¹ ; A ; M ; (tensorLCuspR.inv ▷ e)
   ; λ_ e` with `A := cuspLTensorR.hom ▷ e` and `M := [cast] ; (W ◁ (evInterchange.hom ▷ l_I)) ; [cast]`; so
   `swallowtailEv p = 𝟙 e` iff `A ; M = tensorLCuspR.hom ▷ e` (cancel the unitors and compose with
   `tensorLCuspR.hom ▷ e`: `Iso.inv_comp_eq`, `whiskerRight_inv_hom`/`cancel_epi`), which is (E_G).
2. `Ψ` is faithful: it is the functor of the equivalence `p.tensorLeftHomEquiv R I`
   (`pstragowski_lem_hom_equivalences`, part (2), `X = R`, `Y = I`, `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`,
   sorry-free), hence faithful (`mathlib_equivalence_fully_faithful`: `Functor.IsEquivalence.faithful`,
   `Functor.map_injective`); so is `− ▷ runit R` (`runit R` is the cast `eqToHom (tensorObj_unit R)` in a Gray monoid,
   `runit_eqToHom`, and whiskering with a cast is a bijection of 2-cells). So (E_G) holds iff
   `Ψ.map (A ; M) ▷ r_R = Ψ.map (tensorLCuspR.hom ▷ e) ▷ r_R` in `B(R, R)`.
3. `Ψ` of the left side of (E_G), factor by factor ((GM0) casts). (a) `Ψ.map A ▷ r_R = cast ; X p ; cast`:
   `Ψ.map (cuspLTensorR.hom ▷ e) = S' ◁ (R ⊗ (cuspLTensorR.hom ▷ e))` with `S' = coevLegLeft R = l•_R ⊙ S ⊙ a`; by (GM0)
   `R ⊗ (φ ▷ y) = cast ; ((R ⊗ φ) ▷ (R ⊗ y)) ; cast` (`map₂_whisker_right` of `⊗`, the tensorator at `((U_R, −), (U_R, −))`
   a cast, `IsGrayMonoid.tensor_mapComp_id_left`), `R ⊗ (α ⊗ R) = (R ⊗ α) ⊗ R = alphaRR p` up to casts
   (`⊗ ∘ (1 × ⊗) = ⊗ ∘ (⊗ × 1)` on 2-cells, `IsGrayMonoid.assocSource_eq` through
   `Cattrace.Pseudofunctor.map₂_congr_heq`; `cuspLTensorR.hom = α ⊗ R` up to the cast tensorators of
   `tensorRightComp`), and `S' ◁ (φ ▷ E₁) = a° ; ((S ◁ φ) ▷ E₁) ; a°⁻¹` up to casts (`whisker_assoc`); the casts are
   `triangleOneCell_eq_psiIn`, `uRLR_eq`, `xWord_eq_zWord` of `X p`. (b) `Ψ.map M ▷ r_R = cast ; (sigmaCell p)⁻¹ ; cast`:
   `map₂_whisker_left`, `map₂_whisker_right`, `map₂_comp` of `⊗` with cast tensorators, `tensor_map₂_id_eqToHom` for
   `R ⊗ cast`; `R ⊗ W = RL ⊗ c ⊗ R = aWord p` up to casts, and `R ⊗ Σ_{e,e}` is literally
   `(tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.evInterchange.hom)`, the inverse of the cell of `sigmaCell p`. (`R ⊗ Σ_{e,e} =
   Σ_{E₁,e}`, GM4 (ii), `id_tensorHom_interchanger_heq` of `lem_gray_interchanger_tensor`, is how the parent reads
   this cell; the equivalence does not need it.)
4. `Ψ` of the right side of (E_G): `Ψ.map (tensorLCuspR.hom ▷ e) ▷ r_R = cast ; betaCell p ; cast`, as in 3(a) with
   `R ⊗ (L ⊗ β) = RL ⊗ β` up to casts (`assocSource_eq` on 2-cells, `id_tensorHom_id`; `tensorLCuspR.hom = L ⊗ β` up
   to the cast tensorators of `tensorLeftComp`), from `g = psiIn p` to `psiG p`.
5. Assembly: `Ψ` and `− ▷ r_R` preserve composition (`Functor.map_comp`, `comp_whiskerRight`), so by 2-4 the
   equation of step 2 reads `cast ; X p ; cast ; (sigmaCell p)⁻¹ ; cast = cast ; betaCell p ; cast` in `B(R, R)`; the
   casts between equal 1-cells are unique and merge (`eqToHom_trans`, `eqToHom_refl`), `sigmaCell p` is invertible
   (`p.evInterchange` an `Iso`, `map₂` and the whiskerings functorial), so by `IsIso.eq_comp_inv` the equation is
   `X p = eqToHom _ ≫ betaCell p ≫ eqToHom _ ≫ sigmaCell p = starE p`. With steps 1-2, `swallowtailEv p = 𝟙 e ⟺ (★')`. ∎
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]
variable {L R : B} (p : DualPair L R)

/-! ### Private helpers

Steps 1-2 (`swallowtailEv_eq_id_iff_grayForm`, `psi_whisker_runit_inj`), the cast equalities `hA₁`, `hA₂`, `hB₁`,
`hB₂`, `hM₂` between the words of `SwallowtailRightSide` and `Ψ.obj (−) ≫ runit R`, an `HEq` toolbox for the strict
bicategory `B` (whiskering by a cast 1-cell, or by a cast-prefixed one, is erased heterogeneously), the (GM0)
building blocks (T5), (T5'), (T6), (T8L), (T8R), and the three transport lemmas `psiA`, `psiM`, `psiB` of steps 3-4,
each first as an `HEq` and then as the equality with the casts written (`conj_eqToHom_iff_heq'`). -/

/-- The middle of the Gray form of (E): `[cast] ; (W ◁ (Σ_{e,e} ▷ l_I)) ; [cast]`. -/
private def evMiddle :
    ((runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
        ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R)) ≫ p.ev ⟶
      ((𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)) ≫ p.ev :=
  eqToHom p.evLegIn_eq_gray ≫
    (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
      assocInv L R (L ⊗ R) ◁ (p.evInterchange.hom ▷ lunit (unitObj B)) ≫
    eqToHom p.evLegOut_eq_gray

/-- Step 1: (E) ⟺ (E_G). -/
private theorem swallowtailEv_eq_id_iff_grayForm :
    p.swallowtailEv = 𝟙 p.ev ↔
      p.cuspLTensorR.hom ▷ p.ev ≫ evMiddle p = p.tensorLCuspR.hom ▷ p.ev := by
  rw [p.swallowtail_gray_form.1]
  simp only [evMiddle]
  rw [Iso.inv_comp_eq, Category.comp_id]
  conv => lhs; rhs; rw [← Category.id_comp (λ_ p.ev).hom]
  simp only [← Category.assoc]
  rw [cancel_mono, ← whiskerRightIso_inv, Iso.comp_inv_eq_id, whiskerRightIso_hom]

omit [MonoidalBicategory B] [IsGrayMonoid B] in
/-- Whiskering on the right by a cast is injective on 2-cells. -/
private theorem whiskerRight_eqToHom_inj {X Y Y' : B} (h : Y = Y') {a b : X ⟶ Y} {η θ : a ⟶ b}
    (H : η ▷ eqToHom h = θ ▷ eqToHom h) : η = θ := by
  subst h
  simpa using H

/-- Step 2: `Ψ` followed by `− ▷ r_R` is faithful. -/
private theorem psi_whisker_runit_inj {a b : L ⊗ R ⟶ unitObj B} {η θ : a ⟶ b}
    (H : (p.tensorLeftHomFunctor R (unitObj B)).map η ▷ runit R =
      (p.tensorLeftHomFunctor R (unitObj B)).map θ ▷ runit R) : η = θ := by
  have : (p.tensorLeftHomFunctor R (unitObj B)).Faithful :=
    (p.tensorLeftHomEquiv R (unitObj B)).faithful_functor
  apply Functor.map_injective (p.tensorLeftHomFunctor R (unitObj B))
  refine whiskerRight_eqToHom_inj (tensorObj_unit R) ?_
  rw [← runit_eqToHom]; exact H

/-! ### The five cast equalities and the three transport lemmas (statements) -/

/-- `Ψ = S ⊙ (R ⊗ −) : B(L ⊗ R, I) → B(R, R ⊗ I)`. -/
private abbrev psiF := p.tensorLeftHomFunctor R (unitObj B)

private theorem hA₁ : ((psiF p).obj (𝟙 (L ⊗ R) ≫ p.ev)) ≫ runit R = triangleOneCell p.coev p.ev := by
  simp only [psiF, tensorLeftHomFunctor_obj, coevLegLeft, Category.id_comp, Category.assoc,
    triangleOneCell_eq_word]
private theorem hB₁ : ((psiF p).obj (𝟙 (L ⊗ R) ≫ p.ev)) ≫ runit R = psiIn p := by
  rw [← triangleOneCell_eq_psiIn]; exact hA₁ p
private theorem hA₂ : Z p = ((psiF p).obj (((runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
    ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R)) ≫ p.ev)) ≫ runit R := by
  simp only [psiF, tensorLeftHomFunctor_obj, coevLegLeft, Z, zWord, aWord, sWord, id_tensorHom_comp,
    id_tensorHom, runitInv_eqToHom, assocInv_eqToHom, lunit_eqToHom, lunitInv_eqToHom, assoc_eqToHom,
    runit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id]
  rw [← id_tensorHom_id R L, ← id_tensorHom_id L R]
  simp only [tensorHom_assoc, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
private theorem hM₂ : psiSplit p = ((psiF p).obj (((𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
    (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)) ≫ p.ev)) ≫ runit R := by
  simp only [psiF, tensorLeftHomFunctor_obj, coevLegLeft, psiSplit, aWord, sWord, id_tensorHom_comp,
    tensorHom_id, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom]
  rw [← id_tensorHom_id R L]
  simp only [tensorHom_assoc]
  rw [id_tensorHom_id_tensorHom_eq L R p.ev]
  simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
private theorem hB₂ : psiG p = ((psiF p).obj (((𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
    (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)) ≫ p.ev)) ≫ runit R := by
  rw [psiG_eq_psiSplit]; exact hM₂ p

/-- `sigmaCell` as an isomorphism (its cell is `R ⊗ Σ_{e,e}⁻¹`, invertible). -/
private def sigmaCellIso : psiSplit p ≅ zWord p :=
  whiskerLeftIso (lunitInv R) (whiskerLeftIso (sWord p) (whiskerLeftIso (eqToHom (rlr_eq_rl_ir (L := L) (R := R)))
    (whiskerLeftIso (aWord p) (whiskerLeftIso (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)))
      (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) p.evInterchange.symm))
        (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R))))))

private theorem sigmaCellIso_hom : (sigmaCellIso p).hom = sigmaCell p := rfl

/-! ### HEq toolbox (strict bicategory) -/

omit [MonoidalBicategory B] [IsGrayMonoid B] in
/-- A 2-cell conjugated by casts is heterogeneously equal to the inner 2-cell. -/
private theorem heq_of_conj {X Y : B} {a b c d : X ⟶ Y} {f : a ⟶ b} {g : c ⟶ d} (h : a = c) (h' : d = b)
    (e : f = eqToHom h ≫ g ≫ eqToHom h') : HEq f g :=
  (conj_eqToHom_iff_heq' f g h h').1 e

omit [MonoidalBicategory B] [IsGrayMonoid B] in
/-- `f ◁ eqToHom h` is a cast. -/
private theorem whiskerLeft_eqToHom_eq {X Y Z : B} (f : X ⟶ Y) {a b : Y ⟶ Z} (h : a = b) :
    f ◁ eqToHom h = eqToHom (congrArg (f ≫ ·) h) := by
  subst h; simp

/-- Whiskering by a cast 1-cell does nothing, heterogeneously (strict `B`). -/
private theorem heq_eqToHom_whiskerLeft {X Y Z : B} (h : X = Y) {a b : Y ⟶ Z} (θ : a ⟶ b) :
    HEq (eqToHom h ◁ θ) θ := by
  subst h
  rw [eqToHom_refl, id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_of_conj _ _ rfl

private theorem heq_comp_whiskerLeft {X Y Z W : B} (f : X ⟶ Y) (g : Y ⟶ Z) {a b : Z ⟶ W} (θ : a ⟶ b) :
    HEq ((f ≫ g) ◁ θ) (f ◁ g ◁ θ) := by
  rw [comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_of_conj _ _ rfl

private theorem heq_whiskerRight_comp {X Y Z W : B} {a b : X ⟶ Y} (θ : a ⟶ b) (f : Y ⟶ Z) (g : Z ⟶ W) :
    HEq (θ ▷ (f ≫ g)) (θ ▷ f ▷ g) := by
  rw [whiskerRight_comp, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_of_conj _ _ rfl

private theorem heq_whisker_assoc {X Y Z W : B} (f : X ⟶ Y) {a b : Y ⟶ Z} (θ : a ⟶ b) (g : Z ⟶ W) :
    HEq ((f ◁ θ) ▷ g) (f ◁ (θ ▷ g)) := by
  rw [whisker_assoc, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.associator_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_of_conj _ _ rfl

/-! ### Building blocks for the transport lemmas -/

/-- (T6) Associativity of `⊗` on 2-cells, heterogeneously (`IsGrayMonoid.assocSource_eq`). -/
private theorem heq_map₂_assoc {X X' Y Y' Z Z' : B} {a a' : X ⟶ X'} {b b' : Y ⟶ Y'} {c c' : Z ⟶ Z'}
    (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') :
    HEq ((tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) : (a ⊗ₘ (b ⊗ₘ c)) ⟶ (a' ⊗ₘ (b' ⊗ₘ c')))
      ((tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) : ((a ⊗ₘ b) ⊗ₘ c) ⟶ ((a' ⊗ₘ b') ⊗ₘ c')) :=
  (Cattrace.Pseudofunctor.map₂_congr_heq IsGrayMonoid.assocSource_eq
    ((α ×ₘ (β ×ₘ γ) : (a ×ₘ (b ×ₘ c)) ⟶ (a' ×ₘ (b' ×ₘ c'))))).symm

/-- (T5) `R ⊗ (φ ▷ k) ≍ (R ⊗ φ) ▷ (R ⊗ k)` (the tensorator at `(U_R, −), (U_R, −)` is a cast). -/
private theorem heq_map₂_id_whiskerRight (W : B) {Y Y' Z : B} {a b : Y ⟶ Y'} (φ : a ⟶ b) (k : Y' ⟶ Z) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (φ ▷ k)) : (𝟙 W ⊗ₘ (a ≫ k)) ⟶ (𝟙 W ⊗ₘ (b ≫ k)))
      ((tensorFun B).map₂ (a := (W, Y)) (b := (W, Y')) (𝟙 (𝟙 W) ×ₘ φ) ▷ (𝟙 W ⊗ₘ k)) := by
  have e : (Bicategory.whiskerRight (𝟙 (𝟙 W) ×ₘ φ) (𝟙 W ×ₘ k) :
      (𝟙 W ×ₘ a) ≫ (𝟙 W ×ₘ k) ⟶ (𝟙 W ×ₘ b) ≫ (𝟙 W ×ₘ k)) = 𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (φ ▷ k) :=
    Prod.ext (by simp) rfl
  have h1 : HEq ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (φ ▷ k)) : (𝟙 W ⊗ₘ (a ≫ k)) ⟶ (𝟙 W ⊗ₘ (b ≫ k)))
      ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (φ ▷ k)) : ((𝟙 W ≫ 𝟙 W) ⊗ₘ (a ≫ k)) ⟶ ((𝟙 W ≫ 𝟙 W) ⊗ₘ (b ≫ k))) :=
    tensor_map₂_heq_fst (φ ▷ k) (Bicategory.Strict.id_comp _).symm (Bicategory.Strict.id_comp _).symm
      (heq_id (Bicategory.Strict.id_comp _).symm)
  refine h1.trans ?_
  rw [← e, (tensorFun B).map₂_whisker_right, IsGrayMonoid.tensor_mapComp_id_left,
    IsGrayMonoid.tensor_mapComp_id_left]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_of_conj _ _ rfl

/-- (T8L) `U_L ⊗ β`, as `tensorLCuspR` packages it, is `⊗(1, β)` up to casts. -/
private theorem tensorLCuspR_hom_heq :
    HEq p.tensorLCuspR.hom ((tensorFun B).map₂ (a := (L, R)) (b := (L, R)) (𝟙 (𝟙 L) ×ₘ p.cuspR.hom)) := by
  refine heq_of_conj (id_tensorHom_id L R).symm ?_ ?_
  · show 𝟙 L ⊗ₘ triangleOneCell p.coev p.ev = _
    rw [triangleOneCell_eq_word]; simp only [id_tensorHom_comp]
  · simp only [tensorLCuspR, tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv, IsGrayMonoid.tensor_mapId_eqToIso, IsGrayMonoid.tensor_mapComp_id_left,
      eqToIso.hom, eqToIso.inv, Bicategory.Strict.leftUnitor_eqToIso]
    repeat rw [tensor_map₂_eqToHom_id]
    simp only [whiskerLeft_eqToHom_eq, eqToHom_trans]

omit [MonoidalBicategory B] [IsGrayMonoid B] in
private theorem heq_whiskerLeft' {X Y Y₂ Z Z₂ : B} (hY : Y = Y₂) (hZ : Z = Z₂) {f : X ⟶ Y} {f' : X ⟶ Y₂}
    {a b : Y ⟶ Z} {a' b' : Y₂ ⟶ Z₂} {η : a ⟶ b} {η' : a' ⟶ b'} (hf : HEq f f') (ha : HEq a a')
    (hb : HEq b b') (h : HEq η η') : HEq (f ◁ η) (f' ◁ η') := by
  subst hY hZ; cases hf; cases ha; cases hb; cases h; rfl

omit [MonoidalBicategory B] [IsGrayMonoid B] in
private theorem heq_whiskerRight' {X Y Y₂ Z Z₂ : B} (hY : Y = Y₂) (hZ : Z = Z₂) {a b : X ⟶ Y} {a' b' : X ⟶ Y₂}
    {η : a ⟶ b} {η' : a' ⟶ b'} {g : Y ⟶ Z} {g' : Y₂ ⟶ Z₂} (ha : HEq a a') (hb : HEq b b') (hg : HEq g g')
    (h : HEq η η') : HEq (η ▷ g) (η' ▷ g') := by
  subst hY hZ; cases ha; cases hb; cases hg; cases h; rfl

/-- A 1-cell conjugated by 0-cell casts is heterogeneously equal to the inner 1-cell. -/
private theorem heq₁_of_conj {X X' Y Y' : B} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : X = X') (h' : Y' = Y)
    (e : f = eqToHom h ≫ g ≫ eqToHom h') : HEq f g :=
  (conj_eqToHom_iff_heq' f g h h').1 e

/-- Whiskering on the right by a cast-prefixed 1-cell: the cast is erased (strict `B`). -/
private theorem heq_whiskerRight_eqToHom_comp {X X' Y Z W : B} {a b : X ⟶ Y} {a' b' : X' ⟶ Z} {θ : a ⟶ b}
    {θ' : a' ⟶ b'} (hX : X = X') (h : Y = Z) (g : Z ⟶ W) (ha : HEq a a') (hb : HEq b b') (hθ : HEq θ θ') :
    HEq (θ ▷ (eqToHom h ≫ g)) (θ' ▷ g) := by
  subst hX h; cases ha; cases hb; cases hθ; rw [eqToHom_refl, Bicategory.Strict.id_comp]

/-- Whiskering on the left by a cast-prefixed 1-cell: the cast is erased (strict `B`). -/
private theorem heq_eqToHom_comp_whiskerLeft {X Y Z W : B} (h : X = Y) (f : Y ⟶ Z) {a b : Z ⟶ W} (θ : a ⟶ b) :
    HEq ((eqToHom h ≫ f) ◁ θ) (f ◁ θ) := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.id_comp]

/-- Whiskering on the left by a cast-suffixed 1-cell: the cast is erased (strict `B`). -/
private theorem heq_comp_eqToHom_whiskerLeft {X Y Z W W' : B} (f : X ⟶ Y) (h : Y = Z) (hW : W = W') {a b : Z ⟶ W}
    {a' b' : Y ⟶ W'} {θ : a ⟶ b} {θ' : a' ⟶ b'} (ha : HEq a a') (hb : HEq b b') (hθ : HEq θ θ') :
    HEq ((f ≫ eqToHom h) ◁ θ) (f ◁ θ') := by
  subst h hW; cases ha; cases hb; cases hθ; rw [eqToHom_refl, Bicategory.Strict.comp_id]

/-- The target word of `tensorLCuspR` is `L ⊗ g`. -/
private theorem fiveT_eq : (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
    (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R) = 𝟙 L ⊗ₘ triangleOneCell p.coev p.ev := by
  rw [triangleOneCell_eq_word]; simp only [id_tensorHom_comp]

/-- The inner word of `hB₂` without the common prefix `l•_R ⊙ S`. -/
private theorem innerB₂ :
    assoc R L R ≫ (𝟙 R ⊗ₘ (((𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
      (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)) ≫ p.ev)) ≫ runit R =
    (𝟙 (R ⊗ L) ⊗ₘ triangleOneCell p.coev p.ev) ≫ tailWord p := by
  rw [fiveT_eq, id_tensorHom_comp, id_tensorHom_id_tensorHom_eq]
  simp only [tailWord, eOne, assoc_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

omit [IsGrayMonoid B] in
private theorem map₂_id_id_eq : (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ 𝟙 (𝟙 L)) = 𝟙 (𝟙 R ⊗ₘ 𝟙 L) :=
  (tensorFun B).map₂_id (𝟙 R ×ₘ 𝟙 L)

/-- `R ⊗ (L ⊗ β) ≍ RL ⊗ β` (T8L, T6, and `U_R ⊗ U_L = U_{RL}`). -/
private theorem tensorLCuspR_map₂_heq :
    HEq ((tensorFun B).map₂ (a := (R, L ⊗ R)) (b := (R, L ⊗ R)) (𝟙 (𝟙 R) ×ₘ p.tensorLCuspR.hom))
      ((tensorFun B).map₂ (a := (R ⊗ L, R)) (b := (R ⊗ L, R)) (𝟙 (𝟙 (R ⊗ L)) ×ₘ p.cuspR.hom)) := by
  refine (tensor_map₂_heq_snd (𝟙 (𝟙 R)) (id_tensorHom_id L R).symm (fiveT_eq p)
    (tensorLCuspR_hom_heq p)).trans ?_
  refine (heq_map₂_assoc (𝟙 (𝟙 R)) (𝟙 (𝟙 L)) p.cuspR.hom).trans ?_
  rw [map₂_id_id_eq]
  refine tensor_map₂_heq_fst _ (id_tensorHom_id R L) (id_tensorHom_id R L) ?_
  exact heq_id (id_tensorHom_id R L)

/-- `U_{RL} ⊗ U_R ≍ U_R ⊗ U_{LR}` (both are identities). -/
private theorem heq_id_tensor_id : HEq (𝟙 (R ⊗ L) ⊗ₘ 𝟙 R) (𝟙 R ⊗ₘ 𝟙 (L ⊗ R)) := by
  rw [id_tensorHom_id, id_tensorHom_id]; exact heq_id (tensorObj_assoc R L R)

/-- (T5') `R ⊗ (k ◁ φ) ≍ (R ⊗ k) ◁ (R ⊗ φ)`. -/
private theorem heq_map₂_id_whiskerLeft (W : B) {Y Y' Z : B} (k : Y ⟶ Y') {a b : Y' ⟶ Z} (φ : a ⟶ b) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (k ◁ φ)) : (𝟙 W ⊗ₘ (k ≫ a)) ⟶ (𝟙 W ⊗ₘ (k ≫ b)))
      ((𝟙 W ⊗ₘ k) ◁ (tensorFun B).map₂ (a := (W, Y')) (b := (W, Z)) (𝟙 (𝟙 W) ×ₘ φ)) := by
  have e : (Bicategory.whiskerLeft (𝟙 W ×ₘ k) (𝟙 (𝟙 W) ×ₘ φ) :
      (𝟙 W ×ₘ k) ≫ (𝟙 W ×ₘ a) ⟶ (𝟙 W ×ₘ k) ≫ (𝟙 W ×ₘ b)) = 𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (k ◁ φ) :=
    Prod.ext (by simp) rfl
  have h1 : HEq ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (k ◁ φ)) : (𝟙 W ⊗ₘ (k ≫ a)) ⟶ (𝟙 W ⊗ₘ (k ≫ b)))
      ((tensorFun B).map₂ (𝟙 (𝟙 W ≫ 𝟙 W) ×ₘ (k ◁ φ)) : ((𝟙 W ≫ 𝟙 W) ⊗ₘ (k ≫ a)) ⟶ ((𝟙 W ≫ 𝟙 W) ⊗ₘ (k ≫ b))) :=
    tensor_map₂_heq_fst (k ◁ φ) (Bicategory.Strict.id_comp _).symm (Bicategory.Strict.id_comp _).symm
      (heq_id (Bicategory.Strict.id_comp _).symm)
  refine h1.trans ?_
  rw [← e, (tensorFun B).map₂_whisker_left, IsGrayMonoid.tensor_mapComp_id_left,
    IsGrayMonoid.tensor_mapComp_id_left]
  simp only [eqToIso.hom, eqToIso.inv]
  exact heq_of_conj _ _ rfl

omit [IsGrayMonoid B] in
/-- `R ⊗ (cast ⊙ θ ⊙ cast) ≍ R ⊗ θ`. -/
private theorem heq_map₂_id_conj (W : B) {Y Y' : B} {a a' b b' : Y ⟶ Y'} (h : a = a') (θ : a' ⟶ b') (h' : b' = b) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (eqToHom h ≫ θ ≫ eqToHom h')) : (𝟙 W ⊗ₘ a) ⟶ (𝟙 W ⊗ₘ b))
      ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ θ) : (𝟙 W ⊗ₘ a') ⟶ (𝟙 W ⊗ₘ b')) := by
  subst h h'; simp

/-- A 1-cell equal to a cast followed by another is heterogeneously equal to it (strict `B`). -/
private theorem heq₁_of_eqToHom_comp {X X' Y : B} {f : X ⟶ Y} {g : X' ⟶ Y} (h : X = X') (e : f = eqToHom h ≫ g) :
    HEq f g := by
  subst h; rw [eqToHom_refl, Bicategory.Strict.id_comp] at e; exact heq_of_eq e

/-- `E₁` with its cast `a` written as `eqToHom`. -/
private theorem tailWord_eq : tailWord p = eqToHom (tensorObj_assoc R L R) ≫ (eOne p ≫ runit R) := by
  simp only [tailWord, assoc_eqToHom]

omit [MonoidalBicategory B] [IsGrayMonoid B] in
private theorem heq_eqToHom_comp {X Y : B} {a b c : X ⟶ Y} (h : a = b) (θ : b ⟶ c) : HEq (eqToHom h ≫ θ) θ := by
  subst h; simp

/-- (4) `Ψ((L ⊗ β) ▷ e) ▷ r_R ≍ β̂`, the cell of `betaCell`. -/
private theorem psiB_heq : HEq ((psiF p).map (p.tensorLCuspR.hom ▷ p.ev) ▷ runit R) (betaCell p) := by
  simp only [psiF, tensorLeftHomFunctor_map', coevLegLeft, betaCell]
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_comp_whiskerLeft (lunitInv R) _ _).trans ?_
  refine heq_whiskerLeft' rfl rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq (by simp only [tailWord, eOne, id_tensorHom_id, Category.id_comp, Category.assoc])
  · exact heq_of_eq (by rw [Category.assoc, innerB₂])
  refine (heq_comp_whiskerLeft (sWord p) (assoc R L R) _).trans ?_
  refine heq_whiskerLeft' rfl rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq (by simp only [tailWord, eOne, id_tensorHom_id, Category.id_comp])
  · exact heq_of_eq (innerB₂ p)
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (assoc_eqToHom R L R)) HEq.rfl HEq.rfl HEq.rfl).trans ?_
  refine (heq_eqToHom_whiskerLeft _ _).trans ?_
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerRight R p.tensorLCuspR.hom p.ev)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
  refine HEq.trans ?_ (heq_whiskerRight' rfl rfl HEq.rfl HEq.rfl (heq_of_eq (tailWord_eq p)) HEq.rfl).symm
  refine HEq.symm (heq_whiskerRight_eqToHom_comp (tensorObj_assoc R L R) _ _ ?_ ?_ ?_)
  · exact heq_id_tensor_id
  · rw [fiveT_eq]; exact (heq₁_of_conj _ _ (id_tensorHom_id_tensorHom_eq R L _)).symm
  · exact (tensorLCuspR_map₂_heq p).symm

/-- (T8R) `α ⊗ U_R`, as `cuspLTensorR` packages it, is `⊗(α, 1)` up to casts. -/
private theorem cuspLTensorR_hom_heq :
    HEq p.cuspLTensorR.hom ((tensorFun B).map₂ (a := (L, R)) (b := (L, R)) (p.cuspL.hom ×ₘ 𝟙 (𝟙 R))) := by
  refine heq_of_conj (id_tensorHom_id L R).symm ?_ ?_
  · show triangleOneCellDual p.coev p.ev ⊗ₘ 𝟙 R = _
    rw [triangleOneCellDual_eq_word]; simp only [comp_tensorHom_id]
  · simp only [cuspLTensorR, tensorRightComp, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv, IsGrayMonoid.tensor_mapId_eqToIso, IsGrayMonoid.tensor_mapComp_id_right,
      eqToIso.hom, eqToIso.inv, Bicategory.Strict.leftUnitor_eqToIso]
    repeat rw [tensor_map₂_id_eqToHom]
    simp only [whiskerLeft_eqToHom_eq, eqToHom_trans]

/-- The target word of `cuspLTensorR` is `g' ⊗ R`. -/
private theorem fiveA_eq : (runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
    ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R) = triangleOneCellDual p.coev p.ev ⊗ₘ 𝟙 R := by
  rw [triangleOneCellDual_eq_word]; simp only [comp_tensorHom_id]

/-- The inner word of `xWord` without the common prefix `l•_R ⊙ S`. -/
private theorem innerA₂ :
    assoc R L R ≫ (𝟙 R ⊗ₘ (((runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
      ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R)) ≫ p.ev)) ≫ runit R =
    ((𝟙 R ⊗ₘ triangleOneCellDual p.coev p.ev) ⊗ₘ 𝟙 R) ≫ tailWord p := by
  rw [fiveA_eq, id_tensorHom_comp, tensorHom_assoc]
  simp only [tailWord, eOne, assoc_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `R ⊗ (α ⊗ R) ≍ (R ⊗ α) ⊗ R` (T8R and T6). -/
private theorem cuspLTensorR_map₂_heq :
    HEq ((tensorFun B).map₂ (a := (R, L ⊗ R)) (b := (R, L ⊗ R)) (𝟙 (𝟙 R) ×ₘ p.cuspLTensorR.hom)) (alphaRR p) :=
  (tensor_map₂_heq_snd (𝟙 (𝟙 R)) (id_tensorHom_id L R).symm (fiveA_eq p) (cuspLTensorR_hom_heq p)).trans
    (heq_map₂_assoc (𝟙 (𝟙 R)) p.cuspL.hom (𝟙 (𝟙 R)))

/-- (3) `Ψ((α ⊗ R) ▷ e) ▷ r_R ≍ X̂`, the cell of `X`. -/
private theorem psiA_heq : HEq ((psiF p).map (p.cuspLTensorR.hom ▷ p.ev) ▷ runit R)
    (lunitInv R ◁ (sWord p ◁ ((eqToHom (uRLR_eq (L := L) (R := R)) ≫ alphaRR p) ▷ tailWord p))) := by
  simp only [psiF, tensorLeftHomFunctor_map', coevLegLeft]
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_comp_whiskerLeft (lunitInv R) _ _).trans ?_
  refine heq_whiskerLeft' rfl rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq (by simp only [tailWord, eOne, id_tensorHom_id, Category.id_comp, Category.assoc])
  · exact heq_of_eq (by rw [Category.assoc, innerA₂])
  refine (heq_comp_whiskerLeft (sWord p) (assoc R L R) _).trans ?_
  refine heq_whiskerLeft' rfl rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq (by simp only [tailWord, eOne, id_tensorHom_id, Category.id_comp])
  · exact heq_of_eq (innerA₂ p)
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (assoc_eqToHom R L R)) HEq.rfl HEq.rfl HEq.rfl).trans ?_
  refine (heq_eqToHom_whiskerLeft _ _).trans ?_
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerRight R p.cuspLTensorR.hom p.ev)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
  refine HEq.trans ?_ (heq_whiskerRight' rfl rfl HEq.rfl HEq.rfl (heq_of_eq (tailWord_eq p)) HEq.rfl).symm
  refine HEq.symm (heq_whiskerRight_eqToHom_comp (tensorObj_assoc R L R) _ _ ?_ ?_ ?_)
  · exact heq_id_tensor_id
  · rw [fiveA_eq, tensorHom_assoc]; exact heq₁_of_conj _ _ rfl
  · exact (heq_eqToHom_comp _ _).trans (cuspLTensorR_map₂_heq p).symm

private theorem sigmaCellIso_inv : (sigmaCellIso p).inv =
    lunitInv R ◁ (sWord p ◁ (eqToHom (rlr_eq_rl_ir (L := L) (R := R)) ◁ (aWord p ◁
      (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.evInterchange.hom) ▷
          (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R)))))) := rfl

/-- The inner word of `Z` without the common prefix `l•_R ⊙ S`. -/
private theorem innerZ :
    assoc R L R ≫ (𝟙 R ⊗ₘ (((runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
      ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R)) ≫ p.ev)) ≫ runit R =
    eqToHom (rlr_eq_rl_ir (L := L) (R := R)) ≫ (aWord p ≫ (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫
      ((𝟙 R ⊗ₘ ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev))) ≫
        (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R)))) := by
  simp only [aWord, id_tensorHom_comp, id_tensorHom, runitInv_eqToHom, assocInv_eqToHom, lunit_eqToHom,
    assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id]
  rw [← id_tensorHom_id R L, ← id_tensorHom_id L R]
  simp only [tensorHom_assoc, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- The inner word of `psiSplit` without the common prefix `l•_R ⊙ S`. -/
private theorem innerSplit :
    assoc R L R ≫ (𝟙 R ⊗ₘ (((𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
      (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)) ≫ p.ev)) ≫ runit R =
    eqToHom (rlr_eq_rl_ir (L := L) (R := R)) ≫ (aWord p ≫ (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫
      ((𝟙 R ⊗ₘ ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B)))) ≫
        (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R)))) := by
  simp only [aWord, id_tensorHom_comp, tensorHom_id, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom,
    id_tensorHom_eqToHom]
  rw [← id_tensorHom_id R L]
  simp only [tensorHom_assoc]
  rw [id_tensorHom_id_tensorHom_eq L R p.ev]
  simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `R ⊗ (L ⊗ l•_R)` is a cast. -/
private theorem Rf1_eq : 𝟙 R ⊗ₘ (𝟙 L ⊗ₘ lunitInv R) =
    eqToHom (congrArg (R ⊗ ·) (congrArg (L ⊗ ·) (unit_tensorObj R).symm)) := by
  rw [lunitInv_eqToHom, id_tensorHom_eqToHom, id_tensorHom_eqToHom]

/-- `R ⊗ (L ⊗ a)` is a cast. -/
private theorem Rf3_eq : 𝟙 R ⊗ₘ (𝟙 L ⊗ₘ assoc R L R) =
    eqToHom (congrArg (R ⊗ ·) (congrArg (L ⊗ ·) (tensorObj_assoc R L R))) := by
  rw [assoc_eqToHom, id_tensorHom_eqToHom, id_tensorHom_eqToHom]

/-- `R ⊗ a•` is a cast. -/
private theorem Rf4_eq : 𝟙 R ⊗ₘ assocInv L R (L ⊗ R) = eqToHom (congrArg (R ⊗ ·) (tensorObj_assoc L R (L ⊗ R)).symm) := by
  rw [assocInv_eqToHom, id_tensorHom_eqToHom]

/-- The tail of (M): `R ⊗ ((L ⊗ a) ◁ a• ◁ (Σ ▷ l_I)) ▷ r_R ≍ U_{(RL)(RLR)} ◁ ((R ⊗ Σ) ▷ (cast ⊙ r_R))`. -/
private theorem psiM_tail_heq :
    HEq ((tensorFun B).map₂ (a := (R, L ⊗ ((R ⊗ L) ⊗ R))) (b := (R, unitObj B))
        (𝟙 (𝟙 R) ×ₘ ((𝟙 L ⊗ₘ assoc R L R) ◁ assocInv L R (L ⊗ R) ◁
          (p.evInterchange.hom ▷ lunit (unitObj B)))) ▷ runit R)
      (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.evInterchange.hom) ▷ (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R))) := by
  refine HEq.trans ?_ (heq_eqToHom_whiskerLeft _ _).symm
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerLeft R _ _)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (Rf3_eq (L := L) (R := R))) HEq.rfl HEq.rfl HEq.rfl).trans ?_
  refine (heq_eqToHom_whiskerLeft _ _).trans ?_
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerLeft R _ _)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (Rf4_eq (L := L) (R := R))) HEq.rfl HEq.rfl HEq.rfl).trans ?_
  refine (heq_eqToHom_whiskerLeft _ _).trans ?_
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerRight R _ _)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whiskerRight_comp _ _ _).symm.trans ?_
  exact heq_whiskerRight' rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (by rw [lunit_eqToHom, id_tensorHom_eqToHom])) HEq.rfl

/-- The 1-cell words of the tail of (M): `R ⊗ ((L ⊗ a) ⊙ a• ⊙ w ⊙ l_I) ⊙ r_R` is a cast followed by the word of
`sigmaCell` at `w` (the source and the target of `Σ`). -/
private theorem innerM_word (w : (L ⊗ R) ⊗ (L ⊗ R) ⟶ unitObj B ⊗ unitObj B) :
    (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫ w ≫ lunit (unitObj B))) ≫ runit R =
      eqToHom (tensorObj_assoc R L ((R ⊗ L) ⊗ R)).symm ≫ eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫
        ((𝟙 R ⊗ₘ w) ≫ (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R)) := by
  simp only [id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc]

/-- (M) `Ψ(evMiddle) ▷ r_R ≍ (sigmaCellIso)⁻¹`. -/
private theorem psiM_heq : HEq ((psiF p).map (evMiddle p) ▷ runit R) (sigmaCellIso p).inv := by
  rw [sigmaCellIso_inv]
  simp only [psiF, tensorLeftHomFunctor_map', coevLegLeft, evMiddle]
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_comp_whiskerLeft (lunitInv R) _ _).trans ?_
  refine heq_whiskerLeft' rfl rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq (by rw [Category.assoc, innerZ])
  · exact heq_of_eq (by rw [Category.assoc, innerSplit])
  refine (heq_comp_whiskerLeft (sWord p) (assoc R L R) _).trans ?_
  refine heq_whiskerLeft' rfl rfl HEq.rfl ?_ ?_ ?_
  · exact heq_of_eq (innerZ p)
  · exact heq_of_eq (innerSplit p)
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (assoc_eqToHom R L R)) HEq.rfl HEq.rfl HEq.rfl).trans ?_
  refine (heq_eqToHom_whiskerLeft _ _).trans ?_
  refine HEq.trans ?_ (heq_eqToHom_whiskerLeft _ _).symm
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_conj R _ _ _)).trans ?_
  · exact heq_of_eq (by rw [p.evLegIn_eq_gray])
  · exact heq_of_eq (by rw [p.evLegOut_eq_gray])
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerLeft R _ _)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (Rf1_eq (L := L) (R := R))) HEq.rfl HEq.rfl HEq.rfl).trans ?_
  refine (heq_eqToHom_whiskerLeft _ _).trans ?_
  refine (heq_whiskerRight' rfl rfl ?_ ?_ HEq.rfl (heq_map₂_id_whiskerLeft R _ _)).trans ?_
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  · exact heq_of_eq (id_tensorHom_comp R _ _)
  refine (heq_whisker_assoc _ _ _).trans ?_
  refine (heq_whiskerLeft' rfl rfl (heq_of_eq (id_tensorHom_id_tensorHom_eq R L _)) HEq.rfl HEq.rfl
    HEq.rfl).trans ?_
  refine (heq_eqToHom_comp_whiskerLeft _ _ _).trans ?_
  refine heq_comp_eqToHom_whiskerLeft (aWord p) _ rfl ?_ ?_ (psiM_tail_heq p)
  · exact heq₁_of_eqToHom_comp _ (innerM_word _)
  · exact heq₁_of_eqToHom_comp _ (innerM_word _)

private theorem psiA : (psiF p).map (p.cuspLTensorR.hom ▷ p.ev) ▷ runit R = eqToHom (hA₁ p) ≫ X p ≫ eqToHom (hA₂ p) := by
  simp only [X, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact (conj_eqToHom_iff_heq' _ _ _ _).2 (psiA_heq p)
private theorem psiM : (psiF p).map (evMiddle p) ▷ runit R = eqToHom (hA₂ p).symm ≫ (sigmaCellIso p).inv ≫ eqToHom (hM₂ p) :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (psiM_heq p)
private theorem psiB : (psiF p).map (p.tensorLCuspR.hom ▷ p.ev) ▷ runit R = eqToHom (hB₁ p) ≫ betaCell p ≫ eqToHom (hB₂ p) :=
  (conj_eqToHom_iff_heq' _ _ _ _).2 (psiB_heq p)


/-- **Swallowtail (E) through `Ψ`** (DAG node `lem_gray_swallowtail_ev_through_psi`; Pstrągowski lines
1050-1100; step 4 of `pstragowski_thm_strictification_gray_case`). In a Gray monoid, Swallowtail (E) for the dual
pair `p`, `swallowtailEv p = 𝟙 e`, holds if and only if (★') holds: `X = [S ◁ ((RL ⊗ β) ▷ E₁)] ; [S ◁ ((RL ⊗ c ⊗ R) ◁
(R ⊗ Σ_{e,e})⁻¹)]` as 2-cells `g ⇒ Z` in `B(R, R)`, in the words of
`Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide`: `X p = starE p`. The node's claim is the equivalence of (★')
with the Gray form (E_G) of (E), `[(α ⊗ R) ▷ e] ; [(L ⊗ c ⊗ R) ◁ Σ_{e,e}] = (L ⊗ β) ▷ e`, which `swallowtail_gray_form`
makes equivalent to `swallowtailEv p = 𝟙 e`; more precisely `Ψ = p.tensorLeftHomFunctor R (unitObj B)`, followed by
`− ▷ runit R`, carries `(α ⊗ R) ▷ e` to `X p`, `(L ⊗ c ⊗ R) ◁ Σ_{e,e}` to `(sigmaCell p)⁻¹` and `(L ⊗ β) ▷ e` to
`betaCell p`, each up to the (GM0) casts, and `Ψ` is faithful.

**Proof** (the module docstring has the details). (1) `swallowtail_gray_form`: `swallowtailEv p = (λ_ e)⁻¹ ;
(cuspLTensorR.hom ▷ e) ; M ; (tensorLCuspR.inv ▷ e) ; λ_ e` with `M = cast ; W ◁ (evInterchange.hom ▷ l_I) ; cast`, so
`swallowtailEv p = 𝟙 e` iff (E_G): `(cuspLTensorR.hom ▷ e) ; M = tensorLCuspR.hom ▷ e`. (2) `Ψ` is the functor of the
equivalence `p.tensorLeftHomEquiv R I` (`pstragowski_lem_hom_equivalences` (2) at `X = R`, `Y = I`), hence faithful,
and so is `− ▷ runit R` (a cast in a Gray monoid); so (E_G) iff `Ψ.map (left) ▷ r_R = Ψ.map (right) ▷ r_R`.
(3) `Ψ.map (cuspLTensorR.hom ▷ e) ▷ r_R = cast ≫ X p ≫ cast` by (GM0) (`map₂_whisker_right` of `⊗`,
`tensor_mapComp_id_left`; `R ⊗ (α ⊗ R) = (R ⊗ α) ⊗ R = alphaRR p` by `assocSource_eq` on 2-cells; `whisker_assoc`), and
`Ψ.map M ▷ r_R = cast ≫ (sigmaCell p)⁻¹ ≫ cast` (`map₂_whisker_left`, `map₂_whisker_right`, `map₂_comp`,
`tensor_map₂_id_eqToHom`; `R ⊗ Σ_{e,e}` is literally the cell of `sigmaCell p`, inverted). (4) `Ψ.map (tensorLCuspR.hom
▷ e) ▷ r_R = cast ≫ betaCell p ≫ cast` (`R ⊗ (L ⊗ β) = RL ⊗ β` by `assocSource_eq`, `id_tensorHom_id`). (5) `Ψ` and
`− ▷ r_R` preserve composition; the casts merge (`eqToHom_trans`); `sigmaCell p` is invertible, so `IsIso.eq_comp_inv`
turns the equation into `X p = starE p`. ∎ -/
theorem swallowtailEv_gray_iff_through_psi :
    p.swallowtailEv = 𝟙 p.ev ↔ X p = starE p := by
  rw [swallowtailEv_eq_id_iff_grayForm]
  constructor
  · intro h
    have h' := congrArg (fun φ => (psiF p).map φ ▷ runit R) h
    rw [Functor.map_comp, comp_whiskerRight, psiA, psiM, psiB,
      show eqToHom (hB₁ p) = eqToHom (hA₁ p) ≫ eqToHom (triangleOneCell_eq_psiIn p) from
        (eqToHom_trans _ _).symm] at h'
    simp only [Category.assoc] at h'
    rw [cancel_epi (eqToHom (hA₁ p))] at h'
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h'
    rw [← Category.assoc (X p) (sigmaCellIso p).inv, comp_eqToHom_iff, Iso.comp_inv_eq] at h'
    rw [h', starE]
    simp only [Category.assoc, eqToHom_trans_assoc, sigmaCellIso_hom]
  · intro h
    apply psi_whisker_runit_inj p
    rw [Functor.map_comp, comp_whiskerRight, psiA, psiM, psiB, h, starE,
      show eqToHom (hB₁ p) = eqToHom (hA₁ p) ≫ eqToHom (triangleOneCell_eq_psiIn p) from
        (eqToHom_trans _ _).symm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      ← sigmaCellIso_hom, Iso.hom_inv_id_assoc]

end Cattrace.MonoidalBicategory.DualPair
