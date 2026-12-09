import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.CoherentDualPair

/-!
# The rearrangement isomorphism `γ` of the shadow of Proposition 6.11 (lower side)

DAG node `def_shadow_rearrangement_either_side`. Campbell–Ponto, proof of Proposition 6.11, Figure
`fig:shadow_isomorphism` (`literature/iterated_traces-src/II-shadow_isomorphism.tex`; PDF Figure 6.13,
p. 21): the unlabeled arrow `γ : Z3 ↔ Y3`, the two drawings of one closed circuit with two pairs
`(C', E')` and two boxes `M`, `N`, either pair drawn as the outer loop; line 1111, "all regions in these
diagrams commute by the naturality of the monoidal symmetry map and the unit maps". The node makes
`γ` explicit as `κ ; σ ; κ⁻¹`: open the circuit to the *necklace* `Φ` (both pairs opened, side by
side), swap the two pairs by the braiding, close the other pair. This module builds it for the
**lower side** (data `ShadowDatum .lower`; Proposition 6.11's shadow). The upper side (the node's
mirror dictionary) needs the mirror image of `cyclicShiftBraid` for (s3), which no module provides
yet; see the report of the G3 worker.

Setting: `B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`; (s3) uses the
syllepsis), one-sided dualizability data of the lower side `dR : ShadowDatum .lower R`,
`dS : ShadowDatum .lower S` (`Cattrace.Paper.ShadowEitherSide`): duals `R' = dR.dual`,
`S' = dS.dual`, coevaluations `C'_R = dR.coev : I → R ⊗ R'`, `C'_S`, evaluations
`E'_R = dR.ev : R' ⊗ R → I`, `E'_S`, triangle 1-cells `T_R = dR.T`, `T_S = dS.T`, shadow functors
`Sh_R = dR.shadowFunctor`, `Sh_S`; 1-cells `M : R → S`, `N : S → R`. Composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`), `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`; `a•`, `L•`, `R•` are
`assocInv`, `lunitInv`, `runitInv`; the node's `X ⊗ f` is `𝟙 X ⊗ₘ f`.

## The necklace (N)

`Φ_{R,S}(M, N) := L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`
(`ShadowDatum.necklaceLower`), with `P_{R,S} = cyclicShift R R' S S'` of
`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`.

## The opening `κ` (K): twenty cells, in order

Source `Sh_R(M ⊙ (T_S ⊙ N)) = C'_R ⊙ ((M ⊙ (T_S ⊙ N)) ⊗ 1) ⊙ b_{R,R'} ⊙ E'_R`. Each cell acts on the
factors named; the associators and unitors of `B` are inserted by `≪⊗≫`.

* (k1) `k1`: the tensorators splitting `(M ⊙ T_S ⊙ N) ⊗ 1` into `(M ⊗ 1) ⊙ (L•_S ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ⊙
  (a_{S,S',S} ⊗ 1) ⊙ ((U_S ⊗ E'_S) ⊗ 1) ⊙ (R_S ⊗ 1) ⊙ (N ⊗ 1)` (six inverse `tensorRightComp`, the node's
  `φ⁻¹` of `lem_tensor_interchange_unit_strand_assoc`).
* (k2a) `k2`: `(M ⊗ 1) ⊙ (L•_S ⊗ 1) ≅ (L•_R ⊗ 1) ⊙ ((U_I ⊗ M) ⊗ 1)`: merge, the naturality of `L•` at `M`
  (`(lunitEquiv B).inv.naturality M`), split.
* (k2b) `k3`: `((U_I ⊗ M) ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ≅ ((C'_S ⊗ U_R) ⊗ 1) ⊙ ((U_{S⊗S'} ⊗ M) ⊗ 1)`: merge, the
  interchange of the blocks `C'_S` and `M` (`blockInterchange`: both sides are `C'_S ⊗ M` by the tensorator
  and the unitors of `B`), split.
* (k2c) `k4`: `L•_R ⊗ 1 ≅ L•_{R⊗R'} ⊙ a•_{I,R,R'}` (`lunitInvTensor`: Stay's `λ_{R,R'}` for the adjoint
  inverse, from `Swallowtail.lunitAssocInv` and the counit of `L`).
* (k2c) `k5`: `C'_R ⊙ L•_{R⊗R'} ≅ L•_I ⊙ (U_I ⊗ C'_R)`, the naturality of `L•` at `C'_R`.
* (k2c) `k6`: `a•_{I,R,R'} ⊙ ((C'_S ⊗ U_R) ⊗ 1) ≅ (C'_S ⊗ U_{R⊗R'}) ⊙ a•_{S⊗S',R,R'}`, the naturality of
  `a•` at `(C'_S, U_R, U_{R'})` and the unit constraint `U_R ⊗ U_{R'} ≅ U_{R⊗R'}` (`tensorIdRight`).
* (k2c) `k7`: `(U_I ⊗ C'_R) ⊙ (C'_S ⊗ U_{R⊗R'}) ≅ C'_S ⊗ C'_R` (`unitBlockMerge`).
* (k5-i) `k8`: `a•_{S⊗S',R,R'} ⊙ ((U_{S⊗S'} ⊗ M) ⊗ 1) ≅ (U_{S⊗S'} ⊗ (M ⊗ 1)) ⊙ a•_{S⊗S',S,R'}`, the
  naturality of `a•` at `(U_{S⊗S'}, M, U_{R'})`.
* (k3) `k9`: `(R_S ⊗ 1) ⊙ (N ⊗ 1) ≅ ((N ⊗ U_I) ⊗ 1) ⊙ (R_R ⊗ 1)`: merge, the naturality of `R` at `N`, split.
* (k3) `k10`: `((U_S ⊗ E'_S) ⊗ 1) ⊙ ((N ⊗ U_I) ⊗ 1) ≅ ((N ⊗ U_{S'⊗S}) ⊗ 1) ⊙ ((U_R ⊗ E'_S) ⊗ 1)`: merge, the
  interchange of the blocks `N` and `E'_S`, split.
* (k3) `k11`: `(a_{S,S',S} ⊗ 1) ⊙ ((N ⊗ U_{S'⊗S}) ⊗ 1) ≅ (((N ⊗ U_{S'}) ⊗ U_S) ⊗ 1) ⊙ (a_{R,S',S} ⊗ 1)`:
  merge, the unit constraint `U_{S'} ⊗ U_S ≅ U_{S'⊗S}` and the naturality of `a` at `(N, U_{S'}, U_S)`, split.
* (k5-ii) `k12`: `a•_{S⊗S',S,R'} ⊙ (((N ⊗ U_{S'}) ⊗ U_S) ⊗ 1) ≅ ((N ⊗ 1') ⊗ U_{S⊗R'}) ⊙ a•_{R⊗S',S,R'}`, the
  naturality of `a•` at `(N ⊗ U_{S'}, U_S, U_{R'})` and the unit constraint.
* (k3) `k13`: `(U_{S⊗S'} ⊗ (M ⊗ 1)) ⊙ ((N ⊗ 1') ⊗ U_{S⊗R'}) ≅ (N ⊗ 1') ⊗ (M ⊗ 1)` (`unitBlockMerge`).
* (k4) `k14`: `(a_{R,S',S} ⊗ 1) ⊙ ((U_R ⊗ E'_S) ⊗ 1) ⊙ (R_R ⊗ 1) ⊙ b_{R,R'} ≅ b_{(R⊗S')⊗S,R'} ⊙
  (U_{R'} ⊗ a_{R,S',S}) ⊙ (U_{R'} ⊗ (U_R ⊗ E'_S)) ⊙ (U_{R'} ⊗ R_R)`: merge the three factors
  (`tensorRightComp₃`), the pseudonaturality of `b` at `(f, U_{R'})` for
  `f = a_{R,S',S} ⊙ (U_R ⊗ E'_S) ⊙ R_R`, split (`tensorLeftComp₃`).
* (k5-iii) `k15`: `U_{R'} ⊗ a_{R,S',S} ≅ a•_{R',R⊗S',S} ⊙ (a•_{R',R,S'} ⊗ U_S) ⊙ a_{R'⊗R,S',S} ⊙
  a_{R',R,S'⊗S}` (`pentagonInvPair`: the pentagonator `π_{R',R,S',S}` with the counits of `a`).
* (k5-iv) `k16`: `a_{R',R,S'⊗S} ⊙ (U_{R'} ⊗ (U_R ⊗ E'_S)) ≅ (U_{R'⊗R} ⊗ E'_S) ⊙ a_{R',R,I}`, the
  naturality of `a` at `(U_{R'}, U_R, E'_S)` and the unit constraint (`tensorIdLeft`).
* (k4) `k17`: `a_{R',R,I} ⊙ (U_{R'} ⊗ R_R) ≅ R_{R'⊗R}`, Stay's `ρ_{R',R}` (`rightTwoUnitor`).
* (k4) `k18`: `R_{R'⊗R} ⊙ E'_R ≅ (E'_R ⊗ U_I) ⊙ R_I`, the naturality of `R` at `E'_R`.
* (k4) `k19`: `(U_{R'⊗R} ⊗ E'_S) ⊙ (E'_R ⊗ U_I) ≅ E'_R ⊗ E'_S` (`unitBlockMerge`).
* (k4) `k20`: `R_I ≅ L_I`, `υ_I⁻¹` (`unitorsAgreeIso`).

The result is `Φ_{R,S}(M, N)`: `P_{R,S} = a•_{R⊗S',S,R'} ⊙ b_{(R⊗S')⊗S,R'} ⊙ a•_{R',R⊗S',S} ⊙ (a•_{R',R,S'} ⊗ U_S)
⊙ a_{R'⊗R,S',S}` is assembled from the cells k12, k14, k15. This is the node's "fixed choice" for (k5),
to be recorded in the node.

## The swap `σ` (S): `Φ_{R,S}(M, N) ≅ Φ_{S,R}(N, M)`

* (s1) `s1`: `L•_I ⊙ (C'_S ⊗ C'_R) ≅ L•_I ⊙ b_{I,I} ⊙ (C'_S ⊗ C'_R) ≅ L•_I ⊙ (C'_R ⊗ C'_S) ⊙ b_{R⊗R',S⊗S'}`
  (`braidUnitLunitInvIso⁻¹` of `Cattrace.Bicategory.Monoidal.BraidingUnit`, `b_{(C'_R,C'_S)}⁻¹`).
* (s2) `s2`: `b_{R⊗R',S⊗S'} ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ≅ ((M ⊗ 1) ⊗ (N ⊗ 1')) ⊙ b_{S⊗R',R⊗S'}`
  (`b_{(M ⊗ 1, N ⊗ 1')}⁻¹`).
* (s3) `s3`: `b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}` (`cyclicShiftBraid R R' S S'`, node
  `lem_cyclic_shift_braiding_compat`).
* (s4) `s4`: `b_{S'⊗S,R'⊗R} ⊙ (E'_R ⊗ E'_S) ⊙ L_I ≅ (E'_S ⊗ E'_R) ⊙ b_{I,I} ⊙ L_I ≅ (E'_S ⊗ E'_R) ⊙ L_I`
  (`b_{(E'_S,E'_R)}⁻¹`, `braidUnitLunitIso`).

## `γ`

`γ_{M,N} := κ_{R,S}(M, N) ≪≫ σ_{R,S}(M, N) ≪≫ (κ_{S,R}(N, M)).symm :
Sh_R(M ⊙ (T_S ⊙ N)) ≅ Sh_S(N ⊙ (T_R ⊙ M))` (`ShadowDatum.gammaLower`).

## Main definitions

* `Cattrace.MonoidalBicategory.unitBlockMerge`, `blockUnitMerge`, `blockInterchange`,
  `lunitInvTensor`, `pentagonInvPair`: the general cells of the monoidal bicategory used above.
* `Cattrace.MonoidalBicategory.blockInterchange_id_unit` (with `runitInv_whiskerLeft_mapId_inv`,
  `lunitInv_mapId_inv_whiskerRight`): the unit case of the interchange, for the slot families of the 3-fold twisting.
* `Cattrace.ShadowDatum.necklaceLower`, `kappaLower` (with cells `k1`-`k20`), `sigmaLower` (with
  `s1`-`s4`), `gammaLower`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `(U_X ⊗ g) ⊙ (f ⊗ U_{Y'}) ≅ f ⊗ g`: the inverse tensorator and `⊗` applied to the unitors
`(l°_f, r°_g)` of `B` (the node's "tensorator merging" of two blocks acting on different factors). -/
def unitBlockMerge {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ f ⊗ₘ g :=
  ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ f) (ρ_ g))

/-- `(f ⊗ U_Y) ⊙ (U_{X'} ⊗ g) ≅ f ⊗ g`: the inverse tensorator and `⊗` applied to `(r°_f, l°_g)`. -/
def blockUnitMerge {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g) ≅ f ⊗ₘ g :=
  ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f) (λ_ g))

/-- The interchange of two blocks acting on different tensor factors,
`(U_X ⊗ g) ⊙ (f ⊗ U_{Y'}) ≅ (f ⊗ U_Y) ⊙ (U_{X'} ⊗ g)`, through `f ⊗ g` (the node's "tensorator
rewriting `((U_I ⊗ M) ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ≅ ((C'_S ⊗ U_R) ⊗ 1) ⊙ ((U_{S⊗S'} ⊗ M) ⊗ 1)`" before
whiskering). -/
def blockInterchange {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y') ≅ (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g) :=
  unitBlockMerge f g ≪≫ (blockUnitMerge f g).symm

/-- The right unit axiom of `⊗` at the 1-cell `(U_X, g)`, solved for the removal of the unit block:
`r°⁻¹_{U_X ⊗ g} ; ((U_X ⊗ g) ◁ ι⁻¹_{X,Y'}) = ⊗(r°⁻¹_{(U_X, g)}) ; χ_{(U_X, g), U_{(X,Y')}}` (`map₂_right_unitor` of `⊗`,
solved for the inverse unitor; `U_{(X,Y')} = (U_X, U_{Y'})` by definition of `B × B`). -/
theorem runitInv_whiskerLeft_mapId_inv {X Y Y' : B} (g : Y ⟶ Y') :
    (ρ_ (𝟙 X ⊗ₘ g)).inv ≫ (𝟙 X ⊗ₘ g) ◁ ((tensorFun B).mapId (X, Y')).inv =
      (tensorFun B).map₂ (ρ_ (𝟙 X ×ₘ g)).inv ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ g) (𝟙 (X, Y'))).hom := by
  have h' : (tensorFun B).map₂ (ρ_ (𝟙 X ×ₘ g)).inv =
      (ρ_ (𝟙 X ⊗ₘ g)).inv ≫ (𝟙 X ⊗ₘ g) ◁ ((tensorFun B).mapId (X, Y')).inv ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ g) (𝟙 (X, Y'))).inv := by
    rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (𝟙 X ×ₘ g)).hom), ← PrelaxFunctor.map₂_comp,
      Iso.hom_inv_id, PrelaxFunctor.map₂_id, (tensorFun B).map₂_right_unitor]
    simp
  rw [h']
  simp

/-- The left unit axiom of `⊗` at the 1-cell `(U_X, g)`, solved for the removal of the unit block:
`l°⁻¹_{U_X ⊗ g} ; (ι⁻¹_{X,Y} ▷ (U_X ⊗ g)) = ⊗(l°⁻¹_{(U_X, g)}) ; χ_{U_{(X,Y)}, (U_X, g)}` (`map₂_left_unitor` of `⊗`). -/
theorem lunitInv_mapId_inv_whiskerRight {X Y Y' : B} (g : Y ⟶ Y') :
    (λ_ (𝟙 X ⊗ₘ g)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ g) =
      (tensorFun B).map₂ (λ_ (𝟙 X ×ₘ g)).inv ≫
        ((tensorFun B).mapComp (𝟙 (X, Y)) (𝟙 X ×ₘ g)).hom := by
  have h' : (tensorFun B).map₂ (λ_ (𝟙 X ×ₘ g)).inv =
      (λ_ (𝟙 X ⊗ₘ g)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ g) ≫
        ((tensorFun B).mapComp (𝟙 (X, Y)) (𝟙 X ×ₘ g)).inv := by
    rw [← cancel_epi ((tensorFun B).map₂ (λ_ (𝟙 X ×ₘ g)).hom), ← PrelaxFunctor.map₂_comp,
      Iso.hom_inv_id, PrelaxFunctor.map₂_id, (tensorFun B).map₂_left_unitor]
    simp
  rw [h']
  simp

/-- **The unit case of the block interchange.** With the first block the identity `U_X`, the interchange
`blockInterchange (U_X) g : (U_X ⊗ g) ⊙ (U_X ⊗ U_{Y'}) ≅ (U_X ⊗ U_Y) ⊙ (U_X ⊗ g)` is the unit constraint `ι` of `⊗`
and the unitors of `B`: `r°⁻¹ ; ((U_X ⊗ g) ◁ ι⁻¹_{X,Y'}) ; blockInterchange (U_X) g = l°⁻¹ ; (ι⁻¹_{X,Y} ▷ (U_X ⊗ g))`.
Proof: the two unit axioms above write both unit blocks as `⊗` of the unitors of `(U_X, g)` composed with the
tensorator, the tensorators cancel against those of `unitBlockMerge`, `blockUnitMerge`, and the remaining `⊗`-images
compose componentwise to `(l°_{U_X} ; r°⁻¹_{U_X}, r°_g ; r°⁻¹_g) = (𝟙, 𝟙)` by `unitors_equal`. Formerly a private
lemma of `Cattrace.Paper.ShadowTriangleRotationUpper` (its case `Y' = Y`), public here for the slot families of the
3-fold twisting (`coord/changes/blockInterchange_id_unit_public.md`). -/
theorem blockInterchange_id_unit {X Y Y' : B} (g : Y ⟶ Y') :
    (ρ_ (𝟙 X ⊗ₘ g)).inv ≫ (𝟙 X ⊗ₘ g) ◁ ((tensorFun B).mapId (X, Y')).inv ≫
      (blockInterchange (𝟙 X) g).hom =
    (λ_ (𝟙 X ⊗ₘ g)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ g) := by
  rw [← Category.assoc, runitInv_whiskerLeft_mapId_inv, lunitInv_mapId_inv_whiskerRight]
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  -- `𝟙 (X, Y)` and `𝟙 X ×ₘ 𝟙 Y` are the same 1-cell of `B × B` by definition
  erw [Iso.hom_inv_id_assoc]
  simp only [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp [unitors_equal, unitors_inv_equal]) (by simp)

/-- Stay's `λ_{X,Y}` for the adjoint inverse of the left unitor: `L•_X ⊗ U_Y ≅ L•_{X⊗Y} ⊙ a•_{I,X,Y}`,
from the counit of `L` at `X ⊗ Y` and `Swallowtail.lunitAssocInv X Y : L_{X⊗Y} ⊙ (L•_X ⊗ U_Y) ≅ a•_{I,X,Y}`
(the node's (k2): "Stay's `λ` identifying `L_R⁻¹ ⊗ 1` with `a ⊙ L⁻¹_{R⊗R'}` up to `a`"). -/
def lunitInvTensor (X Y : B) :
    lunitInv X ⊗ₘ 𝟙 Y ≅ lunitInv (X ⊗ Y) ≫ assocInv (unitObj B) X Y :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (X ⊗ Y)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (Swallowtail.lunitAssocInv X Y)

/-- The pentagonator `π_{X,Y,Z,W}` in the form `U_X ⊗ a_{Y,Z,W} ≅ a•_{X,Y⊗Z,W} ⊙ (a•_{X,Y,Z} ⊗ U_W) ⊙
a_{X⊗Y,Z,W} ⊙ a_{X,Y,Z⊗W}`: insert `a•_{X,Y⊗Z,W} ⊙ a_{X,Y⊗Z,W}` by the counit of `a`, then
`(a•_{X,Y,Z} ⊗ U_W) ⊙ (a_{X,Y,Z} ⊗ U_W) ≅ U_{X⊗(Y⊗Z)} ⊗ U_W ≅ U` by the tensorator, the counit of `a` and the
unit constraint, and apply `π_{X,Y,Z,W}` to `pentSrc` (the node's (k5), "every 2-cell between two
composites of `a`'s by the pentagonator"). -/
def pentagonInvPair (X Y Z W : B) :
    𝟙 X ⊗ₘ assoc Y Z W ≅
      assocInv X (Y ⊗ Z) W ≫ (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W ≫ assoc X Y (Z ⊗ W) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X, Y ⊗ Z, W)).symm _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv X (Y ⊗ Z) W)
      ((λ_ _).symm ≪≫
        whiskerRightIso ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).symm _ ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X, Y, Z)).symm
            (Iso.refl (𝟙 W)))) _ ≪≫
        whiskerRightIso (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).symm _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W) (pentagonator X Y Z W))

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- The necklace `Φ_{R,S}(M, N) = L•_I ⊙ (C'_S ⊗ C'_R) ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ⊙ P_{R,S} ⊙ (E'_R ⊗ E'_S) ⊙ L_I`
(the node's (N)): the closed circuit of Figure 6.13 with both pairs `(C', E')` opened and side by side,
`C'_S` emitting `S` below `S'`, `C'_R` emitting `R` below `R'`, `N` acting on `S` and `M` on `R`, the
coherence 1-cell `P_{R,S} = cyclicShift R R' S S'` carrying `R'` to the front so that `E'_R` meets
`(R', R)` and `E'_S` meets `(S', S)`. -/
abbrev necklaceLower : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
    cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)

/-! ### The cells of `κ` -/

/-- (k1): the tensorators splitting `(M ⊙ T_S ⊙ N) ⊗ 1` into the seven whiskered factors. -/
def k1 :
    (M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual ≅
      (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) :=
  ((tensorRightComp M (dS.T ≫ N) dR.dual).symm ≪≫
    whiskerLeftIso (M ⊗ₘ 𝟙 dR.dual)
      ((tensorRightComp dS.T N dR.dual).symm ≪≫
        whiskerRightIso
          ((tensorRightComp (lunitInv S)
              ((dS.coev ⊗ₘ 𝟙 S) ≫ (assoc S dS.dual S ≫ ((𝟙 S ⊗ₘ dS.ev) ≫ runit S))) dR.dual).symm ≪≫
            whiskerLeftIso (lunitInv S ⊗ₘ 𝟙 dR.dual)
              ((tensorRightComp (dS.coev ⊗ₘ 𝟙 S) (assoc S dS.dual S ≫ ((𝟙 S ⊗ₘ dS.ev) ≫ runit S))
                  dR.dual).symm ≪≫
                whiskerLeftIso ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)
                  ((tensorRightComp (assoc S dS.dual S) ((𝟙 S ⊗ₘ dS.ev) ≫ runit S) dR.dual).symm ≪≫
                    whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
                      (tensorRightComp (𝟙 S ⊗ₘ dS.ev) (runit S) dR.dual).symm)))
          (N ⊗ₘ 𝟙 dR.dual))) ≪⊗≫
    Iso.refl _

/-- (k2a): `(M ⊗ 1) ⊙ (L•_S ⊗ 1) ≅ (L•_R ⊗ 1) ⊙ ((U_I ⊗ M) ⊗ 1)`, the naturality of `L•` at `M`
under `− ⊗ 1`. -/
def k2 :
    (M ⊗ₘ 𝟙 dR.dual) ≫ (lunitInv S ⊗ₘ 𝟙 dR.dual) ≅
      (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) :=
  tensorRightComp M (lunitInv S) dR.dual ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod ((lunitEquiv B).inv.naturality M) (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp (lunitInv R) (𝟙 (unitObj B) ⊗ₘ M) dR.dual).symm

/-- (k2b): `((U_I ⊗ M) ⊗ 1) ⊙ ((C'_S ⊗ U_S) ⊗ 1) ≅ ((C'_S ⊗ U_R) ⊗ 1) ⊙ ((U_{S⊗S'} ⊗ M) ⊗ 1)`, the
interchange of the blocks `C'_S` and `M` under `− ⊗ 1`. -/
def k3 :
    ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) :=
  tensorRightComp _ _ dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (blockInterchange dS.coev M) (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp _ _ dR.dual).symm

/-- (k2c): `C'_R ⊙ L•_{R⊗R'} ≅ L•_I ⊙ (U_I ⊗ C'_R)`, the naturality of `L•` at `C'_R`. -/
def k5 : dR.coev ≫ lunitInv (R ⊗ dR.dual) ≅ lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ dR.coev) :=
  (lunitEquiv B).inv.naturality dR.coev

/-- (k2c): `a•_{I,R,R'} ⊙ ((C'_S ⊗ U_R) ⊗ U_{R'}) ≅ (C'_S ⊗ U_{R⊗R'}) ⊙ a•_{S⊗S',R,R'}`, the naturality of
`a•` at `(C'_S, U_R, U_{R'})` and the unit constraint `tensorIdRight`. -/
def k6 :
    assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≅
      (dS.coev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ assocInv (S ⊗ dS.dual) R dR.dual :=
  (assocInvNat dS.coev (𝟙 R) (𝟙 dR.dual)).symm ≪≫
    whiskerRightIso (tensorIdRight dS.coev R dR.dual) _

/-- (k5-i): `a•_{S⊗S',R,R'} ⊙ ((U_{S⊗S'} ⊗ M) ⊗ U_{R'}) ≅ (U_{S⊗S'} ⊗ (M ⊗ U_{R'})) ⊙ a•_{S⊗S',S,R'}`, the
naturality of `a•` at `(U_{S⊗S'}, M, U_{R'})`. -/
def k8 :
    assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≅
      (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (S ⊗ dS.dual) S dR.dual :=
  (assocInvNat (𝟙 (S ⊗ dS.dual)) M (𝟙 dR.dual)).symm

/-- (k3): `(R_S ⊗ 1) ⊙ (N ⊗ 1) ≅ ((N ⊗ U_I) ⊗ 1) ⊙ (R_R ⊗ 1)`, the naturality of `R` at `N` under `− ⊗ 1`. -/
def k9 :
    (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≅
      ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) :=
  tensorRightComp _ _ dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (runitNat N).symm (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp _ _ dR.dual).symm

/-- (k3): `((U_S ⊗ E'_S) ⊗ 1) ⊙ ((N ⊗ U_I) ⊗ 1) ≅ ((N ⊗ U_{S'⊗S}) ⊗ 1) ⊙ ((U_R ⊗ E'_S) ⊗ 1)`, the
interchange of the blocks `N` and `E'_S` under `− ⊗ 1`. -/
def k10 :
    ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual) ≅
      ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) :=
  tensorRightComp _ _ dR.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (blockInterchange N dS.ev) (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp _ _ dR.dual).symm

/-- (k3): `(a_{S,S',S} ⊗ 1) ⊙ ((N ⊗ U_{S'⊗S}) ⊗ 1) ≅ (((N ⊗ U_{S'}) ⊗ U_S) ⊗ 1) ⊙ (a_{R,S',S} ⊗ 1)`: the unit
constraint `U_{S'} ⊗ U_S ≅ U_{S'⊗S}` and the naturality of `a` at `(N, U_{S'}, U_S)`, under `− ⊗ 1`. -/
def k11 :
    (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≅
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) :=
  tensorRightComp _ _ dR.dual ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod
        (whiskerLeftIso _ (tensorIdRight N dS.dual S).symm ≪≫ (assocNat N (𝟙 dS.dual) (𝟙 S)).symm)
        (Iso.refl (𝟙 dR.dual))) ≪≫
    (tensorRightComp _ _ dR.dual).symm

/-- (k5-ii): `a•_{S⊗S',S,R'} ⊙ (((N ⊗ U_{S'}) ⊗ U_S) ⊗ U_{R'}) ≅ ((N ⊗ U_{S'}) ⊗ U_{S⊗R'}) ⊙ a•_{R⊗S',S,R'}`, the
naturality of `a•` at `(N ⊗ U_{S'}, U_S, U_{R'})` and the unit constraint `tensorIdRight`. -/
def k12 :
    assocInv (S ⊗ dS.dual) S dR.dual ≫ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≅
      ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫ assocInv (R ⊗ dS.dual) S dR.dual :=
  (assocInvNat (N ⊗ₘ 𝟙 dS.dual) (𝟙 S) (𝟙 dR.dual)).symm ≪≫
    whiskerRightIso (tensorIdRight (N ⊗ₘ 𝟙 dS.dual) S dR.dual) _

/-- (k4): `(a_{R,S',S} ⊗ 1) ⊙ ((U_R ⊗ E'_S) ⊗ 1) ⊙ (R_R ⊗ 1) ⊙ b_{R,R'} ≅ b_{(R⊗S')⊗S,R'} ⊙ (U_{R'} ⊗ a_{R,S',S}) ⊙
(U_{R'} ⊗ (U_R ⊗ E'_S)) ⊙ (U_{R'} ⊗ R_R)`: the pseudonaturality 2-cell of `b` at `(f, U_{R'})` for
`f = a_{R,S',S} ⊙ (U_R ⊗ E'_S) ⊙ R_R`, with the tensorators merging and splitting the three factors. -/
def k14 :
    (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≅
      braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫ (𝟙 dR.dual ⊗ₘ assoc R dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R) dR.dual)
      (braid R dR.dual) ≪⊗≫
    braidNat (assoc R dS.dual S ≫ (𝟙 R ⊗ₘ dS.ev) ≫ runit R) (𝟙 dR.dual) ≪⊗≫
    whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
      (tensorLeftComp₃ dR.dual (assoc R dS.dual S) (𝟙 R ⊗ₘ dS.ev) (runit R)).symm ≪⊗≫
    Iso.refl _

/-- (k5-iv): `a_{R',R,S'⊗S} ⊙ (U_{R'} ⊗ (U_R ⊗ E'_S)) ≅ (U_{R'⊗R} ⊗ E'_S) ⊙ a_{R',R,I}`, the naturality of
`a` at `(U_{R'}, U_R, E'_S)` and the unit constraint `tensorIdLeft`. -/
def k16 :
    assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≅
      (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) ≫ assoc dR.dual R (unitObj B) :=
  (assocNat (𝟙 dR.dual) (𝟙 R) dS.ev).symm ≪≫
    whiskerRightIso (tensorIdLeft dR.dual R dS.ev) _

/-- (k4): `R_{R'⊗R} ⊙ E'_R ≅ (E'_R ⊗ U_I) ⊙ R_I`, the naturality of `R` at `E'_R`. -/
def k18 : runit (dR.dual ⊗ R) ≫ dR.ev ≅ (dR.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  (runitNat dR.ev).symm

/-- The opening `κ_{R,S}(M, N) : Sh_R(M ⊙ (T_S ⊙ N)) ≅ Φ_{R,S}(M, N)` (the node's (K)): the composite of
the twenty cells `k1`-`k20` listed in the module docstring, each whiskered into its place, glued by
`≪⊗≫` (the associators and unitors of `B`). -/
def kappaLower : (shadowFunctor dR).obj (M ≫ (dS.T ≫ N)) ≅ necklaceLower dR dS M N :=
  eqToIso (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫
    -- k1
    whiskerLeftIso dR.coev (whiskerRightIso (k1 dR dS M N) (braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k2
    whiskerLeftIso dR.coev (whiskerRightIso (k2 dR M)
      (((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
        braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k3
    whiskerLeftIso dR.coev (whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 dR.dual) (whiskerRightIso (k3 dR dS M)
      ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k4
    whiskerLeftIso dR.coev (whiskerRightIso (lunitInvTensor R dR.dual)
      (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k5
    whiskerRightIso (k5 dR)
      (assocInv (unitObj B) R dR.dual ≫ ((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
        braid R dR.dual ≫ dR.ev) ≪⊗≫
    -- k6
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dR.coev)
      (whiskerRightIso (k6 dR dS)
        (((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫
          braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k7
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dS.coev dR.coev)
      (assocInv (S ⊗ dS.dual) R dR.dual ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)) ≪⊗≫
    -- k8
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (k8 dR dS M)
        ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k9
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
            (whiskerLeftIso ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)
              (whiskerRightIso (k9 dR N) (braid R dR.dual ≫ dR.ev))))))) ≪⊗≫
    -- k10
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)
            (whiskerRightIso (k10 dR dS N)
              ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))))) ≪⊗≫
    -- k11
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (S ⊗ dS.dual) S dR.dual)
          (whiskerRightIso (k11 dR dS N)
            (((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫
              braid R dR.dual ≫ dR.ev))))) ≪⊗≫
    -- k12
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso (𝟙 (S ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerRightIso (k12 dR dS N)
          ((assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))) ≪⊗≫
    -- k13
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual))
        (assocInv (R ⊗ dS.dual) S dR.dual ≫ (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
          ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) ≪⊗≫
    -- k14
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerRightIso (k14 dR dS) dR.ev)))) ≪⊗≫
    -- k15
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerRightIso (pentagonInvPair dR.dual R dS.dual S)
              ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.ev)) ≫ (𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev)))))) ≪⊗≫
    -- k16
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerRightIso (k16 dR dS)
                    ((𝟙 dR.dual ⊗ₘ runit R) ≫ dR.ev))))))))) ≪⊗≫
    -- k17
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev)
                    (whiskerRightIso (rightTwoUnitor dR.dual R).symm dR.ev))))))))) ≪⊗≫
    -- k18
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.ev) (k18 dR))))))))) ≪⊗≫
    -- k19
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerRightIso (unitBlockMerge dR.ev dS.ev) (runit (unitObj B)))))))))) ≪⊗≫
    -- k20
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
        (whiskerLeftIso (assocInv (R ⊗ dS.dual) S dR.dual)
          (whiskerLeftIso (braid ((R ⊗ dS.dual) ⊗ S) dR.dual)
            (whiskerLeftIso (assocInv dR.dual (R ⊗ dS.dual) S)
              (whiskerLeftIso (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S)
                (whiskerLeftIso (assoc (dR.dual ⊗ R) dS.dual S)
                  (whiskerLeftIso (dR.ev ⊗ₘ dS.ev) unitorsAgreeIso.symm)))))))) ≪⊗≫
    Iso.refl _

/-! ### The cells of `σ` -/

/-- (s1): `L•_I ⊙ (C'_S ⊗ C'_R) ≅ L•_I ⊙ (C'_R ⊗ C'_S) ⊙ b_{R⊗R',S⊗S'}`: insert `b_{I,I}` after `L•_I`
(`braidUnitLunitInvIso⁻¹`) and move it past `C'_S ⊗ C'_R` by `b_{(C'_R,C'_S)}⁻¹`. -/
def s1 :
    lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≅
      lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ braid (R ⊗ dR.dual) (S ⊗ dS.dual) :=
  whiskerRightIso braidUnitLunitInvIso.symm (dS.coev ⊗ₘ dR.coev) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv (unitObj B)) (braidNat dR.coev dS.coev).symm

/-- (s2): `b_{R⊗R',S⊗S'} ⊙ ((N ⊗ 1') ⊗ (M ⊗ 1)) ≅ ((M ⊗ 1) ⊗ (N ⊗ 1')) ⊙ b_{S⊗R',R⊗S'}`,
`b_{(M ⊗ 1, N ⊗ 1')}⁻¹`. -/
def s2 :
    braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≅
      ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual)) ≫ braid (S ⊗ dR.dual) (R ⊗ dS.dual) :=
  (braidNat (M ⊗ₘ 𝟙 dR.dual) (N ⊗ₘ 𝟙 dS.dual)).symm

/-- (s4): `b_{S'⊗S,R'⊗R} ⊙ (E'_R ⊗ E'_S) ⊙ L_I ≅ (E'_S ⊗ E'_R) ⊙ L_I`: `b_{(E'_S,E'_R)}⁻¹` and
`b_{I,I} ⊙ L_I ≅ L_I` (`braidUnitLunitIso`). -/
def s4 :
    braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) ≅
      (dS.ev ⊗ₘ dR.ev) ≫ lunit (unitObj B) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat dS.ev dR.ev).symm (lunit (unitObj B)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (dS.ev ⊗ₘ dR.ev) braidUnitLunitIso

/-- The swap `σ_{R,S}(M, N) : Φ_{R,S}(M, N) ≅ Φ_{S,R}(N, M)` (the node's (S)): the cells `s1`, `s2`,
(s3) `cyclicShiftBraid R R' S S'`, `s4`, whiskered into place and glued by `≪⊗≫`. -/
def sigmaLower : necklaceLower dR dS M N ≅ necklaceLower dS dR N M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (s1 dR dS)
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual S dS.dual ≫
        (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (s2 dR dS M N)
        (cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))
        (whiskerRightIso (cyclicShiftBraid R dR.dual S dS.dual)
          ((dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((M ⊗ₘ 𝟙 dR.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual))
        (whiskerLeftIso (cyclicShift S dS.dual R dR.dual) (s4 dR dS)))) ≪⊗≫
    Iso.refl _

/-- The rearrangement isomorphism `γ_{M,N} : Sh_R(M ⊙ (T_S ⊙ N)) ≅ Sh_S(N ⊙ (T_R ⊙ M))` of the lower side
(the node's DEFINITION; the arrow `γ : Z3 ↔ Y3` of Figure 6.13): `κ_{R,S}(M, N) ; σ_{R,S}(M, N) ;
κ_{S,R}(N, M)⁻¹`. -/
def gammaLower :
    (shadowFunctor dR).obj (M ≫ (dS.T ≫ N)) ≅ (shadowFunctor dS).obj (N ≫ (dR.T ≫ M)) :=
  kappaLower dR dS M N ≪≫ sigmaLower dR dS M N ≪≫ (kappaLower dS dR N M).symm

/-- `γ` is the composite `κ ; σ ; κ⁻¹`, by definition. -/
theorem gammaLower_eq :
    gammaLower dR dS M N = kappaLower dR dS M N ≪≫ sigmaLower dR dS M N ≪≫ (kappaLower dS dR N M).symm :=
  rfl

end ShadowDatum

end Cattrace
