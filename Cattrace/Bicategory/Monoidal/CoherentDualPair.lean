import Cattrace.Bicategory.Monoidal.DualPair
import Cattrace.Bicategory.Monoidal.UnitorsAgree

/-!
# Coherent dual pairs: the Swallowtail equations (Pstrągowski)

DAG node `pstragowski_defn_coherent_dual_pair`. Source: P. Pstrągowski, *On dualizable objects in
monoidal bicategories, framed surfaces and the Cobordism Hypothesis* (arXiv:1411.6691;
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Definition `defin_coherent_dual_pair`, lines 698-699: "A dual pair `⟨L, R⟩_d = (L, R, e, c, α, β)` is said
to be coherent if the Swallowtail composites depicted in Figures `fig:axiom_1_coherent_dual_pair`
(Swallowtail composite (E), lines 700-765, PDF Figure 3) and `fig:axiom_2_coherent_dual_pair`
(Swallowtail composite (C), lines 766-830, PDF Figure 4) are both identities." The Gray-monoid form
is at lines 852-870; history (Verity, Gurski) at line 831.

The dual pair `(L, R, e, c, α, β)` is `Cattrace.MonoidalBicategory.DualPair L R` (node
`pstragowski_defn_dual_pair`), with `ev = e`, `coev = c`, `cuspL = α`, `cuspR = β`. The ambient
monoidal bicategory is the fully weak one of `Cattrace.Bicategory.Monoidal.Basic` (node
`def_monoidal_bicategory`), as the maintainer's rule for stage 2 requires: every constraint cell of
the two pasting diagrams is written out, cell by cell, in the order in which the figure is read from
its top boundary to its bottom boundary.

## The two Swallowtail composites

Both figures are pasting diagrams of 1-cells; each region is one of the invertible 2-cells named
below, and the composite is the 2-cell from the top boundary path to the bottom boundary path.

**(C)**, Figure 4, around the coevaluation `c : I → R ⊗ L`. Top boundary `c ⊙ U_{RL}`, bottom boundary
`c ⊙ U_{RL}`, both read as `c`. Regions, in the order of `DualPair.swallowtailCoev`:
1. `≃ βL` (10.1, 2.5): `β ⊗ U_L`, with the unit constraint `U_R ⊗ U_L ≅ U_{RL}` and the tensorators
   splitting `(β's target) ⊗ U_L` into five factors (`DualPair.cuspRTensorL`).
2. `≃ l` (2.5, 1.5): `c ≅ l•_I ⊙ (I ⊗ c) ⊙ l_{RL}`, the naturality of `l` at `c` and the counit of the
   adjoint equivalence `l` at `I` (`DualPair.coevUnitL`).
3. `≃` (4.3, 2.3): `l_{RL} ⊙ (l•_R ⊗ L) ≅ a•_{I,R,L}`, from the 2-unitor `λ_{R,L}`, the counit of `a`
   and the unit of `l` at `R` (`Swallowtail.lunitAssocInv`).
4. `≃ a•` (6, 1.5): `a•_{I,R,L} ⊙ ((c ⊗ R) ⊗ L) ≅ (c ⊗ U_{RL}) ⊙ a•_{RL,R,L}`, the naturality of `a•`
   at `(c, U_R, U_L)` and the unit constraint `U_R ⊗ U_L ≅ U_{RL}` (`DualPair.coevAssocInvStep`; the
   figure writes `c(RL)` for `c ⊗ U_{RL}` and suppresses the constraint).
5. `≃` (13.5, 0): `r_R ⊗ L ≅ a_{R,I,L} ⊙ (R ⊗ l_L)`, the 2-unitor `μ_{R,L}` (`middleTwoUnitor`).
6. `≃ a` (11.6, 0.2): `((R ⊗ e) ⊗ L) ⊙ a_{R,I,L} ≅ a_{R,LR,L} ⊙ (R ⊗ (e ⊗ L))`, the naturality of `a`
   at `(U_R, e, U_L)` (`assocNat`).
7. `≃` (8.6, 0): the pentagonator `π_{R,L,R,L}` in the form
   `a•_{RL,R,L} ⊙ (a_{R,L,R} ⊗ L) ⊙ a_{R,LR,L} ≅ a_{R,L,RL} ⊙ (R ⊗ a•_{L,R,L})`, with the unit and the
   counit of `a` (`Swallowtail.pentagonInvLeft`).
8. `≃` (1.3, 0) and `≃ ⊗` (4, 0.4): `l•_I ≅ r•_I` (from `υ_I : l_I ≅ r_I` of
   `Cattrace.Bicategory.Monoidal.UnitorsAgree`, `Swallowtail.lunitInvIsoRunitInv`) and the
   interchanger `(I ⊗ c) ⊙ (c ⊗ U_{RL}) ≅ c ⊗ c ≅ (c ⊗ I) ⊙ (U_{RL} ⊗ c)` (`DualPair.coevInterchange`).
9. `≃ a` (6, -1): `(U_{RL} ⊗ c) ⊙ a_{R,L,RL} ≅ a_{R,L,I} ⊙ (R ⊗ (L ⊗ c))`, the naturality of `a` at
   `(U_R, U_L, c)` and the unit constraint `U_R ⊗ U_L ≅ U_{RL}` (`DualPair.coevAssocStep`).
10. `≃` (4.3, -1.8): `r_{RL} ⊙ (R ⊗ r•_L) ≅ a_{R,L,I}`, from the 2-unitor `ρ_{R,L}` and the unit of
    `r` at `L` (`Swallowtail.runitAssoc`).
11. `≃ r•` (2.5, -1.5): `r•_I ⊙ (c ⊗ I) ⊙ r_{RL} ≅ c` (`DualPair.coevUnitR`).
12. `≃ Rα` (10.1, -2.2): `(U_R ⊗ α)⁻¹`, with the tensorators merging the five factors and the unit
    constraint (`DualPair.tensorRCuspL`).

**(E)**, Figure 3, around the evaluation `e : L ⊗ R → I`: the mirror pasting. Regions, in the order of
`DualPair.swallowtailEv`: `≃ αR` (`DualPair.cuspLTensorR`); `≃ l•` (-2.2, 1.5), really the naturality
of `l` at `e` with the counit of `l` at `L ⊗ R` (`DualPair.evUnitL`); `≃` (-4.1, 2.2):
`(l_L ⊗ R) ⊙ l•_{LR} ≅ a_{I,L,R}` from `λ_{L,R}` (`Swallowtail.lunitTensorLunitInv`); `≃ a` (-6, 1.5):
the naturality of `a` at `(e, U_L, U_R)` with the unit constraint (`DualPair.evAssocStep`); `≃`
(-8.5, 0): `π_{L,R,L,R}` in the form `a_{L,RL,R} ⊙ (L ⊗ a_{R,L,R}) ⊙ a•_{L,R,LR} ≅ (a•_{L,R,L} ⊗ R) ⊙ a_{LR,L,R}`
(`Swallowtail.pentagonInvRight`); `≃ a` (-11.4, 0): the naturality of `a` at `(U_L, c, U_R)`; `≃`
(-13.4, 0): `(r•_L ⊗ R) ⊙ a_{L,I,R} ≅ L ⊗ l•_R` from `μ_{L,R}` (`Swallowtail.runitInvAssoc`); `≃ ⊗`
(-3.9, 0.3) and the unlabelled region between the two arrows `II → I`: the interchanger
`(e ⊗ U_{LR}) ⊙ (I ⊗ e) ≅ e ⊗ e ≅ (U_{LR} ⊗ e) ⊙ (e ⊗ I)` (`DualPair.evInterchange`) and `υ_I : l_I ≅ r_I`;
`≃ a•` (-6, -1): the naturality of `a•` at `(U_L, U_R, e)` with the unit constraint
(`DualPair.evAssocInvStep`); `≃` (-4.2, -1.9): `(L ⊗ r_R) ⊙ r•_{LR} ≅ a•_{L,R,I}` from `ρ_{L,R}`
(`Swallowtail.tensorRunitRunitInv`); `≃ r•` (-2.2, -1.4), really the naturality of `r` at `e`
(`DualPair.evUnitR`); `≃ Lβ` (`DualPair.tensorLCuspR`).

Reading notes on the figures. The arrows `II → I` of Figure 3 are labelled `l•`, `r•`; only
`l_I, r_I : I ⊗ I → I` type-check there (the composite `LR → I(LR) → II → I` must be `e`), so they are
read as `l_I`, `r_I`. The arrows `aL` of Figure 4 and `aR` of Figure 3 between `(R(LR))L`/`(L(RL))R` and
`((RL)R)L`/`((LR)L)R` point in the direction of `a_{R,L,R} ⊗ L` and `a•_{L,R,L} ⊗ R` respectively, as
the cusp isomorphisms require. The node of Figure 3 at `(-10.5, -1)` labelled `L(R(LR))` is `L((RL)R)`
(the target of `L(cR)` and `a`). Where a figure suppresses a unit constraint of `⊗`
(`U_X ⊗ U_Y ≅ U_{X ⊗ Y}`, `tensor.mapId`) or a tensorator (`tensor.mapComp`), it is inserted where
the typing requires and named in the docstring of the step.

## Main definitions

* `Cattrace.MonoidalBicategory.Swallowtail.*`: the cells of the monoidal bicategory used by the two
  composites that do not involve the dual pair (`assocInvNat`, `lunitInvIsoRunitInv`,
  `lunitAssocInv`, `lunitTensorLunitInv`, `runitAssoc`, `tensorRunitRunitInv`, `runitInvAssoc`,
  `pentagonInvLeft`, `pentagonInvRight`).
* `Cattrace.MonoidalBicategory.DualPair.swallowtailCoev p : p.coev ⟶ p.coev` and
  `DualPair.swallowtailEv p : p.ev ⟶ p.ev`: the Swallowtail composites (C) and (E).
* `Cattrace.MonoidalBicategory.DualPair.IsCoherent p : Prop`: both composites are identities; and
  `Cattrace.MonoidalBicategory.CoherentDualPair L R`, a dual pair with that property.

## Conventions

As in `Cattrace.Bicategory.Monoidal.DualPair`: composition is diagrammatic (`f ≫ g` is "`f` then `g`",
Pstrągowski's `g ∘ f`); his `a•`, `l•`, `r•` are `assocInv`, `lunitInv`, `runitInv`; his `X ⊗ f` is
`𝟙 X ⊗ₘ f`; `I` is `unitObj B`. The 2-cells of the composites are glued with `⊗≫`, which inserts only
the associators and unitors of `B` between two bracketings of the same composite of 1-cells; every
constraint cell of `⊗` is explicit.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

namespace Swallowtail

/-- `l•_I ≅ r•_I`: the adjoint inverses of the two unitors at the unit agree, from `υ_I : l_I ≅ r_I`
(`unitorsAgreeIso`): `l•_I ≅ l•_I ⊙ (r_I ⊙ r•_I) ≅ l•_I ⊙ (l_I ⊙ r•_I) ≅ (l•_I ⊙ l_I) ⊙ r•_I ≅ r•_I`, with
the unit of `r` at `I`, `υ_I⁻¹` and the counit of `l` at `I`. The region `≃` at (1.3, 0) of Figure 4
between the arrows `l•`, `r• : I → II`. -/
def lunitInvIsoRunitInv : lunitInv (unitObj B) ≅ runitInv (unitObj B) :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso (lunitInv (unitObj B))
      (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B) ≪≫
        whiskerRightIso unitorsAgreeIso.symm (runitInv (unitObj B))) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B))
      (runitInv (unitObj B)) ≪≫
    λ_ _

/-- `l_{X⊗Y} ⊙ (l•_X ⊗ Y) ≅ a•_{I,X,Y}` (the region `≃` at (4.3, 2.3) of Figure 4): insert
`a•_{I,X,Y} ⊙ a_{I,X,Y} ≅ U` by the counit of `a`, rewrite `a_{I,X,Y} ⊙ l_{X⊗Y}` as `l_X ⊗ Y` by the 2-unitor
`λ_{X,Y}⁻¹`, merge `(l_X ⊗ Y) ⊙ (l•_X ⊗ Y)` by the tensorator into `(l_X ⊙ l•_X) ⊗ Y`, cancel `l_X ⊙ l•_X`
by the unit of `l` at `X`, and remove `U_{I⊗X} ⊗ U_Y ≅ U` by the unit constraint. -/
def lunitAssocInv (X Y : B) :
    lunit (X ⊗ Y) ≫ (lunitInv X ⊗ₘ 𝟙 Y) ≅ assocInv (unitObj B) X Y :=
  whiskerRightIso (λ_ _).symm _ ≪≫
    whiskerRightIso
      (whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (unitObj B, X, Y)).symm _) _ ≪≫
    whiskerRightIso (α_ _ _ _) _ ≪≫
    whiskerRightIso (whiskerLeftIso (assocInv (unitObj B) X Y) (leftTwoUnitor X Y).symm) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (tensorRightComp (lunit X) (lunitInv X) Y) ≪≫
    whiskerLeftIso _ ((tensorFun B).map₂Iso
      (Iso.prod (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).symm (Iso.refl (𝟙 Y)))) ≪≫
    whiskerLeftIso _ ((tensorFun B).mapId (unitObj B ⊗ X, Y)) ≪≫
    ρ_ _

/-- `(l_X ⊗ Y) ⊙ l•_{X⊗Y} ≅ a_{I,X,Y}` (the region `≃` at (-4.1, 2.2) of Figure 3): the 2-unitor
`λ_{X,Y}` followed by the cancellation of `l_{X⊗Y} ⊙ l•_{X⊗Y}` by the unit of `l` at `X ⊗ Y`. -/
def lunitTensorLunitInv (X Y : B) :
    (lunit X ⊗ₘ 𝟙 Y) ≫ lunitInv (X ⊗ Y) ≅ assoc (unitObj B) X Y :=
  whiskerRightIso (leftTwoUnitor X Y) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (X ⊗ Y)).symm ≪≫ ρ_ _

/-- `r_{X⊗Y} ⊙ (X ⊗ r•_Y) ≅ a_{X,Y,I}` (the region `≃` at (4.3, -1.8) of Figure 4): the 2-unitor
`ρ_{X,Y}`, the tensorator merging `(X ⊗ r_Y) ⊙ (X ⊗ r•_Y)` into `X ⊗ (r_Y ⊙ r•_Y)`, the unit of `r` at `Y`
and the unit constraint `U_X ⊗ U_{Y⊗I} ≅ U`. -/
def runitAssoc (X Y : B) :
    runit (X ⊗ Y) ≫ (𝟙 X ⊗ₘ runitInv Y) ≅ assoc X Y (unitObj B) :=
  whiskerRightIso (rightTwoUnitor X Y) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (tensorLeftComp X (runit Y) (runitInv Y)) ≪≫
    whiskerLeftIso _ ((tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 X)) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y).symm)) ≪≫
    whiskerLeftIso _ ((tensorFun B).mapId (X, Y ⊗ unitObj B)) ≪≫
    ρ_ _

/-- `(X ⊗ r_Y) ⊙ r•_{X⊗Y} ≅ a•_{X,Y,I}` (the region `≃` at (-4.2, -1.9) of Figure 3): insert
`a•_{X,Y,I} ⊙ a_{X,Y,I} ≅ U` by the counit of `a`, rewrite `a_{X,Y,I} ⊙ (X ⊗ r_Y)` as `r_{X⊗Y}` by `ρ_{X,Y}⁻¹`,
and cancel `r_{X⊗Y} ⊙ r•_{X⊗Y}` by the unit of `r` at `X ⊗ Y`. -/
def tensorRunitRunitInv (X Y : B) :
    (𝟙 X ⊗ₘ runit Y) ≫ runitInv (X ⊗ Y) ≅ assocInv X Y (unitObj B) :=
  whiskerRightIso (λ_ _).symm _ ≪≫
    whiskerRightIso
      (whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X, Y, unitObj B)).symm _) _ ≪≫
    whiskerRightIso (α_ _ _ _) _ ≪≫
    whiskerRightIso (whiskerLeftIso (assocInv X Y (unitObj B)) (rightTwoUnitor X Y).symm) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (X ⊗ Y)).symm ≪≫
    ρ_ _

/-- `(r•_X ⊗ Y) ⊙ a_{X,I,Y} ≅ X ⊗ l•_Y` (the region `≃` at (-13.4, 0) of Figure 3): insert
`U_{X⊗Y} ≅ U_X ⊗ U_Y ≅ X ⊗ (l_Y ⊙ l•_Y) ≅ (X ⊗ l_Y) ⊙ (X ⊗ l•_Y)` (unit constraint, unit of `l` at `Y`,
tensorator), rewrite `a_{X,I,Y} ⊙ (X ⊗ l_Y)` as `r_X ⊗ Y` by the 2-unitor `μ_{X,Y}⁻¹`, merge
`(r•_X ⊗ Y) ⊙ (r_X ⊗ Y)` into `(r•_X ⊙ r_X) ⊗ Y` by the tensorator, cancel by the counit of `r` at `X`, and
remove `U_X ⊗ U_Y ≅ U` by the unit constraint. -/
def runitInvAssoc (X Y : B) :
    (runitInv X ⊗ₘ 𝟙 Y) ≫ assoc X (unitObj B) Y ≅ 𝟙 X ⊗ₘ lunitInv Y :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso _ ((tensorFun B).mapId (X, unitObj B ⊗ Y)).symm ≪≫
    whiskerLeftIso _ ((tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 X)) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y))) ≪≫
    whiskerLeftIso _ (tensorLeftComp X (lunit Y) (lunitInv Y)).symm ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _) _ ≪≫
    whiskerRightIso (whiskerLeftIso _ (middleTwoUnitor X Y).symm) _ ≪≫
    whiskerRightIso (tensorRightComp (runitInv X) (runit X) Y) _ ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso
      (Iso.prod (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X) (Iso.refl (𝟙 Y)))) _ ≪≫
    whiskerRightIso ((tensorFun B).mapId (X, Y)) _ ≪≫
    λ_ _

/-- The pentagonator `π_{X,Y,Z,W}` in the form
`a•_{X⊗Y,Z,W} ⊙ (a_{X,Y,Z} ⊗ W) ⊙ a_{X,Y⊗Z,W} ≅ a_{X,Y,Z⊗W} ⊙ (X ⊗ a•_{Y,Z,W})` (the region `≃` at (8.6, 0)
of Figure 4): insert `(X ⊗ a_{Y,Z,W}) ⊙ (X ⊗ a•_{Y,Z,W}) ≅ X ⊗ U ≅ U` (unit of `a` at `(Y, Z, W)`,
tensorator, unit constraint) at the end, apply `π_{X,Y,Z,W}` to `pentSrc`, and cancel
`a•_{X⊗Y,Z,W} ⊙ a_{X⊗Y,Z,W}` by the counit of `a`. -/
def pentagonInvLeft (X Y Z W : B) :
    assocInv (X ⊗ Y) Z W ≫ (assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≅
      assoc X Y (Z ⊗ W) ≫ (𝟙 X ⊗ₘ assocInv Y Z W) :=
  whiskerLeftIso (assocInv (X ⊗ Y) Z W)
    ((ρ_ _).symm ≪≫
      whiskerLeftIso _ ((tensorFun B).mapId (X, (Y ⊗ Z) ⊗ W)).symm ≪≫
      whiskerLeftIso _ ((tensorFun B).map₂Iso
        (Iso.prod (Iso.refl (𝟙 X)) (Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (Y, Z, W)))) ≪≫
      whiskerLeftIso _ (tensorLeftComp X (assoc Y Z W) (assocInv Y Z W)).symm ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _) _ ≪≫
      whiskerRightIso (pentagonator X Y Z W) _ ≪≫
      α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X ⊗ Y, Z, W)) _ ≪≫
    λ_ _

/-- The pentagonator `π_{X,Y,Z,W}` in the form
`a_{X,Y⊗Z,W} ⊙ (X ⊗ a_{Y,Z,W}) ⊙ a•_{X,Y,Z⊗W} ≅ (a•_{X,Y,Z} ⊗ W) ⊙ a_{X⊗Y,Z,W}` (the region `≃` at (-8.5, 0)
of Figure 3): insert `U ≅ U_{X⊗(Y⊗Z)} ⊗ U_W ≅ (a•_{X,Y,Z} ⊙ a_{X,Y,Z}) ⊗ W ≅ (a•_{X,Y,Z} ⊗ W) ⊙ (a_{X,Y,Z} ⊗ W)`
(unit constraint, counit of `a` at `(X, Y, Z)`, tensorator) at the front, apply `π_{X,Y,Z,W}` to
`pentSrc`, and cancel `a_{X,Y,Z⊗W} ⊙ a•_{X,Y,Z⊗W}` by the unit of `a`. -/
def pentagonInvRight (X Y Z W : B) :
    assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≅
      (assocInv X Y Z ⊗ₘ 𝟙 W) ≫ assoc (X ⊗ Y) Z W :=
  (λ_ _).symm ≪≫
    whiskerRightIso ((tensorFun B).mapId (X ⊗ (Y ⊗ Z), W)).symm _ ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso
      (Iso.prod (Pseudofunctor.AdjEquiv.counitApp (assocEquiv B) (X, Y, Z)).symm (Iso.refl (𝟙 W)))) _ ≪≫
    whiskerRightIso (tensorRightComp (assocInv X Y Z) (assoc X Y Z) W).symm _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv X Y Z ⊗ₘ 𝟙 W)
      (whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (pentagonator X Y Z W) _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso _ (Pseudofunctor.AdjEquiv.unitApp (assocEquiv B) (X, Y, Z ⊗ W)).symm ≪≫
        ρ_ _)

end Swallowtail

namespace DualPair

open Swallowtail

variable {L R : B} (p : DualPair L R)

/-! ### Cells of the dual pair used by the Swallowtail composites -/

/-- `c ≅ l•_I ⊙ (I ⊗ c) ⊙ l_{RL}` (the region `≃ l` at (2.5, 1.5) of Figure 4): the counit of `l` at `I`
and the naturality of `l` at `c`. -/
def coevUnitL : p.coev ≅ lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ p.coev) ≫ lunit (R ⊗ L) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat p.coev).symm

/-- `c ≅ r•_I ⊙ (c ⊗ I) ⊙ r_{RL}` (the region `≃ r•` at (2.5, -1.5) of Figure 4): the counit of `r` at
`I` and the naturality of `r` at `c`. -/
def coevUnitR : p.coev ≅ runitInv (unitObj B) ≫ (p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (R ⊗ L) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (runitNat p.coev).symm

/-- `e ≅ l•_{LR} ⊙ (I ⊗ e) ⊙ l_I` (the region labelled `≃ l•` at (-2.2, 1.5) of Figure 3): the counit of
`l` at `L ⊗ R` and the naturality of `l` at `e`. -/
def evUnitL : p.ev ≅ lunitInv (L ⊗ R) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (L ⊗ R)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat p.ev).symm

/-- `e ≅ r•_{LR} ⊙ (e ⊗ I) ⊙ r_I` (the region labelled `≃ r•` at (-2.2, -1.4) of Figure 3): the counit
of `r` at `L ⊗ R` and the naturality of `r` at `e`. -/
def evUnitR : p.ev ≅ runitInv (L ⊗ R) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (L ⊗ R)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (runitNat p.ev).symm

/-- The interchanger `(I ⊗ c) ⊙ (c ⊗ U_{RL}) ≅ c ⊗ c ≅ (c ⊗ I) ⊙ (U_{RL} ⊗ c)` (the region `≃ ⊗` at
(4, 0.4) of Figure 4): the inverse tensorator, `⊗` applied to `(l°_c, r°_c)`, then to
`(r°_c⁻¹, l°_c⁻¹)`, and the tensorator. -/
def coevInterchange :
    (𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ≅
      (p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev) :=
  ((tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ p.coev) (p.coev ×ₘ 𝟙 (R ⊗ L))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ p.coev) (ρ_ p.coev)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ p.coev).symm (λ_ p.coev).symm) ≪≫
    (tensorFun B).mapComp (p.coev ×ₘ 𝟙 (unitObj B)) (𝟙 (R ⊗ L) ×ₘ p.coev)

/-- The interchanger `(e ⊗ U_{LR}) ⊙ (I ⊗ e) ≅ e ⊗ e ≅ (U_{LR} ⊗ e) ⊙ (e ⊗ I)` (the region `≃ ⊗` at
(-3.9, 0.3) of Figure 3). -/
def evInterchange :
    (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≅
      (𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B)) :=
  ((tensorFun B).mapComp (p.ev ×ₘ 𝟙 (L ⊗ R)) (𝟙 (unitObj B) ×ₘ p.ev)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ p.ev) (λ_ p.ev)) ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ p.ev).symm (ρ_ p.ev).symm) ≪≫
    (tensorFun B).mapComp (𝟙 (L ⊗ R) ×ₘ p.ev) (p.ev ×ₘ 𝟙 (unitObj B))

/-- `a•_{I,R,L} ⊙ ((c ⊗ R) ⊗ L) ≅ (c ⊗ U_{RL}) ⊙ a•_{RL,R,L}` (the region `≃ a•` at (6, 1.5) of Figure 4):
the inverse of the naturality of `a•` at `(c, U_R, U_L)`, then the unit constraint
`c ⊗ (U_R ⊗ U_L) ≅ c ⊗ U_{RL}` (`tensorIdRight`), which the figure's label `c(RL)` suppresses. -/
def coevAssocInvStep :
    assocInv (unitObj B) R L ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≅
      (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ≫ assocInv (R ⊗ L) R L :=
  (assocInvNat p.coev (𝟙 R) (𝟙 L)).symm ≪≫ whiskerRightIso (tensorIdRight p.coev R L) _

/-- `(U_{RL} ⊗ c) ⊙ a_{R,L,RL} ≅ a_{R,L,I} ⊙ (R ⊗ (L ⊗ c))` (the region `≃ a` at (6, -1) of Figure 4): the
unit constraint `U_{RL} ⊗ c ≅ (U_R ⊗ U_L) ⊗ c` (`tensorIdLeft`, suppressed by the label `(RL)c`), then
the naturality of `a` at `(U_R, U_L, c)`. -/
def coevAssocStep :
    (𝟙 (R ⊗ L) ⊗ₘ p.coev) ≫ assoc R L (R ⊗ L) ≅
      assoc R L (unitObj B) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) :=
  whiskerRightIso (tensorIdLeft R L p.coev).symm _ ≪≫ assocNat (𝟙 R) (𝟙 L) p.coev

/-- `((e ⊗ L) ⊗ R) ⊙ a_{I,L,R} ≅ a_{LR,L,R} ⊙ (e ⊗ U_{LR})` (the region `≃ a` at (-6, 1.5) of Figure 3):
the naturality of `a` at `(e, U_L, U_R)`, then the unit constraint `e ⊗ (U_L ⊗ U_R) ≅ e ⊗ U_{LR}`. -/
def evAssocStep :
    ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ assoc (unitObj B) L R ≅
      assoc (L ⊗ R) L R ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ R)) :=
  assocNat p.ev (𝟙 L) (𝟙 R) ≪≫ whiskerLeftIso _ (tensorIdRight p.ev L R)

/-- `a•_{L,R,LR} ⊙ (U_{LR} ⊗ e) ≅ (L ⊗ (R ⊗ e)) ⊙ a•_{L,R,I}` (the region `≃ a•` at (-6, -1) of Figure 3):
the unit constraint `U_{LR} ⊗ e ≅ (U_L ⊗ U_R) ⊗ e`, then the inverse of the naturality of `a•` at
`(U_L, U_R, e)`. -/
def evAssocInvStep :
    assocInv L R (L ⊗ R) ≫ (𝟙 (L ⊗ R) ⊗ₘ p.ev) ≅
      (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ assocInv L R (unitObj B) :=
  whiskerLeftIso _ (tensorIdLeft L R p.ev).symm ≪≫ (assocInvNat (𝟙 L) (𝟙 R) p.ev).symm

/-- `β ⊗ U_L` as a 2-cell from `U_{RL}` to the five whiskered factors of `β`'s target (the region
`≃ βL` at (10.1, 2.5) of Figure 4): the unit constraint `U_{RL} ≅ U_R ⊗ U_L`, `β ⊗ 𝟙`, and four
inverse tensorators `tensorRightComp` splitting `(s₁ ⊙ ⋯ ⊙ s₅) ⊗ U_L` into `(s₁ ⊗ U_L) ⊙ ⋯ ⊙ (s₅ ⊗ U_L)`. -/
def cuspRTensorL :
    𝟙 (R ⊗ L) ≅
      (lunitInv R ⊗ₘ 𝟙 L) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L) :=
  ((tensorFun B).mapId (R, L)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod p.cuspR (Iso.refl (𝟙 L))) ≪≫
    (tensorRightComp _ _ L).symm ≪≫
    whiskerLeftIso _ ((tensorRightComp _ _ L).symm ≪≫
      whiskerLeftIso _ ((tensorRightComp _ _ L).symm ≪≫
        whiskerLeftIso _ (tensorRightComp _ _ L).symm))

/-- `U_R ⊗ α` as a 2-cell from `U_{RL}` to the five whiskered factors of `α`'s target (the region
`≃ Rα` at (10.1, -2.2) of Figure 4): the unit constraint, `𝟙 ⊗ α`, and four inverse tensorators
`tensorLeftComp`. -/
def tensorRCuspL :
    𝟙 (R ⊗ L) ≅
      (𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L) :=
  ((tensorFun B).mapId (R, L)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) p.cuspL) ≪≫
    (tensorLeftComp R _ _).symm ≪≫
    whiskerLeftIso _ ((tensorLeftComp R _ _).symm ≪≫
      whiskerLeftIso _ ((tensorLeftComp R _ _).symm ≪≫
        whiskerLeftIso _ (tensorLeftComp R _ _).symm))

/-- `α ⊗ U_R` as a 2-cell from `U_{LR}` to the five whiskered factors of `α`'s target (the region
`≃ αR` at (-10.1, 2.5) of Figure 3). -/
def cuspLTensorR :
    𝟙 (L ⊗ R) ≅
      (runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
        ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R) :=
  ((tensorFun B).mapId (L, R)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod p.cuspL (Iso.refl (𝟙 R))) ≪≫
    (tensorRightComp _ _ R).symm ≪≫
    whiskerLeftIso _ ((tensorRightComp _ _ R).symm ≪≫
      whiskerLeftIso _ ((tensorRightComp _ _ R).symm ≪≫
        whiskerLeftIso _ (tensorRightComp _ _ R).symm))

/-- `U_L ⊗ β` as a 2-cell from `U_{LR}` to the five whiskered factors of `β`'s target (the region
`≃ Lβ` at (-10.1, -2.2) of Figure 3). -/
def tensorLCuspR :
    𝟙 (L ⊗ R) ≅
      (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R) :=
  ((tensorFun B).mapId (L, R)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 L)) p.cuspR) ≪≫
    (tensorLeftComp L _ _).symm ≪≫
    whiskerLeftIso _ ((tensorLeftComp L _ _).symm ≪≫
      whiskerLeftIso _ ((tensorLeftComp L _ _).symm ≪≫
        whiskerLeftIso _ (tensorLeftComp L _ _).symm))

/-! ### The Swallowtail composites -/

/-- The **Swallowtail composite (C)** of the dual pair `p = (L, R, e, c, α, β)` (Pstrągowski, Figure
`fig:axiom_2_coherent_dual_pair`, lines 766-830; PDF Figure 4), a 2-cell `c ⇒ c`: the pasting of the
twelve regions listed in the module docstring, from the top boundary `c ⊙ U_{RL}` to the bottom
boundary `c ⊙ U_{RL}`. In order: `c ◁ (β ⊗ L)`; `c ≅ l•_I ⊙ (I ⊗ c) ⊙ l_{RL}`; `l_{RL} ⊙ (l•_R ⊗ L) ≅ a•`
(`λ`); the naturality of `a•` at `(c, U_R, U_L)`; `μ_{R,L}`; the naturality of `a` at `(U_R, e, U_L)`; the
pentagonator; `l•_I ≅ r•_I` and the interchanger; the naturality of `a` at `(U_R, U_L, c)`;
`r_{RL} ⊙ (R ⊗ r•_L) ≅ a` (`ρ`); `r•_I ⊙ (c ⊗ I) ⊙ r_{RL} ≅ c`; `c ◁ (R ⊗ α)⁻¹`. Between the steps `⊗≫`
inserts the associators of `B`. In a Gray monoid (lines 852-870) all but `β ⊗ L`, the interchanger and
`R ⊗ α` are identities. -/
def swallowtailCoev : p.coev ⟶ p.coev :=
  (ρ_ p.coev).inv ≫ p.coev ◁ p.cuspRTensorL.hom ⊗≫
    p.coevUnitL.hom ▷
      ((lunitInv R ⊗ₘ 𝟙 L) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L)) ⊗≫
    lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ p.coev) ◁
      ((lunitAssocInv R L).hom ▷
        (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫
          (runit R ⊗ₘ 𝟙 L))) ⊗≫
    lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ p.coev) ◁
      (p.coevAssocInvStep.hom ▷
        ((assoc R L R ⊗ₘ 𝟙 L) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L))) ⊗≫
    lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ p.coev) ◁ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ◁
      assocInv (R ⊗ L) R L ◁ (assoc R L R ⊗ₘ 𝟙 L) ◁ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ◁
        (middleTwoUnitor R L).hom ⊗≫
    lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ p.coev) ◁ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ◁
      assocInv (R ⊗ L) R L ◁ (assoc R L R ⊗ₘ 𝟙 L) ◁
        ((assocNat (𝟙 R) p.ev (𝟙 L)).hom ▷ (𝟙 R ⊗ₘ lunit L)) ⊗≫
    lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ p.coev) ◁ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ◁
      ((pentagonInvLeft R L R L).hom ▷ ((𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ⊗≫
    lunitInvIsoRunitInv.hom ▷
      ((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ≫ assoc R L (R ⊗ L) ≫
        (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ⊗≫
    runitInv (unitObj B) ◁
      (p.coevInterchange.hom ▷
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L))) ⊗≫
    runitInv (unitObj B) ◁ (p.coev ⊗ₘ 𝟙 (unitObj B)) ◁
      (p.coevAssocStep.hom ▷
        ((𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))) ⊗≫
    runitInv (unitObj B) ◁ (p.coev ⊗ₘ 𝟙 (unitObj B)) ◁
      ((runitAssoc R L).inv ▷
        ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L))) ⊗≫
    p.coevUnitR.inv ▷
      ((𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ⊗≫
    p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom

/-- The **Swallowtail composite (E)** of the dual pair `p = (L, R, e, c, α, β)` (Pstrągowski, Figure
`fig:axiom_1_coherent_dual_pair`, lines 700-765; PDF Figure 3), a 2-cell `e ⇒ e`: the mirror pasting,
from the top boundary `U_{LR} ⊙ e` to the bottom boundary `U_{LR} ⊙ e`. In order: `(α ⊗ R) ▷ e`;
`e ≅ l•_{LR} ⊙ (I ⊗ e) ⊙ l_I`; `(l_L ⊗ R) ⊙ l•_{LR} ≅ a` (`λ`); the naturality of `a` at `(e, U_L, U_R)`;
the pentagonator; the naturality of `a` at `(U_L, c, U_R)`; `(r•_L ⊗ R) ⊙ a ≅ L ⊗ l•_R` (`μ`); the
interchanger and `υ_I : l_I ≅ r_I`; the naturality of `a•` at `(U_L, U_R, e)`;
`(L ⊗ r_R) ⊙ r•_{LR} ≅ a•` (`ρ`); `r•_{LR} ⊙ (e ⊗ I) ⊙ r_I ≅ e`; `(L ⊗ β)⁻¹ ▷ e`. In a Gray monoid
(lines 852-870) this is `(U_L ⊗ β) ▷ e ; interchanger ; (α ⊗ U_R)⁻¹ ▷ e`. -/
def swallowtailEv : p.ev ⟶ p.ev :=
  (λ_ p.ev).inv ≫ p.cuspLTensorR.hom ▷ p.ev ⊗≫
    (runitInv L ⊗ₘ 𝟙 R) ◁ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ◁ (assocInv L R L ⊗ₘ 𝟙 R) ◁
      ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ◁ (lunit L ⊗ₘ 𝟙 R) ◁ p.evUnitL.hom ⊗≫
    (runitInv L ⊗ₘ 𝟙 R) ◁ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ◁ (assocInv L R L ⊗ₘ 𝟙 R) ◁
      ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ◁
        ((lunitTensorLunitInv L R).hom ▷ ((𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))) ⊗≫
    (runitInv L ⊗ₘ 𝟙 R) ◁ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ◁ (assocInv L R L ⊗ₘ 𝟙 R) ◁
      (p.evAssocStep.hom ▷ ((𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))) ⊗≫
    (runitInv L ⊗ₘ 𝟙 R) ◁ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ◁
      ((pentagonInvRight L R L R).inv ▷
        ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))) ⊗≫
    (runitInv L ⊗ₘ 𝟙 R) ◁
      ((assocNat (𝟙 L) p.coev (𝟙 R)).hom ▷
        ((𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫
          (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))) ⊗≫
    (runitInvAssoc L R).hom ▷
      ((𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)) ⊗≫
    (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
      assocInv L R (L ⊗ R) ◁ (p.evInterchange.hom ▷ lunit (unitObj B)) ⊗≫
    (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
      assocInv L R (L ⊗ R) ◁ (𝟙 (L ⊗ R) ⊗ₘ p.ev) ◁ (p.ev ⊗ₘ 𝟙 (unitObj B)) ◁
        unitorsAgreeIso.hom ⊗≫
    (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
      (p.evAssocInvStep.hom ▷ ((p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
    (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
      (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ◁
        ((tensorRunitRunitInv L R).inv ▷ ((p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫
    (𝟙 L ⊗ₘ lunitInv R) ◁ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁ (𝟙 L ⊗ₘ assoc R L R) ◁
      (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ◁ (𝟙 L ⊗ₘ runit R) ◁ p.evUnitR.inv ⊗≫
    p.tensorLCuspR.inv ▷ p.ev ≫ (λ_ p.ev).hom

/-- A dual pair is **coherent** (Pstrągowski, Definition `defin_coherent_dual_pair`, lines 698-699;
DAG node `pstragowski_defn_coherent_dual_pair`) when its two Swallowtail composites are identities. -/
structure IsCoherent : Prop where
  /-- Swallowtail equation (C) (Figure 4): the composite around the coevaluation is `𝟙 c`. -/
  swallowtail_coev : p.swallowtailCoev = 𝟙 p.coev
  /-- Swallowtail equation (E) (Figure 3): the composite around the evaluation is `𝟙 e`. -/
  swallowtail_ev : p.swallowtailEv = 𝟙 p.ev

end DualPair

/-- A **coherent dual pair** `⟨L, R⟩_d` (Pstrągowski, Definition `defin_coherent_dual_pair`; DAG node
`pstragowski_defn_coherent_dual_pair`): a dual pair `(L, R, e, c, α, β)` satisfying the two Swallowtail
equations. Both equations are propositions, so no datum is added to the dual pair. -/
structure CoherentDualPair (L R : B) extends DualPair L R where
  /-- The two Swallowtail equations. -/
  isCoherent : toDualPair.IsCoherent

end Cattrace.MonoidalBicategory
