import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror

/-!
# The rearrangement isomorphism `γ` of the shadow (upper side)

DAG node `def_shadow_rearrangement_either_side_upper` (G1's split by side of
`def_shadow_rearrangement_either_side`). Campbell–Ponto, proof of Proposition 6.11, Figure
`fig:shadow_isomorphism` (`literature/iterated_traces-src/II-shadow_isomorphism.tex`; PDF Figure 6.13,
p. 21), the unlabeled arrow `γ : Z3 ↔ Y3`, read for the **upper side** (the data of Theorem 6.18's second
shadow `⟨⟨M⟩⟩`, `Cattrace.ShadowDatum .upper`, braiding before `M`) through the mirror dictionary of
`def_shadow_functor_either_side`: all tensor orders reversed, `assoc X Y Z ↔ assocInv Z Y X`,
`lunit ↔ runit`, `braid X Y ↔ braid Y X`, `hexR ↔ hexS`, Stay's `λ ↔ ρ`, `cyclicShift ↔ cyclicShiftMirror`,
`lem_tensor_interchange_unit_strand_assoc ↔ lem_tensor_unit_interchange_assoc` (`tensorRightComp ↔
tensorLeftComp`).

The module is the cell-by-cell mirror of G3's lower module `Cattrace.Bicategory.Monoidal.ShadowRearrangement`
(read it alongside: every cell `kN°`, `sN°` below mirrors its `kN`, `sN`, and the docstrings say so), built on
the **mirror functor** `Sh°_A(M) = C' ⊙ ((U_{A'} ⊗ M) ⊙ (b_{A',A} ⊙ E'))` of `Cattrace.Paper.ShadowUpperTransport`
(the exact mirror of the lower functor), and then conjugated by the transport `β : Sh° ≅ Sh`
(`shadowTransportIso`) to the upper shadow functor `Sh_A(M) = C' ⊙ (b_{A',A} ⊙ ((M ⊗ U_{A'}) ⊙ E'))`:

`γ^{up}_{M,N} := β_{M ⊙ (T_S ⊙ N)}⁻¹ ; γ°_{M,N} ; β_{N ⊙ (T_R ⊙ M)}` (`ShadowDatum.gammaUpper`).

Setting: `B` a symmetric monoidal bicategory; upper data `dR : ShadowDatum .upper R`, `dS : ShadowDatum .upper S`:
duals `R' = dR.dual`, `S' = dS.dual`, coevaluations `C'_R = dR.coev : I → R' ⊗ R`, `C'_S`, evaluations
`E'_R = dR.ev : R ⊗ R' → I`, `E'_S`, triangle 1-cells `T_R = dR.T = R•_R ⊙ (U_R ⊗ C'_R) ⊙
a•_{R,R',R} ⊙ (E'_R ⊗ U_R) ⊙ L_R`,
`T_S`; `M : R → S`, `N : S → R`; `1 := U_{R'}`, `1' := U_{S'}`, `I := unitObj B`. Composition diagrammatic.

## The mirrored necklace (N°)

`Φ^{mir}_{R,S}(M, N) := R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ (1' ⊗ N)) ⊙ P^{mir}_{R,S} ⊙ (E'_S ⊗ E'_R) ⊙ R_I`
(`ShadowDatum.necklaceMirror`), `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'` of
`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror` (it carries the first factor `R'` to the last place).

## The opening `κ°` (K°): the twenty mirrored cells

Source `Sh°_R(M ⊙ (T_S ⊙ N)) = C'_R ⊙ (1 ⊗ (M ⊙ T_S ⊙ N)) ⊙ b_{R',R} ⊙ E'_R`.

* (k1°) `k1Mirror`: the tensorators splitting `1 ⊗ (M ⊙ T_S ⊙ N)` into `(1 ⊗ M) ⊙ (1 ⊗ R•_S) ⊙ (1 ⊗ (U_S ⊗ C'_S)) ⊙
  (1 ⊗ a•_{S,S',S}) ⊙ (1 ⊗ (E'_S ⊗ U_S)) ⊙ (1 ⊗ L_S) ⊙ (1 ⊗ N)` (six inverse `tensorLeftComp`, the node's `ψ⁻¹` of
  `lem_tensor_unit_interchange_assoc`); mirrors `k1`.
* (k2°) `k2Mirror`: `(1 ⊗ M) ⊙ (1 ⊗ R•_S) ≅ (1 ⊗ R•_R) ⊙ (1 ⊗ (M ⊗ U_I))`, the naturality of `R•`
at `M`; mirrors `k2`.
* (k3°) `k3Mirror`: the interchange of the blocks `M` and `C'_S` under `1 ⊗ −`; mirrors `k3`.
* (k4°) `runitInvTensor R' R`: `1 ⊗ R•_R ≅ R•_{R'⊗R} ⊙ a_{R',R,I}` (Stay's `ρ` for the adjoint inverse); mirrors
  `lunitInvTensor R R'`.
* (k5°) `k5Mirror`: `C'_R ⊙ R•_{R'⊗R} ≅ R•_I ⊙ (C'_R ⊗ U_I)`, the naturality of `R•` at `C'_R`; mirrors `k5`.
* (k6°) `k6Mirror`: `a_{R',R,I} ⊙ (1 ⊗ (U_R ⊗ C'_S)) ≅ (U_{R'⊗R} ⊗ C'_S) ⊙ a_{R',R,S'⊗S}`; mirrors `k6`.
* (k7°) `blockUnitMerge C'_R C'_S`: `(C'_R ⊗ U_I) ⊙ (U_{R'⊗R} ⊗ C'_S) ≅ C'_R ⊗ C'_S`; mirrors
`unitBlockMerge C'_S C'_R`.
* (k8°) `k8Mirror`: `a_{R',R,S'⊗S} ⊙ (1 ⊗ (M ⊗ U_{S'⊗S})) ≅ ((1 ⊗ M) ⊗ U_{S'⊗S}) ⊙ a_{R',S,S'⊗S}`; mirrors `k8`.
* (k9°) `k9Mirror`: `(1 ⊗ L_S) ⊙ (1 ⊗ N) ≅ (1 ⊗ (U_I ⊗ N)) ⊙ (1 ⊗ L_R)`; mirrors `k9`.
* (k10°) `k10Mirror`: the interchange of the blocks `E'_S` and `N` under `1 ⊗ −`; mirrors `k10`.
* (k11°) `k11Mirror`: `(1 ⊗ a•_{S,S',S}) ⊙ (1 ⊗ (U_{S⊗S'} ⊗ N)) ≅ (1 ⊗ (U_S ⊗ (U_{S'} ⊗ N))) ⊙ (1 ⊗
a•_{S,S',R})`; mirrors `k11`.
* (k12°) `k12Mirror`: `a_{R',S,S'⊗S} ⊙ (1 ⊗ (U_S ⊗ (U_{S'} ⊗ N))) ≅ (U_{R'⊗S} ⊗ (U_{S'} ⊗ N)) ⊙
a_{R',S,S'⊗R}`; mirrors `k12`.
* (k13°) `blockUnitMerge (1 ⊗ M) (1' ⊗ N)`; mirrors `unitBlockMerge (N ⊗ 1') (M ⊗ 1)`.
* (k14°) `k14Mirror`: the pseudonaturality 2-cell of `b` at `(U_{R'}, f)` for `f = a•_{S,S',R} ⊙
(E'_S ⊗ U_R) ⊙ L_R`,
  with the tensorators merging and splitting the three factors; mirrors `k14`.
* (k15°) `pentagonInvPairMirror S S' R R'`: the reversed pentagonator `π•_{S,S',R,R'}` with the units of `a`;
  mirrors `pentagonInvPair R' R S' S`.
* (k16°) `k16Mirror`: `a•_{S⊗S',R,R'} ⊙ ((E'_S ⊗ U_R) ⊗ 1) ≅ (E'_S ⊗ U_{R⊗R'}) ⊙ a•_{I,R,R'}`; mirrors `k16`.
* (k17°) `leftTwoUnitorAssocInv R R'`: `a•_{I,R,R'} ⊙ (L_R ⊗ 1) ≅ L_{R⊗R'}`, Stay's `λ_{R,R'}`; mirrors
  `(rightTwoUnitor R' R).symm`.
* (k18°) `k18Mirror`: `L_{R⊗R'} ⊙ E'_R ≅ (U_I ⊗ E'_R) ⊙ L_I`, the naturality of `L` at `E'_R`; mirrors `k18`.
* (k19°) `blockUnitMerge E'_S E'_R`; mirrors `unitBlockMerge E'_R E'_S`.
* (k20°) `unitorsAgreeIso`: `L_I ≅ R_I`, `υ_I`; mirrors `unitorsAgreeIso.symm`.

The fixed associator-level choices of the node's (k5°) are `k8Mirror`, `k12Mirror`, `k14Mirror`,
`pentagonInvPairMirror S S' R R'`, `k16Mirror`, `unitorsAgreeIso`, the mirrors of the lower k8,
k12, k14, k15, k16, k20.

## The swap `σ°` (S°) and `γ°`, `γ^{up}`

* (s1°) `s1Mirror`: `R•_I ⊙ (C'_R ⊗ C'_S) ≅ R•_I ⊙ (C'_S ⊗ C'_R) ⊙ b_{S'⊗S,R'⊗R}` (`braidUnitRunitInvIso⁻¹`,
  `b_{(C'_S,C'_R)}⁻¹`); mirrors `s1`.
* (s2°) `s2Mirror`: `b_{(1' ⊗ N, 1 ⊗ M)}⁻¹`; mirrors `s2`.
* (s3°) `cyclicShiftMirrorBraid R R' S S'`, `Θ^{mir}_{R,S}`; mirrors `cyclicShiftBraid R R' S S'`.
* (s4°) `s4Mirror`: `b_{(E'_R,E'_S)}⁻¹` and `b_{I,I} ⊙ R_I ≅ R_I` (`braidUnitRunitIso`); mirrors `s4`.

`γ°_{M,N} := κ°_{R,S}(M, N) ≪≫ σ°_{R,S}(M, N) ≪≫ (κ°_{S,R}(N, M)).symm` on `Sh°` (`gammaMirror`), and
`γ^{up}_{M,N} := β⁻¹ ≪≫ γ° ≪≫ β` (`gammaUpper`).

## Main definitions

* `Cattrace.MonoidalBicategory.runitInvTensor`, `pentagonInvPairMirror`, `leftTwoUnitorAssocInv` and
  `Cattrace.BraidedMonoidalBicategory.braidUnitRunitInvIso`, `braidUnitRunitIso`: the general mirror cells.
* `Cattrace.ShadowDatum.necklaceMirror`, `kappaMirror`, `sigmaMirror`, `gammaMirror`, `gammaUpper`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Stay's `ρ` for the adjoint inverse of the right unitor: `U_X ⊗ R•_Y ≅ R•_{X⊗Y} ⊙ a_{X,Y,I}`, from the
counit of `R` at `X ⊗ Y` and `Swallowtail.runitAssoc X Y : R_{X⊗Y} ⊙ (U_X ⊗ R•_Y) ≅ a_{X,Y,I}`. The mirror
of `lunitInvTensor Y X : L•_Y ⊗ U_X ≅ L•_{Y⊗X} ⊙ a•_{I,Y,X}`. -/
def runitInvTensor (X Y : B) :
    𝟙 X ⊗ₘ runitInv Y ≅ runitInv (X ⊗ Y) ≫ assoc X Y (unitObj B) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (X ⊗ Y)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (Swallowtail.runitAssoc X Y)

/-- The reversed pentagonator `π•_{X,Y,Z,W}` in the form `a•_{X,Y,Z} ⊗ U_W ≅ a_{X,Y⊗Z,W} ⊙ (U_X ⊗ a_{Y,Z,W}) ⊙
a•_{X,Y,Z⊗W} ⊙ a•_{X⊗Y,Z,W}`: insert `a_{X,Y⊗Z,W} ⊙ a•_{X,Y⊗Z,W}` by the unit of `a`, then
`(U_X ⊗ a_{Y,Z,W}) ⊙ (U_X ⊗ a•_{Y,Z,W}) ≅ U_X ⊗ U ≅ U` by the tensorator, the unit of `a` and the unit
constraint, and apply `pentRev X Y Z W`. The mirror of `pentagonInvPair W Z Y X`. -/
def pentagonInvPairMirror (X Y Z W : B) :
    assocInv X Y Z ⊗ₘ 𝟙 W ≅
      assoc X (Y ⊗ Z) W ≫ (𝟙 X ⊗ₘ assoc Y Z W) ≫ assocInv X Y (Z ⊗ W) ≫ assocInv (X ⊗ Y) Z W :=
  (λ_ _).symm ≪≫
    whiskerRightIso (assocUnit X (Y ⊗ Z) W) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso (assoc X (Y ⊗ Z) W)
      ((λ_ _).symm ≪≫
        whiskerRightIso ((tensorFun B).mapId (X, (Y ⊗ Z) ⊗ W)).symm _ ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso
          (Iso.prod (Iso.refl (𝟙 X)) (assocUnit Y Z W))) _ ≪≫
        whiskerRightIso (tensorLeftComp X (assoc Y Z W) (assocInv Y Z W)).symm _ ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ assoc Y Z W) (pentRev X Y Z W))

/-- Stay's `λ_{X,Y}` varied along `a_{I,X,Y}`: `a•_{I,X,Y} ⊙ (L_X ⊗ U_Y) ≅ L_{X⊗Y}`, from
`leftTwoUnitor X Y : L_X ⊗ U_Y ≅ a_{I,X,Y} ⊙ L_{X⊗Y}` and the counit of `a`. The mirror of
`(rightTwoUnitor Y X).symm : a_{Y,X,I} ⊙ (U_Y ⊗ R_X) ≅ R_{Y⊗X}`. -/
def leftTwoUnitorAssocInv (X Y : B) :
    assocInv (unitObj B) X Y ≫ (lunit X ⊗ₘ 𝟙 Y) ≅ lunit (X ⊗ Y) :=
  whiskerLeftIso _ (leftTwoUnitor X Y) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (assocCounit (unitObj B) X Y) _ ≪≫ λ_ _

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `R•_I ⊙ b_{I,I} ≅ R•_I`: `R•_I ◁ β_I` then `r°`; the mirror of `braidUnitLunitInvIso` (the 2-cell of
(s1°)). -/
def braidUnitRunitInvIso :
    runitInv (unitObj B) ≫ braid (unitObj B) (unitObj B) ≅ runitInv (unitObj B) :=
  whiskerLeftIso (runitInv (unitObj B)) braidUnitBetaIso ≪≫ ρ_ (runitInv (unitObj B))

/-- `b_{I,I} ⊙ R_I ≅ R_I`: `β_I ▷ R_I` then `l°`; the mirror of `braidUnitLunitIso` (the 2-cell of (s4°)). -/
def braidUnitRunitIso :
    braid (unitObj B) (unitObj B) ≫ runit (unitObj B) ≅ runit (unitObj B) :=
  whiskerRightIso braidUnitBetaIso (runit (unitObj B)) ≪≫ λ_ (runit (unitObj B))

end BraidedMonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- The mirrored necklace `Φ^{mir}_{R,S}(M, N) = R•_I ⊙ (C'_R ⊗ C'_S) ⊙ ((1 ⊗ M) ⊗ (1' ⊗ N)) ⊙ P^{mir}_{R,S} ⊙
(E'_S ⊗ E'_R) ⊙ R_I` (the node's (N°)): the mirror of `necklaceLower`, `P^{mir}_{R,S} =
cyclicShiftMirror R R' S S'`
carrying `R'` to the last place so that `E'_S` meets `(S, S')` and `E'_R` meets `(R, R')`. -/
abbrev necklaceMirror : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫
    cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)

/-! ### The cells of `κ°` -/

/-- (k1°): the tensorators splitting `1 ⊗ (M ⊙ T_S ⊙ N)` into the seven whiskered factors; mirrors `k1`. -/
def k1Mirror :
    𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)) ≅
      (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) :=
  ((tensorLeftComp dR.dual M (dS.T ≫ N)).symm ≪≫
    whiskerLeftIso (𝟙 dR.dual ⊗ₘ M)
      ((tensorLeftComp dR.dual dS.T N).symm ≪≫
        whiskerRightIso
          ((tensorLeftComp dR.dual (runitInv S)
              ((𝟙 S ⊗ₘ dS.coev) ≫ (assocInv S dS.dual S ≫ ((dS.ev ⊗ₘ 𝟙 S) ≫ lunit S)))).symm ≪≫
            whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv S)
              ((tensorLeftComp dR.dual (𝟙 S ⊗ₘ dS.coev)
                  (assocInv S dS.dual S ≫ ((dS.ev ⊗ₘ 𝟙 S) ≫ lunit S))).symm ≪≫
                whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev))
                  ((tensorLeftComp dR.dual (assocInv S dS.dual S) ((dS.ev ⊗ₘ 𝟙 S) ≫ lunit S)).symm ≪≫
                    whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
                      (tensorLeftComp dR.dual (dS.ev ⊗ₘ 𝟙 S) (lunit S)).symm)))
          (𝟙 dR.dual ⊗ₘ N))) ≪⊗≫
    Iso.refl _

/-- (k2°): `(1 ⊗ M) ⊙ (1 ⊗ R•_S) ≅ (1 ⊗ R•_R) ⊙ (1 ⊗ (M ⊗ U_I))`, the naturality of `R•` at `M` under
`1 ⊗ −`; mirrors `k2`. -/
def k2Mirror :
    (𝟙 dR.dual ⊗ₘ M) ≫ (𝟙 dR.dual ⊗ₘ runitInv S) ≅
      (𝟙 dR.dual ⊗ₘ runitInv R) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) :=
  tensorLeftComp dR.dual M (runitInv S) ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 dR.dual)) ((runitEquiv B).inv.naturality M)) ≪≫
    (tensorLeftComp dR.dual (runitInv R) (M ⊗ₘ 𝟙 (unitObj B))).symm

/-- (k3°): `(1 ⊗ (M ⊗ U_I)) ⊙ (1 ⊗ (U_S ⊗ C'_S)) ≅ (1 ⊗ (U_R ⊗ C'_S)) ⊙ (1 ⊗ (M ⊗ U_{S'⊗S}))`, the interchange of
the blocks `M` and `C'_S` under `1 ⊗ −`; mirrors `k3` (`(blockInterchange M C'_S).symm` mirrors
`blockInterchange C'_S M`). -/
def k3Mirror :
    (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (unitObj B))) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≅
      (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) :=
  tensorLeftComp dR.dual _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (blockInterchange M dS.coev).symm) ≪≫
    (tensorLeftComp dR.dual _ _).symm

/-- (k5°): `C'_R ⊙ R•_{R'⊗R} ≅ R•_I ⊙ (C'_R ⊗ U_I)`, the naturality of `R•` at `C'_R`; mirrors `k5`. -/
def k5Mirror : dR.coev ≫ runitInv (dR.dual ⊗ R) ≅ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ 𝟙 (unitObj B)) :=
  (runitEquiv B).inv.naturality dR.coev

/-- (k6°): `a_{R',R,I} ⊙ (U_{R'} ⊗ (U_R ⊗ C'_S)) ≅ (U_{R'⊗R} ⊗ C'_S) ⊙ a_{R',R,S'⊗S}`, the naturality of `a` at
`(U_{R'}, U_R, C'_S)` and the unit constraint `tensorIdLeft`; mirrors `k6`. -/
def k6Mirror :
    assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≅
      (𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ assoc dR.dual R (dS.dual ⊗ S) :=
  (assocNat (𝟙 dR.dual) (𝟙 R) dS.coev).symm ≪≫
    whiskerRightIso (tensorIdLeft dR.dual R dS.coev) _

/-- (k8°): `a_{R',R,S'⊗S} ⊙ (U_{R'} ⊗ (M ⊗ U_{S'⊗S})) ≅ ((U_{R'} ⊗ M) ⊗ U_{S'⊗S}) ⊙ a_{R',S,S'⊗S}`,
the naturality of
`a` at `(U_{R'}, M, U_{S'⊗S})`; mirrors `k8`. -/
def k8Mirror :
    assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≅
      ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) :=
  (assocNat (𝟙 dR.dual) M (𝟙 (dS.dual ⊗ S))).symm

/-- (k9°): `(1 ⊗ L_S) ⊙ (1 ⊗ N) ≅ (1 ⊗ (U_I ⊗ N)) ⊙ (1 ⊗ L_R)`, the naturality of `L` at `N` under `1 ⊗ −`;
mirrors `k9`. -/
def k9Mirror :
    (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≅
      (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) :=
  tensorLeftComp dR.dual _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (lunitNat N).symm) ≪≫
    (tensorLeftComp dR.dual _ _).symm

/-- (k10°): `(1 ⊗ (E'_S ⊗ U_S)) ⊙ (1 ⊗ (U_I ⊗ N)) ≅ (1 ⊗ (U_{S⊗S'} ⊗ N)) ⊙ (1 ⊗ (E'_S ⊗ U_R))`, the interchange
of the blocks `E'_S` and `N` under `1 ⊗ −`; mirrors `k10`. -/
def k10Mirror :
    (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (unitObj B) ⊗ₘ N)) ≅
      (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) :=
  tensorLeftComp dR.dual _ _ ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 dR.dual)) (blockInterchange dS.ev N).symm) ≪≫
    (tensorLeftComp dR.dual _ _).symm

/-- (k11°): `(1 ⊗ a•_{S,S',S}) ⊙ (1 ⊗ (U_{S⊗S'} ⊗ N)) ≅ (1 ⊗ (U_S ⊗ (U_{S'} ⊗ N))) ⊙ (1 ⊗ a•_{S,S',R})`: the unit
constraint `U_S ⊗ U_{S'} ≅ U_{S⊗S'}` and the naturality of `a•` at `(U_S, U_{S'}, N)`, under `1 ⊗ −`;
mirrors `k11`. -/
def k11Mirror :
    (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ N)) ≅
      (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) :=
  tensorLeftComp dR.dual _ _ ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod (Iso.refl (𝟙 dR.dual))
        (whiskerLeftIso _ (tensorIdLeft S dS.dual N).symm ≪≫ (assocInvNat (𝟙 S) (𝟙 dS.dual) N).symm)) ≪≫
    (tensorLeftComp dR.dual _ _).symm

/-- (k12°): `a_{R',S,S'⊗S} ⊙ (U_{R'} ⊗ (U_S ⊗ (U_{S'} ⊗ N))) ≅ (U_{R'⊗S} ⊗ (U_{S'} ⊗ N)) ⊙ a_{R',S,S'⊗R}`, the
naturality of `a` at `(U_{R'}, U_S, U_{S'} ⊗ N)` and the unit constraint `tensorIdLeft`; mirrors `k12`. -/
def k12Mirror :
    assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ≅
      (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ R) :=
  (assocNat (𝟙 dR.dual) (𝟙 S) (𝟙 dS.dual ⊗ₘ N)).symm ≪≫
    whiskerRightIso (tensorIdLeft dR.dual S (𝟙 dS.dual ⊗ₘ N)) _

/-- (k14°): `(1 ⊗ a•_{S,S',R}) ⊙ (1 ⊗ (E'_S ⊗ U_R)) ⊙ (1 ⊗ L_R) ⊙ b_{R',R} ≅ b_{R',S⊗(S'⊗R)} ⊙ (a•_{S,S',R} ⊗ 1) ⊙
((E'_S ⊗ U_R) ⊗ 1) ⊙ (L_R ⊗ 1)`: the pseudonaturality 2-cell of `b` at `(U_{R'}, f)` for
`f = a•_{S,S',R} ⊙ (E'_S ⊗ U_R) ⊙ L_R`, with the tensorators merging and splitting the three factors;
mirrors `k14`. -/
def k14Mirror :
    (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
        (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≅
      braid dR.dual (S ⊗ (dS.dual ⊗ R)) ≫ (assocInv S dS.dual R ⊗ₘ 𝟙 dR.dual) ≫
        ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorLeftComp₃ dR.dual (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R))
      (braid dR.dual R) ≪⊗≫
    braidNat (𝟙 dR.dual) (assocInv S dS.dual R ≫ (dS.ev ⊗ₘ 𝟙 R) ≫ lunit R) ≪⊗≫
    whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
      (tensorRightComp₃ (assocInv S dS.dual R) (dS.ev ⊗ₘ 𝟙 R) (lunit R) dR.dual).symm ≪⊗≫
    Iso.refl _

/-- (k16°): `a•_{S⊗S',R,R'} ⊙ ((E'_S ⊗ U_R) ⊗ U_{R'}) ≅ (E'_S ⊗ U_{R⊗R'}) ⊙ a•_{I,R,R'}`, the naturality of `a•` at
`(E'_S, U_R, U_{R'})` and the unit constraint `tensorIdRight`; mirrors `k16`. -/
def k16Mirror :
    assocInv (S ⊗ dS.dual) R dR.dual ≫ ((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≅
      (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ assocInv (unitObj B) R dR.dual :=
  (assocInvNat dS.ev (𝟙 R) (𝟙 dR.dual)).symm ≪≫
    whiskerRightIso (tensorIdRight dS.ev R dR.dual) _

/-- (k18°): `L_{R⊗R'} ⊙ E'_R ≅ (U_I ⊗ E'_R) ⊙ L_I`, the naturality of `L` at `E'_R`; mirrors `k18`. -/
def k18Mirror : lunit (R ⊗ dR.dual) ≫ dR.ev ≅ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ lunit (unitObj B) :=
  (lunitNat dR.ev).symm

/-- The opening `κ°_{R,S}(M, N) : Sh°_R(M ⊙ (T_S ⊙ N)) ≅ Φ^{mir}_{R,S}(M, N)` (the node's (K°)): the composite of
the twenty mirrored cells listed in the module docstring, each whiskered into its place, glued by `≪⊗≫`;
the mirror of `kappaLower` cell by cell. -/
def kappaMirror : (mirrorShadowFunctor dR).obj (M ≫ (dS.T ≫ N)) ≅ necklaceMirror dR dS M N :=
  eqToIso (mirrorShadowFunctor_obj dR (M ≫ (dS.T ≫ N))) ≪⊗≫
    -- k1°
    whiskerLeftIso dR.coev (whiskerRightIso (k1Mirror dR dS M N) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k2°
    whiskerLeftIso dR.coev (whiskerRightIso (k2Mirror dR M)
      ((𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k3°
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv R) (whiskerRightIso (k3Mirror dR dS M)
      ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k4°
    whiskerLeftIso dR.coev (whiskerRightIso (runitInvTensor dR.dual R)
      ((𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k5°
    whiskerRightIso (k5Mirror dR)
      (assoc dR.dual R (unitObj B) ≫ (𝟙 dR.dual ⊗ₘ (𝟙 R ⊗ₘ dS.coev)) ≫
        (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
        (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
        braid dR.dual R ≫ dR.ev) ≪⊗≫
    -- k6°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (k6Mirror dR dS)
        ((𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫
          braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k7°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (blockUnitMerge dR.coev dS.coev)
      (assoc dR.dual R (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ (M ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫
        (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
        (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev)) ≪⊗≫
    -- k8°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (k8Mirror dR dS M)
        ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) ≫
          (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k9°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S))
              (whiskerRightIso (k9Mirror dR N) (braid dR.dual R ≫ dR.ev))))))) ≪⊗≫
    -- k10°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
            (whiskerRightIso (k10Mirror dR dS N)
              ((𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) ≪⊗≫
    -- k11°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ S))
          (whiskerRightIso (k11Mirror dR dS N)
            ((𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫
              braid dR.dual R ≫ dR.ev))))) ≪⊗≫
    -- k12°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))
        (whiskerRightIso (k12Mirror dR dS N)
          ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫ (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫
            (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≪⊗≫
    -- k13°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerRightIso (blockUnitMerge (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N))
        (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual R) ≫
          (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) ≪⊗≫
    -- k14°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerRightIso (k14Mirror dR dS) dR.ev)))) ≪⊗≫
    -- k15°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerRightIso (pentagonInvPairMirror S dS.dual R dR.dual)
              (((dS.ev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ (lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev)))))) ≪⊗≫
    -- k16°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (k16Mirror dR dS)
                    ((lunit R ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))))))))) ≪⊗≫
    -- k17°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual))
                    (whiskerRightIso (leftTwoUnitorAssocInv R dR.dual) dR.ev))))))))) ≪⊗≫
    -- k18°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ 𝟙 (R ⊗ dR.dual)) (k18Mirror dR))))))))) ≪⊗≫
    -- k19°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerRightIso (blockUnitMerge dS.ev dR.ev) (lunit (unitObj B)))))))))) ≪⊗≫
    -- k20°
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dR.coev ⊗ₘ dS.coev)
      (whiskerLeftIso ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))
        (whiskerLeftIso (assoc dR.dual S (dS.dual ⊗ R))
          (whiskerLeftIso (braid dR.dual (S ⊗ (dS.dual ⊗ R)))
            (whiskerLeftIso (assoc S (dS.dual ⊗ R) dR.dual)
              (whiskerLeftIso (𝟙 S ⊗ₘ assoc dS.dual R dR.dual)
                (whiskerLeftIso (assocInv S dS.dual (R ⊗ dR.dual))
                  (whiskerLeftIso (dS.ev ⊗ₘ dR.ev) unitorsAgreeIso)))))))) ≪⊗≫
    Iso.refl _


/-! ### The cells of `σ°` -/

/-- (s1°): `R•_I ⊙ (C'_R ⊗ C'_S) ≅ R•_I ⊙ (C'_S ⊗ C'_R) ⊙ b_{S'⊗S,R'⊗R}`: insert `b_{I,I}` after `R•_I`
(`braidUnitRunitInvIso⁻¹`) and move it past `C'_R ⊗ C'_S` by `b_{(C'_S,C'_R)}⁻¹`; mirrors `s1`. -/
def s1Mirror :
    runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≅
      runitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ braid (dS.dual ⊗ S) (dR.dual ⊗ R) :=
  whiskerRightIso braidUnitRunitInvIso.symm (dR.coev ⊗ₘ dS.coev) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (unitObj B)) (braidNat dS.coev dR.coev).symm

/-- (s2°): `b_{S'⊗S,R'⊗R} ⊙ ((1 ⊗ M) ⊗ (1' ⊗ N)) ≅ ((1' ⊗ N) ⊗ (1 ⊗ M)) ⊙ b_{S'⊗R,R'⊗S}`, `b_{(1' ⊗ N, 1 ⊗ M)}⁻¹`;
mirrors `s2`. -/
def s2Mirror :
    braid (dS.dual ⊗ S) (dR.dual ⊗ R) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≅
      ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ≫ braid (dS.dual ⊗ R) (dR.dual ⊗ S) :=
  (braidNat (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).symm

/-- (s4°): `b_{R⊗R',S⊗S'} ⊙ (E'_S ⊗ E'_R) ⊙ R_I ≅ (E'_R ⊗ E'_S) ⊙ R_I`: `b_{(E'_R,E'_S)}⁻¹` and
`b_{I,I} ⊙ R_I ≅ R_I` (`braidUnitRunitIso`); mirrors `s4`. -/
def s4Mirror :
    braid (R ⊗ dR.dual) (S ⊗ dS.dual) ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B) ≅
      (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (braidNat dR.ev dS.ev).symm (runit (unitObj B)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (dR.ev ⊗ₘ dS.ev) braidUnitRunitIso

/-- The swap `σ°_{R,S}(M, N) : Φ^{mir}_{R,S}(M, N) ≅ Φ^{mir}_{S,R}(N, M)` (the node's (S°)): the cells `s1Mirror`,
`s2Mirror`, (s3°) `cyclicShiftMirrorBraid R R' S S'` (`Θ^{mir}_{R,S}`), `s4Mirror`, whiskered into
place and glued by
`≪⊗≫`; the mirror of `sigmaLower`. -/
def sigmaMirror : necklaceMirror dR dS M N ≅ necklaceMirror dS dR N M :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (s1Mirror dR dS)
      (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫
        (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerRightIso (s2Mirror dR dS M N)
        (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M))
        (whiskerRightIso (cyclicShiftMirrorBraid R dR.dual S dS.dual)
          ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (dS.coev ⊗ₘ dR.coev)
      (whiskerLeftIso ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M))
        (whiskerLeftIso (cyclicShiftMirror S dS.dual R dR.dual) (s4Mirror dR dS)))) ≪⊗≫
    Iso.refl _

/-- The mirror rearrangement `γ°_{M,N} : Sh°_R(M ⊙ (T_S ⊙ N)) ≅ Sh°_S(N ⊙ (T_R ⊙ M))` on the mirror functors
(the node's `γ°`): `κ°_{R,S}(M, N) ; σ°_{R,S}(M, N) ; κ°_{S,R}(N, M)⁻¹`, the mirror of `gammaLower`. -/
def gammaMirror :
    (mirrorShadowFunctor dR).obj (M ≫ (dS.T ≫ N)) ≅ (mirrorShadowFunctor dS).obj (N ≫ (dR.T ≫ M)) :=
  kappaMirror dR dS M N ≪≫ sigmaMirror dR dS M N ≪≫ (kappaMirror dS dR N M).symm

/-- `γ°` is the composite `κ° ; σ° ; κ°⁻¹`, by definition. -/
theorem gammaMirror_eq :
    gammaMirror dR dS M N =
      kappaMirror dR dS M N ≪≫ sigmaMirror dR dS M N ≪≫ (kappaMirror dS dR N M).symm :=
  rfl

/-- The upper rearrangement isomorphism `γ^{up}_{M,N} : Sh_R(M ⊙ (T_S ⊙ N)) ≅ Sh_S(N ⊙ (T_R ⊙ M))` (the node's
DEFINITION; the arrow `γ : Z3 ↔ Y3` of Figure 6.13 for the upper side): `β_{M ⊙ (T_S ⊙ N)}⁻¹ ; γ°_{M,N} ;
β_{N ⊙ (T_R ⊙ M)}`, the mirror rearrangement conjugated by the transport `β : Sh° ≅ Sh` of
`Cattrace.Paper.ShadowUpperTransport`. Invertible by construction. -/
def gammaUpper :
    (shadowFunctor dR).obj (M ≫ (dS.T ≫ N)) ≅ (shadowFunctor dS).obj (N ≫ (dR.T ≫ M)) :=
  (shadowTransportIso dR (M ≫ (dS.T ≫ N))).symm ≪≫ gammaMirror dR dS M N ≪≫
    shadowTransportIso dS (N ≫ (dR.T ≫ M))

/-- `γ^{up} = β⁻¹ ≪≫ γ° ≪≫ β`, by definition. -/
theorem gammaUpper_eq :
    gammaUpper dR dS M N =
      (shadowTransportIso dR (M ≫ (dS.T ≫ N))).symm ≪≫ gammaMirror dR dS M N ≪≫
        shadowTransportIso dS (N ≫ (dR.T ≫ M)) :=
  rfl

/-- `γ^{up}` is the conjugate of `γ°` by the components of the transport `β` (as isomorphisms of the hom-category
`B(I, I)`), the form `lem_shadow_transport_nat_iso` uses. -/
theorem gammaUpper_eq_transport :
    gammaUpper dR dS M N =
      ((shadowTransport dR).app (M ≫ (dS.T ≫ N))).symm ≪≫ gammaMirror dR dS M N ≪≫
        (shadowTransport dS).app (N ≫ (dR.T ≫ M)) :=
  rfl

/-- Edge check (the node's): for `R = S = A` and `M = N = U_A` the source and target of `γ^{up}` are
`Sh_A(U_A ⊙ (T_A ⊙ U_A))` on both sides, as the node writes them. -/
example {A : B} (dA : ShadowDatum .upper A) :
    (shadowFunctor dA).obj (𝟙 A ≫ (dA.T ≫ 𝟙 A)) ≅ (shadowFunctor dA).obj (𝟙 A ≫ (dA.T ≫ 𝟙 A)) :=
  gammaUpper dA dA (𝟙 A) (𝟙 A)


end ShadowDatum

end Cattrace
