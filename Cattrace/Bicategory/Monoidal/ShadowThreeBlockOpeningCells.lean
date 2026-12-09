import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace

/-!
# Cells of the partial openings `ω` of the three-block necklace (lower side)

DAG node `def_shadow_three_block_necklace_lower`, paragraph PARTIAL OPENINGS: the building blocks of
`ω^{top}_j : Ψ^{top}_j ⇒ Φ_3^{[j]}` and `ω^{bot}_j : Ψ^{bot}_j ⇒ Φ_3^{[j]}`, which
`Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening` glues. The node describes `ω` as the cells
(k1)-(k5) of `def_shadow_rearrangement_either_side_lower` applied to the pair inside one block of a two-block
necklace, the other block carried along as a passive tensor factor; this module states those cells once,
for a block `M ⊙ (T_Y ⊙ N)` with `M : X → Y`, `N : Y → Z` (the output 0-cell `Z` free, as the block of a
three-block circuit is not closed on its own) and a passive strand `X'`, so that both `ω^{top}` (block
`M ⊙ T_S ⊙ N : R → P`) and `ω^{bot}` (block `N ⊙ T_P ⊙ Q : S → R`) are instances.

* `innerOpen dX dY M N` ((w1)-(w3)): `C'_X ⊙ ((M ⊙ (T_Y ⊙ N)) ⊗ 1) ≅ L•_I ⊙ (C'_Y ⊗ C'_X) ⊙ ((N ⊗ 1_Y) ⊗ (M ⊗ 1_X))
  ⊙ a•_{Z⊗Y',Y,X'} ⊙ (f ⊗ 1)` with `f = blockClose dY Z = a_{Z,Y',Y} ⊙ (U_Z ⊗ E'_Y) ⊙ R_Z`: the cells (k1)-(k13) of
  the lower module (`k2`, `k3`, `lunitInvTensor`, `k5`, `k6`, `unitBlockMerge`, `k8` verbatim; `w1`, `w9`-`w12`
  restated with the output 0-cell `Z`), then `tensorRightComp₃` merging the three closing factors.
* `closeOpen dZ dY` ((w4) at the evaluations): `(U_{Z'} ⊗ f) ⊙ E'_Z ≅ a•_{Z',Z⊗Y',Y} ⊙ (a•_{Z',Z,Y'} ⊗ U_Y) ⊙
  a_{Z'⊗Z,Y',Y} ⊙ (E'_Z ⊗ E'_Y) ⊙ L_I`: the cells (k14b)-(k20) of the lower module (`pentagonInvPair`, `k16`,
  `rightTwoUnitor`, `k18`, `unitBlockMerge`, `unitorsAgreeIso`).
* `strandShiftSecond f`, `strandShiftFirst f` ((w4) at the braiding, (w5)): the pseudonaturality of the
  two-block cyclic shift `P` in the strand of its second, resp. first, block (`assocInvNat`, `braidNat`,
  `assocNat`, `blockInterchange`, the unit constraints).
* `compTensorLeftId`, `tensorIdCompLeft`, `compTensorRightId`, `tensorIdCompRight`: tensorator cells
  `(f ⊗ g) ⊙ (U ⊗ h) ≅ f ⊗ (g ⊙ h)` and the like, the node's "tensorators distributing the factors against the
  identity 1-cell of the other block".

Conventions as in `ShadowThreeBlockNecklace`; `≪⊗≫` inserts the associators and unitors of `B` for `⊙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `(f ⊗ g) ⊙ (U_{X'} ⊗ h) ≅ f ⊗ (g ⊙ h)`: the inverse tensorator and `r°_f`. -/
def compTensorLeftId {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (f ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ h) ≅ f ⊗ₘ (g ≫ h) :=
  ((tensorFun B).mapComp (f ×ₘ g) (𝟙 X' ×ₘ h)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f) (Iso.refl (g ≫ h)))

/-- `(U_X ⊗ g) ⊙ (f ⊗ h) ≅ f ⊗ (g ⊙ h)`: the inverse tensorator and `l°_f`. -/
def tensorIdCompLeft {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ h) ≅ f ⊗ₘ (g ≫ h) :=
  ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ h)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ f) (Iso.refl (g ≫ h)))

/-- `(g ⊗ f) ⊙ (h ⊗ U_{X'}) ≅ (g ⊙ h) ⊗ f`: the inverse tensorator and `r°_f`. -/
def compTensorRightId {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (g ⊗ₘ f) ≫ (h ⊗ₘ 𝟙 X') ≅ (g ≫ h) ⊗ₘ f :=
  ((tensorFun B).mapComp (g ×ₘ f) (h ×ₘ 𝟙 X')).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (g ≫ h)) (ρ_ f))

/-- `(g ⊗ U_X) ⊙ (h ⊗ f) ≅ (g ⊙ h) ⊗ f`: the inverse tensorator and `l°_f`. -/
def tensorIdCompRight {X X' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (g ⊗ₘ 𝟙 X) ≫ (h ⊗ₘ f) ≅ (g ≫ h) ⊗ₘ f :=
  ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (h ×ₘ f)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (g ≫ h)) (λ_ f))

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section InnerOpen

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {X Y Z : B}
  (dX : ShadowDatum .lower X) (dY : ShadowDatum .lower Y) (M : X ⟶ Y) (N : Y ⟶ Z)

/-- The closing word `f = a_{Z,Y',Y} ⊙ (U_Z ⊗ E'_Y) ⊙ R_Z : (Z ⊗ Y') ⊗ Y → Z` of an opened block: what remains
of `T_Y` after `C'_Y` has moved to the front (the factor the node's (w3), (w4) carry to the end). -/
abbrev blockClose (dY : ShadowDatum .lower Y) (Z : B) : (Z ⊗ dY.dual) ⊗ Y ⟶ Z :=
  assoc Z dY.dual Y ≫ (𝟙 Z ⊗ₘ dY.ev) ≫ runit Z

/-- (w1), the lower module's (k1) with the output 0-cell `Z`: the tensorators splitting
`(M ⊙ T_Y ⊙ N) ⊗ 1` into the seven whiskered factors. -/
def w1 :
    (M ≫ (dY.T ≫ N)) ⊗ₘ 𝟙 dX.dual ≅
      (M ⊗ₘ 𝟙 dX.dual) ≫ (lunitInv Y ⊗ₘ 𝟙 dX.dual) ≫ ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 dX.dual) ≫
        (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫
        (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual) :=
  ((tensorRightComp M (dY.T ≫ N) dX.dual).symm ≪≫
    whiskerLeftIso (M ⊗ₘ 𝟙 dX.dual)
      ((tensorRightComp dY.T N dX.dual).symm ≪≫
        whiskerRightIso
          ((tensorRightComp (lunitInv Y)
              ((dY.coev ⊗ₘ 𝟙 Y) ≫ (assoc Y dY.dual Y ≫ ((𝟙 Y ⊗ₘ dY.ev) ≫ runit Y))) dX.dual).symm ≪≫
            whiskerLeftIso (lunitInv Y ⊗ₘ 𝟙 dX.dual)
              ((tensorRightComp (dY.coev ⊗ₘ 𝟙 Y) (assoc Y dY.dual Y ≫ ((𝟙 Y ⊗ₘ dY.ev) ≫ runit Y))
                  dX.dual).symm ≪≫
                whiskerLeftIso ((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 dX.dual)
                  ((tensorRightComp (assoc Y dY.dual Y) ((𝟙 Y ⊗ₘ dY.ev) ≫ runit Y) dX.dual).symm ≪≫
                    whiskerLeftIso (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual)
                      (tensorRightComp (𝟙 Y ⊗ₘ dY.ev) (runit Y) dX.dual).symm)))
          (N ⊗ₘ 𝟙 dX.dual))) ≪⊗≫
    Iso.refl _

/-- (w3), the lower module's (k9) with the output 0-cell `Z`: `(R_Y ⊗ 1) ⊙ (N ⊗ 1) ≅ ((N ⊗ U_I) ⊗ 1) ⊙ (R_Z ⊗ 1)`,
the naturality of `R` at `N` under `− ⊗ 1`. -/
def w9 :
    (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual) ≅
      ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dX.dual) ≫ (runit Z ⊗ₘ 𝟙 dX.dual) :=
  tensorRightComp _ _ dX.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (runitNat N).symm (Iso.refl (𝟙 dX.dual))) ≪≫
    (tensorRightComp _ _ dX.dual).symm

/-- (w3), the lower module's (k10) with `Z`: `((U_Y ⊗ E'_Y) ⊗ 1) ⊙ ((N ⊗ U_I) ⊗ 1) ≅ ((N ⊗ U_{Y'⊗Y}) ⊗ 1) ⊙
((U_Z ⊗ E'_Y) ⊗ 1)`, the interchange of the blocks `N` and `E'_Y` under `− ⊗ 1`. -/
def w10 :
    ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dX.dual) ≅
      ((N ⊗ₘ 𝟙 (dY.dual ⊗ Y)) ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) :=
  tensorRightComp _ _ dX.dual ≪≫
    (tensorFun B).map₂Iso (Iso.prod (blockInterchange N dY.ev) (Iso.refl (𝟙 dX.dual))) ≪≫
    (tensorRightComp _ _ dX.dual).symm

/-- (w3), the lower module's (k11) with `Z`: `(a_{Y,Y',Y} ⊗ 1) ⊙ ((N ⊗ U_{Y'⊗Y}) ⊗ 1) ≅ (((N ⊗ U_{Y'}) ⊗ U_Y) ⊗ 1) ⊙
(a_{Z,Y',Y} ⊗ 1)`: the unit constraint and the naturality of `a` at `(N, U_{Y'}, U_Y)`, under `− ⊗ 1`. -/
def w11 :
    (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((N ⊗ₘ 𝟙 (dY.dual ⊗ Y)) ⊗ₘ 𝟙 dX.dual) ≅
      (((N ⊗ₘ 𝟙 dY.dual) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 dX.dual) ≫ (assoc Z dY.dual Y ⊗ₘ 𝟙 dX.dual) :=
  tensorRightComp _ _ dX.dual ≪≫
    (tensorFun B).map₂Iso
      (Iso.prod
        (whiskerLeftIso _ (tensorIdRight N dY.dual Y).symm ≪≫ (assocNat N (𝟙 dY.dual) (𝟙 Y)).symm)
        (Iso.refl (𝟙 dX.dual))) ≪≫
    (tensorRightComp _ _ dX.dual).symm

/-- (w5-ii), the lower module's (k12) with `Z`: `a•_{Y⊗Y',Y,X'} ⊙ (((N ⊗ U_{Y'}) ⊗ U_Y) ⊗ U_{X'}) ≅
((N ⊗ U_{Y'}) ⊗ U_{Y⊗X'}) ⊙ a•_{Z⊗Y',Y,X'}`, the naturality of `a•` at `(N ⊗ U_{Y'}, U_Y, U_{X'})` and the unit
constraint. -/
def w12 :
    assocInv (Y ⊗ dY.dual) Y dX.dual ≫ (((N ⊗ₘ 𝟙 dY.dual) ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 dX.dual) ≅
      ((N ⊗ₘ 𝟙 dY.dual) ⊗ₘ 𝟙 (Y ⊗ dX.dual)) ≫ assocInv (Z ⊗ dY.dual) Y dX.dual :=
  (assocInvNat (N ⊗ₘ 𝟙 dY.dual) (𝟙 Y) (𝟙 dX.dual)).symm ≪≫
    whiskerRightIso (tensorIdRight (N ⊗ₘ 𝟙 dY.dual) Y dX.dual) _

/-- The inner opening ((w1)-(w3) of the node): `C'_X ⊙ ((M ⊙ (T_Y ⊙ N)) ⊗ 1) ≅ L•_I ⊙ (C'_Y ⊗ C'_X) ⊙
((N ⊗ 1_Y) ⊗ (M ⊗ 1_X)) ⊙ a•_{Z⊗Y',Y,X'} ⊙ (f ⊗ 1)`, `f = blockClose dY Z`: the pair `Y` inside the block
`M ⊙ T_Y ⊙ N : X → Z` is opened and its coevaluation `C'_Y` brought to the front beside `C'_X`, by the cells
(k1)-(k13) of the lower module in their order (`w1`, `k2`, `k3`, `lunitInvTensor`, `k5`, `k6`, `unitBlockMerge`,
`k8`, `w9`, `w10`, `w11`, `w12`, `unitBlockMerge`), then `tensorRightComp₃` merging the three closing factors. -/
def innerOpen :
    dX.coev ≫ ((M ≫ (dY.T ≫ N)) ⊗ₘ 𝟙 dX.dual) ≅
      lunitInv (unitObj B) ≫ (dY.coev ⊗ₘ dX.coev) ≫ ((N ⊗ₘ 𝟙 dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual)) ≫
        assocInv (Z ⊗ dY.dual) Y dX.dual ≫ (blockClose dY Z ⊗ₘ 𝟙 dX.dual) :=
  whiskerLeftIso dX.coev (w1 dX dY M N) ≪⊗≫
    whiskerLeftIso dX.coev (whiskerRightIso (k2 dX M)
      (((dY.coev ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 dX.dual) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫
        ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual))) ≪⊗≫
    whiskerLeftIso dX.coev (whiskerLeftIso (lunitInv X ⊗ₘ 𝟙 dX.dual) (whiskerRightIso (k3 dX dY M)
      ((assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫
        (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual)))) ≪⊗≫
    whiskerLeftIso dX.coev (whiskerRightIso (lunitInvTensor X dX.dual)
      (((dY.coev ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 (Y ⊗ dY.dual) ⊗ₘ M) ⊗ₘ 𝟙 dX.dual) ≫
        (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫
        (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual))) ≪⊗≫
    whiskerRightIso (k5 dX)
      (assocInv (unitObj B) X dX.dual ≫ ((dY.coev ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 dX.dual) ≫
        ((𝟙 (Y ⊗ dY.dual) ⊗ₘ M) ⊗ₘ 𝟙 dX.dual) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫
        ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual)) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ dX.coev)
      (whiskerRightIso (k6 dX dY)
        (((𝟙 (Y ⊗ dY.dual) ⊗ₘ M) ⊗ₘ 𝟙 dX.dual) ≫ (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫
          ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge dY.coev dX.coev)
      (assocInv (Y ⊗ dY.dual) X dX.dual ≫ ((𝟙 (Y ⊗ dY.dual) ⊗ₘ M) ⊗ₘ 𝟙 dX.dual) ≫
        (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫
        (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerRightIso (k8 dX dY M)
        ((assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫
          (runit Y ⊗ₘ 𝟙 dX.dual) ≫ (N ⊗ₘ 𝟙 dX.dual)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual))
        (whiskerLeftIso (assocInv (Y ⊗ dY.dual) Y dX.dual)
          (whiskerLeftIso (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual)
            (whiskerLeftIso ((𝟙 Y ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) (w9 dX N)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual))
        (whiskerLeftIso (assocInv (Y ⊗ dY.dual) Y dX.dual)
          (whiskerLeftIso (assoc Y dY.dual Y ⊗ₘ 𝟙 dX.dual)
            (whiskerRightIso (w10 dX dY N) (runit Z ⊗ₘ 𝟙 dX.dual)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual))
        (whiskerLeftIso (assocInv (Y ⊗ dY.dual) Y dX.dual)
          (whiskerRightIso (w11 dX dY N)
            (((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Z ⊗ₘ 𝟙 dX.dual)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerLeftIso (𝟙 (Y ⊗ dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual))
        (whiskerRightIso (w12 dX dY N)
          ((assoc Z dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫ ((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫
            (runit Z ⊗ₘ 𝟙 dX.dual))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerRightIso (unitBlockMerge (N ⊗ₘ 𝟙 dY.dual) (M ⊗ₘ 𝟙 dX.dual))
        (assocInv (Z ⊗ dY.dual) Y dX.dual ≫ (assoc Z dY.dual Y ⊗ₘ 𝟙 dX.dual) ≫
          ((𝟙 Z ⊗ₘ dY.ev) ⊗ₘ 𝟙 dX.dual) ≫ (runit Z ⊗ₘ 𝟙 dX.dual)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (dY.coev ⊗ₘ dX.coev)
      (whiskerLeftIso ((N ⊗ₘ 𝟙 dY.dual) ⊗ₘ (M ⊗ₘ 𝟙 dX.dual))
        (whiskerLeftIso (assocInv (Z ⊗ dY.dual) Y dX.dual)
          (tensorRightComp₃ (assoc Z dY.dual Y) (𝟙 Z ⊗ₘ dY.ev) (runit Z) dX.dual)))) ≪⊗≫
    Iso.refl _

end InnerOpen

section CloseOpen

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {Y Z : B}
  (dZ : ShadowDatum .lower Z) (dY : ShadowDatum .lower Y)

/-- The closing of an opened block at the evaluations ((w4) of the node, the cells (k14b)-(k20) of the lower
module): `(U_{Z'} ⊗ f) ⊙ E'_Z ≅ a•_{Z',Z⊗Y',Y} ⊙ (a•_{Z',Z,Y'} ⊗ U_Y) ⊙ a_{Z'⊗Z,Y',Y} ⊙ (E'_Z ⊗ E'_Y) ⊙ L_I` for
`f = blockClose dY Z`: split `U_{Z'} ⊗ f` (`tensorLeftComp₃`), the pentagonator (`pentagonInvPair Z' Z Y' Y`),
the naturality of `a` at `(U_{Z'}, U_Z, E'_Y)` (`k16`), Stay's `ρ_{Z',Z}` (`rightTwoUnitor`), the naturality of
`R` at `E'_Z` (`k18`), `unitBlockMerge`, `υ_I⁻¹` (`unitorsAgreeIso`). -/
def closeOpen :
    (𝟙 dZ.dual ⊗ₘ blockClose dY Z) ≫ dZ.ev ≅
      assocInv dZ.dual (Z ⊗ dY.dual) Y ≫ (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y) ≫
        assoc (dZ.dual ⊗ Z) dY.dual Y ≫ (dZ.ev ⊗ₘ dY.ev) ≫ lunit (unitObj B) :=
  whiskerRightIso (tensorLeftComp₃ dZ.dual (assoc Z dY.dual Y) (𝟙 Z ⊗ₘ dY.ev) (runit Z)).symm dZ.ev ≪⊗≫
    whiskerRightIso (pentagonInvPair dZ.dual Z dY.dual Y)
      ((𝟙 dZ.dual ⊗ₘ (𝟙 Z ⊗ₘ dY.ev)) ≫ (𝟙 dZ.dual ⊗ₘ runit Z) ≫ dZ.ev) ≪⊗≫
    whiskerLeftIso (assocInv dZ.dual (Z ⊗ dY.dual) Y)
      (whiskerLeftIso (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y)
        (whiskerLeftIso (assoc (dZ.dual ⊗ Z) dY.dual Y)
          (whiskerRightIso (k16 dZ dY) ((𝟙 dZ.dual ⊗ₘ runit Z) ≫ dZ.ev)))) ≪⊗≫
    whiskerLeftIso (assocInv dZ.dual (Z ⊗ dY.dual) Y)
      (whiskerLeftIso (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y)
        (whiskerLeftIso (assoc (dZ.dual ⊗ Z) dY.dual Y)
          (whiskerLeftIso (𝟙 (dZ.dual ⊗ Z) ⊗ₘ dY.ev)
            (whiskerRightIso (rightTwoUnitor dZ.dual Z).symm dZ.ev)))) ≪⊗≫
    whiskerLeftIso (assocInv dZ.dual (Z ⊗ dY.dual) Y)
      (whiskerLeftIso (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y)
        (whiskerLeftIso (assoc (dZ.dual ⊗ Z) dY.dual Y)
          (whiskerLeftIso (𝟙 (dZ.dual ⊗ Z) ⊗ₘ dY.ev) (k18 dZ)))) ≪⊗≫
    whiskerLeftIso (assocInv dZ.dual (Z ⊗ dY.dual) Y)
      (whiskerLeftIso (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y)
        (whiskerLeftIso (assoc (dZ.dual ⊗ Z) dY.dual Y)
          (whiskerRightIso (unitBlockMerge dZ.ev dY.ev) (runit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (assocInv dZ.dual (Z ⊗ dY.dual) Y)
      (whiskerLeftIso (assocInv dZ.dual Z dY.dual ⊗ₘ 𝟙 Y)
        (whiskerLeftIso (assoc (dZ.dual ⊗ Z) dY.dual Y)
          (whiskerLeftIso (dZ.ev ⊗ₘ dY.ev) unitorsAgreeIso.symm))) ≪⊗≫
    Iso.refl _

end CloseOpen

section StrandShift

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The pseudonaturality of the two-block cyclic shift in the strand of its second block ((w4), (w5) of the
node for `ω^{top}`): for `f : Z → Y`, `(U_{X⊗Y'} ⊗ (f ⊗ U_{X'})) ⊙ P_{X,Y} ≅ P_{X,Z}^{(Y')} ⊙ (U_{X'⊗X} ⊗ (U_{Y'} ⊗ f))`,
where `P_{X,Z}^{(Y')} = cyclicShift X X' Z Y'` is the shift with the strand `Y` replaced by `Z`. The five factors
of `P` are crossed by `assocInvNat`, `braidNat`, `assocInvNat`, `blockInterchange`, `assocNat`, with the unit
constraints `tensorIdLeft`. -/
def strandShiftSecond (X X' Y Y' Z : B) (f : Z ⟶ Y) :
    (𝟙 (X ⊗ Y') ⊗ₘ (f ⊗ₘ 𝟙 X')) ≫ cyclicShift X X' Y Y' ≅
      cyclicShift X X' Z Y' ≫ (𝟙 (X' ⊗ X) ⊗ₘ (𝟙 Y' ⊗ₘ f)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocInvNat (𝟙 (X ⊗ Y')) f (𝟙 X'))
      (braid ((X ⊗ Y') ⊗ Y) X' ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
        assoc (X' ⊗ X) Y' Y) ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y') Z X')
      (whiskerRightIso (braidNat (𝟙 (X ⊗ Y') ⊗ₘ f) (𝟙 X'))
        (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y') Z X')
      (whiskerLeftIso (braid ((X ⊗ Y') ⊗ Z) X')
        (whiskerRightIso
          (assocInvNat (𝟙 X') (𝟙 (X ⊗ Y')) f ≪≫
            whiskerLeftIso (assocInv X' (X ⊗ Y') Z) (tensorIdLeft X' (X ⊗ Y') f))
          ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y))) ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y') Z X')
      (whiskerLeftIso (braid ((X ⊗ Y') ⊗ Z) X')
        (whiskerLeftIso (assocInv X' (X ⊗ Y') Z)
          (whiskerRightIso (blockInterchange (assocInv X' X Y') f) (assoc (X' ⊗ X) Y' Y)))) ≪⊗≫
    whiskerLeftIso (assocInv (X ⊗ Y') Z X')
      (whiskerLeftIso (braid ((X ⊗ Y') ⊗ Z) X')
        (whiskerLeftIso (assocInv X' (X ⊗ Y') Z)
          (whiskerLeftIso (assocInv X' X Y' ⊗ₘ 𝟙 Z)
            (whiskerRightIso (tensorIdLeft (X' ⊗ X) Y' f).symm (assoc (X' ⊗ X) Y' Y) ≪≫
              assocNat (𝟙 (X' ⊗ X)) (𝟙 Y') f)))) ≪⊗≫
    Iso.refl _

/-- The pseudonaturality of the two-block cyclic shift in the strand of its first block ((w4), (w5) of the
node for `ω^{bot}`): for `f : Z → X`, `((f ⊗ U_{Y'}) ⊗ U_{Y⊗X'}) ⊙ P_{X,Y} ≅ P_{Z,Y}^{(X')} ⊙ ((U_{X'} ⊗ f) ⊗ U_{Y'⊗Y})`,
where `P_{Z,Y}^{(X')} = cyclicShift Z X' Y Y'` is the shift with the strand `X` replaced by `Z`. The five factors
of `P` are crossed by `assocInvNat`, `braidNat`, `assocInvNat`, `assocInvNat` under `− ⊗ U_Y`, `assocNat`, with
the unit constraints `tensorIdRight`. -/
def strandShiftFirst (X X' Y Y' Z : B) (f : Z ⟶ X) :
    ((f ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 (Y ⊗ X')) ≫ cyclicShift X X' Y Y' ≅
      cyclicShift Z X' Y Y' ≫ ((𝟙 X' ⊗ₘ f) ⊗ₘ 𝟙 (Y' ⊗ Y)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso
      (whiskerRightIso (tensorIdRight (f ⊗ₘ 𝟙 Y') Y X').symm (assocInv (X ⊗ Y') Y X') ≪≫
        assocInvNat (f ⊗ₘ 𝟙 Y') (𝟙 Y) (𝟙 X'))
      (braid ((X ⊗ Y') ⊗ Y) X' ≫ assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫
        assoc (X' ⊗ X) Y' Y) ≪⊗≫
    whiskerLeftIso (assocInv (Z ⊗ Y') Y X')
      (whiskerRightIso (braidNat ((f ⊗ₘ 𝟙 Y') ⊗ₘ 𝟙 Y) (𝟙 X'))
        (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)) ≪⊗≫
    whiskerLeftIso (assocInv (Z ⊗ Y') Y X')
      (whiskerLeftIso (braid ((Z ⊗ Y') ⊗ Y) X')
        (whiskerRightIso (assocInvNat (𝟙 X') (f ⊗ₘ 𝟙 Y') (𝟙 Y))
          ((assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y))) ≪⊗≫
    whiskerLeftIso (assocInv (Z ⊗ Y') Y X')
      (whiskerLeftIso (braid ((Z ⊗ Y') ⊗ Y) X')
        (whiskerLeftIso (assocInv X' (Z ⊗ Y') Y)
          (whiskerRightIso
            (tensorRightComp _ _ Y ≪≫
              (tensorFun B).map₂Iso (Iso.prod (assocInvNat (𝟙 X') f (𝟙 Y')) (Iso.refl (𝟙 Y))) ≪≫
              (tensorRightComp _ _ Y).symm)
            (assoc (X' ⊗ X) Y' Y)))) ≪⊗≫
    whiskerLeftIso (assocInv (Z ⊗ Y') Y X')
      (whiskerLeftIso (braid ((Z ⊗ Y') ⊗ Y) X')
        (whiskerLeftIso (assocInv X' (Z ⊗ Y') Y)
          (whiskerLeftIso (assocInv X' Z Y' ⊗ₘ 𝟙 Y)
            (assocNat (𝟙 X' ⊗ₘ f) (𝟙 Y') (𝟙 Y) ≪≫
              whiskerLeftIso (assoc (X' ⊗ Z) Y' Y) (tensorIdRight (𝟙 X' ⊗ₘ f) Y' Y))))) ≪⊗≫
    Iso.refl _

end StrandShift

end ShadowDatum

end Cattrace
