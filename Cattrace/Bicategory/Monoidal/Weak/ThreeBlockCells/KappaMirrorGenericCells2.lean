import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningCellsUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BlockInterchangeTrans
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UpperCellsComp

/-!
# S2° toolkit (upper): the remaining generic κ° cells — k2°, k8°, k9°, k10°, w1° — and the k6°/k16° bridges

For bc's `UpperLevels` (the mirror of `LowerLevels`, design CANONICAL_FORMS.md v3.3 §5): the upper κ cells with the factor AND both its endpoints
free and the passive strand's dual a free 0-cell `W`, completing `KappaMirrorGenericCells` (k3°, k11°, k12°):

* `k2MirrorGen W f`, `k9MirrorGen W f`, `k10MirrorGen W E f` are DEFINED as the whiskered strong-transformation cells
  `postcompNaturality (runitEquiv B).inv (tensorLeft W) f`, `(postcompNaturality (lunitEquiv B).hom (tensorLeft W) f).symm`,
  `(postcompNaturality (blockInterchangeTrans E) (tensorLeft W) f).symm` (`StrongTransWhisker`, `BlockInterchangeTrans`), so that the landed
  composite laws `k2Mirror_comp_hom`, `k9Mirror_comp_inv`, `k10Mirror_comp_inv`, `w9Mirror_comp_inv`, `w10Mirror_comp_inv` (`UpperCellsComp`) apply
  to them unchanged; the bridges `k2Mirror_eq_k2MirrorGen`, `k9Mirror_eq_k9MirrorGen`, `w9Mirror_eq_k9MirrorGen`, `k10Mirror_eq_k10MirrorGen`,
  `w10Mirror_eq_k10MirrorGen` are the landed recognitions of `UpperCellsComp` read as equalities of the isomorphisms.
* `k8MirrorGen W f Z = (assocNat (𝟙 W) f (𝟙 Z)).symm` (bare), `k8Mirror dR dS M = k8MirrorGen dR.dual M (dS.dual ⊗ S)` by `rfl`.
* `w1MirrorGen W dY M N` (the mirror of bc's `w1Gen`: the splitting of `U_W ⊗ (M ⊙ T_Y ⊙ N)` into its seven whiskered factors by six
  `tensorLeftComp⁻¹`), with `k1Mirror dR dS M N = w1MirrorGen dR.dual dS M N` and `w1Mirror dX dY M N = w1MirrorGen dX.dual dY M N` by `rfl`.
* NO `k6MirrorGen`/`k16MirrorGen`: under the dictionary (`a ↔ a•`, `tensorIdLeft ↔ tensorIdRight`) the mirror of k6 IS bc's `k16Gen` and the
  mirror of k16 IS bc's `k6Gen` — `k6Mirror dR dS = k16Gen dR.dual R dS.coev`, `k16Mirror dR dS = k6Gen dS.ev R dR.dual`, both `rfl`
  (`AssocGenericCells`; one notion, no twin).

Binders: Struct for k2°, k8°, k9°, w1°; Weak for k10° (the binder of `blockInterchangeTrans`); the bridges under the symmetric weak class of
`ShadowDatum`'s cells. Every cell genuine, no cast. Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.Pseudofunctor.StrongTrans

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- (k2°) with everything free: `(U_W ⊗ f) ⊙ (U_W ⊗ R•_Y) ≅ (U_W ⊗ R•_X) ⊙ (U_W ⊗ (f ⊗ U_I))`, the cell of the whiskered `R•` at `f`
(`k2Mirror dR M = k2MirrorGen dR.dual M`). -/
def k2MirrorGen (W : B) {X Y : B} (f : X ⟶ Y) :
    (𝟙 W ⊗ₘ f) ≫ (𝟙 W ⊗ₘ runitInv Y) ≅ (𝟙 W ⊗ₘ runitInv X) ≫ (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 (unitObj B))) :=
  postcompNaturality (runitEquiv B).inv (tensorLeft W) f

/-- (k9°) with everything free: `(U_W ⊗ L_X) ⊙ (U_W ⊗ f) ≅ (U_W ⊗ (U_I ⊗ f)) ⊙ (U_W ⊗ L_Y)`, the inverse of the cell of the whiskered `L` at
`f` (`k9Mirror dR N = k9MirrorGen dR.dual N`, `w9Mirror dX N = k9MirrorGen dX.dual N`). -/
def k9MirrorGen (W : B) {X Y : B} (f : X ⟶ Y) :
    (𝟙 W ⊗ₘ lunit X) ≫ (𝟙 W ⊗ₘ f) ≅ (𝟙 W ⊗ₘ (𝟙 (unitObj B) ⊗ₘ f)) ≫ (𝟙 W ⊗ₘ lunit Y) :=
  (postcompNaturality (lunitEquiv B).hom (tensorLeft W) f).symm

/-- (k8°) with everything free: `a_{W,X,Z} ⊙ (U_W ⊗ (f ⊗ U_Z)) ≅ ((U_W ⊗ f) ⊗ U_Z) ⊙ a_{W,Y,Z}`, the naturality of `a` at `(U_W, f, U_Z)`
inverted (`k8Mirror dR dS M = k8MirrorGen dR.dual M (dS.dual ⊗ S)`). -/
def k8MirrorGen (W : B) {X Y : B} (f : X ⟶ Y) (Z : B) :
    assoc W X Z ≫ (𝟙 W ⊗ₘ (f ⊗ₘ 𝟙 Z)) ≅ ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Z) ≫ assoc W Y Z :=
  (assocNat (𝟙 W) f (𝟙 Z)).symm

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (k10°) with everything free: `(U_W ⊗ (E ⊗ U_X)) ⊙ (U_W ⊗ (U_{V'} ⊗ f)) ≅ (U_W ⊗ (U_V ⊗ f)) ⊙ (U_W ⊗ (E ⊗ U_Y))`, the inverse of the cell of
the whiskered `blockInterchangeTrans E` at `f` (`k10Mirror dR dS N = k10MirrorGen dR.dual dS.ev N`, `w10Mirror dX dY N = k10MirrorGen dX.dual dY.ev N`). -/
def k10MirrorGen (W : B) {V V' : B} (E : V ⟶ V') {X Y : B} (f : X ⟶ Y) :
    (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 X)) ≫ (𝟙 W ⊗ₘ (𝟙 V' ⊗ₘ f)) ≅ (𝟙 W ⊗ₘ (𝟙 V ⊗ₘ f)) ≫ (𝟙 W ⊗ₘ (E ⊗ₘ 𝟙 Y)) :=
  (postcompNaturality (blockInterchangeTrans E) (tensorLeft W) f).symm

end Weak

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory

section Split

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- (w1°)/(k1°) with the passive strand's dual a free 0-cell `W`: `U_W ⊗ (M ⊙ T_Y ⊙ N)` split into its seven whiskered factors
(`k1Mirror dR dS M N = w1MirrorGen dR.dual dS M N`, `w1Mirror dX dY M N = w1MirrorGen dX.dual dY M N`). -/
def w1MirrorGen (W : B) {X Y Z : B} (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    𝟙 W ⊗ₘ (M ≫ (dY.T ≫ N)) ≅
      (𝟙 W ⊗ₘ M) ≫ (𝟙 W ⊗ₘ runitInv Y) ≫ (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev)) ≫
        (𝟙 W ⊗ₘ assocInv Y dY.dual Y) ≫ (𝟙 W ⊗ₘ (dY.ev ⊗ₘ 𝟙 Y)) ≫
        (𝟙 W ⊗ₘ lunit Y) ≫ (𝟙 W ⊗ₘ N) :=
  ((tensorLeftComp W M (dY.T ≫ N)).symm ≪≫
    whiskerLeftIso (𝟙 W ⊗ₘ M)
      ((tensorLeftComp W dY.T N).symm ≪≫
        whiskerRightIso
          ((tensorLeftComp W (runitInv Y)
              ((𝟙 Y ⊗ₘ dY.coev) ≫ (assocInv Y dY.dual Y ≫ ((dY.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)))).symm ≪≫
            whiskerLeftIso (𝟙 W ⊗ₘ runitInv Y)
              ((tensorLeftComp W (𝟙 Y ⊗ₘ dY.coev)
                  (assocInv Y dY.dual Y ≫ ((dY.ev ⊗ₘ 𝟙 Y) ≫ lunit Y))).symm ≪≫
                whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 Y ⊗ₘ dY.coev))
                  ((tensorLeftComp W (assocInv Y dY.dual Y) ((dY.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)).symm ≪≫
                    whiskerLeftIso (𝟙 W ⊗ₘ assocInv Y dY.dual Y)
                      (tensorLeftComp W (dY.ev ⊗ₘ 𝟙 Y) (lunit Y)).symm)))
          (𝟙 W ⊗ₘ N))) ≪⊗≫
    Iso.refl _

end Split

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S)

/-- `kappaMirror`'s (k1°) is the generic splitting at the datum's data. -/
theorem k1Mirror_eq_w1MirrorGen (M : R ⟶ S) (N : S ⟶ R) : k1Mirror dR dS M N = w1MirrorGen dR.dual dS M N := rfl

/-- `innerOpenMirror`'s (w1°) is the generic splitting at the datum's data. -/
theorem w1Mirror_eq_w1MirrorGen {X Y Z : B} (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (M : X ⟶ Y) (N : Y ⟶ Z) :
    w1Mirror dX dY M N = w1MirrorGen dX.dual dY M N := rfl

/-- `kappaMirror`'s (k2°) is the generic cell at the datum's data (the landed recognition `k2Mirror_eq_postcompNaturality`). -/
theorem k2Mirror_eq_k2MirrorGen (M : R ⟶ S) : k2Mirror dR M = k2MirrorGen dR.dual M :=
  k2Mirror_eq_postcompNaturality dR M

/-- `kappaMirror`'s (k8°) is the generic cell at the datum's data. -/
theorem k8Mirror_eq_k8MirrorGen (M : R ⟶ S) : k8Mirror dR dS M = k8MirrorGen dR.dual M (dS.dual ⊗ S) := rfl

/-- `kappaMirror`'s (k9°) is the generic cell at the datum's data (`k9Mirror_symm_eq_postcompNaturality`). -/
theorem k9Mirror_eq_k9MirrorGen (N : S ⟶ R) : k9Mirror dR N = k9MirrorGen dR.dual N :=
  (Iso.symm_symm_eq (k9Mirror dR N)).symm.trans (congrArg Iso.symm (k9Mirror_symm_eq_postcompNaturality dR N))

/-- `innerOpenMirror`'s (w9°) is the generic cell at the datum's data. -/
theorem w9Mirror_eq_k9MirrorGen {X Y Z : B} (dX : ShadowDatum .upper X) (N : Y ⟶ Z) :
    w9Mirror dX N = k9MirrorGen dX.dual N :=
  (Iso.symm_symm_eq (w9Mirror dX N)).symm.trans (congrArg Iso.symm (w9Mirror_symm_eq_postcompNaturality dX N))

/-- `kappaMirror`'s (k10°) is the generic cell at the datum's data (`k10Mirror_symm_eq_postcompNaturality`). -/
theorem k10Mirror_eq_k10MirrorGen (N : S ⟶ R) : k10Mirror dR dS N = k10MirrorGen dR.dual dS.ev N :=
  (Iso.symm_symm_eq (k10Mirror dR dS N)).symm.trans (congrArg Iso.symm (k10Mirror_symm_eq_postcompNaturality dR dS N))

/-- `innerOpenMirror`'s (w10°) is the generic cell at the datum's data (`w10Mirror_inv_eq`). -/
theorem w10Mirror_eq_k10MirrorGen {X Y Z : B} (dX : ShadowDatum .upper X) (dY : ShadowDatum .upper Y) (N : Y ⟶ Z) :
    w10Mirror dX dY N = k10MirrorGen dX.dual dY.ev N :=
  (Iso.symm_symm_eq (w10Mirror dX dY N)).symm.trans (congrArg Iso.symm (Iso.ext (w10Mirror_inv_eq dX dY N)))

/-- Under the mirror dictionary (`a ↔ a•`, `tensorIdLeft ↔ tensorIdRight`) the generic form of `kappaMirror`'s (k6°) is bc's `k16Gen`. -/
theorem k6Mirror_eq_k16Gen : k6Mirror dR dS = k16Gen dR.dual R dS.coev := rfl

/-- Under the mirror dictionary the generic form of `kappaMirror`'s (k16°) is bc's `k6Gen`. -/
theorem k16Mirror_eq_k6Gen : k16Mirror dR dS = k6Gen dS.ev R dR.dual := rfl

end Cattrace.ShadowDatum
