import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The generic κ cells: (k2), (k3), (k8) with the factor free

Toolkit for the level isomorphisms of the three-block canonical forms (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.3 §2.1;
G3 hand MS's `CELL_ORDER.md` §1a; registry `residue_design/BRICKS.md`): the cells (k2), (k3), (k8) of `Cattrace.ShadowDatum.kappaLower`
(`ShadowRearrangement`) are stated there at the box `M`; the canonical opening moves a coevaluation to the front THROUGH THE FACTORS of the box
one at a time, so the same three cells are needed at an arbitrary factor `f : X ⟶ Y` under `− ⊗ 𝟙 W` — `k2Gen` (the naturality of `L•` at `f`),
`k3Gen` (the interchange of a coevaluation block `C : I ⟶ A ⊗ A'` with `f`), `k8Gen` (the naturality of `a•` at `(U_Z, f, U_W)`). The three cells
of `kappaLower` are their instances by `rfl` (`k2_eq_k2Gen`, `k3_eq_k3Gen`, `k8_eq_k8Gen`), so a proof may rewrite either way.
Namespace `Cattrace.MonoidalBicategory` (the toolkit's); binders: the data class for (k2), (k8), `MonoidalBicategoryWeak` for (k3)
(`blockInterchange`). Source: Campbell–Ponto, proof of Proposition 6.11 (the coevaluation moves of Figure 6.13/6.14).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Struct

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- (k2) at a free factor: `(f ⊗ 𝟙 W) ⊙ (L•_Y ⊗ 𝟙 W) ≅ (L•_X ⊗ 𝟙 W) ⊙ ((U_I ⊗ f) ⊗ 𝟙 W)`, the naturality of `L•` at `f` under `− ⊗ 𝟙 W`
(`Cattrace.ShadowDatum.k2 dR M = k2Gen dR.dual M`). -/
def k2Gen (W : B) {X Y : B} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 W) ≫ (lunitInv Y ⊗ₘ 𝟙 W) ≅ (lunitInv X ⊗ₘ 𝟙 W) ≫ ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) :=
  tensorRightComp f (lunitInv Y) W ≪≫
    (tensorFun B).map₂Iso (Iso.prod ((lunitEquiv B).inv.naturality f) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp (lunitInv X) (𝟙 (unitObj B) ⊗ₘ f) W).symm

/-- (k8) at a free factor: `a•_{Z,X,W} ⊙ ((U_Z ⊗ f) ⊗ 𝟙 W) ≅ (U_Z ⊗ (f ⊗ 𝟙 W)) ⊙ a•_{Z,Y,W}`, the naturality of `a•` at `(U_Z, f, U_W)`
(`Cattrace.ShadowDatum.k8 dR dS M = k8Gen (S ⊗ dS.dual) M dR.dual`). -/
def k8Gen (Z : B) {X Y : B} (f : X ⟶ Y) (W : B) :
    assocInv Z X W ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 W) ≅ (𝟙 Z ⊗ₘ (f ⊗ₘ 𝟙 W)) ≫ assocInv Z Y W :=
  (assocInvNat (𝟙 Z) f (𝟙 W)).symm

end Struct

section Weak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- (k3) at a free factor: `((U_I ⊗ f) ⊗ 𝟙 W) ⊙ ((C ⊗ U_Y) ⊗ 𝟙 W) ≅ ((C ⊗ U_X) ⊗ 𝟙 W) ⊙ ((U_{A⊗A'} ⊗ f) ⊗ 𝟙 W)`, the interchange of the
coevaluation block `C : I ⟶ A ⊗ A'` with `f` under `− ⊗ 𝟙 W` (`Cattrace.ShadowDatum.k3 dR dS M = k3Gen dS.coev M dR.dual`). -/
def k3Gen {A A' X Y : B} (C : unitObj B ⟶ A ⊗ A') (f : X ⟶ Y) (W : B) :
    ((𝟙 (unitObj B) ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ ((C ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ≅ ((C ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 W) ≫ ((𝟙 (A ⊗ A') ⊗ₘ f) ⊗ₘ 𝟙 W) :=
  tensorRightComp _ _ W ≪≫
    (tensorFun B).map₂Iso (Iso.prod (blockInterchange C f) (Iso.refl (𝟙 W))) ≪≫
    (tensorRightComp _ _ W).symm

end Weak

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S)

/-- `kappaLower`'s (k2) is the generic cell at the box `M`. -/
theorem k2_eq_k2Gen : k2 dR M = k2Gen dR.dual M := rfl

/-- `kappaLower`'s (k3) is the generic cell at `(C'_S, M)`. -/
theorem k3_eq_k3Gen : k3 dR dS M = k3Gen dS.coev M dR.dual := rfl

/-- `kappaLower`'s (k8) is the generic cell at `(S ⊗ S', M, R')`. -/
theorem k8_eq_k8Gen : k8 dR dS M = k8Gen (S ⊗ dS.dual) M dR.dual := rfl

end Cattrace.ShadowDatum
