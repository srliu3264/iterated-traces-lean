import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The generic associator-naturality cells (k6), (k16) with the block / the pair free

Toolkit for the level isomorphisms of the three-block canonical forms (design `lean/.sandbox/G2/residue_design/CANONICAL_FORMS.md` v3.3 §2.1;
registry `residue_design/BRICKS.md`): `Cattrace.ShadowDatum.k6` (the naturality of `a•` at `(C'_S, U_R, U_{R'})` with the unit constraint
`tensorIdRight`) and `k16` (the naturality of `a` at `(U_{R'}, U_R, E'_S)` with `tensorIdLeft`) of `kappaLower` (`ShadowRearrangement`), stated
with the block, resp. the pair, free: the bottom-order evaluation level moves the closing word of the pair `P` through the closing word of the
pair `S` (`k6Gen` at `a•_{Bx,P,S'}`, with SB's `k12Gen` at `blockClose dP R ⊗ U_{S'}`) and reads the `S`-closing's evaluation at the carried
block `Bx ⊗ P` (`k16Gen Bx P E'_S`). `k6`, `k16` are the instances by `rfl`. Namespace `Cattrace.MonoidalBicategory`, the data-level binder.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- (k6) with the block free: `a•_{X,A,W} ⊙ ((g ⊗ U_A) ⊗ U_W) ≅ (g ⊗ U_{A⊗W}) ⊙ a•_{Y,A,W}`, the naturality of `a•` at `(g, U_A, U_W)` and
`tensorIdRight` (`Cattrace.ShadowDatum.k6 dR dS = k6Gen dS.coev R dR.dual`). -/
def k6Gen {X Y : B} (g : X ⟶ Y) (A W : B) :
    assocInv X A W ≫ ((g ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 W) ≅ (g ⊗ₘ 𝟙 (A ⊗ W)) ≫ assocInv Y A W :=
  (assocInvNat g (𝟙 A) (𝟙 W)).symm ≪≫ whiskerRightIso (tensorIdRight g A W) _

/-- (k16) with the pair free: `a_{X,Y,V} ⊙ (U_X ⊗ (U_Y ⊗ E)) ≅ (U_{X⊗Y} ⊗ E) ⊙ a_{X,Y,V'}`, the naturality of `a` at `(U_X, U_Y, E)` and
`tensorIdLeft` (`Cattrace.ShadowDatum.k16 dR dS = k16Gen dR.dual R dS.ev`). -/
def k16Gen (X Y : B) {V V' : B} (E : V ⟶ V') :
    assoc X Y V ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ E)) ≅ (𝟙 (X ⊗ Y) ⊗ₘ E) ≫ assoc X Y V' :=
  (assocNat (𝟙 X) (𝟙 Y) E).symm ≪≫ whiskerRightIso (tensorIdLeft X Y E) _

end Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S)

/-- `kappaLower`'s (k6) is the generic cell at the block `C'_S`. -/
theorem k6_eq_k6Gen : k6 dR dS = k6Gen dS.coev R dR.dual := rfl

/-- `kappaLower`'s (k16) is the generic cell at the pair `(R', R)` and `E'_S`. -/
theorem k16_eq_k16Gen : k16 dR dS = k16Gen dR.dual R dS.ev := rfl

end Cattrace.ShadowDatum
