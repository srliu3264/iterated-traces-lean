import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.DualPair
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB

/-!
# The generalized sink of the left column in box form

Definitions of 1-cells and 2-isomorphisms and one `rfl` theorem (typed by SHEAF G4 hand CCL, 2026-12-02), binding
`SymmetricMonoidalBicategoryWeak`, for `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) and `f g : A ⟶ A`.
Notation: `A* = d.dual`, `C₁ = d.coev`, `E = d.ev`, `X_f = f ⊗ U_{A*}`, `b` the braiding of `A` and `A*`, `R_A`, `L_I` the unitors;
`F = genSink g : A* ⊗ A ⟶ I` is the generalized sink and `genSinkEvents g` the raw events `(C₁, F)` of
`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`.

**The statement in words.** The generalized sink is the genuine sink `E` behind a box on the `A` strand: `F ≅ (U_{A*} ⊗ z′) ≫ E`,
where `z′ : A ⟶ A` is the zigzag 1-cell of the raw events `(C₁, F)`. Hence the raw shadow word of `f` at these events is the first
shadow of `f ≫ z′`.

* `genuineDualPair : DualPair A* A` — the dual pair of the datum (`Cattrace.Bicategory.Monoidal.DualPair`).
* `genSinkBox g : A ⟶ A` — the box `z′ := (genSinkEvents g).T`.
* `genuineEvLegIso : (U_{A*} ⊗ R_A) ≫ E ≅ (genuineDualPair d).evLegLeft I` — a unit coherence: `rightTwoUnitorAssocInv A* A`
  (`Cattrace.Bicategory.Monoidal.NecklaceSinkMoves`) inverted, the naturality `runitNat E` (`Cattrace.Bicategory.Monoidal.Struct`)
  inverted, and `unitorsAgreeIso` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`) inverted.
* `genSinkBoxBracket g` — the re-bracketing `((genuineDualPair d).coevLegLeft A ≫ (U_A ⊗ F)) ≫ R_A ≅ z′` (associators only).
* `genSinkBoxIso g : F ≅ (U_{A*} ⊗ z′) ≫ E` — **the conversion**: the round trip `DualPair.tensorLeftRoundTrip` of the dual pair at `F`
  (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`, with its legs `evLegLeft`, `coevLegLeft`) inverted, `genuineEvLegIso` inverted, the
  tensorator `tensorLeftComp A*` and `genSinkBoxBracket`.
* `genSinkShBox f g : sh_{(C₁, F)}(f) ≅ C₁ ≫ (((f ≫ z′) ⊗ U_{A*}) ≫ (b ≫ E))` — `genSinkBoxIso` under `C₁ ≫ X_f ≫ b`, one pseudonaturality
  cell of the braiding (`braidNat z′ U_{A*}`, inverted, `Cattrace.Bicategory.Monoidal.Weak.Braided`: the box crosses `b`), and the
  tensorator `tensorRightComp f z′ A*`; `genSinkShBox_tgt`: its target is the value `d.sh.obj (f ≫ z′)` of the first shadow (`rfl`).

`tensorLeftComp`, `tensorRightComp` are the tensorators of `Cattrace.Bicategory.Monoidal.Struct`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (f g : A ⟶ A)

/-- The genuine dual pair `⟨A*, A⟩ = (E, C₁, △_{A*}, △_A)` of the datum. -/
abbrev genuineDualPair : MonoidalBicategory.DualPair d.dual A := d.toOneDualizableData.toDualPair

/-- The box `z′ := Z(C₁, F) : A ⟶ A`, the zigzag 1-cell of the raw events `(C₁, F)`. -/
abbrev genSinkBox : A ⟶ A := (genSinkEvents d g).T

/-- The unit coherence `(U_{A*} ⊗ R_A) ⊙ E ≅ a• ⊙ (E ⊗ U_I) ⊙ L_I` (Stay's `ρ` along `a`, `R` natural at `E`, `υ_I`). -/
def genuineEvLegIso : (𝟙 d.dual ⊗ₘ runit A) ≫ d.ev ≅ (genuineDualPair d).evLegLeft (unitObj B) :=
  whiskerRightIso (rightTwoUnitorAssocInv d.dual A).symm d.ev ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assocInv d.dual A (unitObj B))
      ((runitNat d.ev).symm ≪≫ whiskerLeftIso (d.ev ⊗ₘ 𝟙 (unitObj B)) unitorsAgreeIso.symm)

/-- The bracketing `(K''_A ⊙ (U_A ⊗ F)) ⊙ R_A ≅ z′` (associators only; both sides are written as words in `d.coev`, which the
dual pair's `coev` is by definition). -/
def genSinkBoxBracket : ((genuineDualPair d).coevLegLeft A ≫ (𝟙 A ⊗ₘ genSink d g)) ≫ runit A ≅ genSinkBox d g :=
  show ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A) ≫ (𝟙 A ⊗ₘ genSink d g)) ≫ runit A ≅
      lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A ≫ (𝟙 A ⊗ₘ genSink d g) ≫ runit A from
    Iso.refl _ ≪⊗≫ Iso.refl _

/-- **The conversion `μ`**: the generalized sink is the genuine sink behind the box `z′`: `F ≅ (U_{A*} ⊗ z′) ⊙ E`. -/
def genSinkBoxIso : genSink d g ≅ (𝟙 d.dual ⊗ₘ genSinkBox d g) ≫ d.ev :=
  ((genuineDualPair d).tensorLeftRoundTrip A (unitObj B) (genSink d g)).symm ≪≫
    whiskerLeftIso (𝟙 d.dual ⊗ₘ ((genuineDualPair d).coevLegLeft A ≫ (𝟙 A ⊗ₘ genSink d g))) (genuineEvLegIso d).symm ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso
      (tensorLeftComp d.dual ((genuineDualPair d).coevLegLeft A ≫ (𝟙 A ⊗ₘ genSink d g)) (runit A) ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual))
          (genSinkBoxBracket d g)))
      d.ev

/-- **The generalized shadow word is a genuine shadow**: `sh_{(C₁,F)}(f) = C₁ ⊙ X_f ⊙ b ⊙ F ≅ C₁ ⊙ X_{f ⊙ z′} ⊙ b ⊙ E = ⟨f ⊙ z′⟩`:
`μ`, the box through the crossing (`braidNat z′ U_{A*}`), the tensorator. -/
def genSinkShBox :
    (genSinkEvents d g).sh f ≅ d.coev ≫ (((f ≫ genSinkBox d g) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) :=
  whiskerLeftIso d.coev (whiskerLeftIso (f ⊗ₘ 𝟙 d.dual)
    (whiskerLeftIso (braid A d.dual) (genSinkBoxIso d g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (braidNat (genSinkBox d g) (𝟙 d.dual)).symm d.ev ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorRightComp f (genSinkBox d g) d.dual) (braid A d.dual ≫ d.ev))

/-- The target of `genSinkShBox` is the value `⟨f ⊙ z′⟩` of the first shadow (by `rfl`). -/
theorem genSinkShBox_tgt :
    d.coev ≫ (((f ≫ genSinkBox d g) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) = d.sh.obj (f ≫ genSinkBox d g) := rfl

end TwoDualizableData

end Cattrace
