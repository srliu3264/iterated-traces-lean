import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The passenger of the lower zigzag at a composite box (statement)

One proposition; nothing is proved here (typed by SHEAF G4 hand RF, 2026-12-02):

`Cattrace.ZigzagBraided.PassLoSnkComp f g c e : Prop`, for events `c : I ⟶ A ⊗ A'`, `e : A' ⊗ A ⟶ I` and boxes `f g : A ⟶ A`.

No dualizable datum and no braiding is involved. `Z(c, e) = MonoidalBicategory.triangleOneCell c e` is the lower zigzag 1-cell of the
events, and the passenger `Cattrace.ZigzagBraided.passLoSnk f c e : f ⊙ Z(c, e) ≅ Z(c, (U_{A'} ⊗ f) ⊙ e)`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`) carries a box from the front of the zigzag into its sink. The proposition: the
passenger at the composite box `f ≫ g` is one associator, the passenger of `g` whiskered by `f`, the passenger of `f` at the sink
`(U_{A'} ⊗ g) ⊙ e`, and the sink map `Cattrace.ZigzagBraided.zbLoMapSnkIso c` of the re-bracketing of the sink with the tensorator
`tensorLeftComp A' f g : (U_{A'} ⊗ f) ⊙ (U_{A'} ⊗ g) ≅ U_{A'} ⊗ (f ⊙ g)`.

**The class.** Typed over `SymmetricMonoidalBicategoryWeak`.

**Source.** No document states it. It is proved in `Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkCompProof` and is the
hypothesis of `midTargetFrame_of_passLoSnkComp` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.MidTargetFrame`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A A' : B}

/-- **The passenger at a composite box** (a proposition; NOT proved here; `(LS)_h` stands for the passenger `passLoSnk h c e`;
raw events `c : I ⟶ A ⊗ A'`, `e : A' ⊗ A ⟶ I`, boxes `f g : A ⟶ A`):
`(LS)_{f ⊙ g} = a_{f,g,Z} ; (f ◁ (LS)_g) ; (LS)_f at the sink (U ⊗ g) ⊙ e ; Z(c, a⁻¹ ; φ_{f,g} ▷ e)`, isomorphisms
`(f ⊙ g) ⊙ Z(c, e) ≅ Z(c, (U_{A'} ⊗ (f ⊙ g)) ⊙ e)`, with `φ_{f,g} = tensorLeftComp A' f g : (U ⊗ f) ⊙ (U ⊗ g) ≅ U ⊗ (f ⊙ g)`.
Proof in words: `(LS)_h` is "`h` through `L•` (`lunitInvNaturality h`), past the source `c ⊗ U_A` (`blockInterchange c h`), through `a`
(`zpAssocIdLeft A A' h` = the unit constraint `tensorIdLeft` and `assocNat (𝟙) (𝟙) h`), then the tensorator
`tensorLeftComp A (U_{A'} ⊗ h) e`". At `h = f ⊙ g` each of the three pseudonaturality cells is the pasting of its cells at `f` and at `g`
between tensorators — the composition axiom of the pseudonatural transformations `L•`, `a` and of the interchange (in the weak class:
`StrongTrans.naturality_comp` of `(lunitEquiv B).inv` and of `(assocEquiv B).hom` with the unit constraints
`tensorIdLeft_comp_tensorLeftComp`, and the weak twin of `blockInterchange_comp_right`) — and the tensorators
`tensorLeftComp I f g`, `tensorLeftComp (A ⊗ A') f g`, `U_A ⊗ tensorLeftComp A' f g` so produced are carried through the next cell by
its naturality in the 2-cell; at the end `U_A ⊗ −` of `a⁻¹ ; φ_{f,g} ▷ e` is the associativity of the tensorator of `U_A ⊗ −`
(`tensorLeft_map₂_associator`). The cells of `f` and of `g` act on different factors and are ordered by the interchange law. Syllepsis: none. -/
def PassLoSnkComp (f g : A ⟶ A) (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) : Prop :=
  passLoSnk (f ≫ g) c e =
    α_ f g (MonoidalBicategory.triangleOneCell c e) ≪≫ whiskerLeftIso f (passLoSnk g c e) ≪≫
      passLoSnk f c ((𝟙 A' ⊗ₘ g) ≫ e) ≪≫
      zbLoMapSnkIso c ((α_ (𝟙 A' ⊗ₘ f) (𝟙 A' ⊗ₘ g) e).symm ≪≫ whiskerRightIso (tensorLeftComp A' f g) e)

end Cattrace.ZigzagBraided
