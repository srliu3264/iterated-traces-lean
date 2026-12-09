import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# A box slid into the sink or the source event of a zigzag

For 1-cells `c`, `e` of the types of a source and a sink event (arbitrary 1-cells: no dual pair, no triangle 2-cell) and a box
`f : A ⟶ A`, this module defines four 2-isomorphisms that move the box standing next to a zigzag into one of its two events, and
proves their naturality. `Z(c, e) = triangleOneCell c e` is the lower zigzag (`c : I ⟶ A ⊗ A'`, `e : A' ⊗ A ⟶ I`),
`Z°(c, e) = triangleOneCellDual c e` the upper one (`c : I ⟶ A' ⊗ A`, `e : A ⊗ A' ⟶ I`); both are landed
(`Cattrace.Bicategory.Monoidal.Dualizable`). Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace `Cattrace.ZigzagBraided` (typed and
proved by SHEAF G4 hand DT, 2026-12-02).

* `passLoSnk f c e : f ≫ Z(c, e) ≅ Z(c, (U_{A'} ⊗ f) ≫ e)` — lower zigzag, the box from the front into the SINK (called (LS) in the
  docstrings);
* `passLoSrc c e f : Z(c, e) ≫ f ≅ Z(c ≫ (f ⊗ U_{A'}), e)` — lower zigzag, the box from the back into the SOURCE ((LC));
* `passUpSnk f c e : f ≫ Z°(c, e) ≅ Z°(c, (f ⊗ U_{A'}) ≫ e)` — upper zigzag, the box from the front into the SINK ((US));
* `passUpSrc c e f : Z°(c, e) ≫ f ≅ Z°(c ≫ (U_{A'} ⊗ f), e)` — upper zigzag, the box from the back into the SOURCE ((UC)).

Each is the box carried through the head, resp. the tail, of the zigzag (`passLoHead`, `passLoTail`, `passUpHead`, `passUpTail`),
followed by one tensorator. The head and tail cells are made of the pseudonaturality cell of a unitor (the landed
`lunitInvNaturality`, `runitInvNaturality`, `Cattrace.Bicategory.Monoidal.NecklaceMoves`; `lunitNat`, `runitNat`), the interchange
`blockInterchange` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) of the box with the other event, and the pseudonaturality of
the associator at a box next to two identities, with the unit constraint of the tensor product: `zpAssocIdLeft`, `zpAssocIdRight`
for `a`, `zpAssocInvIdRight`, `zpAssocInvIdLeft` for `a•`.

Naturality:
* `zbLoMapSrcIso`, `zbLoMapSnkIso`, `zbUpMapSrcIso`, `zbUpMapSnkIso` — the maps of the zigzags on 2-cells of the events
  (`zbLoMapSrc`, … of `Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic`) for isomorphisms, with their `_hom` equations;
* in the event that the box enters, PROVED: `passLoSnk_natural_snk`, `passLoSrc_natural_src`, `passUpSnk_natural_snk`,
  `passUpSrc_natural_src` — coherence and the naturality of the tensorator (the landed `DualPair.tensorLeftComp_natural_left`,
  `DualPair.tensorLeftComp_natural_right`, `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`; `tensorRightComp_natural_left`,
  `tensorRightComp_natural_right`, `Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`);
* in the box, for the lower zigzag: STATED as two propositions `PassLoSnkNaturalBox`, `PassLoSrcNaturalBox`, and both PROVED:
  `passLoSnk_natural_box`, `passLoSrc_natural_box`, from
  `passLoHead_natural`, `passLoTail_natural`. Their steps: `zp_inv_square` (an inverse naturality square from the direct one, in
  any category), `zpAssocIdLeft_natural`, `zpAssocIdRight_natural`, and the landed `tensorIdLeft_inv_natural` (the inverse unit
  constraint `tensorIdLeft X Y s` is natural in `s`), `lunitInvNaturality_natural`, `assocNat_natural₃`
  (`Cattrace.Bicategory.Monoidal.SlotGenericCells`), `assocNat_natural` (`Cattrace.Bicategory.Monoidal.SlotRemovalSteps`),
  `runitNat_natural`, `tensorIdRight_natural`, `blockInterchange_natural_left`, `blockInterchange_natural_right`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ZigzagBraided

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ### The pseudonaturality of `a`, `a•` at a box next to two identities (with the unit constraint of `⊗`) -/

/-- `(U_{X⊗Y} ⊗ s) ⊙ a ≅ a ⊙ (U_X ⊗ (U_Y ⊗ s))`. -/
def zpAssocIdLeft (X Y : B) {Z Z' : B} (s : Z ⟶ Z') :
    (𝟙 (X ⊗ Y) ⊗ₘ s) ≫ assoc X Y Z' ≅ assoc X Y Z ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) :=
  whiskerRightIso (tensorIdLeft X Y s).symm (assoc X Y Z') ≪≫ assocNat (𝟙 X) (𝟙 Y) s

/-- `((s ⊗ U_X) ⊗ U_Y) ⊙ a ≅ a ⊙ (s ⊗ U_{X⊗Y})`. -/
def zpAssocIdRight {Z Z' : B} (s : Z ⟶ Z') (X Y : B) :
    ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) ≫ assoc Z' X Y ≅ assoc Z X Y ≫ (s ⊗ₘ 𝟙 (X ⊗ Y)) :=
  assocNat s (𝟙 X) (𝟙 Y) ≪≫ whiskerLeftIso (assoc Z X Y) (tensorIdRight s X Y)

/-- `(s ⊗ U_{X⊗Y}) ⊙ a• ≅ a• ⊙ ((s ⊗ U_X) ⊗ U_Y)`. -/
def zpAssocInvIdRight {Z Z' : B} (s : Z ⟶ Z') (X Y : B) :
    (s ⊗ₘ 𝟙 (X ⊗ Y)) ≫ assocInv Z' X Y ≅ assocInv Z X Y ≫ ((s ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 Y) :=
  whiskerRightIso (tensorIdRight s X Y).symm (assocInv Z' X Y) ≪≫ assocInvNat s (𝟙 X) (𝟙 Y)

/-- `(U_X ⊗ (U_Y ⊗ s)) ⊙ a• ≅ a• ⊙ (U_{X⊗Y} ⊗ s)`. -/
def zpAssocInvIdLeft (X Y : B) {Z Z' : B} (s : Z ⟶ Z') :
    (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ assocInv X Y Z' ≅ assocInv X Y Z ≫ (𝟙 (X ⊗ Y) ⊗ₘ s) :=
  assocInvNat (𝟙 X) (𝟙 Y) s ≪≫ whiskerLeftIso (assocInv X Y Z) (tensorIdLeft X Y s)

variable {A A' : B}

/-! ### Lower zigzag -/

/-- The box through the head of the lower zigzag: `f ⊙ (L• ⊙ (c ⊗ U_A) ⊙ a) ≅ (L• ⊙ (c ⊗ U_A) ⊙ a) ⊙ (U_A ⊗ (U_{A'} ⊗ f))`. -/
def passLoHead (f : A ⟶ A) (c : unitObj B ⟶ A ⊗ A') :
    f ≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≅
      (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) :=
  Iso.refl (f ≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A)) ≪⊗≫
    whiskerRightIso (lunitInvNaturality f) ((c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≪⊗≫
    whiskerLeftIso (lunitInv A) (whiskerRightIso (blockInterchange c f) (assoc A A' A)) ≪⊗≫
    whiskerLeftIso (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) (zpAssocIdLeft A A' f) ≪⊗≫
    Iso.refl ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)))

/-- **(LS)** The box from the front into the sink of the lower zigzag: `f ⊙ Z(c, e) ≅ Z(c, (U_{A'} ⊗ f) ⊙ e)`. -/
def passLoSnk (f : A ⟶ A) (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) :
    f ≫ MonoidalBicategory.triangleOneCell c e ≅ MonoidalBicategory.triangleOneCell c ((𝟙 A' ⊗ₘ f) ≫ e) :=
  Iso.refl (f ≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ≪⊗≫
    whiskerRightIso (passLoHead f c) ((𝟙 A ⊗ₘ e) ≫ runit A) ≪⊗≫
    whiskerLeftIso (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A)
      (whiskerRightIso (tensorLeftComp A (𝟙 A' ⊗ₘ f) e) (runit A)) ≪⊗≫
    Iso.refl (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ f) ≫ e)) ≫ runit A)

/-- The box through the tail of the lower zigzag, backwards: `(a ⊙ (U_A ⊗ e) ⊙ R) ⊙ f ≅ ((f ⊗ U_{A'}) ⊗ U_A) ⊙ (a ⊙ (U_A ⊗ e) ⊙ R)`. -/
def passLoTail (e : A' ⊗ A ⟶ unitObj B) (f : A ⟶ A) :
    (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ≫ f ≅
      ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) :=
  Iso.refl ((assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ≫ f) ≪⊗≫
    whiskerLeftIso (assoc A A' A ≫ (𝟙 A ⊗ₘ e)) (runitNat f).symm ≪⊗≫
    whiskerLeftIso (assoc A A' A) (whiskerRightIso (blockInterchange f e) (runit A)) ≪⊗≫
    whiskerRightIso (zpAssocIdRight f A' A).symm ((𝟙 A ⊗ₘ e) ≫ runit A) ≪⊗≫
    Iso.refl (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A))

/-- **(LC)** The box from the back into the source of the lower zigzag: `Z(c, e) ⊙ f ≅ Z(c ⊙ (f ⊗ U_{A'}), e)`. -/
def passLoSrc (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) (f : A ⟶ A) :
    MonoidalBicategory.triangleOneCell c e ≫ f ≅ MonoidalBicategory.triangleOneCell (c ≫ (f ⊗ₘ 𝟙 A')) e :=
  Iso.refl ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ≫ f) ≪⊗≫
    whiskerLeftIso (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) (passLoTail e f) ≪⊗≫
    whiskerLeftIso (lunitInv A)
      (whiskerRightIso (tensorRightComp c (f ⊗ₘ 𝟙 A') A) (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ≪⊗≫
    Iso.refl (lunitInv A ≫ ((c ≫ (f ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)

/-! ### Upper zigzag -/

/-- The box through the head of the upper zigzag: `f ⊙ (R• ⊙ (U_A ⊗ c) ⊙ a•) ≅ (R• ⊙ (U_A ⊗ c) ⊙ a•) ⊙ ((f ⊗ U_{A'}) ⊗ U_A)`. -/
def passUpHead (f : A ⟶ A) (c : unitObj B ⟶ A' ⊗ A) :
    f ≫ (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ≅
      (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ≫ ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) :=
  Iso.refl (f ≫ (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A)) ≪⊗≫
    whiskerRightIso (runitInvNaturality f) ((𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ≪⊗≫
    whiskerLeftIso (runitInv A) (whiskerRightIso (blockInterchange f c).symm (assocInv A A' A)) ≪⊗≫
    whiskerLeftIso (runitInv A ≫ (𝟙 A ⊗ₘ c)) (zpAssocInvIdRight f A' A) ≪⊗≫
    Iso.refl ((runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ≫ ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A))

/-- **(US)** The box from the front into the sink of the upper zigzag: `f ⊙ Z°(c, e) ≅ Z°(c, (f ⊗ U_{A'}) ⊙ e)`. -/
def passUpSnk (f : A ⟶ A) (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) :
    f ≫ MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≅
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c ((f ⊗ₘ 𝟙 A') ≫ e) :=
  Iso.refl (f ≫ (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    whiskerRightIso (passUpHead f c) ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
    whiskerLeftIso (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A)
      (whiskerRightIso (tensorRightComp (f ⊗ₘ 𝟙 A') e A) (lunit A)) ≪⊗≫
    Iso.refl (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (((f ⊗ₘ 𝟙 A') ≫ e) ⊗ₘ 𝟙 A) ≫ lunit A)

/-- The box through the tail of the upper zigzag, backwards: `(a• ⊙ (e ⊗ U_A) ⊙ L) ⊙ f ≅ (U_A ⊗ (U_{A'} ⊗ f)) ⊙ (a• ⊙ (e ⊗ U_A) ⊙ L)`. -/
def passUpTail (e : A ⊗ A' ⟶ unitObj B) (f : A ⟶ A) :
    (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≫ f ≅
      (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) ≫ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) :=
  Iso.refl ((assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≫ f) ≪⊗≫
    whiskerLeftIso (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A)) (lunitNat f).symm ≪⊗≫
    whiskerLeftIso (assocInv A A' A) (whiskerRightIso (blockInterchange e f).symm (lunit A)) ≪⊗≫
    whiskerRightIso (zpAssocInvIdLeft A A' f).symm ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≪⊗≫
    Iso.refl ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) ≫ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A))

/-- **(UC)** The box from the back into the source of the upper zigzag: `Z°(c, e) ⊙ f ≅ Z°(c ⊙ (U_{A'} ⊗ f), e)`. -/
def passUpSrc (c : unitObj B ⟶ A' ⊗ A) (e : A ⊗ A' ⟶ unitObj B) (f : A ⟶ A) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≫ f ≅
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) (c ≫ (𝟙 A' ⊗ₘ f)) e :=
  Iso.refl ((runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≫ f) ≪⊗≫
    whiskerLeftIso (runitInv A ≫ (𝟙 A ⊗ₘ c)) (passUpTail e f) ≪⊗≫
    whiskerLeftIso (runitInv A)
      (whiskerRightIso (tensorLeftComp A c (𝟙 A' ⊗ₘ f)) (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    Iso.refl (runitInv A ≫ (𝟙 A ⊗ₘ (c ≫ (𝟙 A' ⊗ₘ f))) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)

/-! ### The event maps on isomorphisms -/

/-- `zbLoMapSrc` on an isomorphism of the source. -/
def zbLoMapSrcIso {ĉ ĉ' : unitObj B ⟶ A ⊗ A'} (δ : ĉ ≅ ĉ') (ê : A' ⊗ A ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCell ĉ ê ≅ MonoidalBicategory.triangleOneCell ĉ' ê :=
  whiskerLeftIso (lunitInv A)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod δ (Iso.refl (𝟙 A)))) (assoc A A' A ≫ (𝟙 A ⊗ₘ ê) ≫ runit A))

theorem zbLoMapSrcIso_hom {ĉ ĉ' : unitObj B ⟶ A ⊗ A'} (δ : ĉ ≅ ĉ') (ê : A' ⊗ A ⟶ unitObj B) :
    (zbLoMapSrcIso δ ê).hom = zbLoMapSrc δ.hom ê := rfl

/-- `zbLoMapSnk` on an isomorphism of the sink. -/
def zbLoMapSnkIso (ĉ : unitObj B ⟶ A ⊗ A') {ê ê' : A' ⊗ A ⟶ unitObj B} (φ : ê ≅ ê') :
    MonoidalBicategory.triangleOneCell ĉ ê ≅ MonoidalBicategory.triangleOneCell ĉ ê' :=
  whiskerLeftIso (lunitInv A) (whiskerLeftIso (ĉ ⊗ₘ 𝟙 A) (whiskerLeftIso (assoc A A' A)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) φ)) (runit A))))

theorem zbLoMapSnkIso_hom (ĉ : unitObj B ⟶ A ⊗ A') {ê ê' : A' ⊗ A ⟶ unitObj B} (φ : ê ≅ ê') :
    (zbLoMapSnkIso ĉ φ).hom = zbLoMapSnk ĉ φ.hom := rfl

/-- `zbUpMapSrc` on an isomorphism of the source. -/
def zbUpMapSrcIso {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ≅ c') (e : A ⊗ A' ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≅
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c' e :=
  whiskerLeftIso (runitInv A)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A)) γ)) (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A))

theorem zbUpMapSrcIso_hom {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ≅ c') (e : A ⊗ A' ⟶ unitObj B) :
    (zbUpMapSrcIso γ e).hom = zbUpMapSrc γ.hom e := rfl

/-- `zbUpMapSnk` on an isomorphism of the sink. -/
def zbUpMapSnkIso (c : unitObj B ⟶ A' ⊗ A) {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ≅ e') :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e ≅
      MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c e' :=
  whiskerLeftIso (runitInv A) (whiskerLeftIso (𝟙 A ⊗ₘ c) (whiskerLeftIso (assocInv A A' A)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ε (Iso.refl (𝟙 A)))) (lunit A))))

theorem zbUpMapSnkIso_hom (c : unitObj B ⟶ A' ⊗ A) {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ≅ e') :
    (zbUpMapSnkIso c ε).hom = zbUpMapSnk c ε.hom := rfl

/-! ### Naturality in the event that the box enters (proved) -/

/-- (LS) is natural in the sink. -/
theorem passLoSnk_natural_snk (f : A ⟶ A) (c : unitObj B ⟶ A ⊗ A') {e e' : A' ⊗ A ⟶ unitObj B} (ε : e ⟶ e') :
    f ◁ zbLoMapSnk c ε ≫ (passLoSnk f c e').hom = (passLoSnk f c e).hom ≫ zbLoMapSnk c ((𝟙 A' ⊗ₘ f) ◁ ε) := by
  have ht := MonoidalBicategory.DualPair.tensorLeftComp_natural_right A (𝟙 A' ⊗ₘ f) ε
  calc f ◁ zbLoMapSnk c ε ≫ (passLoSnk f c e').hom
      = 𝟙 _ ⊗≫ ((f ≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ε) ▷ runit A) ≫
            (passLoHead f c).hom ▷ ((𝟙 A ⊗ₘ e') ≫ runit A)) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁ ((tensorLeftComp A (𝟙 A' ⊗ₘ f) e').hom ▷ runit A) ⊗≫
          𝟙 (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ f) ≫ e')) ≫ runit A) := by
        unfold zbLoMapSnk passLoSnk
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((passLoHead f c).hom ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ≫
            ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f))) ◁
              ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ε) ▷ runit A)) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁ ((tensorLeftComp A (𝟙 A' ⊗ₘ f) e').hom ▷ runit A) ⊗≫
          𝟙 (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ f) ≫ e')) ≫ runit A) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (passLoHead f c).hom ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁
            (((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ε) ≫ (tensorLeftComp A (𝟙 A' ⊗ₘ f) e').hom) ▷ runit A) ⊗≫
          𝟙 (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ f) ≫ e')) ≫ runit A) := by
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbLoMapSnk passLoSnk
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- (LC) is natural in the source. -/
theorem passLoSrc_natural_src {c c' : unitObj B ⟶ A ⊗ A'} (γ : c ⟶ c') (e : A' ⊗ A ⟶ unitObj B) (f : A ⟶ A) :
    zbLoMapSrc γ e ▷ f ≫ (passLoSrc c' e f).hom = (passLoSrc c e f).hom ≫ zbLoMapSrc (γ ▷ (f ⊗ₘ 𝟙 A')) e := by
  have ht := tensorRightComp_natural_left γ (f ⊗ₘ 𝟙 A') A
  calc zbLoMapSrc γ e ▷ f ≫ (passLoSrc c' e f).hom
      = 𝟙 _ ⊗≫ ((lunitInv A ◁ (tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A))) ▷ ((assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ≫ f) ≫
            (lunitInv A ≫ (c' ⊗ₘ 𝟙 A)) ◁ (passLoTail e f).hom) ⊗≫
          lunitInv A ◁ ((tensorRightComp c' (f ⊗ₘ 𝟙 A') A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ (f ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) := by
        unfold zbLoMapSrc passLoSrc
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (passLoTail e f).hom ≫
            (lunitInv A ◁ (tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A))) ▷
              (((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A))) ⊗≫
          lunitInv A ◁ ((tensorRightComp c' (f ⊗ₘ 𝟙 A') A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ (f ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (passLoTail e f).hom ⊗≫
          lunitInv A ◁ (((tensorFun B).map₂ (γ ×ₘ 𝟙 (𝟙 A)) ▷ ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (tensorRightComp c' (f ⊗ₘ 𝟙 A') A).hom) ▷
            (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c' ≫ (f ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) := by
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbLoMapSrc passLoSrc
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- (US) is natural in the sink. -/
theorem passUpSnk_natural_snk (f : A ⟶ A) (c : unitObj B ⟶ A' ⊗ A) {e e' : A ⊗ A' ⟶ unitObj B} (ε : e ⟶ e') :
    f ◁ zbUpMapSnk c ε ≫ (passUpSnk f c e').hom = (passUpSnk f c e).hom ≫ zbUpMapSnk c ((f ⊗ₘ 𝟙 A') ◁ ε) := by
  have ht := tensorRightComp_natural_right (f ⊗ₘ 𝟙 A') ε A
  calc f ◁ zbUpMapSnk c ε ≫ (passUpSnk f c e').hom
      = 𝟙 _ ⊗≫ ((f ≫ (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A)) ◁ ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A) ≫
            (passUpHead f c).hom ▷ ((e' ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗≫
          (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ◁ ((tensorRightComp (f ⊗ₘ 𝟙 A') e' A).hom ▷ lunit A) ⊗≫
          𝟙 (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (((f ⊗ₘ 𝟙 A') ≫ e') ⊗ₘ 𝟙 A) ≫ lunit A) := by
        unfold zbUpMapSnk passUpSnk
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((passUpHead f c).hom ▷ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ≫
            ((runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ≫ ((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A)) ◁
              ((tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ▷ lunit A)) ⊗≫
          (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ◁ ((tensorRightComp (f ⊗ₘ 𝟙 A') e' A).hom ▷ lunit A) ⊗≫
          𝟙 (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (((f ⊗ₘ 𝟙 A') ≫ e') ⊗ₘ 𝟙 A) ≫ lunit A) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (passUpHead f c).hom ▷ ((e ⊗ₘ 𝟙 A) ≫ lunit A) ⊗≫
          (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A) ◁
            ((((f ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ◁ (tensorFun B).map₂ (ε ×ₘ 𝟙 (𝟙 A)) ≫ (tensorRightComp (f ⊗ₘ 𝟙 A') e' A).hom) ▷ lunit A) ⊗≫
          𝟙 (runitInv A ≫ (𝟙 A ⊗ₘ c) ≫ assocInv A A' A ≫ (((f ⊗ₘ 𝟙 A') ≫ e') ⊗ₘ 𝟙 A) ≫ lunit A) := by
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbUpMapSnk passUpSnk
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- (UC) is natural in the source. -/
theorem passUpSrc_natural_src {c c' : unitObj B ⟶ A' ⊗ A} (γ : c ⟶ c') (e : A ⊗ A' ⟶ unitObj B) (f : A ⟶ A) :
    zbUpMapSrc γ e ▷ f ≫ (passUpSrc c' e f).hom = (passUpSrc c e f).hom ≫ zbUpMapSrc (γ ▷ (𝟙 A' ⊗ₘ f)) e := by
  have ht := MonoidalBicategory.DualPair.tensorLeftComp_natural_left A γ (𝟙 A' ⊗ₘ f)
  calc zbUpMapSrc γ e ▷ f ≫ (passUpSrc c' e f).hom
      = 𝟙 _ ⊗≫ ((runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ γ)) ▷ ((assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) ≫ f) ≫
            (runitInv A ≫ (𝟙 A ⊗ₘ c')) ◁ (passUpTail e f).hom) ⊗≫
          runitInv A ◁ ((tensorLeftComp A c' (𝟙 A' ⊗ₘ f)).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗≫
          𝟙 (runitInv A ≫ (𝟙 A ⊗ₘ (c' ≫ (𝟙 A' ⊗ₘ f))) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) := by
        unfold zbUpMapSrc passUpSrc
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ ((runitInv A ≫ (𝟙 A ⊗ₘ c)) ◁ (passUpTail e f).hom ≫
            (runitInv A ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ γ)) ▷
              ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) ≫ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A))) ⊗≫
          runitInv A ◁ ((tensorLeftComp A c' (𝟙 A' ⊗ₘ f)).hom ▷ (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗≫
          𝟙 (runitInv A ≫ (𝟙 A ⊗ₘ (c' ≫ (𝟙 A' ⊗ₘ f))) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (runitInv A ≫ (𝟙 A ⊗ₘ c)) ◁ (passUpTail e f).hom ⊗≫
          runitInv A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ γ) ▷ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f)) ≫ (tensorLeftComp A c' (𝟙 A' ⊗ₘ f)).hom) ▷
            (assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A)) ⊗≫
          𝟙 (runitInv A ≫ (𝟙 A ⊗ₘ (c' ≫ (𝟙 A' ⊗ₘ f))) ≫ assocInv A A' A ≫ (e ⊗ₘ 𝟙 A) ≫ lunit A) := by
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbUpMapSrc passUpSrc
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-! ### Naturality in the box (statements) -/

/-- (LS) is natural in the box: for `φ : f ⟶ f'`, `(φ ▷ Z(c, e)) ; (LS)_{f'} = (LS)_f ; Z(c, (U_{A'} ⊗ φ) ▷ e)`. -/
def PassLoSnkNaturalBox {f f' : A ⟶ A} (φ : f ⟶ f') (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) : Prop :=
  φ ▷ MonoidalBicategory.triangleOneCell c e ≫ (passLoSnk f' c e).hom =
    (passLoSnk f c e).hom ≫ zbLoMapSnk c ((tensorFun B).map₂ (𝟙 (𝟙 A') ×ₘ φ) ▷ e)

/-- (LC) is natural in the box: for `φ : f ⟶ f'`, `(Z(c, e) ◁ φ) ; (LC)_{f'} = (LC)_f ; Z(c ◁ (φ ⊗ U_{A'}), e)`. -/
def PassLoSrcNaturalBox (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) {f f' : A ⟶ A} (φ : f ⟶ f') : Prop :=
  MonoidalBicategory.triangleOneCell c e ◁ φ ≫ (passLoSrc c e f').hom =
    (passLoSrc c e f).hom ≫ zbLoMapSrc (c ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 A'))) e

/-! ### Naturality in the box, lower zigzag (proved) -/

omit [SymmetricMonoidalBicategoryWeak B] in
/-- A formal step, in any category: an inverse naturality square from the direct one. -/
theorem zp_inv_square {C : Type*} [Category C] {x y x' y' : C} {t : x ≅ y} {t' : x' ≅ y'} {m : x ⟶ x'} {n : y ⟶ y'}
    (h : m ≫ t'.hom = t.hom ≫ n) : n ≫ t'.inv = t.inv ≫ m :=
  (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 h.symm))

section UnitConstraint

variable (X Y : B) {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s')

/-- `zpAssocIdLeft` is natural in the box. -/
theorem zpAssocIdLeft_natural :
    (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ η) ▷ assoc X Y W ≫ (zpAssocIdLeft X Y s').hom =
      (zpAssocIdLeft X Y s).hom ≫
        assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ η)) := by
  have h1 := tensorIdLeft_inv_natural X Y η
  have h2 := assocNat_natural₃ (𝟙 X) (𝟙 Y) η
  unfold zpAssocIdLeft
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [← Bicategory.comp_whiskerRight_assoc, h1, Bicategory.comp_whiskerRight_assoc, h2, Category.assoc]

/-- `zpAssocIdRight` is natural in the box. -/
theorem zpAssocIdRight_natural :
    (tensorFun B).map₂ ((tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 X)) ×ₘ 𝟙 (𝟙 Y)) ▷ assoc W X Y ≫ (zpAssocIdRight s' X Y).hom =
      (zpAssocIdRight s X Y).hom ≫ assoc Z X Y ◁ (tensorFun B).map₂ (η ×ₘ 𝟙 (𝟙 (X ⊗ Y))) := by
  have h2 := assocNat_natural η (𝟙 (𝟙 X)) (𝟙 (𝟙 Y))
  rw [show (𝟙 (𝟙 X) ×ₘ 𝟙 (𝟙 Y) : (𝟙 X, 𝟙 Y) ⟶ (𝟙 X, 𝟙 Y)) = 𝟙 (𝟙 X, 𝟙 Y) from rfl, PrelaxFunctor.map₂_id] at h2
  have h3 := tensorIdRight_natural η X Y
  unfold zpAssocIdRight
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [reassoc_of% h2, ← Bicategory.whiskerLeft_comp, h3, Bicategory.whiskerLeft_comp, Category.assoc]

end UnitConstraint

/-- The box through the head of the lower zigzag is natural in the box. -/
theorem passLoHead_natural {f f' : A ⟶ A} (φ : f ⟶ f') (c : unitObj B ⟶ A ⊗ A') :
    φ ▷ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (passLoHead f' c).hom =
      (passLoHead f c).hom ≫
        (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A') ×ₘ φ)) := by
  have h1 := lunitInvNaturality_natural φ
  have h2 := blockInterchange_natural_right c φ
  have h3 := zpAssocIdLeft_natural A A' φ
  calc φ ▷ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (passLoHead f' c).hom
      = 𝟙 _ ⊗≫ (φ ▷ lunitInv A ≫ (lunitInvNaturality f').hom) ▷ ((c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ⊗≫
          lunitInv A ◁ ((blockInterchange c f').hom ▷ assoc A A' A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zpAssocIdLeft A A' f').hom ⊗≫
          𝟙 ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f'))) := by
        unfold passLoHead
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInvNaturality f).hom ▷ ((c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ⊗≫
          lunitInv A ◁ (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ) ▷ (c ⊗ₘ 𝟙 A) ≫ (blockInterchange c f').hom) ▷
            assoc A A' A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (zpAssocIdLeft A A' f').hom ⊗≫
          𝟙 ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f'))) := by
        rw [h1]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInvNaturality f).hom ▷ ((c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ⊗≫
          lunitInv A ◁ ((blockInterchange c f).hom ▷ assoc A A' A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁
            ((tensorFun B).map₂ (𝟙 (𝟙 (A ⊗ A')) ×ₘ φ) ▷ assoc A A' A ≫ (zpAssocIdLeft A A' f').hom) ⊗≫
          𝟙 ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ f'))) := by
        rw [h2]
        bicategory
    _ = _ := by
        rw [h3]
        unfold passLoHead
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- **(LS) is natural in the box.** -/
theorem passLoSnk_natural_box {f f' : A ⟶ A} (φ : f ⟶ f') (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) :
    PassLoSnkNaturalBox φ c e := by
  have hh := passLoHead_natural φ c
  have ht := MonoidalBicategory.DualPair.tensorLeftComp_natural_left A
    ((tensorFun B).map₂ (𝟙 (𝟙 A') ×ₘ φ) : 𝟙 A' ⊗ₘ f ⟶ 𝟙 A' ⊗ₘ f') e
  unfold PassLoSnkNaturalBox
  calc φ ▷ MonoidalBicategory.triangleOneCell c e ≫ (passLoSnk f' c e).hom
      = 𝟙 _ ⊗≫ (φ ▷ (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ≫ (passLoHead f' c).hom) ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁ ((tensorLeftComp A (𝟙 A' ⊗ₘ f') e).hom ▷ runit A) ⊗≫
          𝟙 (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ f') ≫ e)) ≫ runit A) := by
        unfold passLoSnk
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ (passLoHead f c).hom ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ⊗≫
          (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A) ◁
            (((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A') ×ₘ φ)) ▷ (𝟙 A ⊗ₘ e) ≫
              (tensorLeftComp A (𝟙 A' ⊗ₘ f') e).hom) ▷ runit A) ⊗≫
          𝟙 (lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ f') ≫ e)) ≫ runit A) := by
        rw [hh]
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbLoMapSnk passLoSnk
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- The box through the tail of the lower zigzag is natural in the box. -/
theorem passLoTail_natural (e : A' ⊗ A ⟶ unitObj B) {f f' : A ⟶ A} (φ : f ⟶ f') :
    (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ◁ φ ≫ (passLoTail e f').hom =
      (passLoTail e f).hom ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 A')) ×ₘ 𝟙 (𝟙 A)) ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) := by
  have h1 : runit A ◁ φ ≫ (runitNat f').inv =
      (runitNat f).inv ≫ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit A :=
    zp_inv_square (runitNat_natural φ)
  have h2 := blockInterchange_natural_left φ e
  have h3 : assoc A A' A ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ≫ (zpAssocIdRight f' A' A).inv =
      (zpAssocIdRight f A' A).inv ≫
        (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 A')) ×ₘ 𝟙 (𝟙 A)) ▷ assoc A A' A :=
    zp_inv_square (zpAssocIdRight_natural A' A φ)
  calc (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ◁ φ ≫ (passLoTail e f').hom
      = 𝟙 _ ⊗≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e)) ◁ (runit A ◁ φ ≫ (runitNat f').inv) ⊗≫
          assoc A A' A ◁ ((blockInterchange f' e).hom ▷ runit A) ⊗≫
          (zpAssocIdRight f' A' A).inv ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) := by
        unfold passLoTail
        simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e)) ◁ (runitNat f).inv ⊗≫
          assoc A A' A ◁ (((𝟙 A ⊗ₘ e) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ≫ (blockInterchange f' e).hom) ▷ runit A) ⊗≫
          (zpAssocIdRight f' A' A).inv ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) := by
        rw [h1]
        bicategory
    _ = 𝟙 _ ⊗≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e)) ◁ (runitNat f).inv ⊗≫
          assoc A A' A ◁ ((blockInterchange f e).hom ▷ runit A) ⊗≫
          (assoc A A' A ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ≫ (zpAssocIdRight f' A' A).inv) ▷ ((𝟙 A ⊗ₘ e) ≫ runit A) ⊗≫
          𝟙 (((f' ⊗ₘ 𝟙 A') ⊗ₘ 𝟙 A) ≫ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) := by
        rw [h2]
        bicategory
    _ = _ := by
        rw [h3]
        unfold passLoTail
        simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

/-- **(LC) is natural in the box.** -/
theorem passLoSrc_natural_box (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) {f f' : A ⟶ A} (φ : f ⟶ f') :
    PassLoSrcNaturalBox c e φ := by
  have hh := passLoTail_natural e φ
  have ht := tensorRightComp_natural_right c ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 A')) : f ⊗ₘ 𝟙 A' ⟶ f' ⊗ₘ 𝟙 A') A
  unfold PassLoSrcNaturalBox
  calc MonoidalBicategory.triangleOneCell c e ◁ φ ≫ (passLoSrc c e f').hom
      = 𝟙 _ ⊗≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ ((assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ◁ φ ≫ (passLoTail e f').hom) ⊗≫
          lunitInv A ◁ ((tensorRightComp c (f' ⊗ₘ 𝟙 A') A).hom ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ (f' ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) := by
        unfold passLoSrc
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory
    _ = 𝟙 _ ⊗≫ (lunitInv A ≫ (c ⊗ₘ 𝟙 A)) ◁ (passLoTail e f).hom ⊗≫
          lunitInv A ◁ (((c ⊗ₘ 𝟙 A) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 A')) ×ₘ 𝟙 (𝟙 A)) ≫
            (tensorRightComp c (f' ⊗ₘ 𝟙 A') A).hom) ▷ (assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A)) ⊗≫
          𝟙 (lunitInv A ≫ ((c ≫ (f' ⊗ₘ 𝟙 A')) ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) := by
        rw [hh]
        bicategory
    _ = _ := by
        rw [ht]
        unfold zbLoMapSrc passLoSrc
        simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, bicategoricalIsoComp]
        bicategory

end Cattrace.ZigzagBraided
