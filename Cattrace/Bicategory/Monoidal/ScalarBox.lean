import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.NecklaceMoves

/-!
# The scalar extraction `sc` (the data of N3) and its mirror — SHEAF G4 hand KW, 2026-12-02 (written in lean/.sandbox/G4/weak_instance_kit_KW/sc/)

REAL DEFINITIONS (no `sorry`), every cell a landed cell of the weak classes. No triangle 2-cell (`triangle`, `triangleDual`) occurs anywhere
in this file: `sc` is defined over RAW event 1-cells.

* `scalarBox s : X ⟶ X := R•_X ⊙ (U_X ⊗ s) ⊙ R_X` — the scalar `s ∈ B(I, I)` standing to the right of the strand `X`.
* `scalarBoxNat g s : scalarBox s ≫ g ≅ g ≫ scalarBox s` — the scalar box is central: `R_g⁻¹` (`runitNat`), the interchange of the blocks `g` and
  `s` (`blockInterchange`), `R•_g⁻¹` (`runitInvNaturality`).
* `scalarBoxUnit s : scalarBox (X := I) s ≅ s` — `υ_I⁻¹`, `L_s` (`lunitNat`), `υ_I` (`unitorsAgreeIso`), the counit of `R` at `I`.
* `scalarBoxTensorLeft X Y s : U_X ⊗ scalarBox_Y s ≅ scalarBox_{X⊗Y} s` — two tensorators (`tensorLeftComp`), Stay's `ρ` in both forms
  (`runitInvTensor`, `rightTwoUnitor`), the naturality of `a` at `(U_X, U_Y, s)` (`assocNat`), the unit constraint (`tensorIdLeft`).
* `scBoxEnd c e s f : c ⊙ ((f ⊙ scalarBox s) ⊗ U) ⊙ b ⊙ e ≅ (c ⊙ (f ⊗ U) ⊙ b ⊙ e) ⊙ s` — THE CORE: the tensorator (`tensorRightComp`), the
  pseudonaturality of `b` at `(scalarBox s, U_{S'})` (`braidNat` — the one strand the scalar crosses), `scalarBoxTensorLeft`, `scalarBoxNat e s`
  (out through the sink), `scalarBoxUnit`.
* `scBox c e s f g` — a scalar box BETWEEN two boxes (hand GS's type): `scalarBoxNat g s`, then `scBoxEnd`.
* `zigScalar c e s : Z(c, e ⊙ s) ≅ Z(c, e) ⊙ scalarBox s` — the tensorator (`tensorLeftComp A e s`) and the unit of `R` at `A`.
* `sc cS eS cR eR s N M : sh_{(cS,eS)}(N ⊙ Z(cR, eR ⊙ s) ⊙ M) ≅ sh_{(cS,eS)}(N ⊙ Z(cR, eR) ⊙ M) ⊙ s` — `zigScalar` in the box, then `scBox`.

MIRROR (upper word `c' ⊙ b_{A',A} ⊙ (X ⊗ U_{A'}) ⊙ e'`, a scalar-HEADED source `s ⊙ c'`): the SAME right scalar box arises
(`zigScalarUp : Z°(s ⊙ c', e') ≅ scalarBox s ⊙ Z°(c', e')`: the upper zigzag begins with `R•_A ⊙ (U_A ⊗ c')`), and it leaves to the LEFT through
`b_{A',A}` and the source: `scBoxHeadUp`, `scBoxUp`, `scUp`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ScalarBox

open Cattrace Cattrace.MonoidalBicategory Cattrace.BraidedMonoidalBicategory

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The scalar box `R•_X ⊙ (U_X ⊗ s) ⊙ R_X : X ⟶ X` of a scalar `s : I ⟶ I` (hand GS's `scalarBox`, the same text). -/
abbrev scalarBox {X : B} (s : unitObj B ⟶ unitObj B) : X ⟶ X :=
  runitInv X ≫ ((𝟙 X ⊗ₘ s) ≫ runit X)

/-- The counit of `R` at `X`, with its type stated on `runitInv`, `runit` (so that `≪⊗≫` reads it). -/
def rCounit (X : B) : runitInv X ≫ runit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X

/-- The unit of `R` at `X`, with its type stated on `runit`, `runitInv`. -/
def rUnit (X : B) : 𝟙 (X ⊗ unitObj B) ≅ runit X ≫ runitInv X := Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X

/-- The scalar box is central: `scalarBox s ⊙ g ≅ g ⊙ scalarBox s` for every 1-cell `g : X ⟶ Y`. -/
def scalarBoxNat {X Y : B} (g : X ⟶ Y) (s : unitObj B ⟶ unitObj B) :
    scalarBox s ≫ g ≅ g ≫ scalarBox s :=
  Iso.refl ((runitInv X ≫ ((𝟙 X ⊗ₘ s) ≫ runit X)) ≫ g) ≪⊗≫
    whiskerLeftIso (runitInv X) (whiskerLeftIso (𝟙 X ⊗ₘ s) (runitNat g).symm) ≪⊗≫
    whiskerLeftIso (runitInv X) (whiskerRightIso (blockInterchange g s) (runit Y)) ≪⊗≫
    whiskerRightIso (runitInvNaturality g).symm ((𝟙 Y ⊗ₘ s) ≫ runit Y) ≪⊗≫
    Iso.refl (g ≫ (runitInv Y ≫ ((𝟙 Y ⊗ₘ s) ≫ runit Y)))

/-- On the unit 0-cell the scalar box is the scalar: `R•_I ⊙ (U_I ⊗ s) ⊙ R_I ≅ s`. -/
def scalarBoxUnit (s : unitObj B ⟶ unitObj B) : scalarBox (X := unitObj B) s ≅ s :=
  Iso.refl (runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ s) ≫ runit (unitObj B))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ s) unitorsAgreeIso.symm) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (lunitNat s) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso unitorsAgreeIso s) ≪⊗≫
    whiskerRightIso (rCounit (unitObj B)) s ≪⊗≫
    Iso.refl s

/-- The scalar box under `U_X ⊗ −`: `U_X ⊗ scalarBox_Y s ≅ scalarBox_{X ⊗ Y} s` (the scalar stands to the right of both strands). -/
def scalarBoxTensorLeft (X Y : B) (s : unitObj B ⟶ unitObj B) :
    𝟙 X ⊗ₘ scalarBox (X := Y) s ≅ scalarBox (X := X ⊗ Y) s :=
  (tensorLeftComp X (runitInv Y) ((𝟙 Y ⊗ₘ s) ≫ runit Y)).symm ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ runitInv Y) (tensorLeftComp X (𝟙 Y ⊗ₘ s) (runit Y)).symm ≪⊗≫
    whiskerRightIso (runitInvTensor X Y) ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ s)) ≫ (𝟙 X ⊗ₘ runit Y)) ≪⊗≫
    whiskerLeftIso (runitInv (X ⊗ Y))
      (whiskerRightIso (assocNat (𝟙 X) (𝟙 Y) s).symm (𝟙 X ⊗ₘ runit Y)) ≪⊗≫
    whiskerLeftIso (runitInv (X ⊗ Y))
      (whiskerLeftIso ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ s) (rightTwoUnitor X Y).symm) ≪⊗≫
    whiskerLeftIso (runitInv (X ⊗ Y)) (whiskerRightIso (tensorIdLeft X Y s) (runit (X ⊗ Y))) ≪⊗≫
    Iso.refl (runitInv (X ⊗ Y) ≫ ((𝟙 (X ⊗ Y) ⊗ₘ s) ≫ runit (X ⊗ Y)))

/-- The lower zigzag at a scalar-tailed sink: `Z(c, e ⊙ s) ≅ Z(c, e) ⊙ scalarBox s`. -/
def zigScalar {A A' : B} (c : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCell c (e ≫ s) ≅ MonoidalBicategory.triangleOneCell c e ≫ scalarBox s :=
  whiskerLeftIso (lunitInv A) (whiskerLeftIso (c ⊗ₘ 𝟙 A) (whiskerLeftIso (assoc A A' A)
      (whiskerRightIso (tensorLeftComp A e s).symm (runit A)))) ≪⊗≫
    whiskerLeftIso (lunitInv A) (whiskerLeftIso (c ⊗ₘ 𝟙 A) (whiskerLeftIso (assoc A A' A)
      (whiskerLeftIso (𝟙 A ⊗ₘ e)
        (whiskerRightIso (rUnit A) ((𝟙 A ⊗ₘ s) ≫ runit A))))) ≪⊗≫
    Iso.refl ((lunitInv A ≫ (c ⊗ₘ 𝟙 A) ≫ assoc A A' A ≫ (𝟙 A ⊗ₘ e) ≫ runit A) ≫
      (runitInv A ≫ ((𝟙 A ⊗ₘ s) ≫ runit A)))

/-- The upper zigzag at a scalar-headed source: `Z°(s ⊙ c', e') ≅ scalarBox s ⊙ Z°(c', e')` (the SAME right scalar box). -/
def zigScalarUp {A A' : B} (c' : unitObj B ⟶ A' ⊗ A) (e' : A ⊗ A' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) (s ≫ c') e' ≅
      scalarBox s ≫ MonoidalBicategory.triangleOneCellDual (A := A') (A' := A) c' e' :=
  whiskerLeftIso (runitInv A)
      (whiskerRightIso (tensorLeftComp A s c').symm (assocInv A A' A ≫ (e' ⊗ₘ 𝟙 A) ≫ lunit A)) ≪⊗≫
    whiskerLeftIso (runitInv A) (whiskerLeftIso (𝟙 A ⊗ₘ s)
      (whiskerRightIso (rUnit A)
        ((𝟙 A ⊗ₘ c') ≫ assocInv A A' A ≫ (e' ⊗ₘ 𝟙 A) ≫ lunit A))) ≪⊗≫
    Iso.refl ((runitInv A ≫ ((𝟙 A ⊗ₘ s) ≫ runit A)) ≫
      (runitInv A ≫ (𝟙 A ⊗ₘ c') ≫ assocInv A A' A ≫ (e' ⊗ₘ 𝟙 A) ≫ lunit A))

end Monoidal

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-! ### Lower word -/

/-- The raw lower shadow word `c ⊙ ((X ⊗ U_{S'}) ⊙ (b_{S,S'} ⊙ e))` (CCL's `ShadowEvents.sh`, the same text). -/
abbrev shLo {S S' : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) (X : S ⟶ S) : unitObj B ⟶ unitObj B :=
  c ≫ ((X ⊗ₘ 𝟙 S') ≫ (braid S S' ≫ e))

/-- A 2-isomorphism in the box slot of the raw lower word. -/
def shLoMapIso {S S' : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) {X X' : S ⟶ S} (φ : X ≅ X') :
    shLo c e X ≅ shLo c e X' :=
  whiskerLeftIso c (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 S')))) (braid S S' ≫ e))

/-- THE CORE of the scalar extraction: a scalar box at the END of the box of a lower shadow word leaves the word to the right, through
the seam `b_{S,S'}` (it crosses the strand `S'`) and the sink. -/
def scBoxEnd {S S' : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) (f : S ⟶ S) :
    shLo c e (f ≫ scalarBox s) ≅ shLo c e f ≫ s :=
  whiskerLeftIso c (whiskerRightIso (tensorRightComp f (scalarBox s) S').symm (braid S S' ≫ e)) ≪⊗≫
    whiskerLeftIso c (whiskerLeftIso (f ⊗ₘ 𝟙 S')
      (whiskerRightIso (braidNat (scalarBox (X := S) s) (𝟙 S')) e)) ≪⊗≫
    whiskerLeftIso c (whiskerLeftIso (f ⊗ₘ 𝟙 S') (whiskerLeftIso (braid S S')
      (whiskerRightIso (scalarBoxTensorLeft S' S s) e))) ≪⊗≫
    whiskerLeftIso c (whiskerLeftIso (f ⊗ₘ 𝟙 S') (whiskerLeftIso (braid S S') (scalarBoxNat e s))) ≪⊗≫
    whiskerLeftIso c (whiskerLeftIso (f ⊗ₘ 𝟙 S') (whiskerLeftIso (braid S S')
      (whiskerLeftIso e (scalarBoxUnit s)))) ≪⊗≫
    Iso.refl ((c ≫ ((f ⊗ₘ 𝟙 S') ≫ (braid S S' ≫ e))) ≫ s)

/-- Hand GS's `scBox`: a scalar box BETWEEN two boxes of a lower shadow word, carried out to the right end. -/
def scBox {S S' X : B} (c : unitObj B ⟶ S ⊗ S') (e : S' ⊗ S ⟶ unitObj B) (s : unitObj B ⟶ unitObj B)
    (f : S ⟶ X) (g : X ⟶ S) :
    shLo c e (f ≫ (scalarBox s ≫ g)) ≅ shLo c e (f ≫ g) ≫ s :=
  shLoMapIso c e (whiskerLeftIso f (scalarBoxNat g s) ≪≫ (α_ f g (scalarBox s)).symm) ≪≫ scBoxEnd c e s (f ≫ g)

/-- THE SCALAR EXTRACTION `sc` (the data of N3), over raw events: the scalar tail of the sink `eR ⊙ s` inside the zigzag
`Z(cR, eR ⊙ s)` of the lower word of `(cS, eS)`, carried out to the right end of the word. An isomorphism. -/
def sc {R S R' S' : B} (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B)
    (cR : unitObj B ⟶ R ⊗ R') (eR : R' ⊗ R ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) (N : S ⟶ R) (M : R ⟶ S) :
    shLo cS eS (N ≫ (MonoidalBicategory.triangleOneCell cR (eR ≫ s) ≫ M)) ≅
      shLo cS eS (N ≫ (MonoidalBicategory.triangleOneCell cR eR ≫ M)) ≫ s :=
  shLoMapIso cS eS
      (whiskerLeftIso N (whiskerRightIso (zigScalar cR eR s) M ≪≫ α_ _ _ _) ≪≫ (α_ N _ _).symm) ≪≫
    scBox cS eS s (N ≫ MonoidalBicategory.triangleOneCell cR eR) M ≪≫
    whiskerRightIso (shLoMapIso cS eS (α_ N (MonoidalBicategory.triangleOneCell cR eR) M)) s

/-! ### Upper word (the mirror) -/

/-- The raw upper shadow word `c' ⊙ (b_{A',A} ⊙ ((X ⊗ U_{A'}) ⊙ e'))` (the upper `shadowFunctor`'s value, arbitrary events). -/
abbrev shUp {A A' : B} (c' : unitObj B ⟶ A' ⊗ A) (e' : A ⊗ A' ⟶ unitObj B) (X : A ⟶ A) : unitObj B ⟶ unitObj B :=
  c' ≫ (braid A' A ≫ ((X ⊗ₘ 𝟙 A') ≫ e'))

/-- A 2-isomorphism in the box slot of the raw upper word. -/
def shUpMapIso {A A' : B} (c' : unitObj B ⟶ A' ⊗ A) (e' : A ⊗ A' ⟶ unitObj B) {X X' : A ⟶ A} (φ : X ≅ X') :
    shUp c' e' X ≅ shUp c' e' X' :=
  whiskerLeftIso c' (whiskerLeftIso (braid A' A)
    (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod φ (Iso.refl (𝟙 A')))) e'))

/-- The core of the mirror: a scalar box at the HEAD of the box of an upper shadow word leaves the word to the LEFT, through the seam
`b_{A',A}` (it crosses the strand `A'`) and the source. -/
def scBoxHeadUp {A A' : B} (c' : unitObj B ⟶ A' ⊗ A) (e' : A ⊗ A' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) (g : A ⟶ A) :
    shUp c' e' (scalarBox s ≫ g) ≅ s ≫ shUp c' e' g :=
  whiskerLeftIso c' (whiskerLeftIso (braid A' A)
      (whiskerRightIso (tensorRightComp (scalarBox s) g A').symm e')) ≪⊗≫
    whiskerLeftIso c'
      (whiskerRightIso (braidNat (𝟙 A') (scalarBox (X := A) s)).symm ((g ⊗ₘ 𝟙 A') ≫ e')) ≪⊗≫
    whiskerLeftIso c'
      (whiskerRightIso (scalarBoxTensorLeft A' A s) (braid A' A ≫ ((g ⊗ₘ 𝟙 A') ≫ e'))) ≪⊗≫
    whiskerRightIso (scalarBoxNat c' s).symm (braid A' A ≫ ((g ⊗ₘ 𝟙 A') ≫ e')) ≪⊗≫
    whiskerRightIso (whiskerRightIso (scalarBoxUnit s) c') (braid A' A ≫ ((g ⊗ₘ 𝟙 A') ≫ e')) ≪⊗≫
    Iso.refl (s ≫ (c' ≫ (braid A' A ≫ ((g ⊗ₘ 𝟙 A') ≫ e'))))

/-- A scalar box BETWEEN two boxes of an upper shadow word, carried out to the left end. -/
def scBoxUp {A A' X : B} (c' : unitObj B ⟶ A' ⊗ A) (e' : A ⊗ A' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B)
    (f : A ⟶ X) (g : X ⟶ A) :
    shUp c' e' (f ≫ (scalarBox s ≫ g)) ≅ s ≫ shUp c' e' (f ≫ g) :=
  shUpMapIso c' e'
      ((α_ f (scalarBox s) g).symm ≪≫ whiskerRightIso (scalarBoxNat f s).symm g ≪≫ α_ (scalarBox s) f g) ≪≫
    scBoxHeadUp c' e' s (f ≫ g)

/-- THE MIRROR of `sc`: the scalar head of the source `s ⊙ c'R` inside the upper zigzag `Z°(s ⊙ c'R, e'R)` of the upper word of
`(c'S, e'S)`, carried out to the left end of the word. An isomorphism. -/
def scUp {R S R' S' : B} (c'S : unitObj B ⟶ S' ⊗ S) (e'S : S ⊗ S' ⟶ unitObj B)
    (c'R : unitObj B ⟶ R' ⊗ R) (e'R : R ⊗ R' ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) (N : S ⟶ R) (M : R ⟶ S) :
    shUp c'S e'S (N ≫ (MonoidalBicategory.triangleOneCellDual (A := R') (A' := R) (s ≫ c'R) e'R ≫ M)) ≅
      s ≫ shUp c'S e'S (N ≫ (MonoidalBicategory.triangleOneCellDual (A := R') (A' := R) c'R e'R ≫ M)) :=
  shUpMapIso c'S e'S (whiskerLeftIso N (whiskerRightIso (zigScalarUp c'R e'R s) M ≪≫ α_ _ _ _)) ≪≫
    scBoxUp c'S e'S s N (MonoidalBicategory.triangleOneCellDual (A := R') (A' := R) c'R e'R ≫ M)

/-! ### The types the direct route of big_square_weak uses, at a 2-dualizable datum -/

variable {A : B} (d : TwoDualizableData A) (s : unitObj B ⟶ unitObj B) (N M : A ⟶ A)

/-- GS's `scBox d s f g`, as an isomorphism. -/
example (f g : A ⟶ A) :
    d.coev ≫ (((f ≫ (scalarBox s ≫ g)) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≅
      (d.coev ≫ (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ s :=
  scBox d.coev d.ev s f g

/-- GS's `zigScalar d s`. -/
example : MonoidalBicategory.triangleOneCell d.coev (d.ev ≫ s) ≅ MonoidalBicategory.triangleOneCell d.coev d.ev ≫ scalarBox s :=
  zigScalar d.coev d.ev s

/-- GS's / IN's `sc d s N M` (the 2-cell is `(scD d s N M).hom`). -/
def scD :
    d.coev ≫ (((N ≫ (MonoidalBicategory.triangleOneCell d.coev (d.ev ≫ s) ≫ M)) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≅
      (d.coev ≫ (((N ≫ (d.T ≫ M)) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ s :=
  sc d.coev d.ev d.coev d.ev s N M

/-- The mirror at the datum: the upper word of `(E*, C*)`, the source `s ⊙ E*` in the inner upper zigzag. -/
def scUpD :
    d.evDual ≫ (braid d.dual A ≫ (((N ≫ (MonoidalBicategory.triangleOneCellDual (A := d.dual) (A' := A) (s ≫ d.evDual) d.coevDual ≫ M)) ⊗ₘ
        𝟙 d.dual) ≫ d.coevDual)) ≅
      s ≫ (d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ M)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) :=
  scUp d.evDual d.coevDual d.evDual d.coevDual s N M

end Braided

end Cattrace.ScalarBox
