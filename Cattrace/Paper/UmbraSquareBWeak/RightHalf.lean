import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperInnerSource
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Paper.UmbraSquareBWeak.Theta
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide

/-!
# The right column of `big_square_weak` through the raw upper rotation at a generalized source

Seven definitions and nine theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand TR2, 2026-12-02). The scalar extraction is a
variable 2-cell here and the two properties of the rotation are hypotheses: the module proves a chase, not the two properties.

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell, `U_X` an identity 1-cell, `b` the braiding, `ν` the syllepsis;
`d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events `C = d.coev`, `E = d.ev`, `E* = d.evDual`,
`C* = d.coevDual`, and `M N P : A ⟶ A`. `⟨−⟩ = d.sh`, `⟨⟨−⟩⟩ = d.dsh`, `⟨⟨−⟩ = d.csh`, `⟨−⟩⟩ = d.esh` are the four functors
`B(A, A) ⥤ B(I, I)` of `Cattrace.Paper.PenumbraFunctorsB`; `κ_csh = d.kappaCsh`, `λ_esh = d.lambdaEsh` (`Cattrace.Paper.PenumbraMapsB`);
`θ'` is `ShadowDatum.thetaUpper` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`) at the upper datum `d.upperShadowDatum`
(`Cattrace.Paper.ShadowEitherSide`), whose triangle is written `△°`; `γ_T` is the symmetry `β_` of `B(I, I)`; `a` an associator of
`B(A, A)`. For raw upper events `dR : ShadowEventsUpper R` (a dual, a source `I ⟶ R* ⊗ R`, a sink `R ⊗ R* ⟶ I`;
`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`), `sh°_{dR}(X) = dR.sh X` is the closed word, `Z°(dR) = dR.T` the upper zigzag,
`dR.withSource c'` the events with the source replaced, and
`Γ°(dR; dS; M, N) = ShadowEventsUpper.gammaUpper dR dS M N : sh°_{dR}(M ⊙ Z°(dS) ⊙ N) ≅ sh°_{dS}(N ⊙ Z°(dR) ⊙ M)` the rearrangement on raw
event 1-cells, called the raw upper rotation.

## The cells

* `upperEvents d` — the raw upper events `(A*, E*, C*)`. They are the events of `d.upperShadowDatum` (`upperShadowDatum_toEventsUpper`), and
  the library's `ShadowDatum.gammaUpper` at that datum is `Γ°` at `upperEvents d` (`gammaUpper_eq_upperEvents`); both by `rfl`.
* `genSource d f = C ⊙ ((f ⊗ U_{A*}) ⊙ b_{A,A*}) : I ⟶ A* ⊗ A` — the generalized source `G`; `genSourceEvents d f` — the events `(A*, G, C*)`.
* `shWord d f = C ⊙ ((f ⊗ U_{A*}) ⊙ (b_{A,A*} ⊙ E))` — the scalar `⟨f⟩` as a word (`shWord_eq : shWord d f = d.sh.obj f`, by `rfl`).
* `genSourceUnit d f : G ⟹ ⟨f⟩ ⊙ E*`, written `C_E` — a right unitor inverse, the unit `d.evUnit` of `E ⊣ E*` whiskered by `G`, three
  associators: the source with the scalar at its head.
* `kappaCshHeadUp d f g : ⟨⟨f ⊙ g⟩ ⟹ sh°_{(G, C*)}(g)`, written `pre°` — the inverse tensorator `(tensorRightComp f g A*)⁻¹`, then the
  inverse syllepsis `U ⟹ b_{A,A*} ⊙ b_{A*,A}` between the two tensor factors, then a re-bracketing: the steps that the docstring of
  `kappaCsh` (`Cattrace.Paper.PenumbraMapsB`) numbers [H1] and [H3].
* `ShadowEventsUpper.shHeadIso dR s X : sh°_{dR.withSource (s ⊙ c)}(X) ≅ s ⊙ sh°_{dR}(X)` for a scalar `s : I ⟶ I` and `c` the source of
  `dR` — one associator.

## The theorems

Write `G = genSource d M`, `Z° = Z°(upperEvents d)`.

* `kappaCsh_eq_sourceMap` — `κ_csh(M, N ⊙ Z° ⊙ P)` is `pre°` into `sh°_{(G, C*)}(N ⊙ Z° ⊙ P)`, then `C_E` whiskered at the place of the
  source (`ShadowEventsUpper.shSourceMapSrc`, `Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`), then `shHeadIso`. Proof: the
  definitions unfolded, then bicategorical coherence (the tactic `bicategory`).
* `rightColumn_eq_of_sourceRotation` — for ANY 2-cells `rotG : sh°_{(G, C*)}(N ⊙ Z° ⊙ P) ⟹ ⟨⟨P ⊙ Z°(G, C*) ⊙ N⟩⟩`, `rotHead` (the same
  type at the source `⟨M⟩ ⊙ E*` in the place of `G`) and `scUp : ⟨⟨P ⊙ Z°(⟨M⟩ ⊙ E*, C*) ⊙ N⟩⟩ ⟹ ⟨M⟩ ⊙ ⟨⟨P ⊙ Z° ⊙ N⟩⟩` with
  `hNat` — `C_E` at the source of the source word, then `rotHead`, equals `rotG`, then `C_E` at the source inside the zigzag of the target
  word (`ShadowEventsUpper.shSourceMapTgt`, the same module) — and
  `hN3` — `rotHead ; scUp` equals `shHeadIso` followed by `⟨M⟩ ◁ γ^{up}_{N,P}` (the library's `ShadowDatum.gammaUpper` at the upper datum):
  the right column `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` of `big_square_weak` equals
  `⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; rotG ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`, where
  `ins △°` inserts the triangle of the upper datum in front of `P` and `rem △°` removes it in front of `N`.
* `rightColumn_eq_rawRotation` — the instance `rotG = Γ°(G, C*; E*, C*; N, P)`, `rotHead = Γ°(⟨M⟩ ⊙ E*, C*; E*, C*; N, P)`. `hNat` is then
  the hypothesis `hN2 : ShadowEventsUpper.GammaUpperSourceSquare` — the naturality of `Γ°` in the source of its first pair along `C_E`
  (a proposition of `Cattrace.Bicategory.Monoidal.ShadowEvents.UpperSource`); `scUp` stays a variable (the defined cell of this type is
  `scUp` of `Cattrace.Bicategory.Monoidal.ScalarBox`) and `hN3` a hypothesis.
* `UmbraOfSymmetricMonoidal.bigSquare_right_eq_rawRotation` — the same at `d = data A` for `data : ∀ A, TwoDualizableDataWeak A`
  (`Cattrace.Bicategory.Monoidal.TwoDualizableWeak`), the left side written as the right side of `big_square_weak`
  (`Cattrace.Paper.UmbraSquareBWeak`) letter for letter.
* `rightColumn_chase` (any category) and `comp₃_whiskerLeft` (any bicategory) — the formal steps: the associativity of `≫`, and
  Mathlib's `whiskerLeft_comp` twice.

## Proof of the chase

`θ'` is the insertion of `△°`, then `γ^{up}`, then the removal — `thetaUpper_hom`
(`Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper`), which holds by `rfl` and is used through unification. The insertion under
`⟨M⟩ ◁ −` passes `κ_csh` by the landed `kappaCsh_natural_right` (`Cattrace.Paper.PenumbraMapsBNatural`); then
`kappaCsh_eq_sourceMap`, `hN3` read from right to left, and `hNat`.

## The class, the source, the consumers

Every statement binds `SymmetricMonoidalBicategoryWeak`, the class of `big_square_weak`, except the two formal steps. The right column
is the right side of the umbra axiom `eq:big_square` of Campbell–Ponto (Definition 5.3, condition (2)) as `big_square_weak` states
it; the form on the right is not in the paper: it is a step of the proof that compares the two columns directly
(`bigSquare_of_bridges`, `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`). The left column has the same treatment with a
generalized sink (`leftColumn_eq_of_sinkRotation`, `Cattrace.Paper.UmbraSquareBWeak.LeftHalf`). Consumers:
`Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar` (the scalar extraction becomes a defined cell) and
`Cattrace.Paper.UmbraSquareBWeak.RightHalfOfScalarHead` (the hypothesis `hN2` is discharged).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEventsUpper

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}

/-- A source with a SCALAR HEAD, re-bracketed: `sh°_{(s ⊙ C', E')}(X) ≅ s ⊙ sh°_{(C', E')}(X)` for `s : I ⟶ I` — the closed word with the
source `s ⊙ C'` is the scalar followed by the closed word with the source `C'`. One associator of `B`, no other cell. -/
def shHeadIso (dR : ShadowEventsUpper R) (s : unitObj B ⟶ unitObj B) (X : R ⟶ R) :
    (dR.withSource (s ≫ dR.coev)).sh X ≅ s ≫ dR.sh X :=
  α_ s dR.coev (braid dR.dual R ≫ ((X ⊗ₘ 𝟙 dR.dual) ≫ dR.ev))

end ShadowEventsUpper

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The raw events `(E*, C*)` of the upper shadow datum of `d` (the second shadow `⟨⟨−⟩⟩`). -/
abbrev upperEvents : ShadowEventsUpper A := ⟨d.dual, d.evDual, d.coevDual⟩

/-- The generalized source `G := C₁ ⊙ X_f ⊙ b : I ⟶ A* ⊗ A` (the mirror of the generalized sink `F`). -/
abbrev genSource (f : A ⟶ A) : unitObj B ⟶ d.dual ⊗ A := d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual)

/-- The raw events `(G, C*)`: the sink of the upper shadow with the generalized source. -/
abbrev genSourceEvents (f : A ⟶ A) : ShadowEventsUpper A := ⟨d.dual, genSource d f, d.coevDual⟩

/-- The scalar `⟨f⟩ = C ⊙ X_f ⊙ b ⊙ E` as its word (the value of the first shadow, by `rfl`: `shWord_eq`). -/
abbrev shWord (f : A ⟶ A) : unitObj B ⟶ unitObj B := d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))

/-- `shWord d f` is `⟨f⟩`. -/
theorem shWord_eq (f : A ⟶ A) : shWord d f = d.sh.obj f := rfl

/-- The events of the upper shadow datum of `d` are `upperEvents d`. -/
theorem upperShadowDatum_toEventsUpper : d.upperShadowDatum.toEventsUpper = upperEvents d := rfl

/-- The column's own upper rearrangement is the raw family at `(E*, C*)` (`rfl`). -/
theorem gammaUpper_eq_upperEvents :
    ShadowDatum.gammaUpper d.upperShadowDatum d.upperShadowDatum N P = ShadowEventsUpper.gammaUpper (upperEvents d) (upperEvents d) N P := rfl

/-- `C_E` as a 2-cell out of the generalized source: `G ⟹ ⟨f⟩ ⊙ E*` (`r°⁻¹`, the unit `C_E = d.evUnit` of `E ⊣ E*`, three associators):
the scalar-HEADED source. -/
def genSourceUnit (f : A ⟶ A) : genSource d f ⟶ shWord d f ≫ d.evDual :=
  (ρ_ (genSource d f)).inv ≫ genSource d f ◁ d.evUnit ≫ (α_ (genSource d f) d.ev d.evDual).inv ≫
    ((α_ d.coev ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual) d.ev).hom ≫
      d.coev ◁ (α_ (f ⊗ₘ 𝟙 d.dual) (braid A d.dual) d.ev).hom) ▷ d.evDual

/-- `[H1] ; [H3]` of `κ_csh(f, g)`, re-bracketed: from `⟨⟨f ⊙ g⟩` to the generalized upper shadow word
`sh°_{(G, C*)}(g) = G ⊙ b′ ⊙ X_g ⊙ C*` with `G = C₁ ⊙ X_f ⊙ b`. -/
def kappaCshHeadUp (f g : A ⟶ A) : d.csh.obj (f ≫ g) ⟶ (genSourceEvents d f).sh g :=
  d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
    𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual)) ≫ (braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))

omit [SymmetricMonoidalBicategoryWeak B] in
/-- Whiskering on the left by a 1-cell is compatible with a composite of three 2-cells (`Bicategory.whiskerLeft_comp` twice). -/
theorem comp₃_whiskerLeft {a b c : B} (s : a ⟶ b) {f₀ f₁ f₂ f₃ : b ⟶ c} (η₁ : f₀ ⟶ f₁) (η₂ : f₁ ⟶ f₂) (η₃ : f₂ ⟶ f₃) :
    s ◁ (η₁ ≫ η₂ ≫ η₃) = s ◁ η₁ ≫ s ◁ η₂ ≫ s ◁ η₃ := by
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]

/-- The chase of the right half, in any category (`leftColumn_chase` with a head cell `h`): with `θ' = i' ≫ g ≫ r` (`hθ`), the
square `κ₀ ≫ i' = c ≫ κ₁` (`hκ`), the factorization `κ₁ = pre ≫ src ≫ br` (`hs`), the square `src ≫ rotHead = rotG ≫ tgt` (`hNat`) and
`rotHead ≫ sc = br ≫ g` (`hN3`): `h ≫ κ₀ ≫ θ' ≫ t = h ≫ c ≫ pre ≫ rotG ≫ tgt ≫ sc ≫ r ≫ t`. Only the associativity of `≫` is used. -/
theorem rightColumn_chase {C : Type*} [Category C] {a₀ a a₁ x x' y y' b₀ b₁ b₂ b₃ z : C}
    {h : a₀ ⟶ a} {κ₀ : a ⟶ b₀} {θ' : b₀ ⟶ b₃} {t : b₃ ⟶ z} {i' : b₀ ⟶ b₁} {g : b₁ ⟶ b₂} {r : b₂ ⟶ b₃}
    {c : a ⟶ a₁} {κ₁ : a₁ ⟶ b₁} {pre : a₁ ⟶ x} {src : x ⟶ x'} {br : x' ⟶ b₁}
    {rotG : x ⟶ y} {tgt : y ⟶ y'} {rotHead : x' ⟶ y'} {sc : y' ⟶ b₂}
    (hθ : θ' = i' ≫ g ≫ r) (hκ : κ₀ ≫ i' = c ≫ κ₁) (hs : κ₁ = pre ≫ src ≫ br)
    (hNat : src ≫ rotHead = rotG ≫ tgt) (hN3 : rotHead ≫ sc = br ≫ g) :
    h ≫ κ₀ ≫ θ' ≫ t = h ≫ c ≫ pre ≫ rotG ≫ tgt ≫ sc ≫ r ≫ t := by
  subst hθ hs
  simp only [Category.assoc]
  rw [reassoc_of% hκ, ← reassoc_of% hN3, reassoc_of% hNat]

/-- `κ_csh(M, N ⊙ T° ⊙ P)` in the source form: `pre° = [H1] ; [H3]` into the generalized upper shadow word `sh°_{(G, C*)}(N ⊙ T° ⊙ P)`,
then `C_E` whiskered at the place of the source (`ShadowEventsUpper.shSourceMapSrc` at `φ = genSourceUnit d M : G ⟹ ⟨M⟩ ⊙ E*`), then the
re-bracketing `sh°_{(⟨M⟩ ⊙ E*, C*)}(X) ≅ ⟨M⟩ ⊙ ⟨⟨X⟩⟩` (`ShadowEventsUpper.shHeadIso`). The mirror of `kappaCsh_eq_sinkMap`. -/
theorem kappaCsh_eq_sourceMap :
    d.kappaCsh M (N ≫ ((upperEvents d).T ≫ P)) =
      kappaCshHeadUp d M (N ≫ ((upperEvents d).T ≫ P)) ≫
        ShadowEventsUpper.shSourceMapSrc (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P ≫
        ((upperEvents d).shHeadIso (shWord d M) (N ≫ ((upperEvents d).T ≫ P))).hom := by
  simp only [kappaCsh, kappaCshHeadUp, genSourceUnit, ShadowEventsUpper.shSourceMapSrc, ShadowEventsUpper.shHeadIso]
  bicategory

/-- **The right column of `big_square_weak`, for a rotation with two properties** (the chase of the direct route's right half; the mirror
of `leftColumn_eq_of_sinkRotation`). Let `G := C₁ ⊙ X_M ⊙ b` (`genSource d M`), `s := ⟨M⟩` (`shWord d M`) and
`C_E : G ⟹ s ⊙ E*` (`genSourceUnit d M`), `T° = Z°(E*, C*)`. Given

* `rotG : sh°_{(G, C*)}(N ⊙ T° ⊙ P) ⟶ ⟨⟨P ⊙ Z°(G, C*) ⊙ N⟩⟩` and
  `rotHead : sh°_{(s ⊙ E*, C*)}(N ⊙ T° ⊙ P) ⟶ ⟨⟨P ⊙ Z°(s ⊙ E*, C*) ⊙ N⟩⟩`, two 2-cells ("the rotation at the source `G`" and "at the source
  `s ⊙ E*`"),
* `scUp : ⟨⟨P ⊙ Z°(s ⊙ E*, C*) ⊙ N⟩⟩ ⟶ s ⊙ ⟨⟨P ⊙ T° ⊙ N⟩⟩`, a 2-cell ("the scalar `s` extracted from the upper zigzag while the zigzag is
  intact"),
* `hNat`: the rotation is natural in its source slot along `C_E` — `C_E` whiskered at the source of the source word, followed by
  `rotHead`, equals `rotG` followed by `C_E` whiskered at the source INSIDE the zigzag box of the target word;
* `hN3`: `rotHead` followed by `scUp` equals the re-bracketing `sh°_{(s ⊙ E*, C*)}(N ⊙ T° ⊙ P) ≅ s ⊙ ⟨⟨N ⊙ T° ⊙ P⟩⟩` followed by the column's
  own rearrangement `s ◁ γ^{up}_{N,P}` (the library's `gammaUpper` at the upper datum of `d`),

the right column `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` equals
`⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; rotG ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`.

Proof: `θ' = ⟨⟨ins △°⟩⟩ ; γ^{up} ; ⟨⟨rem △°⟩⟩` (`thetaUpper_hom`, by `rfl`); `⟨M⟩ ◁ ⟨⟨ins △°⟩⟩` passes `κ_csh` (`kappaCsh_natural_right`,
landed); `κ_csh(M, N ⊙ T° ⊙ P) = pre° ; (C_E at the source) ; (re-bracketing)` (`kappaCsh_eq_sourceMap`); `hN3` read from right to left;
`hNat`. -/
theorem rightColumn_eq_of_sourceRotation
    (rotG : (genSourceEvents d M).sh (N ≫ ((upperEvents d).T ≫ P)) ⟶ (upperEvents d).sh (P ≫ ((genSourceEvents d M).T ≫ N)))
    (rotHead : ((upperEvents d).withSource (shWord d M ≫ d.evDual)).sh (N ≫ ((upperEvents d).T ≫ P)) ⟶
      (upperEvents d).sh (P ≫ (((upperEvents d).withSource (shWord d M ≫ d.evDual)).T ≫ N)))
    (scUp : (upperEvents d).sh (P ≫ (((upperEvents d).withSource (shWord d M ≫ d.evDual)).T ≫ N)) ⟶
      shWord d M ≫ (upperEvents d).sh (P ≫ ((upperEvents d).T ≫ N)))
    (hNat : ShadowEventsUpper.shSourceMapSrc (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P ≫ rotHead =
      rotG ≫ ShadowEventsUpper.shSourceMapTgt (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P)
    (hN3 : rotHead ≫ scUp =
      ((upperEvents d).shHeadIso (shWord d M) (N ≫ ((upperEvents d).T ≫ P))).hom ≫
        shWord d M ◁ (ShadowDatum.gammaUpper d.upperShadowDatum d.upperShadowDatum N P).hom) :
    d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
        d.sh.obj M ◁ (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom =
      d.csh.map (α_ M N P).hom ≫
        d.csh.map (M ◁ (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P))) ≫
        kappaCshHeadUp d M (N ≫ ((upperEvents d).T ≫ P)) ≫
        rotG ≫ ShadowEventsUpper.shSourceMapTgt (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P ≫ scUp ≫
        d.sh.obj M ◁ d.dsh.map (P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom := by
  exact rightColumn_chase
    (hθ := comp₃_whiskerLeft (d.sh.obj M) (d.dsh.map (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P)))
      (ShadowDatum.gammaUpper d.upperShadowDatum d.upperShadowDatum N P).hom
      (d.dsh.map (P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom))))
    (hκ := d.kappaCsh_natural_right M (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P)))
    (hs := d.kappaCsh_eq_sourceMap M N P)
    (hNat := hNat) (hN3 := hN3)
    (t := (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom)

/-- **The right column of `big_square_weak` with the RAW upper rotation at the generalized source** (the parametric right-half theorem of
the direct route; the mirror of `leftColumn_eq_rawRotation`). With `G := C₁ ⊙ X_M ⊙ b`, `s := ⟨M⟩ = G ⊙ E`,
`C_E : G ⟹ s ⊙ E*`, and `Γ°(c_R, e_R; c_S, e_S; M, N) = ShadowEventsUpper.gammaUpper` the rearrangement `β⁻¹ ; κ° ; σ° ; κ°⁻¹ ; β` on raw
upper event 1-cells (the library's `gammaUpper` at the data, by `rfl`):

* `scUp` — a 2-cell `⟨⟨P ⊙ Z°(s ⊙ E*, C*) ⊙ N⟩⟩ ⟶ s ⊙ ⟨⟨P ⊙ T° ⊙ N⟩⟩` (the scalar extraction to the head; a VARIABLE: `Cattrace.ScalarBox.scUp`
  has this type);
* `hN2` — `Γ°` is natural in the source of its first pair along `C_E : G ⟹ s ⊙ E*`
  (`ShadowEventsUpper.GammaUpperSourceSquare`: the whole source-slot square of the upper rotation);
* `hN3` — the rotation at the source with the scalar head, followed by the extraction, is the scalar whiskered on the column's own
  rotation: `Γ°(s ⊙ E*, C*; E*, C*; N, P) ; scUp = (re-bracketing) ; (s ◁ γ^{up}_{N,P})`,

then `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩ =
⟨⟨a⟩ ; ⟨⟨M ◁ ins △°⟩ ; pre° ; Γ°(G, C*; E*, C*; N, P) ; ⟨⟨P ◁ Z°(C_E, C*) ▷ N⟩⟩ ; scUp ; (⟨M⟩ ◁ ⟨⟨rem △°⟩⟩) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩`. -/
theorem rightColumn_eq_rawRotation
    (scUp : (upperEvents d).sh (P ≫ (((upperEvents d).withSource (shWord d M ≫ d.evDual)).T ≫ N)) ⟶
      shWord d M ≫ (upperEvents d).sh (P ≫ ((upperEvents d).T ≫ N)))
    (hN2 : ShadowEventsUpper.GammaUpperSourceSquare (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P)
    (hN3 : (ShadowEventsUpper.gammaUpper ((upperEvents d).withSource (shWord d M ≫ d.evDual)) (upperEvents d) N P).hom ≫ scUp =
      ((upperEvents d).shHeadIso (shWord d M) (N ≫ ((upperEvents d).T ≫ P))).hom ≫
        shWord d M ◁ (ShadowDatum.gammaUpper d.upperShadowDatum d.upperShadowDatum N P).hom) :
    d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
        d.sh.obj M ◁ (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom =
      d.csh.map (α_ M N P).hom ≫
        d.csh.map (M ◁ (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P))) ≫
        kappaCshHeadUp d M (N ≫ ((upperEvents d).T ≫ P)) ≫
        (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) N P).hom ≫
        ShadowEventsUpper.shSourceMapTgt (genSourceEvents d M) (upperEvents d) (genSourceUnit d M) N P ≫ scUp ≫
        d.sh.obj M ◁ d.dsh.map (P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) ≫
        (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (α_ P N M).hom :=
  d.rightColumn_eq_of_sourceRotation M N P
    (ShadowEventsUpper.gammaUpper (genSourceEvents d M) (upperEvents d) N P).hom
    (ShadowEventsUpper.gammaUpper ((upperEvents d).withSource (shWord d M ≫ d.evDual)) (upperEvents d) N P).hom
    scUp hN2 hN3

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- **The right column of `big_square_weak`, in the text of that theorem, with the raw upper rotation at the generalized source**
(`TwoDualizableData.rightColumn_eq_rawRotation` at `d = data A`; the hypotheses are those of that theorem, word for word). -/
theorem bigSquare_right_eq_rawRotation {A : B} (M N P : A ⟶ A)
    (scUp : (upperEvents (data A)).sh
        (P ≫ (((upperEvents (data A)).withSource (shWord (data A) M ≫ (data A).evDual)).T ≫ N)) ⟶
      shWord (data A) M ≫ (upperEvents (data A)).sh (P ≫ ((upperEvents (data A)).T ≫ N)))
    (hN2 : ShadowEventsUpper.GammaUpperSourceSquare (genSourceEvents (data A) M) (upperEvents (data A)) (genSourceUnit (data A) M) N P)
    (hN3 : (ShadowEventsUpper.gammaUpper ((upperEvents (data A)).withSource (shWord (data A) M ≫ (data A).evDual))
          (upperEvents (data A)) N P).hom ≫ scUp =
      ((upperEvents (data A)).shHeadIso (shWord (data A) M) (N ≫ ((upperEvents (data A)).T ≫ P))).hom ≫
        shWord (data A) M ◁
          (ShadowDatum.gammaUpper (data A).upperShadowDatum (data A).upperShadowDatum N P).hom) :
    (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (thetaDsh_weak data N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom =
      (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        (PenumbraFunctorsB.csh data A).map (M ◁ (N ◁ ((λ_ P).inv ≫ (data A).upperShadowDatum.triangle.hom ▷ P))) ≫
        kappaCshHeadUp (data A) M (N ≫ ((upperEvents (data A)).T ≫ P)) ≫
        (ShadowEventsUpper.gammaUpper (genSourceEvents (data A) M) (upperEvents (data A)) N P).hom ≫
        ShadowEventsUpper.shSourceMapTgt (genSourceEvents (data A) M) (upperEvents (data A)) (genSourceUnit (data A) M) N P ≫ scUp ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M)
          ((PenumbraFunctorsB.dsh data A).map (P ◁ ((data A).upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom))) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom :=
  (data A).rightColumn_eq_rawRotation M N P scUp hN2 hN3

end UmbraOfSymmetricMonoidal

end Cattrace
