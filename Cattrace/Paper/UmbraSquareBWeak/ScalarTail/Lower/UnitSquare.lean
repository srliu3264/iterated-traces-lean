import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Main
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage
import Cattrace.Bicategory.Monoidal.ScalarBoxLeft
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.NormalFormsCellsEqLeftBox
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings
import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraMapsBNatural

/-!
# The scalar-head unit square from the raw scalar-head square, the unit axiom of the raw rotation and the swap of the two exits

Two named PROPOSITIONS, one theorem that derives the scalar-head unit square from them, and the formal lemmas of its chase; no
`sorry` (typed and proved by SHEAF G4 hand S1U, 2026-12-02).

## In words

`I` is the unit 0-cell, `U` an identity 1-cell, `b` the braiding, `L`, `R` the unitors and `L•`, `R•` their adjoint inverses. For raw
events `d : ShadowEvents A` — a 0-cell `A'`, a source `C : I ⟶ A ⊗ A'`, a sink `E : A' ⊗ A ⟶ I`, no relation assumed — the lower word of
a box `X : A ⟶ A` is `sh X = C ⊙ (X ⊗ U_{A'}) ⊙ b_{A,A'} ⊙ E : I ⟶ I`, and `⟨φ⟩ = Cattrace.ScalarBox.shLoMap C E φ` is the word on a 2-cell `φ` of the
box (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`, `Cattrace.Bicategory.Monoidal.ScalarBox`,
`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`). A scalar `s : I ⟶ I` rides on the strand `A` as the RIGHT scalar box
`[s]_R = Cattrace.ScalarBox.scalarBox s = R•_A ⊙ (U_A ⊗ s) ⊙ R_A` or as the LEFT scalar box `[s]_L = scalarBoxL s = L•_A ⊙ (s ⊗ U_A) ⊙ L_A`
(`Cattrace.Bicategory.Monoidal.ScalarBoxLeft`); `bigSqBoxSwap A s : [s]_R ≅ [s]_L` reads the box on the other side of the
strand, through the unit cell `u_A : b_{I,A} ⊙ R_A ≅ L_A` of the braiding (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`).
For a 2-dualizable datum `d : TwoDualizableData A`, `lowerEvents d` is its pair of events `(C, E)` and `△ = d.triangle` its triangle
2-cell.

The declaration docstrings use five labels:

* **(S1)** — the scalar-head unit square, the proposition `TwoDualizableData.ScalarHeadUnitSquare d s X op`
  (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`) at the opening cell `op = bigSqOp d s`
  (`Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares`): the box `[s]_R` behind `X` is opened into the zigzag of the datum with the
  scalar at the head of its source, the raw rotation `Γ` is applied, the scalar-headed source is re-bracketed and the triangle
  removed — and this is the box carried out at the end of the word by `Cattrace.ScalarBox.scBox`, a unitor of `X`, and the symmetry `β_` of the
  endomorphisms of `I`.
* **(S1-raw)** — the raw scalar-head square `ShadowEvents.scalarHeadSquareSnd` (a theorem of
  `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Main`), used at both pairs equal to `lowerEvents d`, `M = X`, `N = 𝟙`.
* **(U-a)** — `TwoDualizableData.UnitAxiomSnd d X`, the unit axiom of the raw lower rotation at the second box `𝟙`, a PROPOSITION of
  this module: `⟨X ◁ (△ ▷ 𝟙)⟩ ; Γ(d; d; X, 𝟙) ; ⟨λ ; (△⁻¹ ▷ X) ; λ⟩ = ⟨(X ◁ λ_𝟙) ; ρ_X⟩`, 2-cells `sh(X ⊙ (𝟙 ⊙ 𝟙)) ⟶ sh X`. The triangle
  2-cell enters once and its inverse once.
* **(U-b)** — `ShadowEvents.scBoxHeadLo_natural`, a theorem of this module: the exit `scBoxHeadLo d s g : sh([s]_L ⊙ g) ≅ s ⊙ sh g` of
  a left box at the HEAD of the word (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`) is natural in the 2-cell behind the box.
* **(U-c) = (SWAP)** — `ShadowEvents.ScalarSwapHeadEnd d s X`, a PROPOSITION of this module, for raw events:
  `⟨X ◁ bigSqBoxSwap A s⟩ ; ⟨(scalarBoxLNat X s)⁻¹⟩ ; scBoxHeadLo d s X = Cattrace.ScalarBox.scBoxEnd C E s X ; β_{sh X, s}`, 2-cells
  `sh(X ⊙ [s]_R) ⟶ s ⊙ sh X`. Left: the right box behind `X` is read to the left of the strand, carried in front of `X` by the
  centrality of the left box and out at the HEAD of the word. Right: the same box is carried out at the END of the word, through the
  seam `b_{A,A'}` and the sink, and the scalar then passes the word by the symmetry. No triangle 2-cell occurs in it.

(S1-unit) is the name of the reduction proved here; (Ξ), named in one declaration docstring, is the proposition
`TwoDualizableData.ScalarBoxCrossBraid` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraid`, into which
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions` cuts (SWAP) together with five region statements.

## The declarations

* Formal lemmas over an ARBITRARY bicategory (namespace `TwoDualizableData`): `boxCrossing_slide_abs` (a 2-cell behind a box passes the
  crossing of the box with `X`), `boxCrossing_open_abs`, `boxCrossing_unitBox_abs`, `boxPastId_unitor_abs` (the box maps of the two sides of (S1), from the hypothesis
  that the opening cell followed by the head cell of the zigzag is "swap, a unit box, a 2-cell in it"), `headExit_slide_abs` (the
  head exit of a box behind the source is natural in the 2-cell behind the box), and `scalarHeadUnitSquare_abs`, the chase of (S1): `F`, `Φ` a
  map on the boxes `a ⟶ a` and their 2-cells that respects composition, letters for the cells, ten hypotheses, conclusion
  `Φ(X ◁ (o ▷ 𝟙)) ; Γs ; al ; srem = sb ; rr ; γ`.
* `ShadowEvents.scBoxHeadLo_hom` — `scBoxHeadLo` written out: the tensorator `tensorRightComp`, then `boxExitHeadLo` whiskered by the
  rest of the word.
* `ShadowEvents.scBoxHeadLo_natural` — (U-b).
* `ShadowEvents.ScalarSwapHeadEnd` — (SWAP), a proposition; `TwoDualizableData.UnitAxiomSnd` — (U-a), a proposition.
* `TwoDualizableData.scalarHeadUnitSquare_of_parts (hUa : UnitAxiomSnd d X) (hSwap : ShadowEvents.ScalarSwapHeadEnd (lowerEvents d) s X) :
  ScalarHeadUnitSquare d s X (bigSqOp d s)` — (S1) from (U-a) and (SWAP).

## The class

The formal lemmas hold in any bicategory. The other declarations bind `SymmetricMonoidalBicategoryWeak`, over which the raw rotation
and the scalar boxes of the cited modules are typed.

## Proofs

* `scBoxHeadLo_natural`: the naturality of the tensorator in its second 1-cell, `tensorRightComp_inv_natural_right`
  (`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`), `scBoxHeadLo_hom`, and `headExit_slide_abs` (one interchange).
* `scalarHeadUnitSquare_of_parts`: `scalarHeadUnitSquare_abs` at `F = Cattrace.ScalarBox.shLo C E`, `Φ = Cattrace.ScalarBox.shLoMap C E` (`Cattrace.ScalarBox.shLoMap_comp`), with
  - the cancellation of the last factor of `bigSqOp d s` against the head cell of the zigzag: `bigSqZigHeadScalar C E s` is
    `zigScalarHead C E s` by definition (`bigSqZigHeadScalar_eq_zigScalarHead`,
    `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.NormalFormsCellsEqLeftBox`), so `bigSqOp ; zigScalarHead` is `bigSqBoxSwap A s`, a unit box,
    the triangle in it;
  - (S1-raw) `ShadowEvents.scalarHeadSquareSnd (lowerEvents d) (lowerEvents d) s X (𝟙 A)`, and the definition of the head extraction
    `scHd` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.Stage`; `rfl`);
  - (U-b) twice; (U-a) whiskered by the scalar; (SWAP);
  - the definition of `Cattrace.ScalarBox.scBox` (`rfl`), the naturality `Cattrace.ScalarBox.scBoxEnd_natural C E s ρ_X` of the exit at the end
    (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`), and the unit law of the centrality of the right box,
    `scalarBoxNatUnit A s` (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit`).

**Source.** No document states it; it is the reduction of the scalar-head unit square of G4's direct route for the weak big square to
two statements that are closed elsewhere: (U-a) by `TwoDualizableData.unitAxiomSnd`
(`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.UnitAxiom`) and (SWAP) by the modules
`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapRegions` and `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.SwapClosing`, whose
regions are discharged in the assembly of the route (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

/-! ### Formal lemmas (any bicategory) -/

/-- The 2-cell `t` behind the box `S` passes the crossing `n` of the box with `X` (two associator naturalities, one interchange). -/
theorem boxCrossing_slide_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} (X S : a ⟶ a) {P P' : a ⟶ a}
    (n : X ≫ S ⟶ S ≫ X) (t : P ⟶ P') :
    X ◁ ((S ◁ t) ▷ 𝟙 a) ≫ X ◁ (α_ S P' (𝟙 a)).hom ≫ (α_ X S (P' ≫ 𝟙 a)).inv ≫ n ▷ (P' ≫ 𝟙 a) ≫
        (α_ S X (P' ≫ 𝟙 a)).hom =
      (X ◁ (α_ S P (𝟙 a)).hom ≫ (α_ X S (P ≫ 𝟙 a)).inv ≫ n ▷ (P ≫ 𝟙 a) ≫ (α_ S X (P ≫ 𝟙 a)).hom) ≫
        S ◁ (X ◁ (t ▷ 𝟙 a)) := by
  calc X ◁ ((S ◁ t) ▷ 𝟙 a) ≫ X ◁ (α_ S P' (𝟙 a)).hom ≫ (α_ X S (P' ≫ 𝟙 a)).inv ≫ n ▷ (P' ≫ 𝟙 a) ≫
        (α_ S X (P' ≫ 𝟙 a)).hom
      = X ◁ (α_ S P (𝟙 a)).hom ≫ (α_ X S (P ≫ 𝟙 a)).inv ≫ ((X ≫ S) ◁ (t ▷ 𝟙 a) ≫ n ▷ (P' ≫ 𝟙 a)) ≫
          (α_ S X (P' ≫ 𝟙 a)).hom := by bicategory
    _ = X ◁ (α_ S P (𝟙 a)).hom ≫ (α_ X S (P ≫ 𝟙 a)).inv ≫ (n ▷ (P ≫ 𝟙 a) ≫ (S ≫ X) ◁ (t ▷ 𝟙 a)) ≫
          (α_ S X (P' ≫ 𝟙 a)).hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- The box maps of the left side of (S1): the opening cell `o`, the head cell `z` of the zigzag and the crossing `n`, when
`o ≫ z` is "swap `l`, a unit box, `t` in it", are "swap, unit box, crossing" followed by `t` behind the box. -/
theorem boxCrossing_open_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} (X S : a ⟶ a) {R' Zs T : a ⟶ a}
    (n : X ≫ S ⟶ S ≫ X) (o : R' ⟶ Zs) (z : Zs ⟶ S ≫ T) (l : R' ⟶ S) (t : 𝟙 a ⟶ T)
    (hop : o ≫ z = l ≫ (ρ_ S).inv ≫ S ◁ t) :
    X ◁ (o ▷ 𝟙 a) ≫ X ◁ (z ▷ 𝟙 a ≫ (α_ S T (𝟙 a)).hom) ≫
        ((α_ X S (T ≫ 𝟙 a)).inv ≫ n ▷ (T ≫ 𝟙 a) ≫ (α_ S X (T ≫ 𝟙 a)).hom) =
      (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ S ◁ (X ◁ (t ▷ 𝟙 a)) := by
  have h := boxCrossing_slide_abs X S n t
  calc X ◁ (o ▷ 𝟙 a) ≫ X ◁ (z ▷ 𝟙 a ≫ (α_ S T (𝟙 a)).hom) ≫
        ((α_ X S (T ≫ 𝟙 a)).inv ≫ n ▷ (T ≫ 𝟙 a) ≫ (α_ S X (T ≫ 𝟙 a)).hom)
      = X ◁ ((o ≫ z) ▷ 𝟙 a) ≫ (X ◁ (α_ S T (𝟙 a)).hom ≫ (α_ X S (T ≫ 𝟙 a)).inv ≫ n ▷ (T ≫ 𝟙 a) ≫
          (α_ S X (T ≫ 𝟙 a)).hom) := by
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    _ = X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a) ≫ (X ◁ ((S ◁ t) ▷ 𝟙 a) ≫ X ◁ (α_ S T (𝟙 a)).hom ≫ (α_ X S (T ≫ 𝟙 a)).inv ≫
          n ▷ (T ≫ 𝟙 a) ≫ (α_ S X (T ≫ 𝟙 a)).hom) := by
        rw [hop]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [h]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]

/-- "Swap, unit box, crossing", followed by the unitor word behind the box, is "unit box away, swap, crossing". -/
theorem boxCrossing_unitBox_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} (X S : a ⟶ a) {R' : a ⟶ a}
    (n : X ≫ S ⟶ S ≫ X) (l : R' ⟶ S) :
    (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ S ◁ (X ◁ (λ_ (𝟙 a)).hom ≫ (ρ_ X).hom) =
      X ◁ (ρ_ R').hom ≫ X ◁ l ≫ n := by
  bicategory

/-- The box map of `Cattrace.ScalarBox.scBox` at the second box `𝟙`, followed by the unitor of `X`, when the box passes `𝟙` by the two unitors. -/
theorem boxPastId_unitor_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} (X : a ⟶ a) {R' : a ⟶ a}
    (cR1 : R' ≫ 𝟙 a ⟶ 𝟙 a ≫ R') (hU : cR1 = (ρ_ R').hom ≫ (λ_ R').inv) :
    (X ◁ cR1 ≫ (α_ X (𝟙 a) R').inv) ≫ (ρ_ X).hom ▷ R' = X ◁ (ρ_ R').hom := by
  subst hU
  bicategory

/-- The head exit `ex` of a box `P` standing behind the source `c` is natural in the 2-cell `μ` behind the box. -/
theorem headExit_slide_abs {B' : Type u} [Bicategory.{w, v} B'] {z' a b d' : B'} (c : z' ⟶ a) (P : a ⟶ a)
    {m m' : a ⟶ b} (μ : m ⟶ m') (k : b ⟶ d') {s : z' ⟶ z'} (ex : c ≫ P ⟶ s ≫ c) :
    c ◁ ((P ◁ μ) ▷ k) ≫ c ◁ (α_ P m' k).hom ≫ (α_ c P (m' ≫ k)).inv ≫ ex ▷ (m' ≫ k) ≫ (α_ s c (m' ≫ k)).hom =
      (c ◁ (α_ P m k).hom ≫ (α_ c P (m ≫ k)).inv ≫ ex ▷ (m ≫ k) ≫ (α_ s c (m ≫ k)).hom) ≫ s ◁ (c ◁ (μ ▷ k)) := by
  calc c ◁ ((P ◁ μ) ▷ k) ≫ c ◁ (α_ P m' k).hom ≫ (α_ c P (m' ≫ k)).inv ≫ ex ▷ (m' ≫ k) ≫ (α_ s c (m' ≫ k)).hom
      = c ◁ (α_ P m k).hom ≫ (α_ c P (m ≫ k)).inv ≫ ((c ≫ P) ◁ (μ ▷ k) ≫ ex ▷ (m' ≫ k)) ≫
          (α_ s c (m' ≫ k)).hom := by bicategory
    _ = c ◁ (α_ P m k).hom ≫ (α_ c P (m ≫ k)).inv ≫ (ex ▷ (m ≫ k) ≫ (s ≫ c) ◁ (μ ▷ k)) ≫
          (α_ s c (m' ≫ k)).hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- **The chase of (S1-unit)**, abstract: `a` a 0-cell of any bicategory, `F`, `Φ` a map on the boxes `a ⟶ a` and their 2-cells that
respects composition (here `X ↦ sh X`, `φ ↦ ⟨φ⟩`), letters for the cells, the facts as hypotheses: `hop` the opening cell against the
head cell of the zigzag (CANCEL), `hraw` (S1-raw), `hscHd` the definition of `scHd`, `hUb1`, `hUb2` two instances of (U-b), `hUa`
(U-a) whiskered by the scalar, `hSwap` (SWAP), `hsb` the definition of `scBox`, `hEnat` the naturality of `scBoxEnd`, `hU` the right box
past `𝟙`. -/
theorem scalarHeadUnitSquare_abs {B' : Type u} [Bicategory.{w, v} B'] {a : B'} {C : Type*} [Category C]
    (F : (a ⟶ a) → C) (Φ : ∀ {f g : a ⟶ a}, (f ⟶ g) → (F f ⟶ F g))
    (hΦ : ∀ {f g h : a ⟶ a} (x : f ⟶ g) (y : g ⟶ h), Φ (x ≫ y) = Φ x ≫ Φ y)
    (X : a ⟶ a) {S R' Zs T : a ⟶ a}
    {o : R' ⟶ Zs} {z : Zs ⟶ S ≫ T} {l : R' ⟶ S} {t : 𝟙 a ⟶ T} {n : X ≫ S ⟶ S ≫ X}
    {cR1 : R' ≫ 𝟙 a ⟶ 𝟙 a ≫ R'}
    {Q1 Q2 Zt W1 W0 V V' : C}
    {Γs : F (X ≫ (Zs ≫ 𝟙 a)) ⟶ Q1} {al : Q1 ⟶ Q2} {srem : Q2 ⟶ Zt}
    {scHd : F (X ≫ (Zs ≫ 𝟙 a)) ⟶ W1} {sΓ : W1 ⟶ Q2}
    {H1 : F (S ≫ (X ≫ (T ≫ 𝟙 a))) ⟶ W1} {H0 : F (S ≫ (X ≫ (𝟙 a ≫ 𝟙 a))) ⟶ W0} {HX : F (S ≫ X) ⟶ Zt}
    {sT : W0 ⟶ W1} {sU : W0 ⟶ Zt}
    {E : F (X ≫ R') ⟶ V} {E1 : F ((X ≫ 𝟙 a) ≫ R') ⟶ V'} {rr : V' ⟶ V} {γ : V ⟶ Zt}
    {sb : F (X ≫ (R' ≫ 𝟙 a)) ⟶ V'}
    (hop : o ≫ z = l ≫ (ρ_ S).inv ≫ S ◁ t)
    (hraw : Γs ≫ al = scHd ≫ sΓ)
    (hscHd : scHd = Φ (X ◁ (z ▷ 𝟙 a ≫ (α_ S T (𝟙 a)).hom)) ≫
      Φ ((α_ X S (T ≫ 𝟙 a)).inv ≫ n ▷ (T ≫ 𝟙 a) ≫ (α_ S X (T ≫ 𝟙 a)).hom) ≫ H1)
    (hUb1 : Φ (S ◁ (X ◁ (t ▷ 𝟙 a))) ≫ H1 = H0 ≫ sT)
    (hUa : sT ≫ sΓ ≫ srem = sU)
    (hUb2 : Φ (S ◁ (X ◁ (λ_ (𝟙 a)).hom ≫ (ρ_ X).hom)) ≫ HX = H0 ≫ sU)
    (hSwap : Φ (X ◁ l) ≫ Φ n ≫ HX = E ≫ γ)
    (hsb : sb = Φ (X ◁ cR1 ≫ (α_ X (𝟙 a) R').inv) ≫ E1)
    (hEnat : Φ ((ρ_ X).hom ▷ R') ≫ E = E1 ≫ rr)
    (hU : cR1 = (ρ_ R').hom ≫ (λ_ R').inv) :
    Φ (X ◁ (o ▷ 𝟙 a)) ≫ Γs ≫ al ≫ srem = sb ≫ rr ≫ γ := by
  have hbox1 : Φ (X ◁ (o ▷ 𝟙 a)) ≫ Φ (X ◁ (z ▷ 𝟙 a ≫ (α_ S T (𝟙 a)).hom)) ≫
        Φ ((α_ X S (T ≫ 𝟙 a)).inv ≫ n ▷ (T ≫ 𝟙 a) ≫ (α_ S X (T ≫ 𝟙 a)).hom) =
      Φ (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ Φ (S ◁ (X ◁ (t ▷ 𝟙 a))) := by
    rw [← hΦ, ← hΦ, ← hΦ]
    exact congrArg (fun x => Φ x) (boxCrossing_open_abs X S n o z l t hop)
  have hbox2 : Φ (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ Φ (S ◁ (X ◁ (λ_ (𝟙 a)).hom ≫ (ρ_ X).hom)) =
      Φ (X ◁ (ρ_ R').hom) ≫ Φ (X ◁ l) ≫ Φ n := by
    rw [← hΦ, ← hΦ, ← hΦ]
    exact congrArg (fun x => Φ x) (boxCrossing_unitBox_abs X S n l)
  have hrhs : sb ≫ rr = Φ (X ◁ (ρ_ R').hom) ≫ E := by
    rw [hsb, Category.assoc, ← hEnat, ← Category.assoc, ← hΦ]
    exact congrArg (fun x => Φ x ≫ E) (boxPastId_unitor_abs X cR1 hU)
  calc Φ (X ◁ (o ▷ 𝟙 a)) ≫ Γs ≫ al ≫ srem
      = Φ (X ◁ (o ▷ 𝟙 a)) ≫ (Γs ≫ al) ≫ srem := by simp only [Category.assoc]
    _ = (Φ (X ◁ (o ▷ 𝟙 a)) ≫ Φ (X ◁ (z ▷ 𝟙 a ≫ (α_ S T (𝟙 a)).hom)) ≫
          Φ ((α_ X S (T ≫ 𝟙 a)).inv ≫ n ▷ (T ≫ 𝟙 a) ≫ (α_ S X (T ≫ 𝟙 a)).hom)) ≫ H1 ≫ sΓ ≫ srem := by
        rw [hraw, hscHd]
        simp only [Category.assoc]
    _ = Φ (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ (Φ (S ◁ (X ◁ (t ▷ 𝟙 a))) ≫ H1) ≫ sΓ ≫ srem := by
        rw [hbox1]
        simp only [Category.assoc]
    _ = Φ (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ H0 ≫ (sT ≫ sΓ ≫ srem) := by
        rw [hUb1]
        simp only [Category.assoc]
    _ = Φ (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ (Φ (S ◁ (X ◁ (λ_ (𝟙 a)).hom ≫ (ρ_ X).hom)) ≫ HX) := by
        rw [hUa, hUb2]
    _ = (Φ (X ◁ ((l ≫ (ρ_ S).inv) ▷ 𝟙 a ≫ (α_ S (𝟙 a) (𝟙 a)).hom) ≫ (α_ X S (𝟙 a ≫ 𝟙 a)).inv ≫ n ▷ (𝟙 a ≫ 𝟙 a) ≫
          (α_ S X (𝟙 a ≫ 𝟙 a)).hom) ≫ Φ (S ◁ (X ◁ (λ_ (𝟙 a)).hom ≫ (ρ_ X).hom))) ≫ HX := by
        simp only [Category.assoc]
    _ = Φ (X ◁ (ρ_ R').hom) ≫ (Φ (X ◁ l) ≫ Φ n ≫ HX) := by
        rw [hbox2]
        simp only [Category.assoc]
    _ = (Φ (X ◁ (ρ_ R').hom) ≫ E) ≫ γ := by
        rw [hSwap]
        simp only [Category.assoc]
    _ = sb ≫ rr ≫ γ := by
        rw [← hrhs]
        simp only [Category.assoc]

end TwoDualizableData

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : ShadowEvents A)

/-- `scBoxHeadLo` factored: the tensorator, then `boxExitHeadLo` whiskered by the rest of the word. -/
theorem scBoxHeadLo_hom (s : unitObj B ⟶ unitObj B) (g : A ⟶ A) :
    (scBoxHeadLo d s g).hom =
      d.coev ◁ ((tensorRightComp (scalarBoxL s) g d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ≫
        d.coev ◁ (α_ (scalarBoxL (X := A) s ⊗ₘ 𝟙 d.dual) (g ⊗ₘ 𝟙 d.dual) (braid A d.dual ≫ d.ev)).hom ≫
        (α_ d.coev (scalarBoxL (X := A) s ⊗ₘ 𝟙 d.dual) ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).inv ≫
        (boxExitHeadLo d s).hom ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≫
        (α_ s d.coev ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))).hom := by
  simp only [scBoxHeadLo, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
    bicategoricalIsoComp]
  bicategory

/-- **(U-b)**: the head exit of a left scalar box is natural in the 2-cell behind the box (the left twin of
`Cattrace.ScalarBox.scBoxEnd_natural`): the naturality of the tensorator `tensorRightComp` in its second 1-cell and one interchange with
`boxExitHeadLo`. Raw events; no triangle. -/
theorem scBoxHeadLo_natural (s : unitObj B ⟶ unitObj B) {g g' : A ⟶ A} (φ : g ⟶ g') :
    Cattrace.ScalarBox.shLoMap d.coev d.ev (scalarBoxL s ◁ φ) ≫ (scBoxHeadLo d s g').hom =
      (scBoxHeadLo d s g).hom ≫ s ◁ Cattrace.ScalarBox.shLoMap d.coev d.ev φ := by
  have h1 := tensorRightComp_inv_natural_right (scalarBoxL (X := A) s) φ d.dual
  have e1 : d.coev ◁ ((tensorFun B).map₂ ((scalarBoxL s ◁ φ) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) ≫
        d.coev ◁ ((tensorRightComp (scalarBoxL s) g' d.dual).inv ▷ (braid A d.dual ≫ d.ev)) =
      d.coev ◁ ((tensorRightComp (scalarBoxL s) g d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ≫
        d.coev ◁ (((scalarBoxL (X := A) s ⊗ₘ 𝟙 d.dual) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 d.dual))) ▷
          (braid A d.dual ≫ d.ev)) := by
    rw [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight, h1, Bicategory.comp_whiskerRight,
      Bicategory.whiskerLeft_comp]
  rw [scBoxHeadLo_hom, scBoxHeadLo_hom]
  unfold Cattrace.ScalarBox.shLoMap
  rw [reassoc_of% e1, TwoDualizableData.headExit_slide_abs d.coev (scalarBoxL (X := A) s ⊗ₘ 𝟙 d.dual)
    ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 d.dual))) (braid A d.dual ≫ d.ev) (boxExitHeadLo d s).hom]
  simp only [Category.assoc]

/-- **(U-c) = (SWAP)** (a proposition; NOT proved here): rotation-free, raw events. 2-cells `sh(X ≫ [s]_R) ⟶ s ≫ sh X`. Left: the right
scalar box `[s]_R = R•(U ⊗ s)R` behind `X` read to the left of the strand (`bigSqBoxSwap A s`, through `u_A`), carried in front of `X`
(the centrality `scalarBoxLNat X s` of the left box, inverted) and out at the HEAD of the word (`scBoxHeadLo`: the tensorator, the left
2-unitor, the centrality at the source, `scalarBoxLUnit`; no braid crossed). Right: the same box carried out at the END of the word
(`Cattrace.ScalarBox.scBoxEnd`: the tensorator, `braidNat [s]_R (𝟙 A')` through the seam, `scalarBoxTensorLeft`, the centrality at the sink,
`scalarBoxUnit`), followed by the symmetry `γ_{sh X, s}` of `B(I, I)`. No datum, no triangle 2-cell and no syllepsis cell
in the statement. Cut into five formal regions and the one statement (Ξ) (`TwoDualizableData.ScalarBoxCrossBraid`) in
`…Lower.SwapRegions`. -/
def ScalarSwapHeadEnd (s : unitObj B ⟶ unitObj B) (X : A ⟶ A) : Prop :=
  Cattrace.ScalarBox.shLoMap d.coev d.ev (X ◁ (TwoDualizableData.bigSqBoxSwap A s).hom) ≫
      Cattrace.ScalarBox.shLoMap d.coev d.ev (scalarBoxLNat X s).inv ≫ (scBoxHeadLo d s X).hom =
    (Cattrace.ScalarBox.scBoxEnd d.coev d.ev s X).hom ≫ (β_ (d.sh X) s).hom

end ShadowEvents

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- **(U-a), the unit axiom of the raw lower rotation at the second box `𝟙`** (a proposition; proved in `…Lower.UnitAxiom` by the
citation of the landed first unit triangle `ShadowDatum.thetaLower_leftUnitor_weak`): the rotation `Γ(d; d; X, 𝟙)` between the inserted
triangle and the removed one is the unitor word. 2-cells `sh(X ≫ (𝟙 ≫ 𝟙)) ⟶ sh X`. The triangle 2-cell enters once and its inverse
once. No syllepsis cell in the statement. -/
def UnitAxiomSnd (X : A ⟶ A) : Prop :=
  Cattrace.ScalarBox.shLoMap d.coev d.ev (X ◁ (d.triangle.hom ▷ 𝟙 A)) ≫
      (ShadowEvents.gammaLower (lowerEvents d) (lowerEvents d) X (𝟙 A)).hom ≫
      Cattrace.ScalarBox.shLoMap d.coev d.ev ((λ_ (d.T ≫ X)).hom ≫ d.triangle.inv ▷ X ≫ (λ_ X).hom) =
    Cattrace.ScalarBox.shLoMap d.coev d.ev (X ◁ (λ_ (𝟙 A)).hom ≫ (ρ_ X).hom)

/-- **(S1) from (S1-raw), (U-a) and (SWAP)**: the scalar-head unit square at the opening cell `bigSqOp d s` follows from the proved raw
square `ShadowEvents.scalarHeadSquareSnd` at `dR = dS = lowerEvents d`, `M = X`, `N = 𝟙`, the unit axiom `UnitAxiomSnd d X` and the swap
`ShadowEvents.ScalarSwapHeadEnd (lowerEvents d) s X` — by the cancellation of `bigSqZigHeadScalar⁻¹` against `zigScalarHead` (the rfl bridge
`bigSqZigHeadScalar_eq_zigScalarHead`), (U-b) `ShadowEvents.scBoxHeadLo_natural` twice, `Cattrace.ScalarBox.scBoxEnd_natural`, `scalarBoxNatUnit`, and the
coherence of `B` (`scalarHeadUnitSquare_abs`). The triangle 2-cell of `bigSqOp` and its inverse in the removal
are both consumed by (U-a). -/
theorem scalarHeadUnitSquare_of_parts (s : unitObj B ⟶ unitObj B) (X : A ⟶ A)
    (hUa : UnitAxiomSnd d X) (hSwap : ShadowEvents.ScalarSwapHeadEnd (lowerEvents d) s X) :
    ScalarHeadUnitSquare d s X (bigSqOp d s) := by
  have hop : (bigSqOp d s).hom ≫ (zigScalarHead d.coev d.ev s).hom =
      (bigSqBoxSwap A s).hom ≫ (ρ_ (scalarBoxL (X := A) s)).inv ≫ scalarBoxL (X := A) s ◁ d.triangle.hom := by
    rw [← bigSqZigHeadScalar_eq_zigScalarHead]
    simp only [bigSqOp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hUa' : s ◁ Cattrace.ScalarBox.shLoMap d.coev d.ev (X ◁ (d.triangle.hom ▷ 𝟙 A)) ≫
        s ◁ (ShadowEvents.gammaLower (lowerEvents d) (lowerEvents d) X (𝟙 A)).hom ≫
        s ◁ Cattrace.ScalarBox.shLoMap d.coev d.ev ((λ_ (d.T ≫ X)).hom ≫ d.triangle.inv ▷ X ≫ (λ_ X).hom) =
      s ◁ Cattrace.ScalarBox.shLoMap d.coev d.ev (X ◁ (λ_ (𝟙 A)).hom ≫ (ρ_ X).hom) := by
    rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp]
    exact congrArg (fun t => s ◁ t) hUa
  exact scalarHeadUnitSquare_abs (fun Y => Cattrace.ScalarBox.shLo d.coev d.ev Y) (fun φ => Cattrace.ScalarBox.shLoMap d.coev d.ev φ)
    (fun x y => Cattrace.ScalarBox.shLoMap_comp d.coev d.ev x y) X
    hop (ShadowEvents.scalarHeadSquareSnd (lowerEvents d) (lowerEvents d) s X (𝟙 A)) rfl
    (ShadowEvents.scBoxHeadLo_natural (lowerEvents d) s _) hUa'
    (ShadowEvents.scBoxHeadLo_natural (lowerEvents d) s _) hSwap rfl
    (Cattrace.ScalarBox.scBoxEnd_natural d.coev d.ev s (ρ_ X).hom) (scalarBoxNatUnit A s)

end TwoDualizableData

end Cattrace
