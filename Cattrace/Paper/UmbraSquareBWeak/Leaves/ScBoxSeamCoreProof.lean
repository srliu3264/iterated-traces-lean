import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCore
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreFormal
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower

/-!
# The seam square of the scalar box: the box leaves the upper word at its head = it leaves the braided lower word at its end

Three theorems, proved, no `sorry` (proved by SHEAF G2 hand sg for G4, 2026-12-02; the text is generated, by G2's script
`lean/.sandbox/G2/swaps_residue_sg/g4loan/gen_seam.py`):

* `ShadowEventsUpper.scBoxSeamCore (d : ShadowEventsUpper A) (s : I ⟶ I) (f : A ⟶ X) (g : X ⟶ A) : ScBoxSeamCore d s f g` — the
  proposition of `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCore`, unchanged;
* `scBoxSeam_crossings A' h s`, `scBoxSeam_core A' h s` — its two steps at a 0-cell `A'`, a 1-cell `h : A ⟶ A` and a scalar `s`.

**The statement.** `d = (A', c', e')` are raw upper events (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`): a 0-cell `A'`,
a source `c' : I ⟶ A' ⊗ A` and a sink `e' : A ⊗ A' ⟶ I`; `[s]_W = Cattrace.ScalarBox.scalarBox s` is the right scalar box `R•_W ⊙ (U_W ⊗ s) ⊙ R_W` and
`Cattrace.ScalarBox.scalarBoxNat x s : [s] ≫ x ≅ x ≫ [s]` its centrality at a 1-cell `x` (`Cattrace.Bicategory.Monoidal.ScalarBox`). With
`W = d.sh (f ≫ g)` the upper shadow word of the composite box, `ScBoxSeamCore d s f g` is the equation of 2-cells from the lower shadow
word of the braided events at the box `f ⊙ [s] ⊙ g` to `W ⊙ s`:

`(d.nuOpen (f ≫ ([s] ≫ g))).inv ≫ (Cattrace.ScalarBox.scBoxUp d.coev d.ev s f g).hom ≫ (Cattrace.ScalarBox.scalarBoxUnit s).inv ▷ W ≫ (Cattrace.ScalarBox.scalarBoxNat W s).hom ≫
   W ◁ (Cattrace.ScalarBox.scalarBoxUnit s).hom = (Cattrace.ScalarBox.scBox d.braided.coev d.braided.ev s f g).hom ≫ (d.nuOpen (f ≫ g)).inv ▷ s`.

Left: the two braidings before the sink are closed by the syllepsis `ν_{A,A'}` (`nuOpen` inverted,
`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`), the box leaves the upper word at its head (`scBoxUp`: across the seam `b_{A',A}`
by `braidNat (𝟙 A') [s]_A` inverted, `Cattrace.ScalarBox.scalarBoxTensorLeft A' A s`, back through the source, `Cattrace.ScalarBox.scalarBoxUnit s`), is read as the
box at `I` again and passes the whole word by its centrality. Right: the box leaves the braided lower word at its end (`scBox`: across
the seam `b_{A,A'}` by `braidNat [s]_A (𝟙 A')`, the same `Cattrace.ScalarBox.scalarBoxTensorLeft A' A s`, through the sink, `Cattrace.ScalarBox.scalarBoxUnit s`),
then the two braidings are closed. With the proposition `ScalarBoxNatSymmetry`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatSymmetry`) it gives `ScBoxUpSwapNu d s f g` by `scBoxUpSwapNu_of_core`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxUpSwapNuOfCore`).

**The class.** The three theorems bind `SymmetricMonoidalBicategoryWeak`, the class the proposition and the proved squares below are
typed over. Of the syllepsis only its modification axiom is used (the class field `syllepsis_naturality` of
`SyllepticMonoidalBicategoryStructWeak`), and no fact about the braiding at a unit object: the two crossings of the seam are compared
with each other, neither is evaluated.

**Proof.** Three steps, each an application of a pasting lemma over an arbitrary bicategory
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScBoxSeamCoreFormal`) whose hypotheses are closed by the facts named here. With
`b' = b_{A',A}`, `b = b_{A,A'}`, `hx = h ⊗ U_{A'}`, `bs = [s]_A ⊗ U_{A'}`:

* `scBoxSeam_crossings A' h s` (`scBoxSeam_crossings_abs`) — on the word `b' ≫ bs ≫ hx ≫ b`: the centrality of the box at `h` under `− ⊗ U_{A'}`, the crossing
  `braidNat [s]_A (𝟙 A')` and `scalarBoxTensorLeft A' A s` equal the crossing `braidNat (𝟙 A') [s]_A` inverted, `scalarBoxTensorLeft A' A s`
  and the centrality of the big box `[s]_{A'⊗A}` at `b' ≫ hx ≫ b`. Facts: the landed `braidNat_interchange`
  (`Cattrace.Bicategory.Monoidal.ModificationAxioms`) at the product of the unitor square of `𝟙 A'` and `Cattrace.ScalarBox.scalarBoxNat h s`; the
  modification axiom `syllepsis_naturality (𝟙 A') [s]_A` of `ν_{A',A}` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`); the centrality of
  the big box at `U_{A'} ⊗ h`, `TwoDualizableData.scalarBoxSqTensorLeft A' h s`
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSqTensorLeft`; its proposition in
  `Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxSquares`), its middle read by the landed `whiskerNatLeft_id_hom_g4`
  (`Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift`); the naturality of the centrality in the 1-cell it passes,
  `Cattrace.ScalarBox.scalarBoxNat_natural₂`
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatKit`), at the 2-cell `braidNat (𝟙 A') h⁻¹ ▷ b ; (U_{A'} ⊗ h) ◁ ν_{A',A}`.
* `scBoxSeam_core A' h s` (`scBoxSeam_core_abs`) — on the word `b' ≫ bs ≫ hx ≫ b ≫ b'`: closing the two braidings by `ν_{A,A'}` and carrying
  the box to the left across the seam and through `b'`, `hx` equals the slot centrality, the crossing to the right, the centrality at
  `b'` and then `ν_{A,A'}`. Facts: `scBoxSeam_crossings`; the multiplicativity of the centrality, `Cattrace.ScalarBox.scalarBoxNat_comp` (three times);
  `Cattrace.ScalarBox.scalarBoxNat_natural₂` at `ν_{A,A'}`; the centrality at an identity 1-cell, `TwoDualizableData.scalarBoxNatUnit (A ⊗ A') s`
  (`Cattrace.Paper.UmbraSquareBWeak.Leaves.ScalarBoxNatUnit`).
* `scBoxSeamCore d s f g` (`scBoxSeam_square_abs`) — the proposition is unfolded (`nuOpen`, `Cattrace.ScalarBox.scBoxUp`, `Cattrace.ScalarBox.scBoxHeadUp`, `Cattrace.ScalarBox.scBox`,
  `Cattrace.ScalarBox.scBoxEnd`, `Cattrace.ScalarBox.shUpMapIso`, `Cattrace.ScalarBox.shLoMapIso`); its two sides are the two flat chains of `scBoxSeam_square_abs`. Facts:
  `scBoxSeam_core d.dual (f ≫ g) s`; the slot fact — moving the box to the head of `f ≫ g` and then passing `f ≫ g` under `− ⊗ U_{A'}`
  is moving it to the end — from `Cattrace.ScalarBox.scalarBoxNat_comp f g s`, the landed `whiskerNatRight_id_hom_g4`
  (`Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift`) and the functoriality of `⊗` on 2-cells
  (`PrelaxFunctor.map₂_comp_assoc`); `Cattrace.ScalarBox.scalarBoxNat_comp` along the upper word `c' ≫ b' ≫ hx ≫ e'` (three times) and along `b' ≫ e'`.

`Cattrace.ScalarBox.scalarBox s` abbreviates a composite 1-cell, so a statement written with `⊗≫` on the cells reads the box through other coherence
isomorphisms than a pasting lemma instantiated at the box as one letter; every application of a pasting lemma, and every use of
`scBoxSeam_crossings`, `scBoxSeam_core` as a hypothesis, therefore stands between two regroupings by the tactic `bicategory`.

**Source.** No document states it; it is the square `ScBoxUpSwapNu d s f g` with the symmetry of the scalars read as the centrality of
the scalar box (the two agree by the proposition `ScalarBoxNatSymmetry`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The two crossings of the seam, on the cells of the scalar box**: for `h : A ⟶ A`, a scalar `s` and a 0-cell `A'`, on the word
`b_{A',A} ⊙ ([s]_A ⊗ U) ⊙ (h ⊗ U) ⊙ b_{A,A'}`: the centrality of the box at `h` in the slot `− ⊗ U_{A'}`, the crossing
`braidNat [s] (𝟙 A')` and `scalarBoxTensorLeft A' A s` are the crossing `braidNat (𝟙 A') [s]` inverted, `scalarBoxTensorLeft A' A s` and
the centrality of the big box at `b_{A',A} ⊙ (h ⊗ U) ⊙ b_{A,A'}`. Inputs: `braidNat_interchange` at the product of the identity
square of `𝟙 A'` and `scalarBoxNat h s`; the class field `syllepsis_naturality (𝟙 A') [s]_A` (the modification axiom of `ν_{A',A}`);
the proved square `scalarBoxSqTensorLeft A' h s` (its middle read by `whiskerNatLeft_id_hom_g4`);
`Cattrace.ScalarBox.scalarBoxNat_natural₂` at `ι = braidNat (𝟙 A') h⁻¹ ▷ b ; (U ⊗ h) ◁ ν_{A',A}`; the formal lemma `scBoxSeam_crossings_abs`. No hypothesis
about the braiding at the unit object is needed; the statement contains no syllepsis. -/
theorem scBoxSeam_crossings (A' : B) {A : B} (h : A ⟶ A) (s : unitObj B ⟶ unitObj B) :
    𝟙 ((braid A' A) ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A')) ⊗≫ (braid A' A) ◁ ((whiskerNatRight (Cattrace.ScalarBox.scalarBoxNat h s)
          (𝟙 A')).hom ▷ (braid A A')) ⊗≫ ((braid A' A) ≫ (h ⊗ₘ 𝟙 A')) ◁ (braidNat (Cattrace.ScalarBox.scalarBox (X := A) s) (𝟙 A')).hom ⊗≫ ((braid A' A) ≫ (h ⊗ₘ 𝟙 A')
          ≫ (braid A A')) ◁ (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom ⊗≫ 𝟙 ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A') ≫ (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s))
          =
      𝟙 ((braid A' A) ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A')) ⊗≫ (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s)).inv ▷
            ((h ⊗ₘ 𝟙 A') ≫ (braid A A')) ⊗≫ (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom ▷ ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A')) ⊗≫
            (Cattrace.ScalarBox.scalarBoxNat (braid A' A ≫ (h ⊗ₘ 𝟙 A') ≫ braid A A') s).hom ⊗≫ 𝟙 ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A') ≫ (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s)) := by
  have h12 : (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) ◁ (braidNat (𝟙 A') h).hom ≫ (α_ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) (braid A' A) (h ⊗ₘ 𝟙 A')).inv
        ≫ (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s)).hom ▷ (h ⊗ₘ 𝟙 A') ≫ (α_ (braid A' A) (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') (h ⊗ₘ 𝟙 A')).hom
        ≫ (braid A' A) ◁ (whiskerNatRight (Cattrace.ScalarBox.scalarBoxNat h s) (𝟙 A')).hom ≫ (α_ (braid A' A) (h ⊗ₘ 𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A')).inv
        =
      ((α_ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) (𝟙 A' ⊗ₘ h) (braid A' A)).inv ≫ (whiskerNatLeft (𝟙 A') (Cattrace.ScalarBox.scalarBoxNat h s)).hom ▷ (braid A' A)
            ≫ (α_ (𝟙 A' ⊗ₘ h) (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) (braid A' A)).hom ≫ (𝟙 A' ⊗ₘ h) ◁ (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s)).hom
            ≫ (α_ (𝟙 A' ⊗ₘ h) (braid A' A) (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A')).inv) ≫ (braidNat (𝟙 A') h).hom ▷ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') :=
    braidNat_interchange (ρ_ (𝟙 A') ≪≫ (λ_ (𝟙 A')).symm) (Cattrace.ScalarBox.scalarBoxNat h s)
  have h3 : (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) ◁ (syllepsis A' A).hom ≫ (ρ_ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s)).hom ≫ (λ_ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox
        (X := A) s)).inv =
      ((α_ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) (braid A' A) (braid A A')).inv ≫ (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s)).hom ▷ (braid A A') ≫
            (α_ (braid A' A) (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') (braid A A')).hom ≫ (braid A' A) ◁ (braidNat (Cattrace.ScalarBox.scalarBox (X := A) s) (𝟙 A')).hom
            ≫ (α_ (braid A' A) (braid A A') (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s)).inv) ≫ (syllepsis A' A).hom ▷ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) :=
    SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (B := B) (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s)
  have hq : (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom ▷ (𝟙 A' ⊗ₘ h) ≫ (Cattrace.ScalarBox.scalarBoxNat (𝟙 A' ⊗ₘ h) s).hom = (whiskerNatLeft (𝟙 A')
        (Cattrace.ScalarBox.scalarBoxNat h s)).hom ≫ (𝟙 A' ⊗ₘ h) ◁ (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom := by
    have hq := TwoDualizableData.scalarBoxSqTensorLeft A' h s
    unfold TwoDualizableData.ScalarBoxSqTensorLeft at hq
    rw [whiskerNatLeft_id_hom_g4]
    simpa only [tensorLeftHom₁₁, Category.assoc] using hq
  have hn := Cattrace.ScalarBox.scalarBoxNat_natural₂ ((α_ (braid A' A) (h ⊗ₘ 𝟙 A') (braid A A')).inv ≫ (braidNat (𝟙 A') h).inv ▷ (braid A A') ≫ (α_ (𝟙 A' ⊗ₘ h)
        (braid A' A) (braid A A')).hom ≫ (𝟙 A' ⊗ₘ h) ◁ (syllepsis A' A).hom ≫ (ρ_ (𝟙 A' ⊗ₘ h)).hom) s
  refine Eq.trans (by bicategory) (Eq.trans (scBoxSeam_crossings_abs (ν' := (syllepsis A' A)) (bnL := (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s))) (bnR :=
        (braidNat (Cattrace.ScalarBox.scalarBox (X := A) s) (𝟙 A'))) (bnh := (braidNat (𝟙 A') h)) (stl := (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s)) (TS :=
        (whiskerNatRight (Cattrace.ScalarBox.scalarBoxNat h s) (𝟙 A')).hom) (Tth := (whiskerNatLeft (𝟙 A') (Cattrace.ScalarBox.scalarBoxNat h s)).hom) (Sth :=
        (Cattrace.ScalarBox.scalarBoxNat (𝟙 A' ⊗ₘ h) s).hom) (Su := (Cattrace.ScalarBox.scalarBoxNat (braid A' A ≫ (h ⊗ₘ 𝟙 A') ≫ braid A A') s).hom)
    (Eq.trans (by bicategory) (Eq.trans (congrArg (fun (t : (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) ≫ ((𝟙 A' ⊗ₘ h) ≫ (braid A' A)) ⟶ ((braid A' A) ≫
          (h ⊗ₘ 𝟙 A')) ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A')) => 𝟙 ((𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) ≫ (𝟙 A' ⊗ₘ h) ≫ (braid A' A)) ⊗≫ t ⊗≫ 𝟙
          ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A'))) h12) (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans (congrArg (fun (t : (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) ≫ ((braid A' A) ≫ (braid A A')) ⟶ 𝟙 (A' ⊗ A) ≫ (𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox
          (X := A) s)) => 𝟙 ((𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s) ≫ (braid A' A) ≫ (braid A A')) ⊗≫ t ⊗≫ 𝟙 ((𝟙 A' ⊗ₘ Cattrace.ScalarBox.scalarBox (X := A) s))) h3)
          (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans hq (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans hn.symm (by bicategory)))) (by bicategory))

/-- **The core of the seam square, on the cells of the scalar box**: on the word
`b_{A',A} ⊙ ([s]_A ⊗ U) ⊙ (h ⊗ U) ⊙ b_{A,A'} ⊙ b_{A',A}`, closing the two braidings by `ν_{A,A'}` and carrying the box to the left
across the seam and through `b_{A',A}`, `h ⊗ U` is the slot centrality, the crossing to the right, the centrality at `b_{A',A}` and
then `ν_{A,A'}`. Inputs: `scBoxSeam_crossings`; `Cattrace.ScalarBox.scalarBoxNat_comp` (three times), `Cattrace.ScalarBox.scalarBoxNat_natural₂` at
`ν_{A,A'}`; `scalarBoxNatUnit (A ⊗ A') s`; the formal lemma `scBoxSeam_core_abs`. One syllepsis on each side of the statement. -/
theorem scBoxSeam_core (A' : B) {A : B} (h : A ⟶ A) (s : unitObj B ⟶ unitObj B) :
    𝟙 ((braid A' A) ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A') ≫ (braid A' A)) ⊗≫ ((braid A' A) ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A')
          ≫ (h ⊗ₘ 𝟙 A')) ◁ (syllepsis A A').hom ⊗≫ (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s)).inv ▷ (h ⊗ₘ 𝟙 A') ⊗≫ (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom ▷
          ((braid A' A) ≫ (h ⊗ₘ 𝟙 A')) ⊗≫ (Cattrace.ScalarBox.scalarBoxNat (braid A' A) s).hom ▷ (h ⊗ₘ 𝟙 A') ⊗≫ (braid A' A) ◁ (Cattrace.ScalarBox.scalarBoxNat (h ⊗ₘ 𝟙 A') s).hom
          ⊗≫ 𝟙 ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)) =
      𝟙 ((braid A' A) ≫ (Cattrace.ScalarBox.scalarBox (X := A) s ⊗ₘ 𝟙 A') ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A') ≫ (braid A' A)) ⊗≫ (braid A' A) ◁ ((whiskerNatRight
            (Cattrace.ScalarBox.scalarBoxNat h s) (𝟙 A')).hom ▷ ((braid A A') ≫ (braid A' A))) ⊗≫ ((braid A' A) ≫ (h ⊗ₘ 𝟙 A')) ◁ ((braidNat (Cattrace.ScalarBox.scalarBox (X := A) s)
            (𝟙 A')).hom ▷ (braid A' A)) ⊗≫ ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A')) ◁ ((Cattrace.ScalarBox.scalarBoxTensorLeft A' A s).hom ▷ (braid A' A)) ⊗≫
            ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A')) ◁ (Cattrace.ScalarBox.scalarBoxNat (braid A' A) s).hom ⊗≫ ((braid A' A) ≫ (h ⊗ₘ 𝟙 A')) ◁ ((syllepsis A A').hom ▷
            (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)) ⊗≫ 𝟙 ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)) := by
  have hF : (Cattrace.ScalarBox.scalarBoxNat (braid A' A ≫ (h ⊗ₘ 𝟙 A') ≫ braid A A') s).hom = (α_ (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s) (braid A' A) ((h ⊗ₘ 𝟙 A') ≫
        (braid A A'))).inv ≫ (Cattrace.ScalarBox.scalarBoxNat (braid A' A) s).hom ▷ ((h ⊗ₘ 𝟙 A') ≫ (braid A A')) ≫ (α_ (braid A' A) (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)
        ((h ⊗ₘ 𝟙 A') ≫ (braid A A'))).hom ≫
      (braid A' A) ◁ ((α_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) (h ⊗ₘ 𝟙 A') (braid A A')).inv ≫ (Cattrace.ScalarBox.scalarBoxNat (h ⊗ₘ 𝟙 A') s).hom ▷ (braid A A') ≫
            (α_ (h ⊗ₘ 𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) (braid A A')).hom ≫ (h ⊗ₘ 𝟙 A') ◁ (Cattrace.ScalarBox.scalarBoxNat (braid A A') s).hom ≫ (α_ (h ⊗ₘ 𝟙 A')
            (braid A A') (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s)).inv) ≫ (α_ (braid A' A) ((h ⊗ₘ 𝟙 A') ≫ (braid A A')) (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s)).inv := by
    rw [Cattrace.ScalarBox.scalarBoxNat_comp (braid A' A) ((h ⊗ₘ 𝟙 A') ≫ braid A A') s, Cattrace.ScalarBox.scalarBoxNat_comp (h ⊗ₘ 𝟙 A') (braid A A') s]
  have hu : (Cattrace.ScalarBox.scalarBoxNat (𝟙 (A ⊗ A')) s).hom =
      (ρ_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)).hom ≫ (λ_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)).inv :=
    TwoDualizableData.scalarBoxNatUnit (A ⊗ A') s
  have hn : (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) ◁ (syllepsis A A').hom ≫ (ρ_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)).hom ≫ (λ_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)).inv
        =
      ((α_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) (braid A A') (braid A' A)).inv ≫ (Cattrace.ScalarBox.scalarBoxNat (braid A A') s).hom ▷ (braid A' A) ≫ (α_ (braid A A')
            (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s) (braid A' A)).hom ≫ (braid A A') ◁ (Cattrace.ScalarBox.scalarBoxNat (braid A' A) s).hom ≫ (α_ (braid A A') (braid A' A)
            (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)).inv) ≫ (syllepsis A A').hom ▷ (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) := by
    have hn := Cattrace.ScalarBox.scalarBoxNat_natural₂ (syllepsis A A').hom s
    rw [Cattrace.ScalarBox.scalarBoxNat_comp (braid A A') (braid A' A) s, hu] at hn
    exact hn
  refine Eq.trans (by bicategory) (Eq.trans (scBoxSeam_core_abs (ν := (syllepsis A A')) (bnL := (braidNat (𝟙 A') (Cattrace.ScalarBox.scalarBox (X := A) s))) (bnR :=
        (braidNat (Cattrace.ScalarBox.scalarBox (X := A) s) (𝟙 A'))) (stl := (Cattrace.ScalarBox.scalarBoxTensorLeft A' A s)) (TS := (whiskerNatRight (Cattrace.ScalarBox.scalarBoxNat h s)
        (𝟙 A')).hom) (Su := (Cattrace.ScalarBox.scalarBoxNat (braid A' A ≫ (h ⊗ₘ 𝟙 A') ≫ braid A A') s).hom) (Sb' := (Cattrace.ScalarBox.scalarBoxNat (braid A' A) s).hom)
        (Shx := (Cattrace.ScalarBox.scalarBoxNat (h ⊗ₘ 𝟙 A') s).hom) (Sb := (Cattrace.ScalarBox.scalarBoxNat (braid A A') s).hom)
    (Eq.trans (by bicategory) (Eq.trans (scBoxSeam_crossings A' h s) (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans (congrArg (fun (t : (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s) ≫ ((braid A' A) ≫ ((h ⊗ₘ 𝟙 A') ≫ (braid A A'))) ⟶
          ((braid A' A) ≫ ((h ⊗ₘ 𝟙 A') ≫ (braid A A'))) ≫ (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s)) => 𝟙 ((Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s) ≫ (braid A' A)
          ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A')) ⊗≫ t ⊗≫ 𝟙 ((braid A' A) ≫ (h ⊗ₘ 𝟙 A') ≫ (braid A A') ≫ (Cattrace.ScalarBox.scalarBox (X := A' ⊗ A) s))) hF) (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans (congrArg (fun (t : (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) ≫ ((braid A A') ≫ (braid A' A)) ⟶ 𝟙 (A ⊗ A') ≫
          (Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s)) => 𝟙 ((Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s) ≫ (braid A A') ≫ (braid A' A)) ⊗≫ t ⊗≫ 𝟙 ((Cattrace.ScalarBox.scalarBox (X := A ⊗ A') s))) hn.symm)
          (by bicategory)))) (by bicategory))

namespace ShadowEventsUpper

variable {A : B}

/-- **The seam square of the scalar box** — `ScBoxSeamCore d s f g` holds for raw upper events `d`, every scalar `s` and all boxes
`f : A ⟶ X`, `g : X ⟶ A`. Steps: unfold `nuOpen`, `scBoxUp`, `scBoxHeadUp`, `scBox`, `scBoxEnd`; the two
sides are the flat chains of `scBoxSeam_square_abs`; its hypotheses are the core `scBoxSeam_core d.dual (f ≫ g) s`, the slot fact
(`Cattrace.ScalarBox.scalarBoxNat_comp f g s`, `whiskerNatRight_id_hom_g4`, functoriality of `⊗` on 2-cells) and the multiplicativity of the
centrality along the upper word and along `b_{A',A} ⊙ e'` (`Cattrace.ScalarBox.scalarBoxNat_comp`). No hypothesis about the braiding at the
unit object is needed; one syllepsis on each side of the statement. -/
theorem scBoxSeamCore (d : ShadowEventsUpper A) (s : unitObj B ⟶ unitObj B) {X : B} (f : A ⟶ X) (g : X ⟶ A) :
    ScBoxSeamCore d s f g := by
  have hφ : ((α_ f (Cattrace.ScalarBox.scalarBox s) g).inv ≫ (Cattrace.ScalarBox.scalarBoxNat f s).inv ▷ g ≫ (α_ (Cattrace.ScalarBox.scalarBox s) f g).hom) ≫ (Cattrace.ScalarBox.scalarBoxNat (f ≫ g) s).hom
        =
      f ◁ (Cattrace.ScalarBox.scalarBoxNat g s).hom ≫ (α_ f g (Cattrace.ScalarBox.scalarBox s)).inv := by
    rw [Cattrace.ScalarBox.scalarBoxNat_comp f g s]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  have hsl : ((tensorFun B).map₂ (((α_ f (Cattrace.ScalarBox.scalarBox s) g).inv ≫ (Cattrace.ScalarBox.scalarBoxNat f s).inv ▷ g ≫ (α_ (Cattrace.ScalarBox.scalarBox s) f g).hom) ×ₘ 𝟙 (𝟙 d.dual))
        ≫ (tensorRightComp (Cattrace.ScalarBox.scalarBox s) (f ≫ g) d.dual).inv) ≫ (whiskerNatRight (Cattrace.ScalarBox.scalarBoxNat (f ≫ g) s) (𝟙 d.dual)).hom = ((tensorFun B).map₂
        ((f ◁ (Cattrace.ScalarBox.scalarBoxNat g s).hom ≫ (α_ f g (Cattrace.ScalarBox.scalarBox s)).inv) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp (f ≫ g) (Cattrace.ScalarBox.scalarBox s) d.dual).inv) := by
    rw [whiskerNatRight_id_hom_g4]
    simp only [tensorRightHom₁₁, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext hφ (Category.comp_id _)
  have hW : (Cattrace.ScalarBox.scalarBoxNat (d.coev ≫ braid d.dual A ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) s).hom = (α_ (Cattrace.ScalarBox.scalarBox (X := unitObj B) s) d.coev
        ((braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev)).inv ≫ (Cattrace.ScalarBox.scalarBoxNat d.coev s).hom ▷ ((braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev)
        ≫ (α_ d.coev (Cattrace.ScalarBox.scalarBox (X := d.dual ⊗ A) s) ((braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev)).hom ≫
      d.coev ◁ ((α_ (Cattrace.ScalarBox.scalarBox (X := d.dual ⊗ A) s) (braid d.dual A) (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev)).inv ≫ (Cattrace.ScalarBox.scalarBoxNat (braid d.dual A) s).hom ▷
            (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) ≫ (α_ (braid d.dual A) (Cattrace.ScalarBox.scalarBox (X := A ⊗ d.dual) s) (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev)).hom ≫
        (braid d.dual A) ◁ ((α_ (Cattrace.ScalarBox.scalarBox (X := A ⊗ d.dual) s) ((f ≫ g) ⊗ₘ 𝟙 d.dual) d.ev).inv ≫ (Cattrace.ScalarBox.scalarBoxNat ((f ≫ g) ⊗ₘ 𝟙 d.dual) s).hom ▷ d.ev
              ≫ (α_ ((f ≫ g) ⊗ₘ 𝟙 d.dual) (Cattrace.ScalarBox.scalarBox (X := A ⊗ d.dual) s) d.ev).hom ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ◁ (Cattrace.ScalarBox.scalarBoxNat d.ev s).hom
              ≫ (α_ ((f ≫ g) ⊗ₘ 𝟙 d.dual) d.ev (Cattrace.ScalarBox.scalarBox (X := unitObj B) s)).inv) ≫ (α_ (braid d.dual A) (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev)
              (Cattrace.ScalarBox.scalarBox (X := unitObj B) s)).inv) ≫
      (α_ d.coev ((braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) (Cattrace.ScalarBox.scalarBox (X := unitObj B) s)).inv := by
    rw [Cattrace.ScalarBox.scalarBoxNat_comp d.coev (braid d.dual A ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) s,
      Cattrace.ScalarBox.scalarBoxNat_comp (braid d.dual A) (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) s, Cattrace.ScalarBox.scalarBoxNat_comp ((f ≫ g) ⊗ₘ 𝟙 d.dual) d.ev s]
  have hE : (Cattrace.ScalarBox.scalarBoxNat (braid d.dual A ≫ d.ev) s).hom = (α_ (Cattrace.ScalarBox.scalarBox (X := d.dual ⊗ A) s) (braid d.dual A) d.ev).inv ≫
        (Cattrace.ScalarBox.scalarBoxNat (braid d.dual A) s).hom ▷ d.ev ≫ (α_ (braid d.dual A) (Cattrace.ScalarBox.scalarBox (X := A ⊗ d.dual) s) d.ev).hom ≫ (braid d.dual A) ◁
        (Cattrace.ScalarBox.scalarBoxNat d.ev s).hom ≫ (α_ (braid d.dual A) d.ev (Cattrace.ScalarBox.scalarBox (X := unitObj B) s)).inv :=
    Cattrace.ScalarBox.scalarBoxNat_comp (braid d.dual A) d.ev s
  have hc := scBoxSeam_square_abs (ν := (syllepsis A d.dual)) (bnL := (braidNat (𝟙 d.dual) (Cattrace.ScalarBox.scalarBox (X := A) s))) (bnR := (braidNat (Cattrace.ScalarBox.scalarBox (X := A) s)
        (𝟙 d.dual))) (stl := (Cattrace.ScalarBox.scalarBoxTensorLeft d.dual A s)) (su := (Cattrace.ScalarBox.scalarBoxUnit s)) (Sc' := (Cattrace.ScalarBox.scalarBoxNat d.coev s)) (TS :=
        (whiskerNatRight (Cattrace.ScalarBox.scalarBoxNat (f ≫ g) s) (𝟙 d.dual)).hom) (Sb' := (Cattrace.ScalarBox.scalarBoxNat (braid d.dual A) s).hom) (Shx :=
        (Cattrace.ScalarBox.scalarBoxNat ((f ≫ g) ⊗ₘ 𝟙 d.dual) s).hom) (Se' := (Cattrace.ScalarBox.scalarBoxNat d.ev s).hom) (SL := ((tensorFun B).map₂ (((α_ f
        (Cattrace.ScalarBox.scalarBox s) g).inv ≫ (Cattrace.ScalarBox.scalarBoxNat f s).inv ▷ g ≫ (α_ (Cattrace.ScalarBox.scalarBox s) f g).hom) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp
        (Cattrace.ScalarBox.scalarBox s) (f ≫ g) d.dual).inv)) (SR := ((tensorFun B).map₂ ((f ◁ (Cattrace.ScalarBox.scalarBoxNat g s).hom ≫ (α_ f g (Cattrace.ScalarBox.scalarBox s)).inv) ×ₘ 𝟙
        (𝟙 d.dual)) ≫ (tensorRightComp (f ≫ g) (Cattrace.ScalarBox.scalarBox s) d.dual).inv)) (SW := (Cattrace.ScalarBox.scalarBoxNat (d.coev ≫ braid d.dual A ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual)
        ≫ d.ev) s).hom) (Se := (Cattrace.ScalarBox.scalarBoxNat (braid d.dual A ≫ d.ev) s).hom)
    (Eq.trans (by bicategory) (Eq.trans (scBoxSeam_core d.dual (f ≫ g) s) (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans hsl (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans (congrArg (fun (t : (Cattrace.ScalarBox.scalarBox (X := unitObj B) s) ≫ (d.coev ≫ (braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual)
          ≫ d.ev) ⟶ (d.coev ≫ (braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) ≫ (Cattrace.ScalarBox.scalarBox (X := unitObj B) s)) => 𝟙 ((Cattrace.ScalarBox.scalarBox (X := unitObj B) s)
          ≫ d.coev ≫ (braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev) ⊗≫ t ⊗≫ 𝟙 (d.coev ≫ (braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev ≫
          (Cattrace.ScalarBox.scalarBox (X := unitObj B) s))) hW) (by bicategory)))
    (Eq.trans (by bicategory) (Eq.trans (congrArg (fun (t : (Cattrace.ScalarBox.scalarBox (X := d.dual ⊗ A) s) ≫ ((braid d.dual A) ≫ d.ev) ⟶ ((braid d.dual A) ≫ d.ev)
          ≫ (Cattrace.ScalarBox.scalarBox (X := unitObj B) s)) => 𝟙 ((Cattrace.ScalarBox.scalarBox (X := d.dual ⊗ A) s) ≫ (braid d.dual A) ≫ d.ev) ⊗≫ t ⊗≫ 𝟙 ((braid d.dual A)
          ≫ d.ev ≫ (Cattrace.ScalarBox.scalarBox (X := unitObj B) s))) hE) (by bicategory)))
  unfold ScBoxSeamCore
  simp only [nuOpen, Cattrace.ScalarBox.scBoxUp, Cattrace.ScalarBox.scBoxHeadUp, Cattrace.ScalarBox.scBox, Cattrace.ScalarBox.scBoxEnd, Cattrace.ScalarBox.shUpMapIso, Cattrace.ScalarBox.shLoMapIso, bicategoricalIsoComp,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Category.assoc]
  exact Eq.trans (by bicategory)
    (Eq.trans (congrArg (fun (t : d.coev ≫ (braid d.dual A) ≫ ((f ≫ (Cattrace.ScalarBox.scalarBox s ≫ g)) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual) ≫ (braid d.dual A) ≫ d.ev ⟶ d.coev
          ≫ (braid d.dual A) ≫ ((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev ≫ s) =>
      𝟙 ((d.coev ≫ braid d.dual A) ≫ (((f ≫ (Cattrace.ScalarBox.scalarBox s ≫ g)) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ (braid d.dual A ≫ d.ev)))) ⊗≫ t ⊗≫ 𝟙 ((d.coev
            ≫ (braid d.dual A ≫ (((f ≫ g) ⊗ₘ 𝟙 d.dual) ≫ d.ev))) ≫ s)) hc) (by bicategory))

end ShadowEventsUpper

end Cattrace
