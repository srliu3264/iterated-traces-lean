import Cattrace.Bicategory.Monoidal.Basic
import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The eight structure maps of the penumbra of Theorem 6.18

DAG node `def_penumbra_maps_B`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1262-1264,
"The maps are defined in Figure `fig:penumbra_maps_B`") and that figure (`II-four_shadows_maps.tex`,
subfigures in the order `rspl, luspl, uspl, spl, lspl, ruspl, iunit, ounit`; PDF Figure 6.26 (E)-(L),
p. 26; the names of the maps in `STY-text.sty` lines 55-62 and Definition 5.1, lines 780-793). For a
symmetric monoidal bicategory `B` (`Cattrace.SymmetricMonoidalBicategory`), a 0-cell `A` with chosen
2-dualizability data `d : TwoDualizableData A` (`A* = d.dual`, `C = d.coev`, `E = d.ev`, `C* = d.coevDual`,
`E* = d.evDual`, the dual pairs `C ⊣ C*` and `E ⊣ E*` with `I_C = d.coevUnit`, `P_C = d.coevCounit`,
`C_E = d.evUnit`, `L_E = d.evCounit`; `Cattrace.Bicategory.Monoidal.TwoDualizable`) and the four functors
`⟨−⟩ = d.sh`, `⟨⟨−⟩⟩ = d.dsh`, `⟨⟨−⟩ = d.csh`, `⟨−⟩⟩ = d.esh : B(A, A) ⥤ B(I, I)` of
`Cattrace.Paper.PenumbraFunctorsB` (DAG node `def_penumbra_functors_B`), this module defines, for
`f, g ∈ B(A, A)`, the six structure maps and the two units of a penumbra (Definition 5.1,
`Cattrace.Penumbra`) valued in `T = B(I, I)`:

| node | tex | Lean | type |
|---|---|---|---|
| (E) `λ_dsh` | `rspl` | `lambdaDsh f g` | `⟨⟨f⟩⟩ ⊙ ⟨⟨g⟩ ⟶ ⟨⟨f ⊙ g⟩⟩` |
| (F) `κ_dsh` | `luspl` | `kappaDsh f g` | `⟨⟨f ⊙ g⟩⟩ ⟶ ⟨f⟩⟩ ⊙ ⟨⟨g⟩⟩` |
| (G) `λ_esh` | `uspl` | `lambdaEsh f g` | `⟨⟨f⟩⟩ ⊙ ⟨g⟩ ⟶ ⟨f ⊙ g⟩⟩` |
| (H) `κ_csh` | `spl` | `kappaCsh f g` | `⟨⟨f ⊙ g⟩ ⟶ ⟨f⟩ ⊙ ⟨⟨g⟩⟩` |
| (I) `λ_sh` | `lspl` | `lambdaSh f g` | `⟨⟨f⟩ ⊙ ⟨g⟩ ⟶ ⟨f ⊙ g⟩` |
| (J) `κ_sh` | `ruspl` | `kappaSh f g` | `⟨f ⊙ g⟩ ⟶ ⟨f⟩ ⊙ ⟨g⟩⟩` |
| (K) `ι_csh` | `iunit` | `iotaCsh` | `U_I ⟶ ⟨⟨U_A⟩` |
| (L) `ι_esh` | `ounit` | `iotaEsh` | `⟨U_A⟩⟩ ⟶ U_I` |

The product `⊙` of `T` is `≫` on `I ⟶ I` (DAG node `def_unit_endomorphism_category`,
`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`, whose scoped instance
`Cattrace.EndMonoidal.endMonoidalCategory` has `tensorObj f g := f ≫ g` by definition), so the types above
are, up to that `rfl`, the field types `lambda_dsh M N : (dsh A).obj M ⊗ (csh A).obj N ⟶ (dsh A).obj (M ≫ N)`,
..., `iota_csh A : 𝟙_ T ⟶ (csh A).obj (𝟙 A)`, `iota_esh A : (esh A).obj (𝟙 A) ⟶ 𝟙_ T` of
`Cattrace.Penumbra B (I ⟶ I)`; the families over all 0-cells, in that form, are
`PenumbraMapsB.lambda_dsh data`, ... below. Assembling them into a `Penumbra` needs the eight axioms
(P1)-(P8) (DAG nodes `lem_penumbra_B_P1`-`P8`) and the naturalities (`lem_penumbra_maps_B_natural`),
which is the business of `thm_monoidal_to_umbra`; nothing here is proved, everything is data, no `sorry`.

## The cells (the node's notation, the choices (a)-(e) of its note)

Write `U := 𝟙 A*`, `X_f := f ⊗ₘ 𝟙 A*` (the strand `A` carrying `f`, `A*` carried along; the paper's
`f ⊗ U`), `Y_f := 𝟙 A* ⊗ₘ f`, `b := braid A A* : A ⊗ A* → A* ⊗ A`, `b' := braid A* A`, `1 := 𝟙 (A ⊗ A*)`,
`1' := 𝟙 (A* ⊗ A)`. The non-structural 2-cells, all in Mathlib's directions:

* `P_C = d.coevCounit : C* ⊙ C ⇒ 1`, `I_C = d.coevUnit : U_I ⇒ C ⊙ C*`, `C_E = d.evUnit : 1' ⇒ E ⊙ E*`,
  `L_E = d.evCounit : E* ⊙ E ⇒ U_I` (the dual pairs `C ⊣ C*`, `E ⊣ E*` of `def_2_dualizable`);
* the merging along the unit strand `φ_{f,g} = tensorRightMerge f g A* : X_f ⊙ X_g ⇒ X_{f ⊙ g}`, which is
  `χ⁻¹_{(f,U),(g,U)} ; (1_{f ⊙ g} ⊗ l_U)` — the inverse tensorator of `⊗` followed by the removal of `U ⊙ U`
  by the left unitor `l_U` of `B(A*, A*)` (the node's choice (b); `Cattrace.Bicategory.Monoidal.TensorInterchange`,
  DAG node `lem_tensor_interchange_unit_strand_assoc`), and its inverse `φ⁻¹_{f,g} = (tensorRightComp f g A*).inv`
  (`tensorRightMerge f g A* = (tensorRightComp f g A*).hom` by `rfl`);
* the pseudonaturality 2-cells of the braiding, `b_{(g,U)} = (braidNat g U).hom : X_g ⊙ b ⇒ b ⊙ Y_g` and
  `β_f = b_{(U,f)}⁻¹ = (braidNat U f).inv : b' ⊙ X_f ⇒ Y_f ⊙ b'` (choice (e));
* the syllepsis `ν_{A,A*} = syllepsis A A* : b ⊙ b' ≅ 1` and `ν_{A*,A} = syllepsis A* A : b' ⊙ b ≅ 1'`
  (`Cattrace.Bicategory.Monoidal.Sylleptic`);
* the unit constraints of `⊗`, `ι_{A,A*} = (tensorFun B).mapId (A, A*) : U_A ⊗ U ≅ 1` and
  `ι_{A*,A} = (tensorFun B).mapId (A*, A) : U ⊗ U_A ≅ 1'`, which enter only `ι_csh` and `ι_esh`.

## Bracketing and the structural cells

Every word `I → I` is bracketed from the right, as the functor values of `PenumbraFunctorsB` are
(`⟨⟨f⟩⟩ = E* ≫ (b' ≫ (X_f ≫ C*))`, ...), and a cell on a block of consecutive factors is whiskered by the
identities of the factors before it (nested `◁`) and after it (`▷`). The node fixes the non-structural
cells and their order and leaves the bracketing to Lean, the structural 2-cells between two bracketings
being the unique coherence isomorphisms (DAG nodes `mathlib_bicategory_coherence`,
`mathlib_associator_unitor_naturality`): here they are supplied by Mathlib's `⊗≫` (`bicategoricalComp`,
`Mathlib/Tactic/CategoryTheory/BicategoricalComp.lean`), as in `Cattrace.Bicategory.Monoidal.Basic`.
So in the six binary maps the node's structural steps — the associators, and the unitors that remove the
unit 1-cell left by `P_C` or `ν` ([E2], [I2], [G2], [G6], the left unitor of the block to its right,
choice (c)) or insert the unit 1-cell that `C_E` or `ν⁻¹` consumes ([F3], [H2], [H4], [J3], choice (d)) —
are the coherence isomorphisms `⊗≫` inserts between the written cells; in right-nested words these are
left unitors of the block to the right of the unit, equal to the node's `r_b⁻¹`, `l_{b'}⁻¹` by the
triangle axiom of `B`. The two units `ι_csh`, `ι_esh` are short and written out in full, with the node's
`r_C⁻¹` ([K2]) and `l_E` ([L2]) by name. Consumers that need a specific bracketing rewrite with the
`bicategory` tactic or `bicategoricalComp`'s definition.

## Conventions

Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is "`α` then `β`"); `X ⊗ Y`, `f ⊗ₘ g`
are the tensor product of `Cattrace.Bicategory.Monoidal.Basic`; `◁`, `▷` are the bicategory's whiskerings;
`Bicategory.associator`, `Bicategory.rightUnitor`, `Bicategory.leftUnitor` are written by name. Circuit
diagrams (Section 6): `C` emits `A` below `A*`, `E` consumes `A*` below `A`, `E*` emits `A*` below `A`, `C*`
consumes `A` below `A*`, `X_f` acts on the strand `A` of `A ⊗ A*`, `Y_f` on the strand `A` of `A* ⊗ A`. The
figure's label `P_C` on (F) is a typo for `C_E` (the map inserts the pair `E ⊙ E*`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- (E) `λ_dsh(f, g) : ⟨⟨f⟩⟩ ⊙ ⟨⟨g⟩ ⟶ ⟨⟨f ⊙ g⟩⟩` (tex `rspl`; Figure 6.26 (E), label `P_C`): on the word
`E* ⊙ b' ⊙ X_f ⊙ C* ⊙ C ⊙ X_g ⊙ C*`, [E1] `P_C` on the block `C* ⊙ C`, giving `E* ⊙ b' ⊙ X_f ⊙ 1 ⊙ X_g ⊙ C*`;
[E2] the left unitor of `X_g ⊙ C*` removing `1` (supplied by `⊗≫`); [E3] `φ_{f,g}` on `X_f ⊙ X_g`, giving
`E* ⊙ b' ⊙ X_{f ⊙ g} ⊙ C* = ⟨⟨f ⊙ g⟩⟩`. The leading `𝟙 _ ⊗≫` rebrackets the product `⟨⟨f⟩⟩ ≫ ⟨⟨g⟩` into the
right-nested word. -/
def lambdaDsh (f g : A ⟶ A) : d.dsh.obj f ≫ d.csh.obj g ⟶ d.dsh.obj (f ≫ g) :=
  𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫
      (d.coev ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
    d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁
      (d.coevCounit ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
    d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ d.coevDual))

/-- (I) `λ_sh(f, g) : ⟨⟨f⟩ ⊙ ⟨g⟩ ⟶ ⟨f ⊙ g⟩` (tex `lspl`; Figure 6.26 (I), label `P_C`): on the word
`C ⊙ X_f ⊙ C* ⊙ C ⊙ X_g ⊙ b ⊙ E`, [I1] `P_C` on `C* ⊙ C`; [I2] the left unitor of `X_g ⊙ b ⊙ E` (by `⊗≫`);
[I3] `φ_{f,g}` on `X_f ⊙ X_g`, giving `C ⊙ X_{f ⊙ g} ⊙ b ⊙ E = ⟨f ⊙ g⟩`. -/
def lambdaSh (f g : A ⟶ A) : d.csh.obj f ≫ d.sh.obj g ⟶ d.sh.obj (f ≫ g) :=
  𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫
      (d.coev ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁
      (d.coevCounit ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    d.coev ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))

/-- (G) `λ_esh(f, g) : ⟨⟨f⟩⟩ ⊙ ⟨g⟩ ⟶ ⟨f ⊙ g⟩⟩` (tex `uspl`; Figure 6.26 (G), label `P_C`): on the word
`E* ⊙ b' ⊙ X_f ⊙ C* ⊙ C ⊙ X_g ⊙ b ⊙ E`, [G1] `P_C` on `C* ⊙ C`; [G2] the left unitor of `X_g ⊙ b ⊙ E` (by
`⊗≫`); [G3] `φ_{f,g}` on `X_f ⊙ X_g`, giving `E* ⊙ b' ⊙ X_{f ⊙ g} ⊙ b ⊙ E`; [G4] `β_{f ⊙ g} = b_{(U,f ⊙ g)}⁻¹` on
`b' ⊙ X_{f ⊙ g}`, giving `E* ⊙ Y_{f ⊙ g} ⊙ b' ⊙ b ⊙ E`; [G5] `ν_{A*,A}` on `b' ⊙ b`, giving
`E* ⊙ Y_{f ⊙ g} ⊙ 1' ⊙ E`; [G6] `l_E` (by `⊗≫`), giving `E* ⊙ Y_{f ⊙ g} ⊙ E = ⟨f ⊙ g⟩⟩`. -/
def lambdaEsh (f g : A ⟶ A) : d.dsh.obj f ≫ d.sh.obj g ⟶ d.esh.obj (f ≫ g) :=
  𝟙 ((d.evDual ≫ (braid d.dual A ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫
      (d.coev ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
    d.evDual ◁ (braid d.dual A ◁ ((f ⊗ₘ 𝟙 d.dual) ◁
      (d.coevCounit ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))) ⊗≫
    d.evDual ◁ (braid d.dual A ◁ (tensorRightMerge f g d.dual ▷ (braid A d.dual ≫ d.ev))) ⊗≫
    d.evDual ◁ ((braidNat (𝟙 d.dual) (f ≫ g)).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
    d.evDual ◁ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ◁ ((syllepsis d.dual A).hom ▷ d.ev)) ⊗≫
    𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (f ≫ g)) ≫ d.ev))

/-- (F) `κ_dsh(f, g) : ⟨⟨f ⊙ g⟩⟩ ⟶ ⟨f⟩⟩ ⊙ ⟨⟨g⟩⟩` (tex `luspl`; Figure 6.26 (F), whose label `P_C` is a typo for
`C_E`): on the word `E* ⊙ b' ⊙ X_{f ⊙ g} ⊙ C*`, [F1] `φ⁻¹_{f,g}` on `X_{f ⊙ g}`, giving `E* ⊙ b' ⊙ X_f ⊙ X_g ⊙ C*`;
[F2] `β_f = b_{(U,f)}⁻¹` on `b' ⊙ X_f`, giving `E* ⊙ Y_f ⊙ b' ⊙ X_g ⊙ C*`; [F3] the inverse left unitor inserting
`1'` before `b'` (by `⊗≫`); [F4] `C_E` on `1'`, giving `E* ⊙ Y_f ⊙ E ⊙ E* ⊙ b' ⊙ X_g ⊙ C* = ⟨f⟩⟩ ⊙ ⟨⟨g⟩⟩`; the
trailing `⊗≫ 𝟙 _` rebrackets into the product `⟨f⟩⟩ ≫ ⟨⟨g⟩⟩`. -/
def kappaDsh (f g : A ⟶ A) : d.dsh.obj (f ≫ g) ⟶ d.esh.obj f ≫ d.dsh.obj g :=
  d.evDual ◁ (braid d.dual A ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual)) ⊗≫
    d.evDual ◁ ((braidNat (𝟙 d.dual) f).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⊗≫
    d.evDual ◁ ((𝟙 d.dual ⊗ₘ f) ◁
      (d.evUnit ▷ (braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
    𝟙 ((d.evDual ≫ ((𝟙 d.dual ⊗ₘ f) ≫ d.ev)) ≫
      (d.evDual ≫ (braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))

/-- (H) `κ_csh(f, g) : ⟨⟨f ⊙ g⟩ ⟶ ⟨f⟩ ⊙ ⟨⟨g⟩⟩` (tex `spl`; Figure 6.26 (H), label `C_E`): on the word
`C ⊙ X_{f ⊙ g} ⊙ C*`, [H1] `φ⁻¹_{f,g}` on `X_{f ⊙ g}`, giving `C ⊙ X_f ⊙ X_g ⊙ C*`; [H2] the inverse left unitor
inserting `1` before `X_g` (by `⊗≫`); [H3] `ν_{A,A*}⁻¹` on `1`, giving `C ⊙ X_f ⊙ b ⊙ b' ⊙ X_g ⊙ C*`; [H4] the
inverse unitor inserting `1'` after `b` (by `⊗≫`); [H5] `C_E` on `1'`, giving
`C ⊙ X_f ⊙ b ⊙ E ⊙ E* ⊙ b' ⊙ X_g ⊙ C* = ⟨f⟩ ⊙ ⟨⟨g⟩⟩`. -/
def kappaCsh (f g : A ⟶ A) : d.csh.obj (f ≫ g) ⟶ d.sh.obj f ≫ d.dsh.obj g :=
  d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁
      ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁
      (d.evUnit ▷ (braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ⊗≫
    𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      (d.evDual ≫ (braid d.dual A ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))

/-- (J) `κ_sh(f, g) : ⟨f ⊙ g⟩ ⟶ ⟨f⟩ ⊙ ⟨g⟩⟩` (tex `ruspl`; Figure 6.26 (J), label `C_E`): on the word
`C ⊙ X_{f ⊙ g} ⊙ b ⊙ E`, [J1] `φ⁻¹_{f,g}` on `X_{f ⊙ g}`, giving `C ⊙ X_f ⊙ X_g ⊙ b ⊙ E`; [J2] `b_{(g,U)}` on
`X_g ⊙ b`, giving `C ⊙ X_f ⊙ b ⊙ Y_g ⊙ E`; [J3] the inverse unitor inserting `1'` after `b` (by `⊗≫`); [J4]
`C_E` on `1'`, giving `C ⊙ X_f ⊙ b ⊙ E ⊙ E* ⊙ Y_g ⊙ E = ⟨f⟩ ⊙ ⟨g⟩⟩`. -/
def kappaSh (f g : A ⟶ A) : d.sh.obj (f ≫ g) ⟶ d.sh.obj f ≫ d.esh.obj g :=
  d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((braidNat g (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
    d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁
      (d.evUnit ▷ ((𝟙 d.dual ⊗ₘ g) ≫ d.ev)))) ⊗≫
    𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫
      (d.evDual ≫ ((𝟙 d.dual ⊗ₘ g) ≫ d.ev)))

/-- (K) `ι_csh : U_I ⟶ ⟨⟨U_A⟩ = C ⊙ X_{U_A} ⊙ C*` (tex `iunit`; Figure 6.26 (K), label `I_C`), written out:
[K1] `I_C : U_I ⇒ C ⊙ C*`; [K2] `r_C⁻¹` on `C`, giving `(C ⊙ 1) ⊙ C*` (the node's choice (d)), then the
associator to `C ⊙ (1 ⊙ C*)`; [K3] `ι_{A,A*}⁻¹` on `1`, giving `C ⊙ (U_A ⊗ U) ⊙ C* = ⟨⟨U_A⟩`. -/
def iotaCsh : 𝟙 (unitObj B) ⟶ d.csh.obj (𝟙 A) :=
  d.coevUnit ≫ ((Bicategory.rightUnitor d.coev).inv ▷ d.coevDual) ≫
    (Bicategory.associator d.coev (𝟙 (A ⊗ d.dual)) d.coevDual).hom ≫
    d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ▷ d.coevDual)

/-- (L) `ι_esh : ⟨U_A⟩⟩ = E* ⊙ Y_{U_A} ⊙ E ⟶ U_I` (tex `ounit`; Figure 6.26 (L), label `L_E`), written out:
[L1] `ι_{A*,A}` on `Y_{U_A} = U ⊗ U_A`, giving `E* ⊙ 1' ⊙ E`; [L2] `l_E` on `1' ⊙ E`, giving `E* ⊙ E`;
[L3] `L_E : E* ⊙ E ⇒ U_I`. -/
def iotaEsh : d.esh.obj (𝟙 A) ⟶ 𝟙 (unitObj B) :=
  d.evDual ◁ (((tensorFun B).mapId (d.dual, A)).hom ▷ d.ev) ≫
    d.evDual ◁ (Bicategory.leftUnitor d.ev).hom ≫ d.evCounit

end TwoDualizableData

/-! ### The families over the data of every 0-cell

The eight maps as families over `data : ∀ A : B, TwoDualizableData A`, in the shape of the fields
`lambda_dsh`, ..., `iota_esh` of a `Cattrace.Penumbra B (I ⟶ I)` with the functors
`PenumbraFunctorsB.sh data`, ... (the product `⊗` of `T = I ⟶ I` being `≫`). -/

namespace PenumbraMapsB

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- `λ_dsh` for every 0-cell (the field `lambda_dsh`). -/
abbrev lambda_dsh {A : B} (M N : A ⟶ A) :
    (PenumbraFunctorsB.dsh data A).obj M ≫ (PenumbraFunctorsB.csh data A).obj N ⟶
      (PenumbraFunctorsB.dsh data A).obj (M ≫ N) :=
  (data A).lambdaDsh M N

/-- `κ_dsh` for every 0-cell (the field `kappa_dsh`). -/
abbrev kappa_dsh {A : B} (M N : A ⟶ A) :
    (PenumbraFunctorsB.dsh data A).obj (M ≫ N) ⟶
      (PenumbraFunctorsB.esh data A).obj M ≫ (PenumbraFunctorsB.dsh data A).obj N :=
  (data A).kappaDsh M N

/-- `λ_esh` for every 0-cell (the field `lambda_esh`). -/
abbrev lambda_esh {A : B} (M N : A ⟶ A) :
    (PenumbraFunctorsB.dsh data A).obj M ≫ (PenumbraFunctorsB.sh data A).obj N ⟶
      (PenumbraFunctorsB.esh data A).obj (M ≫ N) :=
  (data A).lambdaEsh M N

/-- `κ_csh` for every 0-cell (the field `kappa_csh`). -/
abbrev kappa_csh {A : B} (M N : A ⟶ A) :
    (PenumbraFunctorsB.csh data A).obj (M ≫ N) ⟶
      (PenumbraFunctorsB.sh data A).obj M ≫ (PenumbraFunctorsB.dsh data A).obj N :=
  (data A).kappaCsh M N

/-- `λ_sh` for every 0-cell (the field `lambda_sh`). -/
abbrev lambda_sh {A : B} (M N : A ⟶ A) :
    (PenumbraFunctorsB.csh data A).obj M ≫ (PenumbraFunctorsB.sh data A).obj N ⟶
      (PenumbraFunctorsB.sh data A).obj (M ≫ N) :=
  (data A).lambdaSh M N

/-- `κ_sh` for every 0-cell (the field `kappa_sh`). -/
abbrev kappa_sh {A : B} (M N : A ⟶ A) :
    (PenumbraFunctorsB.sh data A).obj (M ≫ N) ⟶
      (PenumbraFunctorsB.sh data A).obj M ≫ (PenumbraFunctorsB.esh data A).obj N :=
  (data A).kappaSh M N

/-- `ι_csh` for every 0-cell (the field `iota_csh`). -/
abbrev iota_csh (A : B) : 𝟙 (unitObj B) ⟶ (PenumbraFunctorsB.csh data A).obj (𝟙 A) :=
  (data A).iotaCsh

/-- `ι_esh` for every 0-cell (the field `iota_esh`). -/
abbrev iota_esh (A : B) : (PenumbraFunctorsB.esh data A).obj (𝟙 A) ⟶ 𝟙 (unitObj B) :=
  (data A).iotaEsh

end PenumbraMapsB

/-! ### Check: the field shapes of `Cattrace.Penumbra B (I ⟶ I)`

Under G2's scoped monoidal structure on `I ⟶ I` (`Cattrace.EndMonoidal.endMonoidalCategory`, product
`≫`, unit `𝟙 I`), the eight families have exactly the types of the fields `lambda_dsh`, `kappa_dsh`,
`lambda_esh`, `kappa_csh`, `lambda_sh`, `kappa_sh`, `iota_csh`, `iota_esh` of `Cattrace.Penumbra` for
the functors of `PenumbraFunctorsB` (the monoidal product and unit written by name, to keep clear of
the `⊗` of 0-cells). -/

section PenumbraShapes

open scoped Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A) {A : B} (M N : A ⟶ A)

example : MonoidalCategoryStruct.tensorObj ((PenumbraFunctorsB.dsh data A).obj M)
    ((PenumbraFunctorsB.csh data A).obj N) ⟶ (PenumbraFunctorsB.dsh data A).obj (M ≫ N) :=
  PenumbraMapsB.lambda_dsh data M N

example : (PenumbraFunctorsB.dsh data A).obj (M ≫ N) ⟶
    MonoidalCategoryStruct.tensorObj ((PenumbraFunctorsB.esh data A).obj M)
      ((PenumbraFunctorsB.dsh data A).obj N) :=
  PenumbraMapsB.kappa_dsh data M N

example : MonoidalCategoryStruct.tensorObj ((PenumbraFunctorsB.dsh data A).obj M)
    ((PenumbraFunctorsB.sh data A).obj N) ⟶ (PenumbraFunctorsB.esh data A).obj (M ≫ N) :=
  PenumbraMapsB.lambda_esh data M N

example : (PenumbraFunctorsB.csh data A).obj (M ≫ N) ⟶
    MonoidalCategoryStruct.tensorObj ((PenumbraFunctorsB.sh data A).obj M)
      ((PenumbraFunctorsB.dsh data A).obj N) :=
  PenumbraMapsB.kappa_csh data M N

example : MonoidalCategoryStruct.tensorObj ((PenumbraFunctorsB.csh data A).obj M)
    ((PenumbraFunctorsB.sh data A).obj N) ⟶ (PenumbraFunctorsB.sh data A).obj (M ≫ N) :=
  PenumbraMapsB.lambda_sh data M N

example : (PenumbraFunctorsB.sh data A).obj (M ≫ N) ⟶
    MonoidalCategoryStruct.tensorObj ((PenumbraFunctorsB.sh data A).obj M)
      ((PenumbraFunctorsB.esh data A).obj N) :=
  PenumbraMapsB.kappa_sh data M N

example : MonoidalCategoryStruct.tensorUnit (unitObj B ⟶ unitObj B) ⟶
    (PenumbraFunctorsB.csh data A).obj (𝟙 A) :=
  PenumbraMapsB.iota_csh data A

example : (PenumbraFunctorsB.esh data A).obj (𝟙 A) ⟶
    MonoidalCategoryStruct.tensorUnit (unitObj B ⟶ unitObj B) :=
  PenumbraMapsB.iota_esh data A

end PenumbraShapes

end Cattrace
