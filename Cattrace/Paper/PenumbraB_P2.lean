import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Cattrace.Bicategory.Monoidal.Symmetric
import Cattrace.Bicategory.Monoidal.Sylleptic
import Cattrace.Bicategory.Monoidal.TwoDualizable

/-!
# The second penumbra square (P2) for the penumbra of Theorem 6.18

DAG node `lem_penumbra_B_P2`: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz
theorems*, proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1262-1264:
"the required commutative diagrams follow from conditions on the bicategory and the triangle identities
in Figures `fig:coeval_1_cell` and `fig:coeval_1_cell_2`"); the equation is the second (top right) square
of the figure `def:penumbra` (lines 825-830; PDF Section 5, "The commuting squares for a penumbra"),
numbered as in `def_penumbra`, i.e. the field `associativity_dsh` of `Cattrace.Penumbra`.

For a symmetric monoidal bicategory `B` (`Cattrace.SymmetricMonoidalBicategory`), a 0-cell `A` with
2-dualizability data `d : TwoDualizableData A` (`A* = d.dual`, `C = d.coev`, `E = d.ev`, `C* = d.coevDual`,
`E* = d.evDual`, `P_C = d.coevCounit`, `C_E = d.evUnit`), the four functors `⟨−⟩ = d.sh`, `⟨⟨−⟩⟩ = d.dsh`,
`⟨⟨−⟩ = d.csh`, `⟨−⟩⟩ = d.esh : B(A, A) ⥤ B(I, I)` of `Cattrace.Paper.PenumbraFunctorsB` and the structure
maps `λ_dsh = d.lambdaDsh`, `κ_dsh = d.kappaDsh`, `λ_esh = d.lambdaEsh`, `κ_csh = d.kappaCsh` of
`Cattrace.Paper.PenumbraMapsB` (each the one composite of cells `[E1]-[E3]`, `[F1]-[F4]`, `[G1]-[G6]`,
`[H1]-[H5]` of DAG node `def_penumbra_maps_B`), the square (P2) says, for all `M, N, P ∈ B(A, A)`,

  `(id_{⟨⟨M⟩⟩} ⊗ κ_csh(N, P)) ; a_T⁻¹ ; (λ_esh(M, N) ⊗ id_{⟨⟨P⟩⟩}) = λ_dsh(M, N ⊙ P) ; ⟨⟨a_B⁻¹⟩⟩ ; κ_dsh(M ⊙ N, P)`

as maps `⟨⟨M⟩⟩ ⊗ ⟨⟨N ⊙ P⟩ → ⟨M ⊙ N⟩⟩ ⊗ ⟨⟨P⟩⟩` of `T = (B(I, I), ⊙, U_I)` (DAG node
`def_unit_endomorphism_category`, `Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`), where
`a_T⁻¹ = a⁻¹_{⟨⟨M⟩⟩, ⟨N⟩, ⟨⟨P⟩⟩}` and `a_B⁻¹ = a⁻¹_{M,N,P}`. In `T` the product `⊗` is `≫`, `id ⊗ η` is the
whiskering `◁`, `η ⊗ id` is `▷` and `a_T` is the associator of `B` at the 1-cells `I → I` (the scoped instance
`Cattrace.EndMonoidal.endMonoidalCategory`), so the statement is written below with the bicategory's
`◁`, `▷` and `Bicategory.associator`, exactly the field `associativity_dsh` of `Cattrace.Penumbra B (I ⟶ I)`
for these functors and maps (checked by the `example` at the end, through the scoped instance).

The proof (stage 3, G1) is `TwoDualizableData.associativity_dsh_aux`, the equation in abstract form over the cells as
variables, closed by a chain of `⊗≫`-forms and the `bicategory` tactic with the interchange law, the symmetry axiom and
`tensorRightMerge_assoc`; `TwoDualizableData.associativity_dsh` instantiates it. No `sorry` remains; the node's complete
proof is in the docstring of `TwoDualizableData.associativity_dsh`. Conventions as in `Cattrace.Paper.PenumbraMapsB`: composition is
diagrammatic (`f ≫ g` is the paper's `f ⊙ g`; `α ≫ β` is "`α` then `β`"); `U := 𝟙 A*`, `X_f := f ⊗ₘ 𝟙 A*`,
`Y_f := 𝟙 A* ⊗ₘ f`, `b := braid A A*`, `b' := braid A* A`, `1 := 𝟙 (A ⊗ A*)`, `1' := 𝟙 (A* ⊗ A)`;
`φ_{f,g} = tensorRightMerge f g A*`, `β_f = (braidNat (𝟙 A*) f).inv`, `ν_{A,A*} = syllepsis A A*`,
`ν_{A*,A} = syllepsis A* A`; words are bracketed from the right and a cell "on a block" is whiskered by the
identities of the other factors, the structural 2-cells between bracketings being Mathlib's `⊗≫`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)


/-- The equation (P2) in abstract form, in any bicategory, over the 1-cells and 2-cells that occur in it
(DAG node `lem_penumbra_B_P2`, steps 3-9, with the cells of `def_penumbra_maps_B` as variables):
`Es, b', xM, …` stand for `E*, b', X_M, …`, `pC` for `P_C`, `cE` for `C_E`, `φMN` for `φ_{M,N}`, `φNP'` for
`φ⁻¹_{N,P}`, `φMNP` for `φ_{M,N⊙P}`, `ψ` for `a⁻¹_{M,N,P} ⊗ 1_U`, `φMN_P'` for `φ⁻¹_{M⊙N,P}`, `βMN` for
`β_{M⊙N}`, `ν` for `ν_{A,A*}`, `ν'` for `ν_{A*,A}`. The two hypotheses are the two laws beyond the bicategory
axioms that the node names: `hF`, the associativity of the merges along the unit strand in the form of
step 7 (`(X_M ◁ φ⁻¹_{N,P}) ; a⁻¹ ; (φ_{M,N} ▷ X_P) = φ_{M,N'} ; (a⁻¹ ⊗ 1_U) ; φ⁻¹_{M',P}`, from
`tensorRightMerge_assoc`), and `hZ`, the symmetry axiom in the form of step 8 (`Z = id_{b'}`, from
`syllepsis_symmetry`). The left and right sides are the composites of `kappaCsh`, `lambdaEsh`,
`lambdaDsh`, `kappaDsh` of `Cattrace.Paper.PenumbraMapsB`, unfolded, so that `associativity_dsh` is this
lemma applied to the concrete cells.

**Proof.** A chain of seven forms, each a `⊗≫`-composite of the same atoms in the same whiskering
contexts up to the coherence isomorphisms (which the `bicategory` tactic identifies), with one law
applied between consecutive forms: step 3, the interchange law moving `P_C` in front of the three cells of
`κ_csh(N, P)` on the block `X_{N'} ⊙ C*`; steps 5-6, the interchange law moving `φ_{M,N}` and then `β_{M'}`
in front of the two cells `ν⁻¹_{A,A*}`, `C_E` on the block `X_P ⊙ C*`; step 5 again, the interchange law
moving `C_E` (on the unit factor after `b`) behind `ν_{A*,A}` (on `b' ⊙ b`); step 8, `hZ` on the block `b'`;
step 7, `hF` on the block `X_M ⊙ X_{N'}`; the result is the right side. -/
theorem associativity_dsh_aux {B : Type u} [Bicategory.{w, v} B] {i a a' : B}
    (Es : i ⟶ a') (b' : a' ⟶ a) (xM xN xP xMN xNP xMNP xMN_P : a ⟶ a) (Cs : a ⟶ i) (C : i ⟶ a)
    (b : a ⟶ a') (E : a' ⟶ i) (yMN : a' ⟶ a')
    (pC : Cs ≫ C ⟶ 𝟙 a) (cE : 𝟙 a' ⟶ E ≫ Es)
    (φMN : xM ≫ xN ⟶ xMN) (φNP' : xNP ⟶ xN ≫ xP) (φMNP : xM ≫ xNP ⟶ xMNP) (ψ : xMNP ⟶ xMN_P)
    (φMN_P' : xMN_P ⟶ xMN ≫ xP) (βMN : b' ≫ xMN ⟶ yMN ≫ b')
    (ν : b ≫ b' ≅ 𝟙 a) (ν' : b' ≫ b ≅ 𝟙 a')
    (hF : xM ◁ φNP' ≫ (α_ xM xN xP).inv ≫ φMN ▷ xP = φMNP ≫ ψ ≫ φMN_P')
    (hZ : (ρ_ b').inv ≫ b' ◁ ν.inv ≫ (α_ b' b b').inv ≫ ν'.hom ▷ b' ≫ (λ_ b').hom = 𝟙 b') :
    (Es ≫ (b' ≫ (xM ≫ Cs))) ◁
        (C ◁ (φNP' ▷ Cs) ⊗≫ C ◁ (xN ◁ (ν.inv ▷ (xP ≫ Cs))) ⊗≫
          C ◁ (xN ◁ (b ◁ (cE ▷ (b' ≫ (xP ≫ Cs))))) ⊗≫
          𝟙 ((C ≫ (xN ≫ (b ≫ E))) ≫ (Es ≫ (b' ≫ (xP ≫ Cs))))) ≫
      (α_ (Es ≫ (b' ≫ (xM ≫ Cs))) (C ≫ (xN ≫ (b ≫ E))) (Es ≫ (b' ≫ (xP ≫ Cs)))).inv ≫
      (𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xN ≫ (b ≫ E)))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (pC ▷ (xN ≫ (b ≫ E))))) ⊗≫
          Es ◁ (b' ◁ (φMN ▷ (b ≫ E))) ⊗≫ Es ◁ (βMN ▷ (b ≫ E)) ⊗≫
          Es ◁ (yMN ◁ (ν'.hom ▷ E)) ⊗≫ 𝟙 (Es ≫ (yMN ≫ E))) ▷ (Es ≫ (b' ≫ (xP ≫ Cs))) =
    (𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
        Es ◁ (b' ◁ (xM ◁ (pC ▷ (xNP ≫ Cs)))) ⊗≫ Es ◁ (b' ◁ (φMNP ▷ Cs))) ≫
      Es ◁ (b' ◁ (ψ ▷ Cs)) ≫
      (Es ◁ (b' ◁ (φMN_P' ▷ Cs)) ⊗≫ Es ◁ (βMN ▷ (xP ≫ Cs)) ⊗≫
        Es ◁ (yMN ◁ (cE ▷ (b' ≫ (xP ≫ Cs)))) ⊗≫
        𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs))))) := by
  calc
    -- Form 1: the three cells of `κ_csh` grouped on the block `X_{N'} ⊙ C*`, next to `P_C`.
    _ = 𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ ((Cs ≫ C) ◁
            (φNP' ▷ Cs ⊗≫ xN ◁ (ν.inv ▷ (xP ≫ Cs)) ⊗≫ xN ◁ (b ◁ (cE ▷ (b' ≫ (xP ≫ Cs)))) ⊗≫
              𝟙 (xN ≫ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs))))))) ≫
            pC ▷ (xN ≫ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs))))))))) ⊗≫
          Es ◁ (b' ◁ (φMN ▷ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs))))))) ⊗≫
          Es ◁ (βMN ▷ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ⊗≫
          Es ◁ (yMN ◁ (ν'.hom ▷ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ⊗≫
          𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))) := by
      bicategory
    -- Form 2 (step 3, `P_C` first): then `φ_{M,N}` next to the two cells on the block `X_P ⊙ C*`.
    _ = 𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (pC ▷ (xNP ≫ Cs)))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (φNP' ▷ Cs))) ⊗≫
          Es ◁ (b' ◁ ((xM ≫ xN) ◁
            (𝟙 (xP ≫ Cs) ⊗≫ ν.inv ▷ (xP ≫ Cs) ⊗≫ b ◁ (cE ▷ (b' ≫ (xP ≫ Cs))) ⊗≫
              𝟙 (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ≫
            φMN ▷ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs))))))) ⊗≫
          Es ◁ (βMN ▷ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ⊗≫
          Es ◁ (yMN ◁ (ν'.hom ▷ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ⊗≫
          𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))) := by
      rw [whisker_exchange pC]
      bicategory
    -- Form 3 (step 6, `φ_{M,N}` first): then `β_{M'}` next to the two cells on `X_P ⊙ C*`.
    _ = 𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (pC ▷ (xNP ≫ Cs)))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (φNP' ▷ Cs))) ⊗≫
          Es ◁ (b' ◁ (φMN ▷ (xP ≫ Cs))) ⊗≫
          Es ◁ ((b' ≫ xMN) ◁
            (𝟙 (xP ≫ Cs) ⊗≫ ν.inv ▷ (xP ≫ Cs) ⊗≫ b ◁ (cE ▷ (b' ≫ (xP ≫ Cs))) ⊗≫
              𝟙 (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ≫
            βMN ▷ (b ≫ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ⊗≫
          Es ◁ (yMN ◁ (ν'.hom ▷ (E ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))))) ⊗≫
          𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))) := by
      rw [whisker_exchange φMN]
      bicategory
    -- Form 4 (step 6, `β_{M'}` first): then `C_E` (on the unit after `b`) next to `ν_{A*,A}` (on `b' ⊙ b`).
    _ = 𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (pC ▷ (xNP ≫ Cs)))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (φNP' ▷ Cs))) ⊗≫
          Es ◁ (b' ◁ (φMN ▷ (xP ≫ Cs))) ⊗≫
          Es ◁ (βMN ▷ (xP ≫ Cs)) ⊗≫
          Es ◁ (yMN ◁ (b' ◁ (ν.inv ▷ (xP ≫ Cs)))) ⊗≫
          Es ◁ (yMN ◁ ((b' ≫ b) ◁ (cE ▷ (b' ≫ (xP ≫ Cs))) ≫
            ν'.hom ▷ ((E ≫ Es) ≫ (b' ≫ (xP ≫ Cs))))) ⊗≫
          𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))) := by
      rw [whisker_exchange βMN]
      bicategory
    -- Form 5 (step 5, `C_E` last): the cells `ν⁻¹_{A,A*}`, `ν_{A*,A}` grouped as `Z` on the block `b'`.
    _ = 𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (pC ▷ (xNP ≫ Cs)))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (φNP' ▷ Cs))) ⊗≫
          Es ◁ (b' ◁ (φMN ▷ (xP ≫ Cs))) ⊗≫
          Es ◁ (βMN ▷ (xP ≫ Cs)) ⊗≫
          Es ◁ (yMN ◁ (((ρ_ b').inv ≫ b' ◁ ν.inv ≫ (α_ b' b b').inv ≫ ν'.hom ▷ b' ≫ (λ_ b').hom) ▷
            (xP ≫ Cs))) ⊗≫
          Es ◁ (yMN ◁ (cE ▷ (b' ≫ (xP ≫ Cs)))) ⊗≫
          𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))) := by
      rw [whisker_exchange ν'.hom]
      bicategory
    -- Form 6 (step 8, `Z = id`): the merges `φ⁻¹_{N,P}`, `φ_{M,N}` grouped on the block `X_M ⊙ X_{N'}`.
    _ = 𝟙 ((Es ≫ (b' ≫ (xM ≫ Cs))) ≫ (C ≫ (xNP ≫ Cs))) ⊗≫
          Es ◁ (b' ◁ (xM ◁ (pC ▷ (xNP ≫ Cs)))) ⊗≫
          Es ◁ (b' ◁ ((xM ◁ φNP' ≫ (α_ xM xN xP).inv ≫ φMN ▷ xP) ▷ Cs)) ⊗≫
          Es ◁ (βMN ▷ (xP ≫ Cs)) ⊗≫
          Es ◁ (yMN ◁ (cE ▷ (b' ≫ (xP ≫ Cs)))) ⊗≫
          𝟙 ((Es ≫ (yMN ≫ E)) ≫ (Es ≫ (b' ≫ (xP ≫ Cs)))) := by
      rw [hZ]
      bicategory
    -- Step 7, `hF`: the right side.
    _ = _ := by
      rw [hF]
      bicategory

/-- **(P2)**, DAG node `lem_penumbra_B_P2`: for `M, N, P ∈ B(A, A)`,
`(⟨⟨M⟩⟩ ◁ κ_csh(N, P)) ; a⁻¹_{⟨⟨M⟩⟩,⟨N⟩,⟨⟨P⟩⟩} ; (λ_esh(M, N) ▷ ⟨⟨P⟩⟩) = λ_dsh(M, N ⊙ P) ; ⟨⟨a⁻¹_{M,N,P}⟩⟩ ; κ_dsh(M ⊙ N, P)`
as 2-cells `⟨⟨M⟩⟩ ⊙ ⟨⟨N ⊙ P⟩ ⇒ ⟨M ⊙ N⟩⟩ ⊙ ⟨⟨P⟩⟩` of `B(I, I)` — the field `associativity_dsh` of
`Cattrace.Penumbra` for the functors of `PenumbraFunctorsB` and the maps of `PenumbraMapsB`.

**Proof (the node's nine steps; in Lean, `associativity_dsh_aux` with `hF` for step 7 and `hZ` for step 8).** Write `V := E* ⊙ b'`, `W := V ⊙ X_M` (so
`⟨⟨M⟩⟩ = W ⊙ C*`), `N' := N ⊙ P`, `M' := M ⊙ N`, `Q := X_P ⊙ C*`, `R := E ⊙ ⟨⟨P⟩⟩ = E ⊙ E* ⊙ b' ⊙ X_P ⊙ C*`.

1. *Conventions.* Associators of `B` are implicit (`mathlib_bicategory_coherence`,
   `mathlib_associator_unitor_naturality`): whiskerings are re-bracketed freely, whiskering is functorial for
   vertical composition, and a cell on one block commutes with the rebracketings and with the insertion or
   removal of a unit 1-cell next to another block. In `T = B(I, I)`: `X ⊗ Y = X ≫ Y`, `id ⊗ η = X ◁ η`,
   `η ⊗ id = η ▷ Y`, `a_T = Bicategory.associator`.
2. *Unfold both sides* (`def_penumbra_maps_B`). Source `S := ⟨⟨M⟩⟩ ⊙ ⟨⟨N'⟩ = W ⊙ C* ⊙ C ⊙ X_{N'} ⊙ C*`,
   target `T' := ⟨M'⟩⟩ ⊙ ⟨⟨P⟩⟩ = E* ⊙ Y_{M'} ⊙ E ⊙ E* ⊙ b' ⊙ X_P ⊙ C*`. Put
   `ζ := l⁻¹_{X_P} ; (ν⁻¹_{A,A*} ▷ X_P) ; (r⁻¹_b ▷ (b' ⊙ X_P)) ; ((b ◁ C_E) ▷ (b' ⊙ X_P)) : X_P ⇒ b ⊙ E ⊙ E* ⊙ b' ⊙ X_P`
   (`[H2];[H3];[H4];[H5]` on the block `X_P`) and `κ' := (φ⁻¹_{N,P} ▷ C*) ; ((X_N ◁ ζ) ▷ C*)`, so that
   `κ_csh(N, P) = C ◁ κ'` and `⟨⟨M⟩⟩ ◁ κ_csh = W ◁ ((C* ⊙ C) ◁ κ')`. The cells `[G1]-[G5]` of `λ_esh(M, N)` act on
   `W ⊙ C* ⊙ C ⊙ X_N ⊙ b` and `[G6]` on `1' ⊙ E`, so
   `λ_esh ▷ ⟨⟨P⟩⟩ = (W ◁ (P_C ▷ (X_N ⊙ b ⊙ R))) ; (W ◁ l_{X_N ⊙ b ⊙ R}) ; (V ◁ (φ_{M,N} ▷ (b ⊙ R))) ; (E* ◁ (β_{M'} ▷ (b ⊙ R))) ; (E* ◁ (Y_{M'} ◁ (ν_{A*,A} ▷ R))) ; (E* ◁ (Y_{M'} ◁ l_R))`
   (`leftUnitor_comp`). Hence `LHS = (W ◁ ((C* ⊙ C) ◁ κ')) ; [these six]`, the associator `a⁻¹` absorbed into
   the implicit rebracketing, and
   `RHS = (W ◁ (P_C ▷ (X_{N'} ⊙ C*))) ; (W ◁ l_{X_{N'} ⊙ C*}) ; (V ◁ (φ_{M,N'} ▷ C*)) ; (V ◁ ((a⁻¹_{M,N,P} ⊗ 1_U) ▷ C*)) ; (V ◁ (φ⁻¹_{M',P} ▷ C*)) ; (E* ◁ (β_{M'} ▷ Q)) ; (E* ◁ ((Y_{M'} ◁ l⁻¹_{b'}) ▷ Q)) ; (E* ◁ ((Y_{M'} ◁ (C_E ▷ b')) ▷ Q))`
   (`[E1], [E2], [E3], ⟨⟨a_B⁻¹⟩⟩, [F1], [F2], [F3], [F4]`).
3. *`P_C` first.* Interchange law (`whisker_exchange`) for `P_C : C* ⊙ C ⇒ 1` and `κ'` on the disjoint blocks
   `C* ⊙ C` and `X_{N'} ⊙ C*`: `((C* ⊙ C) ◁ κ') ; (P_C ▷ (X_N ⊙ b ⊙ R)) = (P_C ▷ (X_{N'} ⊙ C*)) ; (1 ◁ κ')`.
4. *Naturality of the left unitor* in `κ'`: `(1 ◁ κ') ; l_{X_N ⊙ b ⊙ R} = l_{X_{N'} ⊙ C*} ; κ'`. Hence
   `LHS = Π ; (W ◁ κ') ; Λ` with `Π := (W ◁ (P_C ▷ (X_{N'} ⊙ C*))) ; (W ◁ l_{X_{N'} ⊙ C*})` (`[E1];[E2]`) and
   `Λ := (V ◁ (φ_{M,N} ▷ (b ⊙ R))) ; (E* ◁ (β_{M'} ▷ (b ⊙ R))) ; (E* ◁ (Y_{M'} ◁ (ν_{A*,A} ▷ R))) ; (E* ◁ (Y_{M'} ◁ l_R))`,
   while `RHS = Π ; Θ` with `Θ` the last six factors of step 2's RHS. It remains: `(W ◁ κ') ; Λ = Θ`.
5. *`C_E` last.* Split `κ' = κ'_0 ; ((X_N ◁ ((b ◁ C_E) ▷ (b' ⊙ X_P))) ▷ C*)` with
   `κ'_0 := (φ⁻¹_{N,P} ▷ C*) ; ((X_N ◁ ζ_0) ▷ C*)`, `ζ_0 := l⁻¹_{X_P} ; (ν⁻¹_{A,A*} ▷ X_P) ; (r⁻¹_b ▷ (b' ⊙ X_P))`
   (`[H2];[H3];[H4]`); replace `Y_{M'} ◁ l_R` in `Λ` by `r_{Y_{M'}} ▷ R` (triangle axiom), so `Λ = Λ_0 ▷ R` with
   `Λ_0 := (V ◁ (φ_{M,N} ▷ b)) ; (E* ◁ (β_{M'} ▷ b)) ; (E* ◁ (Y_{M'} ◁ ν_{A*,A})) ; (E* ◁ r_{Y_{M'}})`. The
   `C_E`-insertion and `Λ_0` act on disjoint blocks, so by the interchange law
   `(W ◁ κ') ; Λ = (W ◁ κ'_0) ; (Λ_0 ▷ (1' ⊙ b' ⊙ Q)) ; ((E* ⊙ Y_{M'}) ◁ (C_E ▷ (b' ⊙ Q)))`, whose last factor
   is `[F4]`. It remains: `(W ◁ κ'_0) ; (Λ_0 ▷ (1' ⊙ b' ⊙ Q)) = Θ_0` (the first five factors of `Θ`).
6. *Separate the merges on the strand from the syllepsis insertion.* `Λ_0 = (Λ_1 ▷ b) ; Λ_2` with
   `Λ_1 := (V ◁ φ_{M,N}) ; (E* ◁ β_{M'})`, `Λ_2 := (E* ◁ (Y_{M'} ◁ ν_{A*,A})) ; (E* ◁ r_{Y_{M'}})`, and
   `W ◁ κ'_0 = (V ◁ (X_M ◁ (φ⁻¹_{N,P} ▷ C*))) ; ((V ⊙ X_M ⊙ X_N) ◁ (ζ_0 ▷ C*))`; the `ζ_0`-cell (on `Q`) and `Λ_1`
   (on `V ⊙ X_M ⊙ X_N`) commute (interchange law):
   `(W ◁ κ'_0) ; (Λ_0 ▷ (1' ⊙ b' ⊙ Q)) = (V ◁ (X_M ◁ (φ⁻¹_{N,P} ▷ C*))) ; (Λ_1 ▷ Q) ; ((E* ⊙ Y_{M'} ⊙ b') ◁ (ζ_0 ▷ C*)) ; (Λ_2 ▷ (1' ⊙ b' ⊙ Q))`.
7. *Interchange associativity along the unit strand* (`lem_tensor_interchange_unit_strand_assoc`,
   `Cattrace.Bicategory.Monoidal.TensorInterchange`, at `(M, N, P, A*)`):
   `(X_M ◁ φ⁻¹_{N,P}) ; a⁻¹_{X_M,X_N,X_P} ; (φ_{M,N} ▷ X_P) = φ_{M,N'} ; (a⁻¹_{M,N,P} ⊗ 1_U) ; φ⁻¹_{M',P}`
   (splitting `N'` and merging `M` with `N` equals merging `M` with `N'`, rebracketing by `a_B⁻¹` on the
   strand `A`, and splitting `M'` from `P`). Hence the first two factors of step 6 equal
   `(V ◁ (φ_{M,N'} ▷ C*)) ; (V ◁ ((a⁻¹_{M,N,P} ⊗ 1_U) ▷ C*)) ; (V ◁ (φ⁻¹_{M',P} ▷ C*)) ; (E* ◁ (β_{M'} ▷ Q))`
   `= [E3] ; ⟨⟨a_B⁻¹⟩⟩ ; [F1] ; [F2]`; the cell `β_{M'} = (braidNat U (M ⊙ N)).inv` is the same on both sides
   (`[G4]` of `λ_esh(M, N)` and `[F2]` of `κ_dsh(M', P)`).
8. *The syllepsis zigzag.* It remains
   `((E* ⊙ Y_{M'} ⊙ b') ◁ (ζ_0 ▷ C*)) ; (Λ_2 ▷ (1' ⊙ b' ⊙ Q)) = E* ◁ ((Y_{M'} ◁ l⁻¹_{b'}) ▷ Q)` (`[F3]`). Both sides
   are `(E* ⊙ Y_{M'}) ◁ (− ▷ C*)` of a 2-cell `b' ⊙ X_P ⇒ 1' ⊙ b' ⊙ X_P`: on the right `l⁻¹_{b'} ▷ X_P = l⁻¹_{b' ⊙ X_P}`
   (`leftUnitor_comp`); on the left, unfolding `ζ_0`, moving `r⁻¹_b` to `l⁻¹_{b' ⊙ X_P}` (triangle axiom),
   exchanging it with `ν_{A*,A} ▷ −` (interchange law) and cancelling against `l_{1' ⊙ b' ⊙ X_P}`
   (`leftUnitor_naturality`), then the triangle axiom, the naturality of the associator in `ν⁻¹_{A,A*}`,
   `ν_{A*,A}` and `leftUnitor_comp`, it equals `(Z ▷ X_P) ; l⁻¹_{b' ⊙ X_P}` with
   `Z := r⁻¹_{b'} ; (b' ◁ ν⁻¹_{A,A*}) ; a⁻¹_{b',b,b'} ; (ν_{A*,A} ▷ b') ; l_{b'} : b' ⇒ b'`. Stay's symmetry axiom
   (`SymmetricMonoidalBicategory.syllepsis_symmetry` at `(A*, A)`, `def_symmetric_monoidal_bicategory`):
   `(ν_{A*,A} ▷ b') ; l_{b'} = a_{b',b,b'} ; (b' ◁ ν_{A,A*}) ; r_{b'}`, so
   `Z = r⁻¹_{b'} ; (b' ◁ (ν⁻¹_{A,A*} ; ν_{A,A*})) ; r_{b'} = id_{b'}`: creating the pair `b ⊙ b'` after `b'` by the
   inverse syllepsis and cancelling `b' ⊙ b` before the new `b'` by the syllepsis is the identity of `b'`.
9. *Conclusion.* By steps 6-8 `(W ◁ κ'_0) ; (Λ_0 ▷ (1' ⊙ b' ⊙ Q)) = Θ_0`; by step 5 `(W ◁ κ') ; Λ = Θ`; by step 4
   `LHS = Π ; Θ = RHS`. Laws beyond the bicategory axioms: the associativity and naturality of the tensorator
   (through `lem_tensor_interchange_unit_strand_assoc`) and the symmetry axiom of `B` (step 8); `P_C` and `C_E`
   enter only through the interchange law, and no triangle identity of `C ⊣ C*` or `E ⊣ E*` is used.
   In a sylleptic monoidal bicategory that is not symmetric, (P2) is not expected to hold for these maps. -/
theorem associativity_dsh (M N P : A ⟶ A) :
    d.dsh.obj M ◁ d.kappaCsh N P ≫
        (Bicategory.associator (d.dsh.obj M) (d.sh.obj N) (d.dsh.obj P)).inv ≫
        d.lambdaEsh M N ▷ d.dsh.obj P =
      d.lambdaDsh M (N ≫ P) ≫ d.dsh.map (Bicategory.associator M N P).inv ≫
        d.kappaDsh (M ≫ N) P := by
  -- step 7: the associativity of the merges along the unit strand, in the form of `hF`
  have hF : (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N P d.dual).inv ≫
      (α_ (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual) (P ⊗ₘ 𝟙 d.dual)).inv ≫
      tensorRightMerge M N d.dual ▷ (P ⊗ₘ 𝟙 d.dual) =
      tensorRightMerge M (N ≫ P) d.dual ≫ (tensorFun B).map₂ ((α_ M N P).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorRightComp (M ≫ N) P d.dual).inv := by
    have h := tensorRightMerge_assoc M N P d.dual
    rw [← cancel_mono (tensorRightComp (M ≫ N) P d.dual).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← tensorRightMerge_eq_tensorRightComp_hom, h, tensorRightMerge_eq_tensorRightComp_hom N P]
    simp
  -- step 8: the symmetry axiom of `B` at `(A*, A)`, in the form `Z = id_{b'}`
  have hZ : (ρ_ (braid d.dual A)).inv ≫ braid d.dual A ◁ (syllepsis A d.dual).inv ≫
      (α_ (braid d.dual A) (braid A d.dual) (braid d.dual A)).inv ≫
      (syllepsis d.dual A).hom ▷ braid d.dual A ≫ (λ_ (braid d.dual A)).hom = 𝟙 (braid d.dual A) := by
    rw [SymmetricMonoidalBicategoryWeak.syllepsis_symmetry d.dual A]
    simp
  exact associativity_dsh_aux d.evDual (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual)
    (P ⊗ₘ 𝟙 d.dual) ((M ≫ N) ⊗ₘ 𝟙 d.dual) ((N ≫ P) ⊗ₘ 𝟙 d.dual) ((M ≫ (N ≫ P)) ⊗ₘ 𝟙 d.dual)
    (((M ≫ N) ≫ P) ⊗ₘ 𝟙 d.dual) d.coevDual d.coev (braid A d.dual) d.ev (𝟙 d.dual ⊗ₘ (M ≫ N))
    d.coevCounit d.evUnit (tensorRightMerge M N d.dual) (tensorRightComp N P d.dual).inv
    (tensorRightMerge M (N ≫ P) d.dual) ((tensorFun B).map₂ ((α_ M N P).inv ×ₘ 𝟙 (𝟙 d.dual)))
    (tensorRightComp (M ≫ N) P d.dual).inv (braidNat (𝟙 d.dual) (M ≫ N)).inv
    (syllepsis A d.dual) (syllepsis d.dual A) hF hZ

end TwoDualizableData

namespace PenumbraMapsB

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- (P2) for the families over the data of every 0-cell, in the shape of the field
`associativity_dsh` of `Cattrace.Penumbra B (I ⟶ I)` for `PenumbraFunctorsB.sh/dsh/csh/esh data` and
`PenumbraMapsB.lambda_dsh/kappa_dsh/lambda_esh/kappa_csh data`; it is
`TwoDualizableData.associativity_dsh (data A)` (no further `sorry`). -/
theorem associativity_dsh {A : B} (M N P : A ⟶ A) :
    (PenumbraFunctorsB.dsh data A).obj M ◁ kappa_csh data N P ≫
        (Bicategory.associator ((PenumbraFunctorsB.dsh data A).obj M)
          ((PenumbraFunctorsB.sh data A).obj N) ((PenumbraFunctorsB.dsh data A).obj P)).inv ≫
        lambda_esh data M N ▷ (PenumbraFunctorsB.dsh data A).obj P =
      lambda_dsh data M (N ≫ P) ≫
        (PenumbraFunctorsB.dsh data A).map (Bicategory.associator M N P).inv ≫
        kappa_dsh data (M ≫ N) P :=
  (data A).associativity_dsh M N P

end PenumbraMapsB

/-! ### Check: the field shape of `Cattrace.Penumbra`

Under the scoped monoidal structure on `I ⟶ I` (`Cattrace.EndMonoidal.endMonoidalCategory`: product `≫`,
whiskerings `◁`, `▷`, associator `Bicategory.associator`), the statement is exactly the field
`associativity_dsh` of `Cattrace.Penumbra B (I ⟶ I)` (the monoidal operations written by name, to keep
clear of the `⊗` of 0-cells). -/

section PenumbraShape

open scoped Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A) {A : B} (M N P : A ⟶ A)

example :
    MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.dsh data A).obj M)
        (PenumbraMapsB.kappa_csh data N P) ≫
      (MonoidalCategoryStruct.associator ((PenumbraFunctorsB.dsh data A).obj M)
        ((PenumbraFunctorsB.sh data A).obj N) ((PenumbraFunctorsB.dsh data A).obj P)).inv ≫
      MonoidalCategoryStruct.whiskerRight (PenumbraMapsB.lambda_esh data M N)
        ((PenumbraFunctorsB.dsh data A).obj P) =
    PenumbraMapsB.lambda_dsh data M (N ≫ P) ≫
      (PenumbraFunctorsB.dsh data A).map (Bicategory.associator M N P).inv ≫
      PenumbraMapsB.kappa_dsh data (M ≫ N) P :=
  PenumbraMapsB.associativity_dsh data M N P

end PenumbraShape

end Cattrace
