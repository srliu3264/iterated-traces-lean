import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The three-block necklace `Φ_3` of the shadow (lower side)

DAG node `def_shadow_three_block_necklace_lower`, created for the cocycle `lem_shadow_rearrangement_cocycle_lower`
(Campbell–Ponto, proof of Proposition 6.11, Figure `fig:shadow_isomorphism_assoc`,
`literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`; PDF Figure 6.14, p. 21: the nodes `C1`, `B1`,
`B2` are the closed forms `Cl_1`, `Cl_2`, `Cl_3`; line 1111). The three-loop circuit of that figure with all three
pairs `(C', E')` opened and standing side by side, and the names of the two-block forms it is compared with.

Setting: `B` a symmetric monoidal bicategory, lower one-sided dualizability data `dR`, `dS`, `dP` for the 0-cells
`(A₁, A₂, A₃) = (R, S, P)` and boxes `(f₁, f₂, f₃) = (M : R → S, N : S → P, Q : P → R)`; indices modulo 3. Every
declaration is the node's `j = 1` instance; `j = 2` is the same declaration at `(dS, dP, dR, N, Q, M)` and `j = 3`
at `(dP, dR, dS, Q, M, N)`, so that `Φ_3^{[1]}, Φ_3^{[2]}, Φ_3^{[3]}` are the same six boxes in the three cyclic
block orders. Composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `1_i := U_{A_i'}`, `I := unitObj B`;
`a•`, `L•` are `assocInv`, `lunitInv`.

* `MonoidalBicategory.cyclicShiftThree X X' Y Y' Z Z'`: the three-block cyclic shift `P^{(3)}` (the node's fixed
  choice, documented at the declaration); at `j`, `X = A_j`, `Y = A_{j+2}`, `Z = A_{j+1}`.
* `ShadowDatum.necklaceThree dR dS dP M N Q`: `Φ_3^{[1]}`.
* `ShadowDatum.closedForm`, `closedForm'`, `closedAssoc`: `Cl_1`, `Cl'_1`, `Sh_R(a°_1)`.
* `ShadowDatum.passengerTop`, `passengerBot`: `Ψ^{top}_1`, `Ψ^{bot}_1`, two-block necklaces with the third pair
  closed inside a box (a "passenger").
* `ShadowDatum.kappaTop`, `kappaBot`, `sigmaTop`, `sigmaBot`: `κ^{(a)}_1`, `κ^{(b)}_1`, `σ^{top}_1`, `σ^{bot}_1`,
  the opening and the swap of `Cattrace.Bicategory.Monoidal.ShadowRearrangement` at the node's arguments.

The partial openings `ω^{top}`, `ω^{bot}` (cells (w1)-(w5)) are in `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

open BraidedMonoidalBicategory

/-- The three-block cyclic shift `P^{(3)} : (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) → (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))`
of `def_shadow_three_block_necklace_lower` (at `j`: `X = A_j`, `Y = A_{j+2}`, `Z = A_{j+1}`, primes the duals):
it carries the last strand `X'` to the front, so that `E'_X` meets `(X', X)`, `E'_Y` meets `(Y', Y)` and `E'_Z`
meets `(Z', Z)` in the three-block necklace. The node's fixed choice: associators rebracketing the source to
`W ⊗ X'` with `W := (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ Z)`, the braiding `b_{W,X'}`, associators rebracketing `X' ⊗ W` to the
target, namely `(U ⊗ a•_{Y⊗Z',Z,X'}) ⊙ [a•_{X⊗Y',(Y⊗Z')⊗Z,X'} ⊙ b_{W,X'} ⊙ a•_{X',X⊗Y',(Y⊗Z')⊗Z} ⊙ (a•_{X',X,Y'} ⊗ U) ⊙
a_{X'⊗X,Y',(Y⊗Z')⊗Z}] ⊙ (U ⊗ (a•_{Y',Y⊗Z',Z} ⊙ (a•_{Y',Y,Z'} ⊗ U) ⊙ a_{Y'⊗Y,Z',Z}))`, where the bracket is the
two-block shift `P_{X,(Y⊗Z')⊗Z} = cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y'` of
`Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`, by definition: the strand `Y` of the two-block shift is
replaced by the three strands `(Y ⊗ Z') ⊗ Z` that the opened inner pair leaves there. -/
abbrev cyclicShiftThree (X X' Y Y' Z Z' : B) :
    (X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) ⟶ (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)) :=
  (𝟙 (X ⊗ Y') ⊗ₘ assocInv (Y ⊗ Z') Z X') ≫ cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y' ≫
    (𝟙 (X' ⊗ X) ⊗ₘ (assocInv Y' (Y ⊗ Z') Z ≫ (assocInv Y' Y Z' ⊗ₘ 𝟙 Z) ≫ assoc (Y' ⊗ Y) Z' Z))

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The three-block necklace `Φ_3^{[1]} = L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ ((Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗
(M ⊗ 1_R))) ⊙ P^{(3)}_{[1]} ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I` (the node's THREE-BLOCK NECKLACE at `j = 1`):
the closed circuit `Cl_1` with all three pairs `(C', E')` opened and drawn side by side, blocks bottom to top
(first to last tensor factor) `P`, `S`, `R`, the outer pair `R` of `Cl_1` on top. In strands: `C'_i` emits `A_i`
below `A_i'`; `Q` acts on `P`, `N` on `S`, `M` on `R`; `E'_R` consumes `R'` and `Q`'s output `R`, `E'_P` consumes
`P'` and `N`'s output `P`, `E'_S` consumes `S'` and `M`'s output `S`. `Φ_3^{[2]} = necklaceThree dS dP dR N Q M`,
`Φ_3^{[3]} = necklaceThree dP dR dS Q M N`. -/
abbrev necklaceThree : unitObj B ⟶ unitObj B :=
  lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ≫
    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
    cyclicShiftThree R dR.dual P dP.dual S dS.dual ≫ (dR.ev ⊗ₘ (dP.ev ⊗ₘ dS.ev)) ≫
    (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)

/-- The closed form `Cl_1 = Sh_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q))`: the three-loop circuit of Figure 6.14 with the pair
`R` drawn as the outer loop, the node `C1` of the figure (`Cl_2 = closedForm dS dP dR N Q M` is `B1`,
`Cl_3 = closedForm dP dR dS Q M N` is `B2`). -/
abbrev closedForm : unitObj B ⟶ unitObj B :=
  (shadowFunctor dR).obj ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))

/-- The closed form `Cl'_1 = Sh_R(M ⊙ (T_S ⊙ (N ⊙ (T_P ⊙ Q))))`, the same circuit as `Cl_1` in the other
bracketing. -/
abbrev closedForm' : unitObj B ⟶ unitObj B :=
  (shadowFunctor dR).obj (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))

/-- `Sh_R(a°_1) : Cl_1 ≅ Cl'_1`, the fixed composite of associators of `⊙` inside `Sh_R`:
`a°_{M, T_S ⊙ N, T_P ⊙ Q}` then `M ◁ a°_{T_S, N, T_P ⊙ Q}` (any two agree, `mathlib_bicategory_coherence`). -/
def closedAssoc : closedForm dR dS dP M N Q ≅ closedForm' dR dS dP M N Q :=
  (shadowFunctor dR).mapIso
    (α_ M (dS.T ≫ N) (dP.T ≫ Q) ≪≫ whiskerLeftIso M (α_ dS.T N (dP.T ≫ Q)))

/-- `Ψ^{top}_1 = Φ_{R,P}(M ⊙ (T_S ⊙ N), Q)`: the two-block necklace with the pairs `R` (top block) and `P` (bottom
block) open and the pair `S` closed inside the box `(M ⊙ (T_S ⊙ N)) ⊗ 1_R` of the top block (the passenger). -/
abbrev passengerTop : unitObj B ⟶ unitObj B :=
  necklaceLower dR dP (M ≫ (dS.T ≫ N)) Q

/-- `Ψ^{bot}_1 = Φ_{R,S}(M, N ⊙ (T_P ⊙ Q))`: the two-block necklace with the pairs `R` (top) and `S` (bottom) open
and the pair `P` closed inside the box `(N ⊙ (T_P ⊙ Q)) ⊗ 1_S` of the bottom block. -/
abbrev passengerBot : unitObj B ⟶ unitObj B :=
  necklaceLower dR dS M (N ≫ (dP.T ≫ Q))

/-- `κ^{(a)}_1 = κ_{R,P}(M ⊙ (T_S ⊙ N), Q) : Cl_1 ≅ Ψ^{top}_1`, the opening (K) of
`def_shadow_rearrangement_either_side_lower` at these arguments: it opens the pair `P`. -/
abbrev kappaTop : closedForm dR dS dP M N Q ≅ passengerTop dR dS dP M N Q :=
  kappaLower dR dP (M ≫ (dS.T ≫ N)) Q

/-- `κ^{(b)}_1 = κ_{R,S}(M, N ⊙ (T_P ⊙ Q)) : Cl'_1 ≅ Ψ^{bot}_1`: it opens the pair `S`. -/
abbrev kappaBot : closedForm' dR dS dP M N Q ≅ passengerBot dR dS dP M N Q :=
  kappaLower dR dS M (N ≫ (dP.T ≫ Q))

/-- `σ^{top}_1 = σ_{R,P}(M ⊙ (T_S ⊙ N), Q) : Ψ^{top}_1 ≅ Ψ^{bot}_3`, the swap (S) at these arguments
(`Φ_{P,R}(Q, M ⊙ (T_S ⊙ N)) = Ψ^{bot}_3 = passengerBot dP dR dS Q M N` by the index conventions). -/
abbrev sigmaTop : passengerTop dR dS dP M N Q ≅ passengerBot dP dR dS Q M N :=
  sigmaLower dR dP (M ≫ (dS.T ≫ N)) Q

/-- `σ^{bot}_1 = σ_{R,S}(M, N ⊙ (T_P ⊙ Q)) : Ψ^{bot}_1 ≅ Ψ^{top}_2`
(`Φ_{S,R}(N ⊙ (T_P ⊙ Q), M) = Ψ^{top}_2 = passengerTop dS dP dR N Q M`). -/
abbrev sigmaBot : passengerBot dR dS dP M N Q ≅ passengerTop dS dP dR N Q M :=
  sigmaLower dR dS M (N ≫ (dP.T ≫ Q))

end ShadowDatum

end Cattrace
