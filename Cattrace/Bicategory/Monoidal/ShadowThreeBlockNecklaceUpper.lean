import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# The three-block necklace `Φ°_3` of the shadow (upper side, on the mirror functor)

DAG node `def_shadow_three_block_necklace_upper` (G3, split by side from `def_shadow_three_block_necklace`;
created for the upper cocycle `lem_shadow_rearrangement_cocycle_upper`; Campbell–Ponto, proof of Proposition
6.11, Figure `fig:shadow_isomorphism_assoc`, `literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`;
PDF Figure 6.14, p. 21, read for the upper side; line 1111). The three-loop circuit of that figure with all three
pairs `(C', E')` opened and standing side by side, for upper data, and the names of the two-block forms it is
compared with: the lower module `Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace` read through the mirror
dictionary of `def_shadow_functor_either_side` (every tensor product reversed, `a ↔ a⁻¹` at reversed
arguments, `L ↔ R`, `λ ↔ ρ`, `b_{X,Y} ↔ b_{Y,X}`, each pseudonaturality 2-cell replaced by that of its mirror),
on the mirror functor `Sh°_A(M) = C'_A ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'_A` (`Cattrace.ShadowDatum.mirrorShadowFunctor`,
`Cattrace.Paper.ShadowUpperTransport`), with G2's `Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`
(`necklaceMirror`, `kappaMirror`, `sigmaMirror`) as the two-block layer.

Setting: `B` a symmetric monoidal bicategory, upper one-sided dualizability data `dR`, `dS`, `dP`
(`C'_A ∈ B(I, A' ⊗ A)`, `E'_A ∈ B(A ⊗ A', I)`, `T_A = R•_A ⊙ (U_A ⊗ C'_A) ⊙ a• ⊙ (E'_A ⊗ U_A) ⊙ L_A`) for the
0-cells `(A₁, A₂, A₃) = (R, S, P)` and boxes `(f₁, f₂, f₃) = (M : R → S, N : S → P, Q : P → R)`; indices modulo 3.
Every declaration is the node's `j = 1` instance; `j = 2` is the same declaration at `(dS, dP, dR, N, Q, M)` and
`j = 3` at `(dP, dR, dS, Q, M, N)`. Composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `1_i := U_{A_i'}`,
`I := unitObj B`; `a•`, `R•` are `assocInv`, `runitInv`.

## Labels (the node's remark)

The names top/bot are kept from the lower side and read upside down: the mirror reverses the tensor order, so the
lower side's top block (the pair `A_j`, the outer pair of `Cl_j`, the LAST tensor factor of `Φ_3^{[j]}`) is the
FIRST tensor factor of `Φ°_3^{[j]}`, and the lower side's bottom block is the last factor.

## Declarations (each the mirror of the lower declaration named)

* `MonoidalBicategory.cyclicShiftThreeMirror X X' Y Y' Z Z'`: `P^{(3)mir}` (mirror of `cyclicShiftThree`);
  at `j`, `X = A_j`, `Y = A_{j+2}`, `Z = A_{j+1}`.
* `ShadowDatum.necklaceThreeMirror dR dS dP M N Q`: `Φ°_3^{[1]}` (mirror of `necklaceThree`).
* `ShadowDatum.closedFormMirror`, `closedFormMirror'`, `closedAssocMirror`: `Cl°_1`, `Cl°'_1`, `Sh°_R(a°_1)` (mirrors
  of `closedForm`, `closedForm'`, `closedAssoc`, on `Sh°`); `closedFormUpper`, `closedFormUpper'` the closed forms
  of the upper functor `Sh_R` itself (the nodes `C1`, `B1`, `B2` of Figure 6.14 read for the upper side), and
  `closedTransport`, `closedTransport'` the components `β_{W_1} : Cl°_1 ≅ Cl_1`, `β_{W'_1} : Cl°'_1 ≅ Cl'_1`.
* `ShadowDatum.passengerTopMirror`, `passengerBotMirror`: `Ψ°^{top}_1`, `Ψ°^{bot}_1` (mirrors of `passengerTop`,
  `passengerBot`), two-block mirrored necklaces with the third pair closed inside a box.
* `ShadowDatum.kappaTopMirror`, `kappaBotMirror`, `sigmaTopMirror`, `sigmaBotMirror`: `κ°^{(a)}_1`, `κ°^{(b)}_1`,
  `σ°^{top}_1`, `σ°^{bot}_1` (mirrors of `kappaTop`, `kappaBot`, `sigmaTop`, `sigmaBot`), the opening and the swap of
  `ShadowRearrangementUpper` at the node's arguments.

The partial openings `ω°^{top}`, `ω°^{bot}` (cells (w1°)-(w5°)), the full openings `κ3°` and the transported
swaps `Σ°` follow in further modules, mirroring `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening` and its
successor as they land.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

open BraidedMonoidalBicategory

/-- The mirrored three-block cyclic shift
`P^{(3)mir} : ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) → ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X')` of
`def_shadow_three_block_necklace_upper` (at `j`: `X = A_j`, `Y = A_{j+2}`, `Z = A_{j+1}`, primes the duals): it
carries the first strand `X'` to the last place, so that `E'_Z` meets `(Z, Z')`, `E'_Y` meets `(Y, Y')` and `E'_X`
meets `(X, X')` in the mirrored three-block necklace. The node's fixed choice: associators rebracketing the source
to `X' ⊗ W^{mir}` with `W^{mir} := (Z ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X)`, the braiding `b_{X',W^{mir}}`, associators
rebracketing `W^{mir} ⊗ X'` to the target, namely
`(a_{X',Z,Z'⊗Y} ⊗ U) ⊙ [a_{X',Z⊗(Z'⊗Y),Y'⊗X} ⊙ b_{X',W^{mir}} ⊙ a_{Z⊗(Z'⊗Y),Y'⊗X,X'} ⊙ (U ⊗ a_{Y',X,X'}) ⊙
a•_{Z⊗(Z'⊗Y),Y',X⊗X'}] ⊙ ((a_{Z,Z'⊗Y,Y'} ⊙ (U ⊗ a_{Z',Y,Y'}) ⊙ a•_{Z,Z',Y⊗Y'}) ⊗ U)`, where the bracket is the
mirrored two-block shift `P^{mir}_{X,Z⊗(Z'⊗Y)} = cyclicShiftMirror X X' (Z ⊗ (Z' ⊗ Y)) Y'` of
`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`, by definition: the strand `Y` of the two-block shift is
replaced by the three strands `Z ⊗ (Z' ⊗ Y)` that the opened inner pair leaves there.

Mirror of `cyclicShiftThree X X' Y Y' Z Z' = (U_{X⊗Y'} ⊗ a•_{Y⊗Z',Z,X'}) ⊙ cyclicShift X X' ((Y ⊗ Z') ⊗ Z) Y' ⊙
(U_{X'⊗X} ⊗ (a•_{Y',Y⊗Z',Z} ⊙ (a•_{Y',Y,Z'} ⊗ U_Z) ⊙ a_{Y'⊗Y,Z',Z}))` cell by cell: the first cell
`U ⊗ a•_{Y⊗Z',Z,X'}` becomes `a_{X',Z,Z'⊗Y} ⊗ U`, the two-block shift becomes its mirror, and the last three
associators become `a_{Z,Z'⊗Y,Y'}`, `U_Z ⊗ a_{Z',Y,Y'}`, `a•_{Z,Z',Y⊗Y'}` tensored on the left of `U_{X⊗X'}`. -/
abbrev cyclicShiftThreeMirror (X X' Y Y' Z Z' : B) :
    ((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) ⟶ ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X') :=
  (assoc X' Z (Z' ⊗ Y) ⊗ₘ 𝟙 (Y' ⊗ X)) ≫ cyclicShiftMirror X X' (Z ⊗ (Z' ⊗ Y)) Y' ≫
    ((assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y')) ⊗ₘ 𝟙 (X ⊗ X'))

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The mirrored three-block necklace `Φ°_3^{[1]} = R•_I ⊙ (R•_I ⊗ U_I) ⊙ ((C'_R ⊗ C'_S) ⊗ C'_P) ⊙ (((1_R ⊗ M) ⊗
(1_S ⊗ N)) ⊗ (1_P ⊗ Q)) ⊙ P^{(3)mir}_{[1]} ⊙ ((E'_S ⊗ E'_P) ⊗ E'_R) ⊙ (R_I ⊗ U_I) ⊙ R_I` (the node's THREE-BLOCK
NECKLACE at `j = 1`): the mirrored closed circuit `Cl°_1` with all three pairs `(C', E')` opened and drawn side by
side, blocks first to last `R`, `S`, `P` (the outer pair `R` of `Cl°_1` first: the lower side's top block read upside
down). In strands: `C'_i` emits `A_i'` then `A_i`; `M` acts on `R`, `N` on `S`, `Q` on `P`; `E'_S` consumes `M`'s
output `S` and `S'`, `E'_P` consumes `N`'s output `P` and `P'`, `E'_R` consumes `Q`'s output `R` and `R'`.
`Φ°_3^{[2]} = necklaceThreeMirror dS dP dR N Q M`, `Φ°_3^{[3]} = necklaceThreeMirror dP dR dS Q M N`.

Mirror of `necklaceThree dR dS dP M N Q = L•_I ⊙ (U_I ⊗ L•_I) ⊙ (C'_P ⊗ (C'_S ⊗ C'_R)) ⊙ ((Q ⊗ 1_P) ⊗ ((N ⊗ 1_S) ⊗
(M ⊗ 1_R))) ⊙ P^{(3)}_{[1]} ⊙ (E'_R ⊗ (E'_P ⊗ E'_S)) ⊙ (U_I ⊗ L_I) ⊙ L_I`: every tensor factor reversed, `L ↔ R`,
`P^{(3)} ↔ P^{(3)mir}` at the same arguments `(R, R', P, P', S, S')`. -/
abbrev necklaceThreeMirror : unitObj B ⟶ unitObj B :=
  runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫
    (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫
    cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫
    (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)

/-- The mirrored closed form `Cl°_1 = Sh°_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q))` on the mirror functor `Sh°_R`: the
three-loop circuit of Figure 6.14 read for the upper side with the pair `R` drawn as the outer loop (`Cl°_2 =
closedFormMirror dS dP dR N Q M`, `Cl°_3 = closedFormMirror dP dR dS Q M N`). Mirror of `closedForm`. -/
abbrev closedFormMirror : unitObj B ⟶ unitObj B :=
  (mirrorShadowFunctor dR).obj ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))

/-- The mirrored closed form `Cl°'_1 = Sh°_R(M ⊙ (T_S ⊙ (N ⊙ (T_P ⊙ Q))))`, the same circuit as `Cl°_1` in the
other bracketing. Mirror of `closedForm'`. -/
abbrev closedFormMirror' : unitObj B ⟶ unitObj B :=
  (mirrorShadowFunctor dR).obj (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))

/-- `Sh°_R(a°_1) : Cl°_1 ≅ Cl°'_1`, the fixed composite of associators of `⊙` inside `Sh°_R`:
`a°_{M, T_S ⊙ N, T_P ⊙ Q}` then `M ◁ a°_{T_S, N, T_P ⊙ Q}` (any two agree, `mathlib_bicategory_coherence`). Mirror of
`closedAssoc`, the same associators of `⊙` (the mirror dictionary leaves `⊙` alone). -/
def closedAssocMirror : closedFormMirror dR dS dP M N Q ≅ closedFormMirror' dR dS dP M N Q :=
  (mirrorShadowFunctor dR).mapIso
    (α_ M (dS.T ≫ N) (dP.T ≫ Q) ≪≫ whiskerLeftIso M (α_ dS.T N (dP.T ≫ Q)))

/-- The closed form `Cl_1 = Sh_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q))` of the upper functor `Sh_R` itself (the node `C1`
of Figure 6.14 read for the upper side; `Cl_2`, `Cl_3` are `B1`, `B2`). -/
abbrev closedFormUpper : unitObj B ⟶ unitObj B :=
  (shadowFunctor dR).obj ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))

/-- The closed form `Cl'_1 = Sh_R(M ⊙ (T_S ⊙ (N ⊙ (T_P ⊙ Q))))` of the upper functor `Sh_R` itself. -/
abbrev closedFormUpper' : unitObj B ⟶ unitObj B :=
  (shadowFunctor dR).obj (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))

/-- The transport `β_{W_1} : Cl°_1 ≅ Cl_1`, the component of `β : Sh° ≅ Sh` (`shadowTransportIso`,
`Cattrace.Paper.ShadowUpperTransport`) at `W_1 = (M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)`; the node's `β_{W_j}`. -/
abbrev closedTransport : closedFormMirror dR dS dP M N Q ≅ closedFormUpper dR dS dP M N Q :=
  shadowTransportIso dR ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q))

/-- The transport `β_{W'_1} : Cl°'_1 ≅ Cl'_1` at `W'_1 = M ⊙ (T_S ⊙ (N ⊙ (T_P ⊙ Q)))`; the node's `β_{W'_j}`. -/
abbrev closedTransport' : closedFormMirror' dR dS dP M N Q ≅ closedFormUpper' dR dS dP M N Q :=
  shadowTransportIso dR (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))

/-- `Ψ°^{top}_1 = Φ^{mir}_{R,P}(M ⊙ (T_S ⊙ N), Q)`: the mirrored two-block necklace with the pairs `R` (first block;
the lower side's top block read upside down) and `P` (last block) open and the pair `S` closed inside the box
`1_R ⊗ (M ⊙ (T_S ⊙ N))` of the first block (the passenger). Mirror of `passengerTop`. -/
abbrev passengerTopMirror : unitObj B ⟶ unitObj B :=
  necklaceMirror dR dP (M ≫ (dS.T ≫ N)) Q

/-- `Ψ°^{bot}_1 = Φ^{mir}_{R,S}(M, N ⊙ (T_P ⊙ Q))`: the mirrored two-block necklace with the pairs `R` (first) and `S`
(last) open and the pair `P` closed inside the box `1_S ⊗ (N ⊙ (T_P ⊙ Q))` of the last block. Mirror of
`passengerBot`. -/
abbrev passengerBotMirror : unitObj B ⟶ unitObj B :=
  necklaceMirror dR dS M (N ≫ (dP.T ≫ Q))

/-- `κ°^{(a)}_1 = κ°_{R,P}(M ⊙ (T_S ⊙ N), Q) : Cl°_1 ≅ Ψ°^{top}_1`, the mirrored opening (K°) of
`def_shadow_rearrangement_either_side_upper` (`kappaMirror`, cells (k1°)-(k5°)) at these arguments: it opens the
pair `P`. Mirror of `kappaTop`. -/
abbrev kappaTopMirror : closedFormMirror dR dS dP M N Q ≅ passengerTopMirror dR dS dP M N Q :=
  kappaMirror dR dP (M ≫ (dS.T ≫ N)) Q

/-- `κ°^{(b)}_1 = κ°_{R,S}(M, N ⊙ (T_P ⊙ Q)) : Cl°'_1 ≅ Ψ°^{bot}_1`: it opens the pair `S`. Mirror of `kappaBot`. -/
abbrev kappaBotMirror : closedFormMirror' dR dS dP M N Q ≅ passengerBotMirror dR dS dP M N Q :=
  kappaMirror dR dS M (N ≫ (dP.T ≫ Q))

/-- `σ°^{top}_1 = σ°_{R,P}(M ⊙ (T_S ⊙ N), Q) : Ψ°^{top}_1 ≅ Ψ°^{bot}_3`, the mirrored swap (S°) (`sigmaMirror`, cells
(s1°)-(s4°) with `Θ^{mir}` in (s3°)) at these arguments (`Φ^{mir}_{P,R}(Q, M ⊙ (T_S ⊙ N)) = Ψ°^{bot}_3 =
passengerBotMirror dP dR dS Q M N` by the index conventions). Mirror of `sigmaTop`. -/
abbrev sigmaTopMirror : passengerTopMirror dR dS dP M N Q ≅ passengerBotMirror dP dR dS Q M N :=
  sigmaMirror dR dP (M ≫ (dS.T ≫ N)) Q

/-- `σ°^{bot}_1 = σ°_{R,S}(M, N ⊙ (T_P ⊙ Q)) : Ψ°^{bot}_1 ≅ Ψ°^{top}_2`
(`Φ^{mir}_{S,R}(N ⊙ (T_P ⊙ Q), M) = Ψ°^{top}_2 = passengerTopMirror dS dP dR N Q M`). Mirror of `sigmaBot`. -/
abbrev sigmaBotMirror : passengerBotMirror dR dS dP M N Q ≅ passengerTopMirror dS dP dR N Q M :=
  sigmaMirror dR dS M (N ≫ (dP.T ≫ Q))

end ShadowDatum

end Cattrace
