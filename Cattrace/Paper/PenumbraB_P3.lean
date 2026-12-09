import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.SyllepsisInsert
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The penumbra square (P3) for the umbra of Theorem 6.18

DAG node `lem_penumbra_B_P3`. Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
proof of Theorem 6.18 (`literature/iterated_traces-src/iterated_traces.tex` lines 1262-1264: "the required
commutative diagrams follow from conditions on the bicategory and the triangle identities in Figures
`fig:coeval_1_cell` and `fig:coeval_1_cell_2`"); the equation is the third square (second row, left) of
the figure `def:penumbra`, lines 834-839 (the field `associativity_csh` of `Cattrace.Penumbra`, DAG node
`def_penumbra`), for the maps of Figure `fig:penumbra_maps_B` (`II-four_shadows_maps.tex`, subfigures
`spl`, `luspl`, `ruspl`; PDF Figure 6.26 (H), (F), (J); `Cattrace.Paper.PenumbraMapsB`, DAG node
`def_penumbra_maps_B`) and the functors of `Cattrace.Paper.PenumbraFunctorsB` (`def_penumbra_functors_B`).

Setting: `B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`), `A` a 0-cell with
2-dualizability data `d : TwoDualizableData A` (`A* = d.dual`, `C = d.coev`, `E = d.ev`, `C* = d.coevDual`,
`E* = d.evDual`, `C_E = d.evUnit : U_{A* ⊗ A} ⇒ E ⊙ E*`), `T = B(I, I)` with product `⊙ = ≫`, whose
associator `a_T` is the bicategory's `α_` (`Cattrace.Bicategory.Monoidal.UnitEndomorphismCategory`;
`id_⟨M⟩ ⊗ κ = ⟨M⟩ ◁ κ`, `κ ⊗ id = κ ▷ _`). Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`).

## Statement

For `M, N, P ∈ B(A, A)`, as 2-cells `⟨⟨(M ⊙ N) ⊙ P⟩ ⇒ ⟨M⟩ ⊙ (⟨N⟩⟩ ⊙ ⟨⟨P⟩⟩)`:

`⟨⟨a_B⟩ ; κ_csh^{(M, N ⊙ P)} ; (⟨M⟩ ◁ κ_dsh^{(N,P)}) = κ_csh^{(M ⊙ N, P)} ; (κ_sh^{(M,N)} ▷ ⟨⟨P⟩⟩) ; a_T`

(`TwoDualizableData.associativity_csh`), and the same in the shape of the field `associativity_csh` of
`Cattrace.Penumbra B (I ⟶ I)` for the families over all 0-cells (`PenumbraMapsB.associativity_csh`).

## Names (the node's step 1, in the Lean of `PenumbraMapsB`)

`U := 𝟙 A*`; `X⊗U := X ⊗ₘ 𝟙 A*`, `U⊗X := 𝟙 A* ⊗ₘ X`; `b := braid A A*`, `b' := braid A* A`;
`χ_{X,Y} := (tensorRightComp X Y A*).inv : (X ⊙ Y)⊗U ⇒ (X⊗U) ⊙ (Y⊗U)` (the inverse of
`φ_{X,Y} = tensorRightMerge X Y A*` of `Cattrace.Bicategory.Monoidal.TensorInterchange`, which is
`(tensorRightComp X Y A*).hom` by `rfl`); `β_X := (braidNat X (𝟙 A*)).hom : (X⊗U) ⊙ b ⇒ b ⊙ (U⊗X)`,
`β'_X⁻¹ := (braidNat (𝟙 A*) X).inv : b' ⊙ (X⊗U) ⇒ (U⊗X) ⊙ b'`; `ν⁻¹ := (syllepsis A A*).inv : 1 ⇒ b ⊙ b'`
(`1 := 𝟙 (A ⊗ A*)`, `1' := 𝟙 (A* ⊗ A)`); `⟨⟨a_B⟩ = d.csh.map (α_ M N P).hom = C ◁ (((α_ M N P).hom ⊗ 1_U) ▷ C*)`
(`csh_map`). The structural 2-cells of `B` are the coherence isomorphisms that `⊗≫` inserts between the
written cells of `kappaCsh`, `kappaDsh`, `kappaSh` (`bicategoricalComp`), equal between any two bracketings
of the same word (`mathlib_bicategory_coherence`).

## Proof (the node's steps 2-7)

2. **Unfolding.** `κ_csh^{(X,Y)} = [C ◁ χ_{X,Y} ▷ C*] ; [ν⁻¹ at the slot between X⊗U and Y⊗U] ; [C_E at the slot
   between b and b']` (`kappaCsh`, cells [H1], [H3], [H5], the unitors [H2], [H4] by `⊗≫`);
   `κ_dsh^{(X,Y)} = [(E* ⊙ b') ◁ χ_{X,Y} ▷ C*] ; [E* ◁ β'_X⁻¹ ▷ ((Y⊗U) ⊙ C*)] ; [C_E at the slot between U⊗X and b']`
   (`kappaDsh`, [F1], [F2], [F4]); `κ_sh^{(X,Y)} = [C ◁ χ_{X,Y} ▷ (b ⊙ E)] ; [(C ⊙ (X⊗U)) ◁ β_Y ▷ E] ; [C_E at the slot
   between b and U⊗Y]` (`kappaSh`, [J1], [J2], [J4]). Both sides are 2-cells from
   `S₀ := C ⊙ (((M ⊙ N) ⊙ P)⊗U) ⊙ C* = ⟨⟨(M ⊙ N) ⊙ P⟩` to
   `Z_fin := C ⊙ (M⊗U) ⊙ b ⊙ E ⊙ E* ⊙ (U⊗N) ⊙ E ⊙ E* ⊙ b' ⊙ (P⊗U) ⊙ C* = ⟨M⟩ ⊙ (⟨N⟩⟩ ⊙ ⟨⟨P⟩⟩)`.
3. **Both `C_E`'s move to the end** (`whisker_exchange`, inside whiskerings and up to structural cells).
   Left: after `κ_csh^{(M, N ⊙ P)}` the pair `E ⊙ E*` sits at slot 1 (between `b` and `b'`); the coherence part
   of `⟨M⟩ ◁ κ_dsh^{(N,P)}` acts on `b' ⊙ ((N ⊙ P)⊗U) ⊙ C*`, to the right of slot 1, so `C_E` at slot 1 passes
   after it; the `C_E` of `κ_dsh` is at slot 2 (between `U⊗N` and `b'`); the two `C_E`'s commute. Hence
   `LHS = Φ_L ; Γ`, `Γ := (C_E at slot 1) ; (C_E at slot 2) : Z ⇒ Z_fin`,
   `Z := C ⊙ (M⊗U) ⊙ b ⊙ 1' ⊙ (U⊗N) ⊙ 1' ⊙ b' ⊙ (P⊗U) ⊙ C*`, and
   `Φ_L := [C ◁ ((α_ M N P).hom ⊗ 1_U) ▷ C*] ; [C ◁ χ_{M, N ⊙ P} ▷ C*] ; [ν⁻¹ between M⊗U and (N ⊙ P)⊗U, unitor
   inserting 1' between b and b'] ; [χ_{N,P} on (N ⊙ P)⊗U] ; [β'_N⁻¹ on b' ⊙ (N⊗U)] ; [unitor inserting 1' between
   U⊗N and b']`. Right: after `κ_csh^{(M ⊙ N, P)}` the pair sits at slot 2; the coherence part of
   `κ_sh^{(M,N)} ▷ ⟨⟨P⟩⟩` acts on `C ⊙ ((M ⊙ N)⊗U) ⊙ b`, to the left of it, so that `C_E` passes after it; the `C_E`
   of `κ_sh` is at slot 1; the two commute; `a_T` is natural in its three arguments
   (`associator_naturality_left/middle/right`) and moves before the `C_E`'s, where it is a structural cell between
   two bracketings of `Z`. Hence `RHS = Φ_R ; Γ`,
   `Φ_R := [C ◁ χ_{M ⊙ N, P} ▷ C*] ; [ν⁻¹ between (M ⊙ N)⊗U and P⊗U, unitor inserting 1' between b and b'] ;
   [χ_{M,N} on (M ⊙ N)⊗U] ; [β_N on (N⊗U) ⊙ b] ; [unitor inserting 1' between b and U⊗N]`. It remains: `Φ_L = Φ_R`.
4. **Rearranging** (`whisker_exchange`, `whiskerLeft_comp`, `comp_whiskerRight`, `whisker_assoc`): in `Φ_L`,
   `χ_{N,P}` and the `ν⁻¹`-insertion act on disjoint factors and commute; likewise `χ_{M,N}` and the
   `ν⁻¹`-insertion in `Φ_R`. So `Φ_L = C ◁ (Θ_L ; ((M⊗U) ◁ Λ_L ▷ (P⊗U))) ▷ C*`,
   `Φ_R = C ◁ (Θ_R ; ((M⊗U) ◁ Λ_R ▷ (P⊗U))) ▷ C*`, with
   `Θ_L := ((α_ M N P).hom ⊗ 1_U) ; χ_{M, N ⊙ P} ; ((M⊗U) ◁ χ_{N,P})`,
   `Θ_R := χ_{M ⊙ N, P} ; (χ_{M,N} ▷ (P⊗U)) ; (α_ (M⊗U) (N⊗U) (P⊗U)).hom`, both
   `((M ⊙ N) ⊙ P)⊗U ⇒ (M⊗U) ⊙ ((N⊗U) ⊙ (P⊗U))`, and
   `Λ_L := (λ_ (N⊗U)).inv ; (ν⁻¹ ▷ (N⊗U)) ; (α_ b b' (N⊗U)).hom ; (b ◁ β'_N⁻¹)`,
   `Λ_R := (ρ_ (N⊗U)).inv ; ((N⊗U) ◁ ν⁻¹) ; (α_ (N⊗U) b b').inv ; (β_N ▷ b') ; (α_ b (U⊗N) b').hom`, both
   `N⊗U ⇒ b ⊙ ((U⊗N) ⊙ b')`, each followed by the two unitors inserting `1'`.
5. **`Θ_L = Θ_R`**: `tensorRightMerge_assoc M N P A*` (`lem_tensor_interchange_unit_strand_assoc`) says
   `(φ_{M,N} ▷ (P⊗U)) ; φ_{M ⊙ N, P} = (α_ _ _ _).hom ; ((M⊗U) ◁ φ_{N,P}) ; φ_{M, N ⊙ P} ; ((α_ M N P).inv ⊗ 1_U)`;
   inverting both sides (`φ = χ⁻¹`, `Iso.inv` of composites and whiskerings) gives
   `χ_{M ⊙ N, P} ; (χ_{M,N} ▷ (P⊗U)) = ((α_ M N P).hom ⊗ 1_U) ; χ_{M, N ⊙ P} ; ((M⊗U) ◁ χ_{N,P}) ; (α_ _ _ _).inv`,
   i.e. `Θ_R = Θ_L`. (Conceptually the associativity axiom `map₂_associator` of the pseudofunctor `− ⊗ A*`,
   `Pseudofunctor.mapComp_assoc_left_hom`.)
6. **`Λ_L = Λ_R`**: `syllepsis_insert_either_side N (𝟙 A*)` (`lem_syllepsis_insert_either_side`,
   `Cattrace.Bicategory.Monoidal.SyllepsisInsert`; `X = X' = A`, `Y = Y' = A*`, `b_{(f,g)} = braidNat N (𝟙 A*)`,
   `b_{(g,f)} = braidNat (𝟙 A*) N`, `ν = syllepsis A A*`) is literally
   `(ρ_ (N⊗U)).inv ≫ (N⊗U) ◁ ν⁻¹ ≫ (α_ _ _ _).inv ≫ β_N ▷ b' ≫ (α_ _ _ _).hom =
    (λ_ (N⊗U)).inv ≫ ν⁻¹ ▷ (N⊗U) ≫ (α_ _ _ _).hom ≫ b ◁ β'_N⁻¹`, i.e. `Λ_R = Λ_L`; the two unitors completing
   them are the same structural cells on both sides.
7. **Conclusion.** `Φ_L = Φ_R` by steps 4-6 and the functoriality of whiskering; `LHS = Φ_L ; Γ = Φ_R ; Γ = RHS`.
   `C_E` enters only as a 2-cell: no triangle identity of `E ⊣ E*` or `C ⊣ C*`, no `P_C`, `I_C`, `L_E`, and no
   braiding axiom beyond the modification condition of the syllepsis (inside step 6).

In Lean: unfold `kappaCsh`, `kappaDsh`, `kappaSh`, `csh_map`, `tensorHom`; normalise the `⊗≫` glue with the
`bicategory` tactic / `bicategoricalComp`; move the two `d.evUnit` to the end by `whisker_exchange`
(`calc` steps as in `Cattrace.Bicategory.Monoidal.DualTriangleCompare`); rewrite the core with
`tensorRightMerge_assoc` (in the inverted form, through `tensorRightMerge_eq_tensorRightComp_hom` and
`Iso.inv_comp_eq`/`Iso.eq_inv_comp`) and `syllepsis_insert_either_side N (𝟙 d.dual)`; close with `bicategory`.

## The Lean proof (stage 3, G4)

Steps 3-7 use nothing of the meaning of the atomic 2-cells beyond steps 5 and 6, so they are proved once for
arbitrary 1-cells and 2-cells of the right types, `Cattrace.associativity_csh_core` (section `Core`, in a bare
bicategory), from two hypotheses `H1` (= step 5) and `H2` (= step 6); its coherence steps are closed by the
`bicategory` tactic and its interchanges by `Bicategory.whisker_exchange`. `TwoDualizableData.associativity_csh`
derives `H1` from `tensorRightMerge_assoc M N P A*` (cancelling the isomorphisms `tensorRightComp` and the
`map₂` of the associator, `hψ`), takes `H2 := syllepsis_insert_either_side N (𝟙 A*)`, and is the core at
`d.evUnit`, `(tensorRightComp _ _ A*).inv`, `(syllepsis A A*).inv`, `(braidNat N (𝟙 A*)).hom`,
`(braidNat (𝟙 A*) N).inv` and `(tensorFun B).map₂ ((α_ M N P).hom ×ₘ 𝟙 (𝟙 A*))`, which matches the unfolded
statement definitionally (`exact`). The identity 2-cells opening and closing the `⊗≫` chains of the core are
written in the source and target bracketings of the statement, so that the chains have its type.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ## The abstract core

Once the three maps are unfolded, (P3) involves the word `C ⊙ X_{(M⊙N)⊙P} ⊙ C*` and nine atomic 2-cells: the
associator `a_X = (a_{M,N,P} ⊗ 1_U)` carried by `⟨⟨−⟩`, the four splittings `χ`, the syllepsis inverse `ν⁻¹`
(twice, on different slots), `C_E` (three times), and the two pseudonaturality cells `β_N`, `β'_N⁻¹`. Nothing of
their meaning is used except two identities, the associativity of the splittings (`H1`, from
`tensorRightMerge_assoc`) and the syllepsis insertion on either side (`H2`, `syllepsis_insert_either_side`), so
the computation is stated and proved for arbitrary 1-cells and 2-cells of the right types and instantiated
afterwards; the `bicategory` tactic supplies every coherence isomorphism between two bracketings of the same
word, and `whisker_exchange` every interchange of two cells acting on disjoint blocks. -/

section Core

variable {B : Type u} [Bicategory.{w, v} B]

/-- The abstract form of (P3) (the node's steps 3-7). In a bicategory, for 0-cells `I`, `Q`, `R`, 1-cells
`C : I → Q`, `Cs : Q → I`, `b : Q → R`, `E : R → I`, `Es : I → R`, `b' : R → Q`, endo-1-cells
`XM, XN, XP, XMN, XNP, XMNP, XMN_P : Q → Q` and `YN : R → R`, and 2-cells `aX : XMN_P ⇒ XMNP` (the associator on
the strand), `χMNP : XMNP ⇒ XM ⊙ XNP`, `χNP : XNP ⇒ XN ⊙ XP`, `χMN_P : XMN_P ⇒ XMN ⊙ XP`, `χMN : XMN ⇒ XM ⊙ XN`
(the splittings), `νi : U_Q ⇒ b ⊙ b'` (the syllepsis inverse), `cE : U_R ⇒ E ⊙ Es` (`C_E`), `βN : XN ⊙ b ⇒ b ⊙ YN`,
`β'N : b' ⊙ XN ⇒ YN ⊙ b'` (the pseudonaturality cells of the braiding), satisfying

* `H1` (step 5, the associativity of the splittings): `χMN_P ; (χMN ▷ XP) = aX ; χMNP ; (XM ◁ χNP) ; a⁻¹`;
* `H2` (step 6, the syllepsis inserted on either side of `XN`):
  `r⁻¹ ; (XN ◁ νi) ; a⁻¹ ; (βN ▷ b') ; a = l⁻¹ ; (νi ▷ XN) ; a ; (b ◁ β'N)`;

the two composites `C ⊙ XMN_P ⊙ Cs ⇒ (C ⊙ XM ⊙ b ⊙ E) ⊙ ((Es ⊙ YN ⊙ E) ⊙ (Es ⊙ b' ⊙ XP ⊙ Cs))` of the statement
agree: the left side is `⟨⟨a_B⟩ ; κ_csh(M, N⊙P) ; (⟨M⟩ ◁ κ_dsh(N,P))` unfolded (`aX`, `χMNP`, `νi` after `XM`, `cE`
after `b`, `χNP`, `β'N`, `cE` after `YN`), the right side `κ_csh(M⊙N, P) ; (κ_sh(M,N) ▷ ⟨⟨P⟩⟩) ; a_T` unfolded
(`χMN_P`, `νi` after `XMN`, `cE` after `b`, `χMN`, `βN`, `cE` after `b`), with `⊗≫` inserting the unitors that
place the unit 1-cells `νi` and `cE` act on and the associators between bracketings.

**Proof.** Both sides are brought to the common form
`(χMN_P ; (χMN ▷ XP)) ; (XM ◁ Λ_R ▷ XP) ; (cE after b) ; (cE after YN)`, `Λ_R` the left side of `H2`, whiskered
into the word. Left (step 3): the first `cE` passes `χNP` and `β'N`, which act on the block to its right
(`whisker_exchange`); then the `νi`-insertion passes `χNP` (disjoint blocks); the cells now group as
`aX ; χMNP ; (XM ◁ χNP) ; a⁻¹` on the strand and `Λ_L` on `XN`, replaced by `H1` and `H2`. Right (step 3): the
first `cE` passes `χMN` and `βN`, which act on the block to its left; the two `cE` are interchanged (disjoint
slots); the `νi`-insertion passes `χMN`; the cells now group as `χMN_P ; (χMN ▷ XP)` and `Λ_R`. Every other step
is a change of bracketing or of the place of a unitor, i.e. coherence of `B` (`bicategory`). -/
theorem associativity_csh_core {I Q R : B} (C : I ⟶ Q) (Cs : Q ⟶ I) (b : Q ⟶ R) (E : R ⟶ I)
    (Es : I ⟶ R) (b' : R ⟶ Q) {XM XN XP XMN XNP XMNP XMN_P : Q ⟶ Q} {YN : R ⟶ R}
    (aX : XMN_P ⟶ XMNP) (χMNP : XMNP ⟶ XM ≫ XNP) (χNP : XNP ⟶ XN ≫ XP)
    (χMN_P : XMN_P ⟶ XMN ≫ XP) (χMN : XMN ⟶ XM ≫ XN) (νi : 𝟙 Q ⟶ b ≫ b') (cE : 𝟙 R ⟶ E ≫ Es)
    (βN : XN ≫ b ⟶ b ≫ YN) (β'N : b' ≫ XN ⟶ YN ≫ b')
    (H1 : χMN_P ≫ χMN ▷ XP = aX ≫ χMNP ≫ XM ◁ χNP ≫ (α_ XM XN XP).inv)
    (H2 : (ρ_ XN).inv ≫ XN ◁ νi ≫ (α_ XN b b').inv ≫ βN ▷ b' ≫ (α_ b YN b').hom =
      (λ_ XN).inv ≫ νi ▷ XN ≫ (α_ b b' XN).hom ≫ b ◁ β'N) :
    C ◁ (aX ▷ Cs) ≫
      (C ◁ (χMNP ▷ Cs) ⊗≫ C ◁ (XM ◁ (νi ▷ (XNP ≫ Cs))) ⊗≫
        C ◁ (XM ◁ (b ◁ (cE ▷ (b' ≫ (XNP ≫ Cs))))) ⊗≫
        𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ (Es ≫ (b' ≫ (XNP ≫ Cs))))) ≫
      (C ≫ (XM ≫ (b ≫ E))) ◁
        (Es ◁ (b' ◁ (χNP ▷ Cs)) ⊗≫ Es ◁ (β'N ▷ (XP ≫ Cs)) ⊗≫
          Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))) ⊗≫
          𝟙 ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) =
    (C ◁ (χMN_P ▷ Cs) ⊗≫ C ◁ (XMN ◁ (νi ▷ (XP ≫ Cs))) ⊗≫
        C ◁ (XMN ◁ (b ◁ (cE ▷ (b' ≫ (XP ≫ Cs))))) ⊗≫
        𝟙 ((C ≫ (XMN ≫ (b ≫ E))) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) ≫
      (C ◁ (χMN ▷ (b ≫ E)) ⊗≫ C ◁ (XM ◁ (βN ▷ E)) ⊗≫
        C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ E)))) ⊗≫
        𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ (Es ≫ (YN ≫ E)))) ▷ (Es ≫ (b' ≫ (XP ≫ Cs))) ≫
      (α_ (C ≫ (XM ≫ (b ≫ E))) (Es ≫ (YN ≫ E)) (Es ≫ (b' ≫ (XP ≫ Cs)))).hom := by
  have hL : C ◁ (aX ▷ Cs) ≫
      (C ◁ (χMNP ▷ Cs) ⊗≫ C ◁ (XM ◁ (νi ▷ (XNP ≫ Cs))) ⊗≫
        C ◁ (XM ◁ (b ◁ (cE ▷ (b' ≫ (XNP ≫ Cs))))) ⊗≫
        𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ (Es ≫ (b' ≫ (XNP ≫ Cs))))) ≫
      (C ≫ (XM ≫ (b ≫ E))) ◁
        (Es ◁ (b' ◁ (χNP ▷ Cs)) ⊗≫ Es ◁ (β'N ▷ (XP ≫ Cs)) ⊗≫
          Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))) ⊗≫
          𝟙 ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) =
      𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ ((χMN_P ≫ χMN ▷ XP) ▷ Cs) ⊗≫
      C ◁ (XM ◁ (((ρ_ XN).inv ≫ XN ◁ νi ≫ (α_ XN b b').inv ≫ βN ▷ b' ≫ (α_ b YN b').hom) ▷ (XP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (b' ≫ (XP ≫ Cs)))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
    calc
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ (aX ▷ Cs) ⊗≫ C ◁ (χMNP ▷ Cs) ⊗≫ C ◁ (XM ◁ (νi ▷ (XNP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (b' ≫ (XNP ≫ Cs)) ≫
        (E ≫ Es) ◁ (b' ◁ (χNP ▷ Cs) ⊗≫ β'N ▷ (XP ≫ Cs) ⊗≫ 𝟙 (YN ≫ (b' ≫ (XP ≫ Cs))))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          bicategory
      -- step 3: the first `cE` passes `χNP` and `β'N`.
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ (aX ▷ Cs) ⊗≫ C ◁ (χMNP ▷ Cs) ⊗≫
      C ◁ (XM ◁ (νi ▷ (XNP ≫ Cs) ≫ (b ≫ b') ◁ (χNP ▷ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (β'N ▷ (XP ≫ Cs)))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (b' ≫ (XP ≫ Cs)))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          rw [← whisker_exchange cE]
          bicategory
      -- step 4: the `νi`-insertion passes `χNP`; the strand cells and `Λ_L` grouped.
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ ((aX ≫ χMNP ≫ XM ◁ χNP ≫ (α_ XM XN XP).inv) ▷ Cs) ⊗≫
      C ◁ (XM ◁ (((λ_ XN).inv ≫ νi ▷ XN ≫ (α_ b b' XN).hom ≫ b ◁ β'N) ▷ (XP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (b' ≫ (XP ≫ Cs)))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          rw [← whisker_exchange νi]
          bicategory
      -- steps 5, 6: `H1` and `H2`.
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ ((χMN_P ≫ χMN ▷ XP) ▷ Cs) ⊗≫
      C ◁ (XM ◁ (((ρ_ XN).inv ≫ XN ◁ νi ≫ (α_ XN b b').inv ≫ βN ▷ b' ≫ (α_ b YN b').hom) ▷ (XP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (b' ≫ (XP ≫ Cs)))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          rw [← H1, ← H2]
  have hR : (C ◁ (χMN_P ▷ Cs) ⊗≫ C ◁ (XMN ◁ (νi ▷ (XP ≫ Cs))) ⊗≫
        C ◁ (XMN ◁ (b ◁ (cE ▷ (b' ≫ (XP ≫ Cs))))) ⊗≫
        𝟙 ((C ≫ (XMN ≫ (b ≫ E))) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) ≫
      (C ◁ (χMN ▷ (b ≫ E)) ⊗≫ C ◁ (XM ◁ (βN ▷ E)) ⊗≫
        C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ E)))) ⊗≫
        𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ (Es ≫ (YN ≫ E)))) ▷ (Es ≫ (b' ≫ (XP ≫ Cs))) ≫
      (α_ (C ≫ (XM ≫ (b ≫ E))) (Es ≫ (YN ≫ E)) (Es ≫ (b' ≫ (XP ≫ Cs)))).hom =
      𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ ((χMN_P ≫ χMN ▷ XP) ▷ Cs) ⊗≫
      C ◁ (XM ◁ (((ρ_ XN).inv ≫ XN ◁ νi ≫ (α_ XN b b').inv ≫ βN ▷ b' ≫ (α_ b YN b').hom) ▷ (XP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (b' ≫ (XP ≫ Cs)))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
    calc
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ (χMN_P ▷ Cs) ⊗≫ C ◁ (XMN ◁ (νi ▷ (XP ≫ Cs))) ⊗≫
      C ◁ ((XMN ≫ b) ◁ (cE ▷ (b' ≫ (XP ≫ Cs))) ≫
        (χMN ▷ b ⊗≫ XM ◁ βN) ▷ ((E ≫ Es) ≫ (b' ≫ (XP ≫ Cs)))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (E ≫ (Es ≫ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          bicategory
      -- step 3: the first `cE` passes `χMN` and `βN`.
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ (χMN_P ▷ Cs) ⊗≫
      C ◁ (XMN ◁ (νi ▷ (XP ≫ Cs)) ≫ χMN ▷ ((b ≫ b') ≫ (XP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (βN ▷ (b' ≫ (XP ≫ Cs)))) ⊗≫
      C ◁ (XM ◁ (b ◁ (𝟙 R ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))) ≫
        cE ▷ (YN ≫ ((E ≫ Es) ≫ (b' ≫ (XP ≫ Cs))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          rw [whisker_exchange (θ := cE ▷ (b' ≫ (XP ≫ Cs)))]
          bicategory
      -- step 3, 4: the two `cE` interchanged; the `νi`-insertion passes `χMN`; grouped as the common form.
      _ = 𝟙 (C ≫ (XMN_P ≫ Cs)) ⊗≫ C ◁ ((χMN_P ≫ χMN ▷ XP) ▷ Cs) ⊗≫
      C ◁ (XM ◁ (((ρ_ XN).inv ≫ XN ◁ νi ≫ (α_ XN b b').inv ≫ βN ▷ b' ≫ (α_ b YN b').hom) ▷ (XP ≫ Cs))) ⊗≫
      C ◁ (XM ◁ (b ◁ (cE ▷ (YN ≫ (b' ≫ (XP ≫ Cs)))))) ⊗≫
      C ◁ (XM ◁ (b ◁ (E ◁ (Es ◁ (YN ◁ (cE ▷ (b' ≫ (XP ≫ Cs)))))))) ⊗≫ 𝟙 ((C ≫ (XM ≫ (b ≫ E))) ≫ ((Es ≫ (YN ≫ E)) ≫ (Es ≫ (b' ≫ (XP ≫ Cs))))) := by
          rw [whisker_exchange cE, whisker_exchange χMN]
          bicategory
  exact hL.trans hR.symm

end Core

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- **(P3) for the penumbra of Theorem 6.18** (DAG node `lem_penumbra_B_P3`; Campbell–Ponto, lines 1262-1264;
figure `def:penumbra`, lines 834-839; the maps (H), (F), (J) of Figure 6.26): for `M, N, P ∈ B(A, A)`, both ways
around `⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨M⟩ ⊙ (⟨N⟩⟩ ⊙ ⟨⟨P⟩⟩)` agree,
`⟨⟨a_B⟩ ; κ_csh^{(M, N ⊙ P)} ; (⟨M⟩ ◁ κ_dsh^{(N,P)}) = κ_csh^{(M ⊙ N, P)} ; (κ_sh^{(M,N)} ▷ ⟨⟨P⟩⟩) ; a_T`, with
`⟨⟨a_B⟩ = d.csh.map (α_ M N P).hom`, `κ_csh = d.kappaCsh`, `κ_dsh = d.kappaDsh`, `κ_sh = d.kappaSh`, and `a_T` the
associator of `B(I, I)` (`α_`). This is the field `associativity_csh` of `Cattrace.Penumbra` for the data of
`PenumbraMapsB` (`PenumbraMapsB.associativity_csh` below gives it in that shape).

Proof (the node's steps, detailed in the module docstring): unfold the three maps (step 2); move both `C_E`
(`d.evUnit`) to the end by the interchange law, where they form the common tail `Γ`, and move `a_T` to the front
by the naturality of the associator (step 3); the remaining coherence parts are `C ◁ (Θ ; ((M⊗U) ◁ Λ ▷ (P⊗U))) ▷ C*`
with `Θ_L = Θ_R` by `tensorRightMerge_assoc M N P d.dual` inverted (`lem_tensor_interchange_unit_strand_assoc`,
step 5) and `Λ_L = Λ_R` by `syllepsis_insert_either_side N (𝟙 d.dual)` (`lem_syllepsis_insert_either_side`,
step 6); whisker and compose (steps 4, 7). -/
theorem associativity_csh (M N P : A ⟶ A) :
    d.csh.map (α_ M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫ d.sh.obj M ◁ d.kappaDsh N P =
      d.kappaCsh (M ≫ N) P ≫ d.kappaSh M N ▷ d.dsh.obj P ≫
        (α_ (d.sh.obj M) (d.esh.obj N) (d.dsh.obj P)).hom := by
  -- `(a_{M,N,P} ⊗ 1_U)` is the inverse of `(a⁻¹_{M,N,P} ⊗ 1_U)` (functoriality of `map₂` on `B × B`).
  have hψ : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual))
        ((α_ M N P).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorFun B).map₂ ((α_ M N P).hom ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, prod_comp]
    dsimp
    rw [Iso.inv_hom_id, Category.id_comp, ← prod_id, PrelaxFunctor.map₂_id]
  -- step 5: `tensorRightMerge_assoc` inverted, `Θ_R = Θ_L`.
  have H1 : (tensorRightComp (M ≫ N) P d.dual).inv ≫
        (tensorRightComp M N d.dual).inv ▷ (P ⊗ₘ 𝟙 d.dual) =
      (tensorFun B).map₂ ((α_ M N P).hom ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M (N ≫ P) d.dual).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N P d.dual).inv ≫
        (α_ (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual) (P ⊗ₘ 𝟙 d.dual)).inv := by
    have h := tensorRightMerge_assoc M N P d.dual
    simp only [tensorRightMerge_eq_tensorRightComp_hom] at h
    rw [← cancel_epi (tensorRightComp (M ≫ N) P d.dual).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi ((tensorRightComp M N d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual)), ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, reassoc_of% h, reassoc_of% hψ]
    simp
  -- steps 2-4, 6, 7: the core at the cells of `kappaCsh`, `kappaDsh`, `kappaSh`, with `H2` the syllepsis
  -- inserted on either side of `X_N` (`syllepsis_insert_either_side N (𝟙 A*)`).
  exact associativity_csh_core d.coev d.coevDual (braid A d.dual) d.ev d.evDual (braid d.dual A)
    ((tensorFun B).map₂ ((α_ M N P).hom ×ₘ 𝟙 (𝟙 d.dual))) (tensorRightComp M (N ≫ P) d.dual).inv
    (tensorRightComp N P d.dual).inv (tensorRightComp (M ≫ N) P d.dual).inv
    (tensorRightComp M N d.dual).inv (syllepsis A d.dual).inv d.evUnit
    (braidNat N (𝟙 d.dual)).hom (braidNat (𝟙 d.dual) N).inv H1
    (syllepsis_insert_either_side N (𝟙 d.dual))

end TwoDualizableData

/-! ### The field shape

(P3) for the families over all 0-cells, in the shape of the field `associativity_csh` of
`Cattrace.Penumbra B (I ⟶ I)` under the scoped monoidal structure `Cattrace.EndMonoidal.endMonoidalCategory`
(product `≫`, whiskerings and associator those of the bicategory, written by name to keep clear of the `⊗` of
0-cells), as `PenumbraMapsB` checks the shapes of the maps. -/

namespace PenumbraMapsB

open scoped Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- (P3) in the shape of the field `associativity_csh` of `Cattrace.Penumbra B (I ⟶ I)`, for the functors
`PenumbraFunctorsB.sh/dsh/csh/esh data` and the maps `PenumbraMapsB.kappa_csh/kappa_dsh/kappa_sh data`: the
monoidal whiskerings and associator of `I ⟶ I` are the bicategory's, so this is `TwoDualizableData.associativity_csh`
by definitional unfolding. -/
theorem associativity_csh {A : B} (M N P : A ⟶ A) :
    (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫ kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft ((PenumbraFunctorsB.sh data A).obj M) (kappa_dsh data N P) =
      kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (kappa_sh data M N) ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (MonoidalCategoryStruct.associator ((PenumbraFunctorsB.sh data A).obj M)
          ((PenumbraFunctorsB.esh data A).obj N) ((PenumbraFunctorsB.dsh data A).obj P)).hom :=
  (data A).associativity_csh M N P

end PenumbraMapsB

end Cattrace
