import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.PenumbraBP7
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.Monoidal.TensorInterchangeUnit

/-!
# Axiom (P8) of the penumbra of Theorem 6.18: left unitality of `⟨⟨−⟩⟩`

DAG node `lem_penumbra_B_P8` (G3's split of `thm_monoidal_to_umbra`). Campbell–Ponto, *Iterated traces
in 2-categories and Lefschetz theorems*, proof of Theorem 6.18, `literature/iterated_traces-src/iterated_traces.tex`
lines 1262-1264 ("the required commutative diagrams follow from conditions on the bicategory and the
triangle identities in Figures `fig:coeval_1_cell` and `fig:coeval_1_cell_2`"); the equation is the eighth
square of the figure `def:penumbra` (lines 861-864; PDF, Section 5, "The commuting squares for a penumbra"),
numbered (P8) as in the DAG node `def_penumbra` and the field `Cattrace.Penumbra.left_unitality_dsh`:

`κ_⟩⟨ ; (ι_⟩⟩ ⊗ id_⟨⟨M⟩⟩) ; l_T = ⟨⟨l_B⟩⟩` as maps `⟨⟨U_A ⊙ M⟩⟩ → ⟨⟨M⟩⟩`, with `κ_⟩⟨` at `(U_A, M)`,

for the four functors `⟨−⟩, ⟨⟨−⟩⟩, ⟨⟨−⟩, ⟨−⟩⟩` of `Cattrace.Paper.PenumbraFunctorsB`
(`def_penumbra_functors_B`) and the maps `κ_dsh`, `ι_esh` of `Cattrace.Paper.PenumbraMapsB`
(`def_penumbra_maps_B`), as families over chosen 2-dualizability data `data : ∀ A, TwoDualizableData A`,
in `T = (B(I, I), ⊙, U_I)` with G2's scoped monoidal instance `Cattrace.EndMonoidal.endMonoidalCategory`
(`def_unit_endomorphism_category`), whose product is `≫`, whose whiskering `▷` is `Bicategory.whiskerRight`
and whose left unitor `l_T` is `Bicategory.leftUnitor` of the 1-cell `I → I`. The statement is exactly the
field `left_unitality_dsh` of `Cattrace.Penumbra B (I ⟶ I)` instantiated at `PenumbraFunctorsB.dsh data`,
`esh data`, `PenumbraMapsB.kappa_dsh data`, `iota_esh data`, so that `thm_monoidal_to_umbra` can assemble the
penumbra from it (`T`'s `▷` and `λ_` are written by name, `MonoidalCategoryStruct.whiskerRight`,
`MonoidalCategoryStruct.leftUnitor`, to keep clear of `B`'s own `▷`, `λ_`, which are open here).

Conventions as in `PenumbraMapsB`: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` its
`α ; β`), `U := 𝟙 A*`, `X_f := f ⊗ₘ 𝟙 A*`, `b' := braid A* A`, `C* = d.coevDual`, `E* = d.evDual`,
`C_E = d.evUnit : 𝟙 (A* ⊗ A) ⟶ E ≫ E*`, `L_E = d.evCounit : E* ≫ E ⟶ 𝟙 I` (the dual pair `E ⊣ E*`);
`⟨⟨M⟩⟩ = E* ≫ (b' ≫ (X_M ≫ C*))`, `⟨U_A⟩⟩ = E* ≫ ((𝟙 A* ⊗ₘ 𝟙 A) ≫ E)` (`dsh_obj`, `esh_obj`, `rfl`).

The proof of `left_unitality_dsh` follows the nine steps of its docstring as one `calc` whose pure-coherence
steps are `bicategory`. Its three inputs beyond the coherence of `B` are landed lemmas: the unit axiom of the
pseudonatural braiding, `BraidedMonoidalBicategory.braidNat_id_id`, in its inverse form `braidNat_id_id_inv`
(both `Cattrace.Bicategory.Monoidal.BraidingNaturality`); the triangle identity (T2) of `E ⊣ E*`,
`Bicategory.Adjunction.rightUnitor_inv_right_triangle` (`Cattrace.Bicategory.AdjunctionTriangle`, (E6)); and
the left unit axiom of `⊗` on the merge cell, `MonoidalBicategory.tensorRightMerge_id_left`
(`Cattrace.Bicategory.Monoidal.TensorInterchangeUnit`), restated here against the splitting cell
`(tensorRightComp (𝟙 X) f Z).inv` as `tensorRightComp_inv_mapId_leftUnitor`, the mirror of `PenumbraBP7`'s
`tensorRightComp_inv_mapId_rightUnitor`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Lemmas

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The left unit axiom of `⊗` on the strand `f ⊗ U_Z`** (step 8 of the proof of (P8); DAG node
`mathlib_pseudofunctor_left_unitor`; the mirror of `MonoidalBicategory.tensorRightComp_inv_mapId_rightUnitor`
of `Cattrace.Paper.PenumbraBP7`): splitting `(U_X ⊙ f) ⊗ U_Z` by `φ⁻¹_{U_X,f} = (tensorRightComp (𝟙 X) f Z).inv`
into `(U_X ⊗ U_Z) ⊙ (f ⊗ U_Z)`, absorbing `U_X ⊗ U_Z` by the unit constraint `ι_{X,Z}` and removing the unit
1-cell by `l_{f ⊗ U_Z}` is `⊗` applied to `(l_f, 1_{U_Z})`:
`φ⁻¹_{U_X,f} ; (ι_{X,Z} ▷ (f ⊗ U_Z)) ; l_{f ⊗ U_Z} = l_f ⊗ 1_{U_Z}` as 2-cells `(U_X ⊙ f) ⊗ U_Z ⇒ f ⊗ U_Z`.

Proof: G1's `MonoidalBicategory.tensorRightMerge_id_left` (`Cattrace.Bicategory.Monoidal.TensorInterchangeUnit`,
from Mathlib's `Pseudofunctor.map₂_left_unitor` for `⊗` at the 1-cell `(f, U_Z)` of `B × B`) is the same
equation with the merge cell `φ_{U_X,f} = tensorRightMerge (𝟙 X) f Z` composed on the left of both sides,
`φ_{U_X,f} ; (l_f ⊗ 1_{U_Z}) = (ι_{X,Z} ▷ (f ⊗ U_Z)) ; l_{f ⊗ U_Z}`; `φ_{U_X,f}` is `(tensorRightComp (𝟙 X) f Z).hom`
(`tensorRightMerge_eq_tensorRightComp_hom`), so composing both sides with `φ⁻¹_{U_X,f}` on the left
(`Iso.inv_hom_id_assoc`) gives the claim. ∎ -/
theorem MonoidalBicategory.tensorRightComp_inv_mapId_leftUnitor [MonoidalBicategoryStruct B] {X Y : B}
    (f : X ⟶ Y) (Z : B) :
    (tensorRightComp (𝟙 X) f Z).inv ≫ ((tensorFun B).mapId (X, Z)).hom ▷ (f ⊗ₘ 𝟙 Z) ≫
        (λ_ (f ⊗ₘ 𝟙 Z)).hom =
      (tensorFun B).map₂ ((λ_ f).hom ×ₘ 𝟙 (𝟙 Z)) := by
  rw [← tensorRightMerge_id_left, tensorRightMerge_eq_tensorRightComp_hom, Iso.inv_hom_id_assoc]

end Lemmas

namespace PenumbraFunctorsB

open scoped Cattrace.EndMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- **(P8), left unitality of `⟨⟨−⟩⟩`** for the penumbra of Theorem 6.18 (DAG node `lem_penumbra_B_P8`;
the eighth square of the figure `def:penumbra`, lines 861-864; the field `Penumbra.left_unitality_dsh`):
for a 0-cell `A` and `M ∈ B(A, A)`,
`κ_dsh(U_A, M) ; (ι_esh ⊗ id_⟨⟨M⟩⟩) ; l_T = ⟨⟨l_B⟩⟩ : ⟨⟨U_A ⊙ M⟩⟩ → ⟨⟨M⟩⟩`, with `⊗` the product `⊙` of
`T = B(I, I)`, `l_T` its left unitor and `l_B : U_A ⊙ M → M` the left unitor of `B(A, A)`.

**Proof** (the node's nine steps; G3's; proof by agent, the paper gives only "conditions on the bicategory
and the triangle identities"). Write `U := U_{A*}`, `S := A* ⊗ A`, `S' := A ⊗ A*`, `b := b_{A*,A} : S → S'`,
`V := E* ⊙ b`, `Z := (M ⊗ U) ⊙ C*`, so `⟨⟨M⟩⟩ = V ⊙ Z`, `⟨⟨U_A ⊙ M⟩⟩ = V ⊙ (((U_A ⊙ M) ⊗ U) ⊙ C*)`,
`⟨U_A⟩⟩ = E* ⊙ (U ⊗ U_A) ⊙ E`; `mapId_{(A,A*)} : U_A ⊗ U ≅ U_{S'}`, `mapId_{(A*,A)} : U ⊗ U_A ≅ U_S`,
`mapComp_{(U_A,U),(M,U)} : (U_A ⊙ M) ⊗ (U ⊙ U) ≅ (U_A ⊗ U) ⊙ (M ⊗ U)` the constraints of `⊗`, and
`β := b_{(U,U_A)} : (U ⊗ U_A) ⊙ b ≅ b ⊙ (U_A ⊗ U)` the pseudonaturality 2-cell of `b` at `(U, U_A)`;
associators of `B` implicit (coherence).

1. *Notation* as above; in `T`, `X ⊗ Y = X ⊙ Y`, `ι ⊗ id_Y = ι ▷ Y`, `l_T = l` of `B` at a 1-cell `I → I`.
2. *Unfold the left side.* `κ_dsh(U_A, M) = (V ◁ (σ ▷ C*)) ; ((E* ◁ β⁻¹) ▷ Z) ; ((E* ◁ ((U ⊗ U_A) ◁ l_b⁻¹)) ▷ Z) ;
   ((E* ◁ ((U ⊗ U_A) ◁ (C_E ▷ b))) ▷ Z)` with `σ := (id ⊗ l_U⁻¹) ; mapComp_{(U_A,U),(M,U)}` (the cells
   [F1]-[F4] of `def_penumbra_maps_B`: splitting, `β⁻¹` moving `U_A ⊗ U` before the braiding, `l_b⁻¹`
   inserting `U_S`, `C_E` inserting `E ⊙ E*`); `ι_esh = (E* ◁ (mapId_{(A*,A)} ▷ E)) ; (E* ◁ l_E) ; L_E`
   ([L1]-[L3]); `l_T = l_{V ⊙ Z} = l_V ▷ Z` up to the associator; `⟨⟨l_B⟩⟩ = V ◁ ((l_M ⊗ id_U) ▷ C*)`.
   Re-bracketing, LHS `= (V ◁ (σ ▷ C*)) ; (ψ ▷ Z)` with `ψ : E* ⊙ b ⊙ (U_A ⊗ U) ⇒ E* ⊙ b` the composite of
   `E* ◁ β⁻¹`, `E* ◁ ((U ⊗ U_A) ◁ l_b⁻¹)`, `E* ◁ ((U ⊗ U_A) ◁ (C_E ▷ b))`, `(E* ◁ (mapId_{(A*,A)} ▷ E)) ▷ V`,
   `(E* ◁ l_E) ▷ V`, `L_E ▷ V`, `l_V`.
3. *The unit axiom of the pseudonatural transformation `b`* (`StrongTrans.naturality_id`, at the 0-cell
   `(A*, A)` of `B × B`, whose unit 1-cell is `(U, U_A)`; `BraidedMonoidalBicategory.braidNat_id_id` of
   `Cattrace.Bicategory.Monoidal.BraidingNaturality`, in the inverse form `braidNat_id_id_inv` there): `β⁻¹ = (b ◁ mapId_{(A,A*)}) ; r_b ; l_b⁻¹ ;
   (mapId_{(A*,A)}⁻¹ ▷ b)` — moving the unit 1-cells across the braiding is "erase them, re-create them".
4. *Interchange law.* Substituting 3 into `ψ`, the 2-cells `mapId_{(A*,A)}` (on `U ⊗ U_A`) and
   `θ := l_b⁻¹ ; (C_E ▷ b)` (on `b`) act on disjoint factors and commute (`whisker_exchange`), and
   `mapId_{(A*,A)}⁻¹ ▷ b` cancels `mapId_{(A*,A)} ▷ b`.
5. *Naturality of the left unitor absorbs the inserted unit:* `(U_S ◁ θ) ; l_{(E ⊙ E*) ⊙ b} = l_b ; θ`
   (`leftUnitor_naturality`), so `ψ = (E* ◁ ((b ◁ mapId_{(A,A*)}) ; r_b)) ; ζ` with
   `ζ := (E* ◁ l_b⁻¹) ; (E* ◁ (C_E ▷ b)) ; (L_E ▷ V) ; l_V : V ⇒ V`.
6. *The triangle identity of `E ⊣ E*` kills `ζ`:* collecting the whiskerings to the form `(−) ▷ b`
   (`triangle`, `associator_naturality_middle/left`, `leftUnitor_comp`, `comp_whiskerRight`),
   `ζ = (r_{E*}⁻¹ ; (E* ◁ C_E) ; a⁻¹ ; (L_E ▷ E*) ; l_{E*}) ▷ b`, and the bracket is the identity of `E*` by the
   triangle identity (T2) of the dual pair `E ⊣ E*` (`Bicategory.Adjunction.right_triangle`, in the form (E6)
   `rightUnitor_inv_right_triangle` of `Cattrace.Bicategory.AdjunctionTriangle`; the right-hand triangle of
   Figure `fig:coeval_1_cell_2` (C)). So `ψ = E* ◁ ((b ◁ mapId_{(A,A*)}) ; r_b)`.
7. *Back to the whole composite:* LHS `= V ◁ (Φ ▷ C*)` with
   `Φ := σ ; (mapId_{(A,A*)} ▷ (M ⊗ U)) ; l_{M ⊗ U} : (U_A ⊙ M) ⊗ U ⇒ M ⊗ U` (coherence: `r_b ▷ (M ⊗ U) =
   a ; (b ◁ l_{M ⊗ U})`, re-bracketing of whiskerings).
8. *The left unit axiom of the pseudofunctor `⊗`* (`Pseudofunctor.map₂_left_unitor` at the 1-cell `(M, U)`
   of `B × B`, whose left unitor is `(l_M, l_U)`): `l_M ⊗ l_U = mapComp_{(U_A,U),(M,U)} ;
   (mapId_{(A,A*)} ▷ (M ⊗ U)) ; l_{M ⊗ U}`, hence `Φ = (id ⊗ l_U⁻¹) ; (l_M ⊗ l_U) = l_M ⊗ id_U`
   (functoriality of `⊗` on 2-cells, `map₂_comp`); in the library this is G1's `tensorRightMerge_id_left`,
   restated as `tensorRightComp_inv_mapId_leftUnitor` above.
9. *Conclusion:* LHS `= V ◁ ((l_M ⊗ id_U) ▷ C*) = ⟨⟨l_M⟩⟩` (`dsh_map`), which is (P8). Beyond the
   coherence of `B`, the proof uses the unit axiom of `b` (3), the triangle identity of `E ⊣ E*` (6) and the
   left unit axiom of `⊗` (8); the syllepsis, the symmetry axiom and the dual pair `C ⊣ C*` play no part. ∎ -/
theorem left_unitality_dsh {A : B} (M : A ⟶ A) :
    PenumbraMapsB.kappa_dsh data (𝟙 A) M ≫
        MonoidalCategoryStruct.whiskerRight (PenumbraMapsB.iota_esh data A)
          ((PenumbraFunctorsB.dsh data A).obj M) ≫
        (MonoidalCategoryStruct.leftUnitor ((PenumbraFunctorsB.dsh data A).obj M)).hom =
      (PenumbraFunctorsB.dsh data A).map (Bicategory.leftUnitor M).hom := by
  -- Step 1: in `T`, `⊗ = ≫`, `ι ⊗ id = ι ▷ −` and `l_T = λ_` of `B`; the four families at `A` are the
  -- cells of the datum `data A` (`kappa_dsh`, `iota_esh`, `dsh` are `rfl` at `A`).
  change TwoDualizableData.kappaDsh (data A) (𝟙 A) M ≫
      (TwoDualizableData.iotaEsh (data A) ▷ (data A).dsh.obj M) ≫ (λ_ ((data A).dsh.obj M)).hom =
    (data A).dsh.map (λ_ M).hom
  -- Step 2: unfold `κ_dsh(U_A, M)` ([F1]-[F4]), `ι_esh` ([L1]-[L3]), `⟨⟨M⟩⟩` and `⟨⟨l_B⟩⟩` (`dsh_obj`, `dsh_map`).
  dsimp only [TwoDualizableData.kappaDsh, TwoDualizableData.iotaEsh, TwoDualizableData.dsh_obj,
    TwoDualizableData.dsh_map, TwoDualizableData.evUnit, TwoDualizableData.evCounit]
  -- Step 3: the unit axiom of `b` replaces `β⁻¹` by `(b ◁ mapId_{(A,A*)}) ; r_b ; l_b⁻¹ ; (mapId_{(A*,A)}⁻¹ ▷ b)`;
  -- steps 8-9, read backwards: the right side `⟨⟨l_M⟩⟩ = V ◁ ((l_M ⊗ id_U) ▷ C*)` is `V ◁ (Φ ▷ C*)` with
  -- `Φ = σ ; (mapId_{(A,A*)} ▷ (M ⊗ U)) ; l_{M ⊗ U}` (the left unit axiom of `⊗`).
  rw [braidNat_id_id_inv, ← tensorRightComp_inv_mapId_leftUnitor M (data A).dual]
  -- Names for the datum and its atomic 1-cells and constraint 2-cells (`σ = s`, `mapId_{(A*,A)} = ιh/ιi`,
  -- `mapId_{(A,A*)} = ι'h`), typed so that `bicategory` sees `U ⊗ U_A` and `U_S` as distinct atoms.
  set d := data A with hd
  set XM := M ⊗ₘ 𝟙 d.dual with hXM
  set XU := 𝟙 A ⊗ₘ 𝟙 d.dual with hXU
  set YU := 𝟙 d.dual ⊗ₘ 𝟙 A with hYU
  set s := (tensorRightComp (𝟙 A) M d.dual).inv with hs
  set ιh : YU ⟶ 𝟙 (d.dual ⊗ A) := ((tensorFun B).mapId (d.dual, A)).hom with hιh
  set ιi : 𝟙 (d.dual ⊗ A) ⟶ YU := ((tensorFun B).mapId (d.dual, A)).inv with hιi
  set ι'h : XU ⟶ 𝟙 (A ⊗ d.dual) := ((tensorFun B).mapId (A, d.dual)).hom with hι'h
  have hcancel : ιi ≫ ιh = 𝟙 _ := by rw [hιi, hιh]; exact Iso.inv_hom_id _
  -- Below, `Z = b ≫ XM ≫ C*` and `V ◁ (σ ▷ C*) = E* ◁ b ◁ s ▷ C*`.
  calc _
      -- Step 2 (re-bracketing, coherence): the left side as `(V ◁ (σ ▷ C*)) ; (ψ ▷ Z)` with the factors of
      -- `ψ` in order: `E* ◁ β⁻¹` (substituted by step 3), `l_b⁻¹`-and-`C_E` on `b ≫ Z` behind `U ⊗ U_A`,
      -- then `mapId_{(A*,A)} ▷ −`, `l_E`-type unitor, `L_E ▷ −`, `l_V`.
      = d.evDual ◁ braid d.dual A ◁ s ▷ d.coevDual ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ι'h ≫ (ρ_ (braid d.dual A)).hom ≫
          (λ_ (braid d.dual A)).inv) ▷ (XM ≫ d.coevDual) ⊗≫
        d.evDual ◁ (ιi ▷ (braid d.dual A ≫ XM ≫ d.coevDual) ≫
          YU ◁ (λ_ (braid d.dual A ≫ XM ≫ d.coevDual)).inv ≫
          (YU ◁ (d.adjEv.unit ▷ (braid d.dual A ≫ XM ≫ d.coevDual)) ≫
            ιh ▷ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ XM ≫ d.coevDual))) ⊗≫
        d.evDual ◁ (λ_ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ XM ≫ d.coevDual)).hom ⊗≫
        d.adjEv.counit ▷ (d.evDual ≫ braid d.dual A ≫ XM ≫ d.coevDual) ⊗≫
        (λ_ (d.evDual ≫ braid d.dual A ≫ XM ≫ d.coevDual)).hom := by
          bicategory
    -- Step 4 (interchange law): `mapId_{(A*,A)}` on the factor `U ⊗ U_A` and `C_E ▷ Z` on the factor `Z`
    -- act on disjoint factors and commute.
    _ = d.evDual ◁ braid d.dual A ◁ s ▷ d.coevDual ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ι'h ≫ (ρ_ (braid d.dual A)).hom ≫
          (λ_ (braid d.dual A)).inv) ▷ (XM ≫ d.coevDual) ⊗≫
        d.evDual ◁ (ιi ▷ (braid d.dual A ≫ XM ≫ d.coevDual) ≫
          YU ◁ (λ_ (braid d.dual A ≫ XM ≫ d.coevDual)).inv ≫
          (ιh ▷ (𝟙 (d.dual ⊗ A) ≫ braid d.dual A ≫ XM ≫ d.coevDual) ≫
            𝟙 (d.dual ⊗ A) ◁ (d.adjEv.unit ▷ (braid d.dual A ≫ XM ≫ d.coevDual)))) ⊗≫
        d.evDual ◁ (λ_ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ XM ≫ d.coevDual)).hom ⊗≫
        d.adjEv.counit ▷ (d.evDual ≫ braid d.dual A ≫ XM ≫ d.coevDual) ⊗≫
        (λ_ (d.evDual ≫ braid d.dual A ≫ XM ≫ d.coevDual)).hom := by
          rw [whisker_exchange]
    -- Step 4 (coherence): `mapId_{(A*,A)}⁻¹ ▷ Z` now meets `mapId_{(A*,A)} ▷ Z`; the unitor `l_b⁻¹` of `Z`
    -- passes the whiskering `U_S ◁ −` (naturality of `l`, coherence).
    _ = d.evDual ◁ braid d.dual A ◁ s ▷ d.coevDual ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ι'h ≫ (ρ_ (braid d.dual A)).hom ≫
          (λ_ (braid d.dual A)).inv) ▷ (XM ≫ d.coevDual) ⊗≫
        d.evDual ◁ ((ιi ≫ ιh) ▷ (braid d.dual A ≫ XM ≫ d.coevDual)) ⊗≫
        d.evDual ◁ (𝟙 (d.dual ⊗ A) ◁ (d.adjEv.unit ▷ (braid d.dual A ≫ XM ≫ d.coevDual)) ≫
          (λ_ ((d.ev ≫ d.evDual) ≫ braid d.dual A ≫ XM ≫ d.coevDual)).hom) ⊗≫
        d.adjEv.counit ▷ (d.evDual ≫ braid d.dual A ≫ XM ≫ d.coevDual) ⊗≫
        (λ_ (d.evDual ≫ braid d.dual A ≫ XM ≫ d.coevDual)).hom := by
          bicategory
    -- Step 4 (cancellation `mapId⁻¹ ; mapId = 𝟙`), step 5 (naturality of the left unitor absorbs the
    -- inserted unit `U_S`), step 6 (coherence collects `C_E`, `L_E` and the unitors to `(−) ▷ Z`, the
    -- bracket being the right zigzag of `E ⊣ E*`).
    _ = d.evDual ◁ braid d.dual A ◁ s ▷ d.coevDual ⊗≫
        d.evDual ◁ (braid d.dual A ◁ ι'h ≫ (ρ_ (braid d.dual A)).hom) ▷ (XM ≫ d.coevDual) ⊗≫
        ((ρ_ d.evDual).inv ≫ d.evDual ◁ d.adjEv.unit ≫ (α_ d.evDual d.ev d.evDual).inv ≫
          d.adjEv.counit ▷ d.evDual ≫ (λ_ d.evDual).hom) ▷ (braid d.dual A ≫ XM ≫ d.coevDual) := by
          rw [hcancel, id_whiskerRight, leftUnitor_naturality]
          bicategory
    -- Step 6 (the triangle identity (T2) of `E ⊣ E*` kills the zigzag), step 7 (coherence:
    -- `r_b ▷ (M ⊗ U) = a ; (b ◁ l_{M ⊗ U})`, re-bracketing to `V ◁ (Φ ▷ C*)`). Steps 8-9 were taken on
    -- the right side above, so this closes the goal.
    _ = d.evDual ◁ braid d.dual A ◁ (s ≫ ι'h ▷ XM ≫ (λ_ XM).hom) ▷ d.coevDual := by
          rw [d.adjEv.rightUnitor_inv_right_triangle, id_whiskerRight]
          bicategory

end PenumbraFunctorsB

end Cattrace
