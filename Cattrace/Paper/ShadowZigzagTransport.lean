import Cattrace.Paper.PairSwapStrandTransport
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells

/-!
# The zigzag transport of the triangle block equals the rearrangement `γ` (lower side)

DAG node `lem_shadow_zigzag_transport_eq_rearrangement` (G1's split of `lem_shadow_triangle_rotation`, the
unit axiom of the shadow of Proposition 6.11). Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems* (`literature/iterated_traces-src/iterated_traces.tex`): not stated; its `γ` is the
unlabeled arrow of Figure `fig:shadow_isomorphism` (PDF Figure 6.13, p. 21), whose regions "commute by the
naturality of the monoidal symmetry map and the unit maps" (line 1111). The node compares two explicit
composites of structural 2-cells between the same two shadows, needed because `lem_shadow_triangle_rotation`
is proved along the zigzag transport `γ°` while the shadow isomorphism `θ` is defined along `γ`.

## Setting

`B` a symmetric monoidal bicategory (`Cattrace.SymmetricMonoidalBicategory`), `d : ShadowDatum .lower A` a
lower one-sided dualizability datum `(A', C', E', △, △')` for `A` (`Cattrace.Paper.ShadowEitherSide`;
`A' = d.dual`, `C' = d.coev : I → A ⊗ A'`, `E' = d.ev : A' ⊗ A → I`), with triangle 1-cells
`T = d.T = L•_A ⊙ (C' ⊗ U_A) ⊙ a_{A,A',A} ⊙ (U_A ⊗ E') ⊙ R_A` and
`T' = d.TDual = R•_{A'} ⊙ (U_{A'} ⊗ C') ⊙ a•_{A',A,A'} ⊙ (E' ⊗ U_{A'}) ⊙ L_{A'}`, shadow functor
`Sh = d.shadowFunctor`, `Sh(M) = C' ⊙ (M ⊗ 1) ⊙ b ⊙ E'` (`b = braid A A'`, `1 = U_{A'}`), and `M : A → A`.
In Pstrągowski's letters the datum is the dual pair `p = d.toOneDualizableData.toDualPair : DualPair A' A`
(`L = A'`, `R = A`, `p.coev = C'`, `p.ev = E'`, all `rfl`), whose zigzag words and structural cells `ζ`
`Cattrace.Paper.CoherentDualPairZigzagEv` and `CoherentDualPairZigzagCoev` provide. Composition is
diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `a•`, `L•`, `R•` are `assocInv`, `lunitInv`, `runitInv`;
`X ⊗ f` is `𝟙 X ⊗ₘ f`; the isomorphisms are glued with `≪⊗≫`, which inserts only the associators of `B`.

The node's setting is that of `lem_shadow_triangle_rotation`, a datum whose `△'` is the coherent cusp. No
cusp occurs in either side of the equation (the node's step 8: "the cusps `△, △'` are not used; nothing
here depends on the dual pair being coherent"; `lem_pair_swap_eq_strand_transport`: "NO cusps are part
of the data"), so the statements below carry no coherence hypothesis: they hold for every lower datum, and
in particular for the coherent one of `lem_shadow_triangle_rotation`.

## The zigzag transport `γ°_M : Sh(M ⊙ T) ⇒ Sh(T ⊙ M)` (`ShadowDatum.zigzagTransport`)

The composite of the node's seven structural isomorphisms (each whiskered into place):

* (t1) `tensorRightComp M T A'⁻¹`: the tensorator `(M ⊙ T) ⊗ 1 ⇒ (M ⊗ 1) ⊙ (T ⊗ 1)` (the node's `φ⁻¹_{M,T}`,
  the inverse of `tensorRightMerge` of `Cattrace.Bicategory.Monoidal.TensorInterchange`);
* (t2) `braidNat T (𝟙 A')`: the pseudonaturality 2-cell `b_{(T,1)} : (T ⊗ 1) ⊙ b ⇒ b ⊙ (1 ⊗ T)` of the
  braiding, moving the triangle block through the crossing;
* (t3) `zigzagEvExchange`: the zigzag exchange at `E'`, `(1 ⊗ T) ⊙ E' ⇒ (T' ⊗ U_A) ⊙ E'`, i.e.
  `ζ_E^A ; (ζ_E^{A'})⁻¹` (`DualPair.zetaEvR`, `zetaEvL` of `CoherentDualPairZigzagEv`), through the meeting word
  `Z_E ⊙ l_I = p.zigzagEvWord`;
* (t4) `(braidNat (𝟙 A) T')⁻¹`: the pseudonaturality 2-cell `b_{(U_A,T')}⁻¹ : b ⊙ (T' ⊗ U_A) ⇒ (U_A ⊗ T') ⊙ b`;
* (t5) `(blockInterchange M T')⁻¹`: the interchanger `ξ_{M,T'} : (M ⊗ 1) ⊙ (U_A ⊗ T') ⇒ (U_A ⊗ T') ⊙ (M ⊗ 1)`
  moving `T'` on the strand `A'` past `M` on the strand `A` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`:
  the two tensorators through `M ⊗ T'` with the unitors `(ρ_ M ⊗ λ_ T')`, `(λ_ M ⊗ ρ_ T')⁻¹`, exactly the node's `ξ`);
* (t6) `zigzagCoevExchange`: the zigzag exchange at `C'`, `C' ⊙ (U_A ⊗ T') ⇒ C' ⊙ (T ⊗ 1)`, i.e.
  `ζ_C^{A'} ; (ζ_C^A)⁻¹` (`DualPair.zetaCoevL`, `zetaCoevR` of `CoherentDualPairZigzagCoev`), through
  `Z_C = p.zigzagCoevWord`;
* (t7) `tensorRightComp T M A'`: the tensorator `(T ⊗ 1) ⊙ (M ⊗ 1) ⇒ (T ⊙ M) ⊗ 1` (`φ_{T,M}`).

**Coherence isomorphisms the node suppresses.** The structural cells `ζ` of the landed zigzag modules are
typed on the five-factor words `U_L ⊗ T_R`, `T_L ⊗ U_R`, `U_R ⊗ T_L`, `T_R ⊗ U_L` *split by the tensorators*
(`DualPair.tensorLCuspRTarget`, `cuspLTensorRTarget`, `tensorRCuspLTarget`, `cuspRTensorLTarget`), while the
node writes `(1 ⊗ T) ⊙ E'`, `(T' ⊗ U) ⊙ E'`, `C' ⊙ (U ⊗ T')`, `C' ⊙ (T ⊗ 1)` with the block whole. So (t3) and
(t6) begin by splitting the block into its five whiskered factors and end by merging them again, by the
four inverse tensorators `tensorLeftComp`/`tensorRightComp` of `Cattrace.Bicategory.Monoidal.Basic`
(`MonoidalBicategory.tensorLeftSplit₅`, `tensorRightSplit₅` below, the same cells `DualPair.tensorLCuspR`
etc. use after the cusp). These are the cells of the node's "five-fold splitting (ii)" of step 2, taken
here inside (t3) and (t6) rather than in `Σ^±`; in the quasistrict model (`coord/HUMAN.md` option (B)) they
are the only non-identity cells besides the tensorators, the `b_{(f,g)}` and the two interchangers.

## The rearrangement route: `γ'_M`, `γ''_M` (`ShadowDatum.gammaPrime`, `gammaDoublePrime`)

`γ'_M := Sh(M ◁ r°_T⁻¹) ; γ_{M,U} ; Sh(l°_{T⊙M}) : Sh(M ⊙ T) ⇒ Sh(T ⊙ M)` and
`γ''_M := Sh(l°_{T⊙M}⁻¹) ; γ_{U,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ⇒ Sh(M ⊙ T)`, with `γ_{M,U} = gammaLower d d M (𝟙 A)`
and `γ_{U,M} = gammaLower d d (𝟙 A) M` the rearrangement isomorphism of `def_shadow_rearrangement_either_side`
at the degenerate second, resp. first, argument `U = 𝟙 A` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`).
They are the composites `lem_shadow_triangle_rotation` names (and `lem_shadow_rearrangement_unit_contraction`,
`_left`); no module defined them yet, so they are defined here.

## The claim (`zigzagTransport_eq_gammaPrime`, `zigzagTransport_inv_eq_gammaDoublePrime`)

`γ°_M = γ'_M` and `(γ°_M)⁻¹ = γ''_M` as 2-cells of `B(I, I)`: the necklace rearrangement (open both
pairs, swap them by the braiding, close the other pair) equals the transport of the triangle block around the
loop through the two crossings and the two zigzag exchanges. The node's nine-step plan is kept in the
docstring of `zigzagTransport_eq_gammaPrime`; the proof below is its REDUCTION (steps 1, 2 and 7) to the
coherence core, which `Cattrace.Paper.PairSwapStrandTransport` states as the two named theorems
`ShadowDatum.strandTransport_eq_necklaceRoute` (claim (a), `sorry`) and
`ShadowDatum.strandTransport_inv_eq_necklaceRouteInv` (claim (b), `sorry`) of the node
`lem_pair_swap_eq_strand_transport`; nothing else is assumed.

## The proof: reduction to the core

Write `(t1) = tensorSplitCell`, `(t7) = tensorMergeCell` for the two tensorator cells whiskered into the word.

* *Step 1 (`zigzagTransport_eq_strandTransport`).* The inner cells (t2)-(t6) of `γ°_M` are, cell for cell,
  the strand transport `τ°_M = strandTransport d M : X1 ≅ X6` of `PairSwapStrandTransport`: its
  `zigzagExchangeEv`, `zigzagExchangeCoev`, `tensorLeftFivefold`, `tensorRightFivefold` are definitionally
  `zigzagEvExchange`, `zigzagCoevExchange`, `tensorLeftSplit₅`, `tensorRightSplit₅` of this module
  (`zigzagEvExchange_eq`, `zigzagCoevExchange_eq`, both `rfl`), so
  `γ°_M = eqToIso ≪≫ ((t1) ≪⊗≫ τ°_M ≪⊗≫ (t7)) ≪≫ eqToIso⁻¹`, the two sides differing only by the
  associators `≪⊗≫` inserts (`bicategory`, `mathlib_bicategory_coherence`).
* *Step 2 (`sigmaPlus_eq`, `sigmaMinus_eq`).* `Sh(M ◁ r°_T⁻¹) ; κ(M,U) = eqToIso ; ((t1) ≪⊗≫ Σ⁺_M) ; κ°(M,U)`
  and `κ(U,M)⁻¹ ; Sh(l°_{T⊙M}) = κ°(U,M)⁻¹ ; ((Σ⁻_M)⁻¹ ≪⊗≫ (t7)) ; eqToIso⁻¹`, with `Σ^±_M = sigmaPlus d M`,
  `sigmaMinus d M` and `κ° = kappaCoreLower` (`kappaLower = eqToIso ≪⊗≫ k1 ≪⊗≫ κ°` by `rfl`,
  `kappaLower_eq_kappaCoreLower`; here in the forms `kappaLower_hom_eq`, `kappaLower_inv_eq`). Both reduce to
  the block `(M ⊙ T) ⊗ 1`, resp. `(T ⊙ M) ⊗ 1` (`k1_unit_right`, `k1_unit_left`): the naturality of the
  tensorator in its second argument (`tensorRightComp_inv_natural_right`, `lem_tensorator_cells_natural`)
  moves `(M ◁ r°_T⁻¹) ⊗ 1` through the first inverse tensorator of `k1`, after which the right unit axiom
  of the pseudofunctor `⊗` at the 1-cell `(T, U_{A'})` of `B × B` (`tensorRightComp_inv_unit_right`,
  `lem_tensorator_unit_cells`: `Pseudofunctor.map₂_right_unitor` with `ρ_ U = λ_ U`) turns
  `(r°_T⁻¹ ⊗ 1) ; φ⁻¹_{T,U}` into `r°⁻¹_{T⊗1} ; ((T ⊗ 1) ◁ ι⁻¹_{A,A'})`, the unit-box insertion of `Σ⁺_M`; the
  mirror uses the left unit axiom (`tensorRightComp_hom_unit`, the `hom` form of `tensorRightComp_inv_unit`),
  `whisker_exchange` and the naturality of `λ_`. The remaining structural cells agree by coherence
  (`bicategory`).
* *Step 7 (`gammaPrime_eq`, `gammaDoublePrime_eq`).* Hence `γ'_M = eqToIso ≪≫ ((t1) ≪⊗≫ τ'_M ≪⊗≫ (t7)) ≪≫ eqToIso⁻¹`
  with `τ'_M = necklaceRoute d M = Σ⁺ ; κ° ; σ ; κ°⁻¹ ; (Σ⁻)⁻¹`, and
  `γ''_M = (eqToIso ≪≫ ((t1) ≪⊗≫ (τ''_M)⁻¹ ≪⊗≫ (t7)) ≪≫ eqToIso⁻¹)⁻¹` with `τ''_M = necklaceRouteInv d M`, by
  rewriting alone.
* *Conclusion.* Claim (a) `τ°_M = τ'_M` gives `γ°_M = γ'_M`; claim (b) `(τ°_M)⁻¹ = τ''_M` gives
  `(γ°_M)⁻¹ = γ''_M`. `#print axioms` on both theorems shows `sorryAx` through (a), resp. (b), only.

### Which hexagon opens which crossing (the node's steps 3-4, corrected)

A pseudonaturality cell of `b` at a 1-cell with a *tensor in its first argument*, `b_{(f ⊗ U_W, U_Y)}` or
`b_{(U_W ⊗ f, U_Y)}` (forms (a), (b) of `lem_braiding_naturality_tensor_factor`), is opened into single-strand
crossings by the hexagon modification `S` (the modification axiom of the variation `Ŝ` of `S` at that 1-cell
of `B³`, `lem_variation_of_modification`); one with a *tensor in its second argument*, `b_{(U_Y, f ⊗ U_W)}` or
`b_{(U_Y, U_W ⊗ f)}` (forms (c), (d)), by `R`, with naturality cells of `a•` (not of `a`) as the two outer cells.
So in (t2) both atom crossings `b_{(C' ⊗ U_A, 1)}` (form (a)) and `b_{(U_A ⊗ E', 1)}` (form (b)) are opened by
`S`; in (t4) the crossings of the atoms `1 ⊗ C'`, `E' ⊗ 1` of `T'` in `b_{(U_A, T')}⁻¹` are of forms (c), (d) and
are opened by `R`; in the swap `σ`, `b_{(U_{A⊗A'}, C')}` ((s1), form (c)/(d)) and `b_{(E', U_{A'⊗A})}` ((s4)) are
opened by `R`, and `b_{(M ⊗ 1, U ⊗ 1)}` ((s2), form (a)) by `S`.

## Upper side

The node covers the upper side by its mirror dictionary and the transport along `b_{(U,M)}` of
`def_shadow_functor_either_side`; `gammaLower` exists for the lower side only (the upper side waits for the
mirrored cyclic shift, see `ShadowRearrangement`), so this module states the lower side only.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- Splitting a five-factor 1-cell whiskered on the left by the 0-cell `X` into its five whiskered factors:
`U_X ⊗ (s₁ ⊙ s₂ ⊙ s₃ ⊙ s₄ ⊙ s₅) ≅ (U_X ⊗ s₁) ⊙ (U_X ⊗ s₂) ⊙ (U_X ⊗ s₃) ⊙ (U_X ⊗ s₄) ⊙ (U_X ⊗ s₅)`, four inverse
tensorators `tensorLeftComp` (the cells `DualPair.tensorLCuspR`, `tensorRCuspL` of
`Cattrace.Bicategory.Monoidal.CoherentDualPair` apply after the cusp; here without it). The node
`lem_shadow_zigzag_transport_eq_rearrangement` suppresses these cells in (t3), (t6). -/
def tensorLeftSplit₅ (X : B) {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃)
    (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) :
    𝟙 X ⊗ₘ (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ≅
      (𝟙 X ⊗ₘ s₁) ≫ (𝟙 X ⊗ₘ s₂) ≫ (𝟙 X ⊗ₘ s₃) ≫ (𝟙 X ⊗ₘ s₄) ≫ (𝟙 X ⊗ₘ s₅) :=
  (tensorLeftComp X s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅)).symm ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ s₁) ((tensorLeftComp X s₂ (s₃ ≫ s₄ ≫ s₅)).symm ≪≫
      whiskerLeftIso (𝟙 X ⊗ₘ s₂) ((tensorLeftComp X s₃ (s₄ ≫ s₅)).symm ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ s₃) (tensorLeftComp X s₄ s₅).symm))

/-- Splitting a five-factor 1-cell whiskered on the right by the 0-cell `W`:
`(s₁ ⊙ s₂ ⊙ s₃ ⊙ s₄ ⊙ s₅) ⊗ U_W ≅ (s₁ ⊗ U_W) ⊙ (s₂ ⊗ U_W) ⊙ (s₃ ⊗ U_W) ⊙ (s₄ ⊗ U_W) ⊙ (s₅ ⊗ U_W)`, four inverse
tensorators `tensorRightComp` (the cells of `DualPair.cuspRTensorL`, `cuspLTensorR` after the cusp). -/
def tensorRightSplit₅ {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : B} (s₁ : Y₀ ⟶ Y₁) (s₂ : Y₁ ⟶ Y₂) (s₃ : Y₂ ⟶ Y₃)
    (s₄ : Y₃ ⟶ Y₄) (s₅ : Y₄ ⟶ Y₅) (W : B) :
    (s₁ ≫ s₂ ≫ s₃ ≫ s₄ ≫ s₅) ⊗ₘ 𝟙 W ≅
      (s₁ ⊗ₘ 𝟙 W) ≫ (s₂ ⊗ₘ 𝟙 W) ≫ (s₃ ⊗ₘ 𝟙 W) ≫ (s₄ ⊗ₘ 𝟙 W) ≫ (s₅ ⊗ₘ 𝟙 W) :=
  (tensorRightComp s₁ (s₂ ≫ s₃ ≫ s₄ ≫ s₅) W).symm ≪≫
    whiskerLeftIso (s₁ ⊗ₘ 𝟙 W) ((tensorRightComp s₂ (s₃ ≫ s₄ ≫ s₅) W).symm ≪≫
      whiskerLeftIso (s₂ ⊗ₘ 𝟙 W) ((tensorRightComp s₃ (s₄ ≫ s₅) W).symm ≪≫
        whiskerLeftIso (s₃ ⊗ₘ 𝟙 W) (tensorRightComp s₄ s₅ W).symm))

/-- The left unit axiom of `⊗` at the 1-cell `(y, U_W)` of `B × B`, read through the tensorator
`tensorRightComp (𝟙 Y) y W` in `hom` form: `φ_{U,y} ; (l°_y ⊗ 1) = (ι_{Y,W} ▷ (y ⊗ 1)) ; l°_{y⊗1}`. It is
`tensorRightComp_inv_unit` of `Cattrace.Bicategory.Monoidal.TensoratorUnitCells` (`lem_tensorator_unit_cells`)
with both sides inverted (`Iso.inv_eq_inv`). -/
theorem tensorRightComp_hom_unit {Y Z : B} (y : Y ⟶ Z) (W : B) :
    (tensorRightComp (𝟙 Y) y W).hom ≫ (tensorFun B).map₂ ((λ_ y).hom ×ₘ 𝟙 (𝟙 W)) =
      ((tensorFun B).mapId (Y, W)).hom ▷ (y ⊗ₘ 𝟙 W) ≫ (λ_ (y ⊗ₘ 𝟙 W)).hom := by
  have h2 := (Iso.inv_eq_inv
      (tensorRightComp (𝟙 Y) y W ≪≫ (tensorFun B).map₂Iso (Iso.prod (λ_ y) (Iso.refl (𝟙 W))))
      (whiskerRightIso ((tensorFun B).mapId (Y, W)) (y ⊗ₘ 𝟙 W) ≪≫ λ_ (y ⊗ₘ 𝟙 W))).mp
    (by simpa using tensorRightComp_inv_unit y W)
  simpa using h2

end MonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Kappa

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- The `hom` of the opening `κ` is the cell `k1`, whiskered into the word, followed by the core `κ°`
(`kappaLower_eq_kappaCoreLower` with the leading `eqToIso` an identity; the coherence cells agree by
`bicategory`). -/
theorem kappaLower_hom_eq :
    (kappaLower dR dS M N).hom =
      dR.coev ◁ ((k1 dR dS M N).hom ▷ (braid R dR.dual ≫ dR.ev)) ⊗≫
        (kappaCoreLower dR dS M N).hom := by
  rw [kappaLower_eq_kappaCoreLower]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  erw [show eqToHom (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))) = 𝟙 _ from rfl, Category.id_comp]
  bicategory

/-- The `inv` of the opening `κ`: the inverse of the core `κ°` followed by `k1⁻¹` whiskered into the word. -/
theorem kappaLower_inv_eq :
    (kappaLower dR dS M N).inv =
      (kappaCoreLower dR dS M N).inv ⊗≫
        dR.coev ◁ ((k1 dR dS M N).inv ▷ (braid R dR.dual ≫ dR.ev)) := by
  rw [kappaLower_eq_kappaCoreLower]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_inv, eqToIso.inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  erw [show eqToHom (shadowFunctor_lower_obj dR (M ≫ (dS.T ≫ N))).symm = 𝟙 _ from rfl,
    Category.comp_id]
  bicategory

end Kappa

section Main

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- (t3) The zigzag exchange at `E'`: `(1 ⊗ T) ⊙ E' ⇒ (T' ⊗ U_A) ⊙ E'`, the node's `ζ_E^A ; (ζ_E^{A'})⁻¹`
(`lem_coherent_dual_pair_zigzag_ev`): the block `1 ⊗ T` split into its five whiskered factors
(`tensorLeftSplit₅`, the cells the node suppresses), the structural isomorphism `ζ_E^A = DualPair.zetaEvR`
to the meeting word `Z_E ⊙ l_I = p.zigzagEvWord` (the inner `E'` and the outer `E'` interchanged, through
`e ⊗ e`), the inverse of `ζ_E^{A'} = DualPair.zetaEvL` back from it, and the five factors of `T' ⊗ U_A` merged
again (`tensorRightSplit₅⁻¹`). No cusp occurs. -/
def zigzagEvExchange : (𝟙 d.dual ⊗ₘ d.T) ≫ d.ev ≅ (d.TDual ⊗ₘ 𝟙 A) ≫ d.ev :=
  whiskerRightIso
      (tensorLeftSplit₅ d.dual (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev) (runit A))
      d.ev ≪≫
    d.toOneDualizableData.toDualPair.zetaEvR ≪≫
    d.toOneDualizableData.toDualPair.zetaEvL.symm ≪≫
    whiskerRightIso
      (tensorRightSplit₅ (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev) (assocInv d.dual A d.dual)
        (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual) A).symm
      d.ev

/-- (t6) The zigzag exchange at `C'`: `C' ⊙ (U_A ⊗ T') ⇒ C' ⊙ (T ⊗ 1)`, the node's `ζ_C^{A'} ; (ζ_C^A)⁻¹`
(`lem_coherent_dual_pair_zigzag_coev`): the block `U_A ⊗ T'` split into its five whiskered factors
(`tensorLeftSplit₅`), `ζ_C^{A'} = DualPair.zetaCoevL` to the meeting word `Z_C = p.zigzagCoevWord` (the two
coevaluations interchanged, through `c ⊗ c`), the inverse of `ζ_C^A = DualPair.zetaCoevR`, and the five
factors of `T ⊗ 1` merged again (`tensorRightSplit₅⁻¹`). No cusp occurs. -/
def zigzagCoevExchange : d.coev ≫ (𝟙 A ⊗ₘ d.TDual) ≅ d.coev ≫ (d.T ⊗ₘ 𝟙 d.dual) :=
  whiskerLeftIso d.coev
      (tensorLeftSplit₅ A (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev) (assocInv d.dual A d.dual)
        (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)) ≪≫
    d.toOneDualizableData.toDualPair.zetaCoevL ≪≫
    d.toOneDualizableData.toDualPair.zetaCoevR.symm ≪≫
    whiskerLeftIso d.coev
      (tensorRightSplit₅ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev) (runit A)
        d.dual).symm

/-- The **zigzag transport** `γ°_M : Sh(M ⊙ T) ≅ Sh(T ⊙ M)` (DAG node
`lem_shadow_zigzag_transport_eq_rearrangement`, the DEFINITION in its statement; the construction of
`lem_shadow_triangle_rotation`): the triangle block `T ⊗ 1` is carried around the loop, through the crossing
`b` (t2), exchanged at `E'` for the triangle `T'` of `A'` (t3), back through the crossing (t4), past `M` (t5),
exchanged at `C'` for the triangle `T` of `A` again (t6), with the tensorators splitting and merging the strand
`A` at both ends (t1), (t7). The seven cells, in order (module docstring): (t1) `(tensorRightComp M T A')⁻¹`,
(t2) `braidNat T (𝟙 A')`, (t3) `zigzagEvExchange`, (t4) `(braidNat (𝟙 A) T')⁻¹`, (t5) `(blockInterchange M T')⁻¹`,
(t6) `zigzagCoevExchange`, (t7) `tensorRightComp T M A'`, each whiskered by the other factors of the word and
glued by `≪⊗≫` (the associators of `B`). Every cell is a structural isomorphism of `B` (tensorators,
pseudonaturality 2-cells of `b`, the cells `ζ` of Pstrągowski's Swallowtail figures); no cusp occurs, so the
transport is defined for every lower datum. -/
def zigzagTransport : (shadowFunctor d).obj (M ≫ d.T) ≅ (shadowFunctor d).obj (d.T ≫ M) :=
  eqToIso (shadowFunctor_lower_obj d (M ≫ d.T)) ≪≫
    (-- (t1)
    whiskerLeftIso d.coev
      (whiskerRightIso (tensorRightComp M d.T d.dual).symm (braid A d.dual ≫ d.ev)) ≪⊗≫
    -- (t2)
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso (braidNat d.T (𝟙 d.dual)) d.ev)) ≪⊗≫
    -- (t3)
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (whiskerLeftIso (braid A d.dual) (zigzagEvExchange d))) ≪⊗≫
    -- (t4)
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso (braidNat (𝟙 A) d.TDual).symm d.ev)) ≪⊗≫
    -- (t5)
    whiskerLeftIso d.coev
      (whiskerRightIso (blockInterchange M d.TDual).symm (braid A d.dual ≫ d.ev)) ≪⊗≫
    -- (t6)
    whiskerRightIso (zigzagCoevExchange d) ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≪⊗≫
    -- (t7)
    whiskerLeftIso d.coev
      (whiskerRightIso (tensorRightComp d.T M d.dual) (braid A d.dual ≫ d.ev))) ≪≫
    (eqToIso (shadowFunctor_lower_obj d (d.T ≫ M))).symm


/-- `γ'_M := Sh(M ◁ r°_T⁻¹) ; γ_{M,U} ; Sh(l°_{T⊙M}) : Sh(M ⊙ T) ≅ Sh(T ⊙ M)` (the node's setting, from
`lem_shadow_triangle_rotation` and `lem_shadow_rearrangement_unit_contraction`): the rearrangement
isomorphism `γ_{M,U} = gammaLower d d M (𝟙 A) : Sh(M ⊙ (T ⊙ U)) ≅ Sh(U ⊙ (T ⊙ M))` of
`def_shadow_rearrangement_either_side` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) at the degenerate
second argument `U = 𝟙 A`, conjugated by the unitors of `B(A, A)` carried by the shadow functor: the unit box
`U` is inserted after `T` by `r°_T⁻¹` and removed before `T ⊙ M` by `l°_{T⊙M}`. -/
def gammaPrime : (shadowFunctor d).obj (M ≫ d.T) ≅ (shadowFunctor d).obj (d.T ≫ M) :=
  (shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T).symm) ≪≫ gammaLower d d M (𝟙 A) ≪≫
    (shadowFunctor d).mapIso (λ_ (d.T ≫ M))

/-- `γ''_M := Sh(l°_{T⊙M}⁻¹) ; γ_{U,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ≅ Sh(M ⊙ T)` (the node's setting, from
`lem_shadow_triangle_rotation` and `lem_shadow_rearrangement_unit_contraction_left`): the rearrangement
isomorphism `γ_{U,M} = gammaLower d d (𝟙 A) M : Sh(U ⊙ (T ⊙ M)) ≅ Sh(M ⊙ (T ⊙ U))` at the degenerate first
argument `U = 𝟙 A`, conjugated by the unitors: the unit box is inserted before `T ⊙ M` by `l°_{T⊙M}⁻¹` and
removed after `T` by `r°_T`. -/
def gammaDoublePrime : (shadowFunctor d).obj (d.T ≫ M) ≅ (shadowFunctor d).obj (M ≫ d.T) :=
  (shadowFunctor d).mapIso (λ_ (d.T ≫ M)).symm ≪≫ gammaLower d d (𝟙 A) M ≪≫
    (shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T))

/-- (t3) of this module is (t3) of `Cattrace.Paper.PairSwapStrandTransport`, by definition (the bodies are
identical). -/
theorem zigzagEvExchange_eq : zigzagEvExchange d = zigzagExchangeEv d := rfl

/-- (t6) of this module is (t6) of `Cattrace.Paper.PairSwapStrandTransport`, by definition. -/
theorem zigzagCoevExchange_eq : zigzagCoevExchange d = zigzagExchangeCoev d := rfl

/-- (t1) whiskered into the word: `C' ◁ (φ⁻¹_{M,T} ▷ (b ⊙ E'))`, the first cell of `zigzagTransport`. -/
abbrev tensorSplitCell :
    d.coev ≫ (((M ≫ d.T) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ≅
      d.coev ≫ (((M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ≫ (braid A d.dual ≫ d.ev)) :=
  whiskerLeftIso d.coev
    (whiskerRightIso (tensorRightComp M d.T d.dual).symm (braid A d.dual ≫ d.ev))

/-- (t7) whiskered into the word: `C' ◁ (φ_{T,M} ▷ (b ⊙ E'))`, the last cell of `zigzagTransport`. -/
abbrev tensorMergeCell :
    d.coev ≫ (((d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual)) ≫ (braid A d.dual ≫ d.ev)) ≅
      d.coev ≫ (((d.T ≫ M) ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) :=
  whiskerLeftIso d.coev
    (whiskerRightIso (tensorRightComp d.T M d.dual) (braid A d.dual ≫ d.ev))

/-- The five-fold splitting `T ⊗ 1 ≅ (L•_A ⊗ 1) ⊙ ((C' ⊗ U) ⊗ 1) ⊙ (a ⊗ 1) ⊙ ((U ⊗ E') ⊗ 1) ⊙ (R_A ⊗ 1)` of the
triangle block (the cell inside `k1 d d M (𝟙 A)`, `sigmaPlus d M` and `sigmaMinus d M`). -/
abbrev triangleSplit :=
  tensorRightFivefold (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev) (runit A) d.dual

/-- Step 2 of the node on the block `(M ⊙ T) ⊗ 1`: `((M ◁ r°_T⁻¹) ⊗ 1) ; k1[M,U]` is the splitting
tensorator `φ⁻¹_{M,T}` of (t1) followed by the block of `Σ⁺_M` (unit box `r°⁻¹_{T⊗1} ; (T ⊗ 1) ◁ ι⁻¹_{A,A'}`,
then the five-fold splitting), up to the associators of `B`. By the naturality of the tensorator in its
second argument (`tensorRightComp_inv_natural_right`) and the right unit axiom of `⊗` at `(T, U)`
(`tensorRightComp_inv_unit_right`). -/
theorem k1_unit_right :
    (tensorFun B).map₂ ((M ◁ (ρ_ d.T).inv) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (k1 d d M (𝟙 A)).hom =
      (tensorRightComp M d.T d.dual).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ ((ρ_ (d.T ⊗ₘ 𝟙 d.dual)).inv ≫
          (d.T ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).mapId (A, d.dual)).inv ≫
          (triangleSplit d).hom ▷ (𝟙 A ⊗ₘ 𝟙 d.dual)) ⊗≫ 𝟙 _ := by
  simp only [k1, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id]
  have hu := tensorRightComp_inv_unit_right d.T d.dual
  rw [tensorRightComp_inv_natural_right_assoc, ← whiskerLeft_comp_assoc, reassoc_of% hu]
  simp only [triangleSplit, tensorRightFivefold, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]

/-- Step 2 of the node, mirror, on the block `(T ⊙ M) ⊗ 1`: `k1[U,M]⁻¹ ; (l°_{T⊙M} ⊗ 1)` is the block of
`(Σ⁻_M)⁻¹` (the five factors merged, the unit box removed by `ι_{A,A'} ▷ _ ; l°`) followed by the merging
tensorator `φ_{T,M}` of (t7), up to the associators of `B`. By the left unit axiom of `⊗` at `(U, T ⊙ M)`
(`tensorRightComp_hom_unit`), `whisker_exchange` and the naturality of `λ_`. -/
theorem k1_unit_left :
    (k1 d d (𝟙 A) M).inv ≫ (tensorFun B).map₂ ((λ_ (d.T ≫ M)).hom ×ₘ 𝟙 (𝟙 d.dual)) =
      𝟙 _ ⊗≫ ((𝟙 A ⊗ₘ 𝟙 d.dual) ◁ ((triangleSplit d).inv ▷ (M ⊗ₘ 𝟙 d.dual)) ≫
        ((tensorFun B).mapId (A, d.dual)).hom ▷ ((d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual)) ≫
        (λ_ ((d.T ⊗ₘ 𝟙 d.dual) ≫ (M ⊗ₘ 𝟙 d.dual))).hom ≫ (tensorRightComp d.T M d.dual).hom) := by
  simp only [k1, bicategoricalIsoComp, bicategoricalComp, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, Category.id_comp]
  rw [tensorRightComp_hom_unit, whiskerLeft_comp, Category.assoc]
  erw [whisker_exchange_assoc]
  rw [leftUnitor_naturality]
  simp only [triangleSplit, tensorRightFivefold, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  bicategory

/-- **Step 1: the zigzag transport is the strand transport between (t1) and (t7).** The cells (t2)-(t6) of
`zigzagTransport` are those of `strandTransport d M` (`Cattrace.Paper.PairSwapStrandTransport`), cell for
cell and definitionally (`zigzagEvExchange_eq`, `zigzagCoevExchange_eq`); the two sides differ only by the
associators that `≪⊗≫` inserts (`bicategory`). -/
theorem zigzagTransport_eq_strandTransport :
    zigzagTransport d M =
      eqToIso (shadowFunctor_lower_obj d (M ≫ d.T)) ≪≫
        (tensorSplitCell d M ≪⊗≫ strandTransport d M ≪⊗≫ tensorMergeCell d M) ≪≫
        (eqToIso (shadowFunctor_lower_obj d (d.T ≫ M))).symm := by
  ext
  simp only [zigzagTransport, strandTransport, zigzagEvExchange_eq, zigzagCoevExchange_eq,
    bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- Step 2 of the node, on the word, in explicit whiskered form (the functor form `sigmaPlus_eq` follows
by `exact`, since `Sh(α)` is the whiskering by definition). -/
theorem sigmaPlus_eq_aux :
    d.coev ◁ ((tensorFun B).map₂ ((M ◁ (ρ_ d.T).inv) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) ≫
        (d.coev ◁ ((k1 d d M (𝟙 A)).hom ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          (kappaCoreLower d d M (𝟙 A)).hom) =
      (tensorSplitCell d M ≪⊗≫ sigmaPlus d M).hom ≫ (kappaCoreLower d d M (𝟙 A)).hom := by
  simp only [bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, k1_unit_right]
  simp only [sigmaPlus, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc, Category.comp_id]
  bicategory

/-- **Step 2: removing the unit box.** `Sh(M ◁ r°_T⁻¹) ; κ(M,U) = eqToIso ; ((t1) ≪⊗≫ Σ⁺_M) ; κ°(M,U)`: the
unitor carried by the shadow functor and the splitting cell `k1` of `κ` are (t1) followed by the unit-box
insertion and five-fold splitting `Σ⁺_M = sigmaPlus d M`, before the core `κ° = kappaCoreLower`. -/
theorem sigmaPlus_eq :
    (shadowFunctor d).mapIso (whiskerLeftIso M (ρ_ d.T).symm) ≪≫ kappaLower d d M (𝟙 A) =
      eqToIso (shadowFunctor_lower_obj d (M ≫ d.T)) ≪≫
        (tensorSplitCell d M ≪⊗≫ sigmaPlus d M) ≪≫ kappaCoreLower d d M (𝟙 A) := by
  ext
  simp only [Iso.trans_hom, kappaLower_hom_eq]
  erw [show (eqToIso (shadowFunctor_lower_obj d (M ≫ d.T))).hom = 𝟙 _ from rfl, Category.id_comp]
  exact sigmaPlus_eq_aux d M

/-- The mirror of `sigmaPlus_eq_aux`, in explicit whiskered form. -/
theorem sigmaMinus_eq_aux :
    ((kappaCoreLower d d (𝟙 A) M).inv ⊗≫
        d.coev ◁ ((k1 d d (𝟙 A) M).inv ▷ (braid A d.dual ≫ d.ev))) ≫
        d.coev ◁ ((tensorFun B).map₂ ((λ_ (d.T ≫ M)).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷
          (braid A d.dual ≫ d.ev)) =
      (kappaCoreLower d d (𝟙 A) M).inv ≫ ((sigmaMinus d M).symm ≪⊗≫ tensorMergeCell d M).hom := by
  simp only [bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whiskerLeft_comp, ← comp_whiskerRight, k1_unit_left]
  simp only [sigmaMinus, bicategoricalIsoComp, bicategoricalComp, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Iso.symm_inv, Iso.refl_inv, Category.assoc, Category.id_comp]
  bicategory

/-- **Step 2, mirror: removing the unit box at the other end.**
`κ(U,M)⁻¹ ; Sh(l°_{T⊙M}) = κ°(U,M)⁻¹ ; ((Σ⁻_M)⁻¹ ≪⊗≫ (t7)) ; eqToIso⁻¹`, with `Σ⁻_M = sigmaMinus d M`. -/
theorem sigmaMinus_eq :
    (kappaLower d d (𝟙 A) M).symm ≪≫ (shadowFunctor d).mapIso (λ_ (d.T ≫ M)) =
      (kappaCoreLower d d (𝟙 A) M).symm ≪≫ ((sigmaMinus d M).symm ≪⊗≫ tensorMergeCell d M) ≪≫
        (eqToIso (shadowFunctor_lower_obj d (d.T ≫ M))).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, kappaLower_inv_eq]
  erw [show (eqToIso (shadowFunctor_lower_obj d (d.T ≫ M))).inv = 𝟙 _ from rfl, Category.comp_id]
  exact sigmaMinus_eq_aux d M

/-- **Step 7 for `γ'`:** `γ'_M = eqToIso ≪≫ ((t1) ≪⊗≫ τ'_M ≪⊗≫ (t7)) ≪≫ eqToIso⁻¹` with the necklace route
`τ'_M = necklaceRoute d M = Σ⁺ ; κ° ; σ ; κ°⁻¹ ; (Σ⁻)⁻¹`, from `gammaLower_eq`, `sigmaPlus_eq` and
`sigmaMinus_eq` by rewriting. -/
theorem gammaPrime_eq :
    gammaPrime d M =
      eqToIso (shadowFunctor_lower_obj d (M ≫ d.T)) ≪≫
        (tensorSplitCell d M ≪⊗≫ necklaceRoute d M ≪⊗≫ tensorMergeCell d M) ≪≫
        (eqToIso (shadowFunctor_lower_obj d (d.T ≫ M))).symm := by
  have hP := congrArg Iso.hom (sigmaPlus_eq d M)
  have hM := congrArg Iso.hom (sigmaMinus_eq d M)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp, Category.assoc] at hP hM
  ext
  simp only [gammaPrime, gammaLower_eq, necklaceRoute, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Category.assoc]
  rw [reassoc_of% hP, hM]

/-- **Step 7 for `γ''`:** `γ''_M = (eqToIso ≪≫ ((t1) ≪⊗≫ (τ''_M)⁻¹ ≪⊗≫ (t7)) ≪≫ eqToIso⁻¹)⁻¹` with
`τ''_M = necklaceRouteInv d M = Σ⁻ ; κ°(U,M) ; σ(U,M) ; κ°(M,U)⁻¹ ; (Σ⁺)⁻¹`, from `gammaLower_eq` and the
inverses of `sigmaPlus_eq`, `sigmaMinus_eq` by rewriting. -/
theorem gammaDoublePrime_eq :
    gammaDoublePrime d M =
      (eqToIso (shadowFunctor_lower_obj d (M ≫ d.T)) ≪≫
        (tensorSplitCell d M ≪⊗≫ (necklaceRouteInv d M).symm ≪⊗≫ tensorMergeCell d M) ≪≫
        (eqToIso (shadowFunctor_lower_obj d (d.T ≫ M))).symm).symm := by
  have hP := congrArg Iso.inv (sigmaPlus_eq d M)
  have hM := congrArg Iso.inv (sigmaMinus_eq d M)
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    bicategoricalIsoComp, Category.assoc] at hP hM
  ext
  simp only [gammaDoublePrime, gammaLower_eq, necklaceRouteInv, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, bicategoricalIsoComp, Category.assoc]
  rw [reassoc_of% hM, hP]

/-- **The zigzag transport equals the rearrangement**, `γ°_M = γ'_M` as 2-cells `Sh(M ⊙ T) ⇒ Sh(T ⊙ M)` of
`B(I, I)` (DAG node `lem_shadow_zigzag_transport_eq_rearrangement`, first claim; the paper's "naturality of
the monoidal symmetry map and the unit maps", line 1111, for the unlabeled `γ` of Figure 6.13 at the
degenerate argument `U`): the necklace rearrangement of `def_shadow_rearrangement_either_side` (open both
pairs, swap them by `b`, close the other pair) equals the transport of the triangle block around the loop
through the two crossings and the two zigzag exchanges. Stated without a coherence hypothesis: no cusp
occurs in either side (the node's step 8).

**Proof** (module docstring, "The proof: reduction to the core"): `zigzagTransport_eq_strandTransport`
(step 1), `gammaPrime_eq` (steps 2 and 7) and claim (a) of `lem_pair_swap_eq_strand_transport`
(`strandTransport_eq_necklaceRoute`, `sorry`, the coherence core). The node's nine-step plan, of which
steps 3-6 are the content of that core, follows.

1. *The two chains.* `γ°_M = (t1) ; (t2) ; (t3) ; (t4) ; (t5) ; (t6) ; (t7)` through the words
   `X0 = Sh(M ⊙ T)`, `X1 = C' ⊙ (M ⊗ 1) ⊙ (T ⊗ 1) ⊙ b ⊙ E'`, `X2 = C' ⊙ (M ⊗ 1) ⊙ b ⊙ (1 ⊗ T) ⊙ E'`,
   `X3 = C' ⊙ (M ⊗ 1) ⊙ b ⊙ (T' ⊗ U) ⊙ E'`, `X4 = C' ⊙ (M ⊗ 1) ⊙ (U ⊗ T') ⊙ b ⊙ E'`,
   `X5 = C' ⊙ (U ⊗ T') ⊙ (M ⊗ 1) ⊙ b ⊙ E'`, `X6 = C' ⊙ (T ⊗ 1) ⊙ (M ⊗ 1) ⊙ b ⊙ E'`, `X7 = Sh(T ⊙ M)`
   (`zigzagTransport`, with the splitting cells `tensorLeftSplit₅`, `tensorRightSplit₅` inside (t3), (t6));
   `γ'_M = Sh(M ◁ r°_T⁻¹) ; κ(M,U) ; σ(M,U) ; κ(U,M)⁻¹ ; Sh(l°_{T⊙M})` (`gammaPrime`, `gammaLower_eq`) through the
   words `Y0, …, Y14` of `kappaLower`, `sigmaLower` (the necklace `Φ_{A,A}(M, U)` with the unit box `U ⊗ 1` on the
   first pair, `necklaceLower`). Every word of both chains is the same closed circuit (two pairs `(C', E')`,
   one box `M`) drawn differently; the strands: the outer `C'` creates `A1 a1`, the inner `C'` creates `A2 a2`,
   `M` acts on `A1`, the inner `E'` consumes `(a2, A1)`, `b` crosses the two survivors, the outer `E'` consumes
   them. The cusps `△`, `△'` occur nowhere.
2. *Removing the unit box.* `Sh(M ◁ r°_T⁻¹) ; k1 = (t1) ; Σ⁺_M` with `Σ⁺_M : X1 ⇒ Y1` the insertion of the
   unit box `(T ⊗ 1) ⇒ (T ⊗ 1) ⊙ U_{A⊗A'} ⇒ (T ⊗ 1) ⊙ (U ⊗ 1)` (`ρ_⁻¹`, `(tensorFun B).mapId⁻¹`) followed by the
   five-fold splitting of `T ⊗ 1` (`tensorRightSplit₅`): by the naturality of the tensorator in its first
   argument (`Pseudofunctor.mapComp_naturality_left`, `lem_tensorator_natural`) and the right unit axiom of `⊗`
   at the 1-cell `(T, 1)` of `B × B` (`Pseudofunctor.map₂_right_unitor`, whose right unitor of `B × B` is
   `(ρ_ T, ρ_ 1)` and `ρ_ 1 = λ_ 1`, `unitors_equal`). Its mirror at the end (`map₂_left_unitor`):
   `k1⁻¹ ; Sh(l°_{T⊙M}) = (Σ⁻_M)⁻¹ ; (t7)`. Hence `γ'_M = (t1) ; Σ⁺_M ; κ° ; σ ; κ°⁻¹ ; (Σ⁻_M)⁻¹ ; (t7)` with
   `κ° = k2 ; … ; k20`, and the claim is equivalent to
   (★) `(t2) ; (t3) ; (t4) ; (t5) ; (t6) = Σ⁺_M ; κ°(M,U) ; σ(M,U) ; κ°(U,M)⁻¹ ; (Σ⁻_M)⁻¹ : X1 ⇒ X6`.
3. *Decomposing the block crossings (t2), (t4) into atom crossings.* By the compositor axiom of the
   pseudonatural transformation `b` (`StrongTrans.naturality_comp`, four times along the five factors of `T`)
   and its unit axiom (`naturality_id`) `braidNat T (𝟙 A')` is the composite of the five-fold splitting, the
   crossings `b_{(L•_A,1)} ; b_{(C' ⊗ U,1)} ; b_{(a,1)} ; b_{(U ⊗ E',1)} ; b_{(R_A,1)}` and the merging of `1 ⊗ T`; the
   crossings of the structural factors `L•, a, R` are pseudonaturality cells at structural 1-cells (identities
   in the quasistrict model). The two atom crossings `b_{(C' ⊗ U_A, 1)}` and `b_{(U_A ⊗ E', 1)}` have a tensor in
   the FIRST argument of `b` (forms (a), (b) of `lem_braiding_naturality_tensor_factor`) and are opened by the
   hexagon modification `S` (the modification axiom of its variation `Ŝ` at the 1-cells `(C', U_A, U_{A'})`,
   `(U_A, E', U_{A'})` of `B³`, `lem_variation_of_modification`, with the pseudonaturality of `a` and the
   tensorator) into the single-strand crossings `b_{(C',1)}` (the inner `C'` over `a1`) and `b_{(E',1)}` (the inner
   `E'` over `a1`), conjugated by the hexagon components `S_{I,A,A'}`, `S_{A⊗A',A,A'}` and `a`-cells; the unit
   crossings `b_{I,A'}`, `b_{A⊗I,A'}` are identified with the unitors through `u` (`lem_braiding_unit`) and `R`, `L`.
   Likewise in (t4) the atoms `1 ⊗ C'`, `E' ⊗ 1` of `T'` cross the strand `A1` inside `b_{(U_A, T')}⁻¹`, a tensor in
   the SECOND argument (forms (c), (d)), opened by the hexagon `R`, with naturality cells of `a•` as the outer
   cells, into `b_{(U,C')}`-, `b_{(U,E')}`-type single-strand crossings. Result: `(t2) ; … ; (t6)` is a composite
   of (E1) tensorator/unit-constraint cells, (E2) single-strand atom crossings and their inverses, (E3)
   structural cells of the monoidal structure (`a, L, R`, their pseudonaturality cells, units/counits, `π, λ, μ,
   ρ, υ_I, u, β_I`, hexagon components, `b`-cells at structural 1-cells) and the two zigzag exchanges (step 5);
   no syllepsis.
4. *Decomposing the swap `σ(M,U)` into atom crossings.* (s1) `b_{(C',C')}⁻¹` with `C' ⊗ C'` identified with
   `(C' ⊗ U_I) ⊙ (U_{A⊗A'} ⊗ C')`: by `naturality_comp` the pasting of the unit crossing `b_{(C',U_I)}` (`u`, `β_I`,
   `lem_braiding_unit`) and `b_{(U_{A⊗A'},C')}`, a tensor in the second argument (form (c)/(d)), opened by `R` (with
   `a•`-naturality cells) into the single-strand crossings `b_{(U_A,C')}`, `b_{(U_{A'},C')}`; (s2)
   `b_{((M ⊗ 1),(U ⊗ 1))}⁻¹`, a tensor in the first argument (form (a)), opened by `S` (with `naturality_id` at the
   unit component) into `b_{(M,U_A)}`-, `b_{(M,U_{A'})}`-type crossings (`M` over `A2`, `a2`); (s3) `Θ_{A,A} = Θ_L ; Θ_R⁻¹`
   exactly as `cyclicShiftBraid A A' A A'` constructs it (`lem_cyclic_shift_braiding_compat`: the hexagon
   components, two pentagonators, four `b`-cells at structural 1-cells and the two syllepsis components
   `ν_{A',A⊗A'}` (L5) and `ν_{A'⊗A,A'}` (R7)); (s4) `b_{(E',E')}⁻¹` as (s1), with `b_{(E',U_{A'⊗A})}` (form (c)/(d), `R`)
   into `b_{(E',U_{A'})}`, `b_{(E',U_A)}` and the unit crossing `b_{(U_I,E')}`. The opening and closing `κ°(M,U)`,
   `κ°(U,M)⁻¹` are (E1), (E3) cells and one crossing each, `b_{((U ⊗ E') ⊙ R_A, 1)}` in `k14`, decomposed as in step 3.
5. *The zigzag exchanges are interchangers.* By their definitions, `(t3) = ζ_E^A ; (ζ_E^{A'})⁻¹`
   (`DualPair.zetaEvR`, `zetaEvL`) is the composite of the unit cells at `I` (`evUnitR`, `evUnitL`, `υ_I`), the
   tensorator cells identifying `(U_{A'⊗A} ⊗ E') ⊙ (E' ⊗ U_I)` and `(E' ⊗ U_{A'⊗A}) ⊙ (U_I ⊗ E')` with `E' ⊗ E'`
   (`evInterchangeSnd⁻¹`, `evInterchangeFst`: the two evaluations pass each other), the pseudonaturality cells of
   `a` at `(U_{A'}, C', U_A)`, `(U_{A'}, U_A, E')`, `(E', U_{A'}, U_A)`, the pentagonator `π_{A',A,A',A}` and the
   2-unitors `λ, μ, ρ` (`lunitTensorLunitInv`, `runitInvAssoc`, `tensorRunitRunitInv`); likewise
   `(t6) = ζ_C^{A'} ; (ζ_C^A)⁻¹` (`zetaCoevL`, `zetaCoevR`) is the interchange of the two coevaluations through
   `C' ⊗ C'` with the `a`-cells, `π_{A,A',A,A'}` and the unit cells. Neither contains a crossing or a cusp:
   both are (E1)+(E3) composites; in the quasistrict model (t3) is the single interchanger of `E' ⊗ U_{A'⊗A}`
   past `U_{A'⊗A} ⊗ E'` and (t6) that of `C' ⊗ U_I` past `U_{A⊗A'} ⊗ C'`.
6. *The core identity.* After steps 3-5 both sides of (★) are composites of elementary cells (E1)-(E4)
   between `X1` and `X6`: LEFT, `[inner E' crosses a1] ; [inner C' crosses a1] ; [the two E' interchange] ;
   [E' crosses A1 back] ; [C' crosses A1 back] ; [C' ⊗ 1, E' ⊗ 1 pass M] ; [the two C' interchange]`; RIGHT,
   `Σ⁺_M ; [C' passes M] ; [the two C' merge] ; [inner E' crosses a1] ; [the two E' merge] ; [assemble P] ;
   [C' crosses A1, a1] ; [M crosses A2, a2] ; [Θ_L ; Θ_R⁻¹ with the two ν] ; [E' crosses a1, A1] ; [κ°(U,M)⁻¹] ;
   (Σ⁻_M)⁻¹`. Their equality is `lem_pair_swap_eq_strand_transport` (a), the coherence identity proper: the two
   `ν` of `Θ` cancel the two full twists created when the first pair crosses the second pair in (s1)-(s4)
   (each pair of strands crosses twice there, in `b_{A⊗A',A⊗A'}` and inside `P_{A,A}`), while on the left no
   strand crosses another twice. Granting it, (★) holds and `γ°_M = γ'_M` by step 2.
7. *The inverse* (`zigzagTransport_inv_eq_gammaDoublePrime`): `γ''_M = (t7)⁻¹ ; Σ⁻_M ; κ°(U,M) ; σ(U,M) ;
   κ°(M,U)⁻¹ ; (Σ⁺_M)⁻¹ ; (t1)⁻¹` by step 2 read backwards, and `(γ°_M)⁻¹ = (t7)⁻¹ ; … ; (t1)⁻¹`; so the second
   claim is equivalent to (★') `(t6)⁻¹ ; (t5)⁻¹ ; (t4)⁻¹ ; (t3)⁻¹ ; (t2)⁻¹ = Σ⁻_M ; κ°(U,M) ; σ(U,M) ; κ°(M,U)⁻¹ ;
   (Σ⁺_M)⁻¹ : X6 ⇒ X1`, decomposed as in steps 3-5, whose elementary form is
   `lem_pair_swap_eq_strand_transport` (b).
8. *What is used.* Both sides are built from the structure of `B` alone: `naturality_comp`, `naturality_id`,
   the naturality of `b`'s cells in 2-cells, the pseudofunctor axioms of `⊗`, the modification axioms of
   `S, R, π, λ, μ, ρ, ν`, the pseudonaturality of `a, L, R` (steps 2-5), and the core identity of step 6, which
   needs the syllepsis (the two `ν` of `Θ`) and nothing of the symmetric axiom. In the quasistrict model the
   (E3) cells are identities and the core identity is an equation between words in the interchangers, the
   single-strand crossings and `ν`; in the fully weak model (this module) the (E3) cells are those of steps
   2-5, each carried by its own axiom. The cusps `△`, `△'` are not used.
9. *Upper side.* By the mirror dictionary and the transport along `b_{(U,M)}` (`def_shadow_functor_either_side`,
   `lem_braiding_naturality_2cell_natural`); not stated here (`gammaLower` is lower-side only). -/
theorem zigzagTransport_eq_gammaPrime :
    (zigzagTransport d M).hom = (gammaPrime d M).hom := by
  rw [zigzagTransport_eq_strandTransport, gammaPrime_eq,
    Iso.ext (strandTransport_eq_necklaceRoute d M)]

/-- **The inverse of the zigzag transport equals `γ''_M`**, `(γ°_M)⁻¹ = γ''_M` as 2-cells `Sh(T ⊙ M) ⇒ Sh(M ⊙ T)`
(DAG node `lem_shadow_zigzag_transport_eq_rearrangement`, second claim): the transport of the triangle
block the other way around the loop (through `C'` first) equals the necklace route whose swap `σ(U,M)` has
the inner pair of `Sh(T ⊙ M)` as its first factor. Stated without a coherence hypothesis (no cusp occurs).

**Proof**: `zigzagTransport_eq_strandTransport` (step 1), `gammaDoublePrime_eq` (steps 2 and 7 read
backwards: the inverses of `sigmaPlus_eq`, `sigmaMinus_eq`) and claim (b) of
`lem_pair_swap_eq_strand_transport` (`strandTransport_inv_eq_necklaceRouteInv`, `sorry`), which says
`strandTransport d M = (necklaceRouteInv d M).symm` (`Iso.inv_eq_inv`, `Iso.ext`). -/
theorem zigzagTransport_inv_eq_gammaDoublePrime :
    (zigzagTransport d M).inv = (gammaDoublePrime d M).hom := by
  have hb : strandTransport d M = (necklaceRouteInv d M).symm :=
    Iso.ext ((Iso.inv_eq_inv (strandTransport d M) (necklaceRouteInv d M).symm).mp
      (strandTransport_inv_eq_necklaceRouteInv d M))
  rw [gammaDoublePrime_eq, Iso.symm_hom, zigzagTransport_eq_strandTransport, hb]

end Main

end ShadowDatum

end Cattrace
