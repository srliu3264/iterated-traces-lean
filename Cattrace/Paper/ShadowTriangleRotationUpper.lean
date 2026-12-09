import Cattrace.Paper.ShadowZigzagTransportUpper
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# The triangle 2-cell slides around the loop past `M` (upper side)

DAG node `lem_shadow_triangle_rotation_upper` (G2's split; the upper side of `lem_shadow_triangle_rotation`,
split by side on the maintainer's ruling), the mirror of G4's `Cattrace.Paper.ShadowTriangleRotation`. Let
`d = (A', C', E', △, △') : Cattrace.ShadowDatum .upper A` be an upper one-sided dualizability datum for the 0-cell
`A` of a symmetric monoidal bicategory `B` (`def_shadow_functor_either_side`; the side of the second shadow of
Theorem 6.18, `literature/iterated_traces-src/iterated_traces.tex` lines 1244-1257, PDF Figure 6.26(B)), with
`C' = d.coev : I → A' ⊗ A`, `E' = d.ev : A ⊗ A' → I`, both triangle 2-cells `△ = d.triangle : U_A ≅ T` and
`△' = d.triangleDual : U_{A'} ≅ T'`, triangle 1-cells `T = d.T = R•_A ⊙ (U_A ⊗ C') ⊙ a• ⊙ (E' ⊗ U_A) ⊙ L_A` and
`T' = d.TDual = L•_{A'} ⊙ (C' ⊗ U_{A'}) ⊙ a ⊙ (U_{A'} ⊗ E') ⊙ R_{A'}`, the upper shadow functor
`Sh = shadowFunctor d : B(A, A) ⥤ B(I, I)`, `Sh(M) = C' ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'` (`Cattrace.Paper.ShadowEitherSide`),
the mirror functor `Sh° = mirrorShadowFunctor d`, `Sh°(M) = C' ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'`, and the transport
`β = shadowTransportIso d : Sh° ≅ Sh` (`Cattrace.Paper.ShadowUpperTransport`, `def_shadow_functor_upper_transport`);
the upper rearrangement `γ^{up} = gammaUpper d d = β⁻¹ ; γ° ; β` with `γ° = gammaMirror d d` the mirrored necklace
rearrangement on `Sh°` (`def_shadow_rearrangement_either_side_upper`,
`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`), and, for `M : A ⟶ A`
(`Cattrace.Paper.ShadowZigzagTransportUpper`, `lem_shadow_zigzag_transport_eq_rearrangement_upper`):

* `γ'_M = gammaPrimeUpper d M = Sh(M ◁ r°_T⁻¹) ; γ^{up}_{M,U} ; Sh(l°_{T⊙M}) : Sh(M ⊙ T) ≅ Sh(T ⊙ M)`,
* `γ''_M = gammaDoublePrimeUpper d M = Sh(l°_{T⊙M}⁻¹) ; γ^{up}_{U,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ≅ Sh(M ⊙ T)`,
* their mirror-functor forms `γ'^{mir}_M = gammaPrimeMirror d M`, `γ''^{mir}_M = gammaDoublePrimeMirror d M` on `Sh°`, with
  `γ'_M = β⁻¹_{M⊙T} ; γ'^{mir}_M ; β_{T⊙M}` (`gammaPrimeUpper_eq_transport`) and `γ''_M = β⁻¹_{T⊙M} ; γ''^{mir}_M ; β_{M⊙T}`
  (`gammaDoublePrimeUpper_eq_transport`).

Composition is diagrammatic (`f ≫ g` = `f ⊙ g`, "f then g"); `λ_`, `ρ_` are the unitors `l°`, `r°` of `B` for `⊙`, `◁`, `▷`
the whiskerings.

## The claim

(ZZ) `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as 2-cells `Sh(M) ⇒ Sh(T ⊙ M)`
(`ShadowDatum.triangleRotationUpper`), and

(ZZ') `Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh(M) ⇒ Sh(M ⊙ T)`
(`ShadowDatum.triangleRotationUpper'`):

the triangle 2-cell inserted after `M` and carried around the loop by the upper rearrangement is the triangle
2-cell inserted before `M`. Equivalently `γ'_M = Sh(c_M)` and `γ''_M = Sh(c_M⁻¹)` for the `△`-conjugated unit swap
`c_M = (M ◁ △⁻¹) ; r°_M ; l°_M⁻¹ ; (△ ▷ M) : M ⊙ T ⇒ T ⊙ M`. This is the identity that the first unit axiom of the
second shadow (`lem_shadow_either_side_unit_upper`, `lem_shadow_rearrangement_unit_contraction_upper` and
`_left_upper`) reduces to: the paper's region `A2 → A3` (γ) against the two contractions `△⁻¹` of Figure
`fig:shadow_isomorphism_unit` (`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21), which line 1111 says
"commutes by the naturality of the monoidal symmetry map and the unit maps", read for the second shadow of
Theorem 6.18 (line 1244), for which the paper draws nothing. It is NOT a naturality. The second triangle
2-cell `△'` enters only through the datum (a field of `ShadowDatum`); the statement does not mention it, and no
coherence of `(△, △')` is assumed: it is produced in the proof. Whether (ZZ) follows from `△` alone is OPEN and
not assumed anywhere.

The proof lives on the mirror functor: the Sh°-forms (ZZ°) `triangleRotationMirror` and (ZZ'°)
`triangleRotationMirror'` (the node's steps 1-9) are proved from the private `triangleRotation_zigzagMirror`, the
rotation identity with `zigzagTransportMirror` in place of `γ'^{mir}` (steps 1-8, assembled from seven local
identities, one per cell of the loop), and the zigzag identities `zigzagTransportMirror_eq_gammaPrimeMirror`,
`zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror` of `Cattrace.Paper.ShadowZigzagTransportUpper`; (ZZ), (ZZ')
are then proved by the β-transport (the node's step 10), as `zigzagTransportUpper_eq_gammaPrimeUpper` is proved
from its mirror form.

## Proof (the node's ten steps, G2; `proof_source.by = "agent"`)

1. *Coherent cusp (mirror of lower step 1; the direction of the strictification theorem is the opposite one).*
   In the upper datum Pstrągowski's letters are UNPERMUTED: the dual pair is `(L, R, e, c, α, β) = (A, A', E', C',
   △, △')` (`pstragowski_defn_dual_pair`; `p = d.upperToOneDualizableData.toDualPair : DualPair A A'`, `p.cuspL = △`
   on `L = A` with target `T`, `p.cuspR = △'` on `R = A'` with target `T'`). By the strictification theorem
   (`pstragowski_thm_strictification_for_dual_pairs`, in Pstrągowski's own direction "`α` given, `β` unique";
   `Cattrace.Bicategory.Monoidal.DualPairStrictification`, `DualPair.existsUnique_cuspR_isCoherent`,
   `exists_withCuspR_isCoherent`) there is a unique `△'_coh : U_{A'} ⇒ T'` making `(A, A', E', C', △, △'_coh)`
   coherent (`pstragowski_defn_coherent_dual_pair`, `DualPair.IsCoherent`). Replace `△'` by `△'_coh`: nothing in
   `Sh`, `Sh°`, `β`, `γ^{up}`, `γ'`, `γ''` or in (ZZ), (ZZ') involves `△'`, so nothing to be proved changes.
2. *Insertion after `M`, moved to the crossing, for the mirror functor `Sh°`.* With `1 = U_{A'}`, `b' = b_{A',A}`:
   `Sh°(r°_M⁻¹ ; (M ◁ △)) ; (t1°)` is, by the naturality of the tensorator in its second pair
   (`lem_tensorator_natural`) and the right unit axiom of `⊗` at `(1, M)` (the unit constraint `ι_{A',A}`,
   `map₂_right_unitor`), the 2-cell `C' ◁ ((1 ⊗ M) ◁ ((1 ⊗ △) ▷ (b' ⊙ E')))` inserting the block `1 ⊗ T` on the strand
   `A` (the upper factor of `A' ⊗ A`) between `1 ⊗ M` and `b'`, where (t1°) is the mirror merge
   `ψ⁻¹_{M,T} : 1 ⊗ (M ⊙ T) ⇒ (1 ⊗ M) ⊙ (1 ⊗ T)` of `lem_tensor_unit_interchange_assoc` (`tensorLeftComp`).
3. *Through the crossing.* By the naturality of the pseudonaturality 2-cells of `b` in 2-cells
   (`lem_braiding_naturality_2cell_natural`, `braidNat_natural` at `(id_1, △) : (1, U) ⇒ (1, T)`; the component at
   `(1, U)` is the unit axiom of `b`, `mathlib_pseudonatural_transformation_unit_axiom`),
   `[insert 1 ⊗ T before b'] ; b'_{(1,T)} = [insert T ⊗ 1 after b']`: (step 2) ; (t2°) `= C' ◁ ((1 ⊗ M) ◁ (b' ◁ ((△ ⊗ 1) ▷ E')))`,
   the triangle of `A` on the strand `A` (now the lower factor of `A ⊗ A'`, the source of `E'`) right before `E'`.
4. *Zigzag exchange at `E'`.* Swallowtail (E) for the coherent pair of step 1, `lem_coherent_dual_pair_zigzag_ev` read
   for the upper datum (`Cattrace.Paper.CoherentDualPairZigzagEv`, `ShadowDatum.insertTriangleEvR_eq_L_upper` for the
   datum with `△'_coh`): `((△ ⊗ 1) ▷ E') ; ζ_E^A = ((U ⊗ △'_coh) ▷ E') ; ζ_E^{A'}` with `ζ_E^A = zetaEvL p` and
   `ζ_E^{A'} = zetaEvR p`, Pstrągowski's cells FOR THE UPPER PAIR IN `B` (the roles of the two halves exchanged
   relative to the lower side, `L = A`); whiskered by `C' ⊙ (1 ⊗ M) ⊙ b'`: (step 3) ; (t3°)
   `= C' ◁ ((1 ⊗ M) ◁ (b' ◁ ((U ⊗ △'_coh) ▷ E')))`, the triangle of `A'` on the strand `A'` right before `E'`
   (`zigzagEvExchangeMirror d` is the cusp-free part (t3°)).
5. *Back through the crossing.* `lem_braiding_naturality_2cell_natural` at `(△'_coh, id_U) : (1, U) ⇒ (T', U)`:
   `[insert U ⊗ T' after b'] ; b'_{(T',U)}⁻¹ = [insert T' ⊗ U before b']`, so (step 4) ; (t4°)
   `= C' ◁ ((1 ⊗ M) ◁ ((△'_coh ⊗ U) ▷ (b' ⊙ E')))`, the triangle of `A'` between `1 ⊗ M` and `b'`.
6. *Past `M`.* `△'_coh ⊗ U` acts on the strand `A'` and `1 ⊗ M` on the strand `A`: by the naturality of the
   tensorator (`lem_tensorator_natural`) and the interchange law (`mathlib_whisker_exchange`), both
   `(1 ⊗ M) ⊙ (T' ⊗ U)` and `(T' ⊗ U) ⊙ (1 ⊗ M)` are identified with `T' ⊗ M` (`blockInterchange T' M`) and the
   insertion commutes with `M`: (step 5) ; (t5°) `= C' ◁ ((△'_coh ⊗ U) ▷ ((1 ⊗ M) ⊙ b' ⊙ E'))`, the triangle of `A'`
   right after `C'`.
7. *Zigzag exchange at `C'`.* Swallowtail (C), `lem_coherent_dual_pair_zigzag_coev` read for the upper datum
   (`Cattrace.Paper.CoherentDualPairZigzagCoev`, `ShadowDatum.insertTriangleCoevR_eq_L_upper`):
   `(C' ◁ (△'_coh ⊗ U)) ; ζ_C^{A'} = (C' ◁ (1 ⊗ △)) ; ζ_C^A` with `ζ_C^{A'} = zetaCoevR p`, `ζ_C^A = zetaCoevL p`; whiskered
   by `(1 ⊗ M) ⊙ b' ⊙ E'`: (step 6) ; (t6°) `= C' ◁ ((1 ⊗ △) ▷ ((1 ⊗ M) ⊙ b' ⊙ E'))`, the triangle of `A` right after `C'`,
   before `M` (`zigzagCoevExchangeMirror d` is the cusp-free part (t6°)).
8. *Insertion before `M`.* (step 7) ; (t7°) `= Sh°(l°_M⁻¹ ; (△ ▷ M))` by the naturality of the tensorator and the left
   unit axiom of `⊗` at `(1, M)` (`map₂_left_unitor`), the mirror of step 2, with (t7°) `= ψ_{T,M}`. Altogether
   `Sh°(r°_M⁻¹ ; (M ◁ △)) ; τ^{mir}_M = Sh°(l°_M⁻¹ ; (△ ▷ M))`, where `τ^{mir}_M = (t1°) ; … ; (t7°) = zigzagTransportMirror d M`
   is the mirrored zigzag transport of `lem_shadow_zigzag_transport_eq_rearrangement_upper`.
9. *(ZZ°) and (ZZ'°), the mirror-side conclusion.* By `zigzagTransportMirror_eq_gammaPrimeMirror` ((M°) of that
   node), `τ^{mir}_M = γ'^{mir}_M`, which gives (ZZ°) `Sh°(r°_M⁻¹ ; (M ◁ △)) ; γ'^{mir}_M = Sh°(l°_M⁻¹ ; (△ ▷ M))`
   (`triangleRotationMirror`). By `zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror` ((M°')),
   `(τ^{mir}_M)⁻¹ = γ''^{mir}_M`; precomposing the identity of step 8 with it,
   `Sh°(l°_M⁻¹ ; (△ ▷ M)) ; γ''^{mir}_M = Sh°(r°_M⁻¹ ; (M ◁ △)) ; τ^{mir}_M ; (τ^{mir}_M)⁻¹ = Sh°(r°_M⁻¹ ; (M ◁ △))`, which is
   (ZZ'°) (`triangleRotationMirror'`).
10. *Transport along `β` to the upper functor `Sh` (the one step with no lower counterpart; PROVED below).*
    `β` is natural: `Sh(φ) ; β_Y⁻¹ = β_X⁻¹ ; Sh°(φ)` and `Sh°(φ) ; β_Y = β_X ; Sh(φ)` for `φ : X ⇒ Y`
    (`shadowTransportIso_inv_naturality`, `shadowTransportIso_naturality`, from `lem_braiding_naturality_2cell_natural`;
    `mathlib_nat_iso`). With `γ'_M = β⁻¹_{M⊙T} ; γ'^{mir}_M ; β_{T⊙M}` (`gammaPrimeUpper_eq_transport`):
    `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = β⁻¹_M ; Sh°(r°_M⁻¹ ; (M ◁ △)) ; γ'^{mir}_M ; β_{T⊙M} = β⁻¹_M ; Sh°(l°_M⁻¹ ; (△ ▷ M)) ; β_{T⊙M}`
    (by (ZZ°)) `= β⁻¹_M ; β_M ; Sh(l°_M⁻¹ ; (△ ▷ M)) = Sh(l°_M⁻¹ ; (△ ▷ M))`, which is (ZZ); likewise (ZZ') from (ZZ'°)
    through `gammaDoublePrimeUpper_eq_transport`. The equivalent forms `γ'_M = Sh(c_M)`, `γ''_M = Sh(c_M⁻¹)` follow as on
    the lower side (precompose with `Sh((M ◁ △⁻¹) ; r°_M)`, functoriality of `Sh`).

Sources: Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`, proof of Proposition 6.11, line 1111,
Figure `fig:shadow_isomorphism_unit` (PDF Figure 6.15, p. 21), and the proof of Theorem 6.18, line 1244 (the
second shadow); Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the Cobordism
Hypothesis* (arXiv:1411.6691, `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`):
dual pairs with cusp isomorphisms (line 668), coherent dual pairs (line 699, Figures `fig:axiom_1_coherent_dual_pair`,
`fig:axiom_2_coherent_dual_pair`), Theorem `thm:strictification_for_dual_pairs` (lines 835-843).

## Lower side

`Cattrace.Paper.ShadowTriangleRotation` (`triangleRotation`, `triangleRotation'`), of which this module is the mirror:
`shadowFunctor` at `.lower`, `gammaPrime`, `gammaDoublePrime`, the permuted letters `L = A'`, the strictification
direction "`β` given, `α` unique", and no transport step.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

/-! ### Local identities for the seven cells of the mirrored zigzag transport

Each cell (t1°)-(t7°) of `zigzagTransportMirror` carries the inserted triangle 2-cell one position along the
loop. The identities below say so, cell by cell, with the triangle written as an insertion
`ι⁻¹ ; (𝟙 ⊗ △)` or `ι⁻¹ ; (△ ⊗ 𝟙)` of a 2-cell out of the unit 1-cell (`ι = (tensorFun B).mapId`). They are
stated for arbitrary 0-cells and 2-cells `δ : 𝟙 Y ⟶ t`, and use the pseudofunctor axioms of `⊗`
(`map₂_whisker_left`, `map₂_whisker_right`, `map₂_left_unitor`, `map₂_right_unitor`), the naturality of the
pseudonaturality 2-cells of the braiding and its unit axiom (`braidNat_natural`, `braidNat_id_id_hom`,
`braidNat_id_id_inv` of `Cattrace.Bicategory.Monoidal.BraidingNaturality`),
the naturality of `blockInterchange`, the two equalities `ins_R = ins_L` of a coherent dual pair
(`DualPair.insertTriangleEvR_eq_insertTriangleEvL`, `DualPair.insertTriangleCoevR_eq_insertTriangleCoevL`),
and `unitors_equal`; the tensorator cells are rearranged with `DualPair.mapComp_hom_whiskerLeft_map₂`,
`DualPair.mapComp_hom_map₂_whiskerRight` of `Cattrace.Bicategory.Monoidal.DualPairHomEquiv`. The lemma
`rotation_assembly` (generic, public: the lower rotation module has the same chain) then glues them along the chain;
the seven one-cell identities are specific to this module's loop and stay private. -/

section LocalCells

open MonoidalBicategory BraidedMonoidalBicategory

universe w₁ v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B]

section Unit

variable [MonoidalBicategory B]

/-- **Cell (t1°).** `⊗(𝟙, r⁻¹_M ; (M ◁ δ))` followed by the inverse tensorator `(𝟙X ⊗ M) ⊙ (𝟙X ⊗ t) ≅ 𝟙X ⊗ (M ⊙ t)`
is the insertion `r⁻¹ ; ((𝟙X ⊗ M) ◁ (ι⁻¹ ; ⊗(𝟙, δ)))` (steps 1-2 of the node). -/
private theorem map₂_runitInv_comp_tensorLeftComp_inv {X Y : B} (M t : Y ⟶ Y) (δ : 𝟙 Y ⟶ t) :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((ρ_ M).inv ≫ M ◁ δ)) ≫ (tensorLeftComp X M t).inv =
      (ρ_ (𝟙 X ⊗ₘ M)).inv ≫
        (𝟙 X ⊗ₘ M) ◁ (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ δ)) := by
  rw [whiskerLeft_comp, ← Category.assoc, runitInv_whiskerLeft_mapId_inv, Category.assoc,
    DualPair.mapComp_hom_whiskerLeft_map₂, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
  simp only [tensorLeftComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, ← Category.assoc,
    ← PrelaxFunctor.map₂_comp]
  congr 2
  exact Prod.ext (by simp [unitors_inv_equal]) (by simp)

/-- **Cell (t7°).** The insertion `l⁻¹ ; ((ι⁻¹ ; ⊗(𝟙, δ)) ▷ (𝟙X ⊗ M))` followed by the tensorator
`(𝟙X ⊗ t) ⊙ (𝟙X ⊗ M) ≅ 𝟙X ⊗ (t ⊙ M)` is `⊗(𝟙, l⁻¹_M ; (δ ▷ M))` (steps 9-10 of the node). -/
private theorem lunitInv_insert_comp_tensorLeftComp_hom {X Y : B} (t M : Y ⟶ Y) (δ : 𝟙 Y ⟶ t) :
    (λ_ (𝟙 X ⊗ₘ M)).inv ≫
      (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ δ)) ▷ (𝟙 X ⊗ₘ M) ≫
      (tensorLeftComp X t M).hom =
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ ((λ_ M).inv ≫ δ ▷ M)) := by
  rw [comp_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc, lunitInv_mapId_inv_whiskerRight, Category.assoc,
    reassoc_of% DualPair.mapComp_hom_map₂_whiskerRight]
  simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.hom_inv_id_assoc,
    ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

end Unit

section Interchange

variable [MonoidalBicategory B]

/-- **Cell (t5°).** The insertion `r⁻¹ ; ((𝟙X ⊗ M) ◁ (ι⁻¹ ; ⊗(δ, 𝟙)))` followed by the interchange of the two
blocks `(𝟙X ⊗ M) ⊙ (t ⊗ 𝟙Y) ≅ (t ⊗ 𝟙Y) ⊙ (𝟙X ⊗ M)` is `l⁻¹ ; ((ι⁻¹ ; ⊗(δ, 𝟙)) ▷ (𝟙X ⊗ M))` (step 7 of the node). -/
private theorem runitInv_insert_comp_blockInterchange {X Y : B} (M : Y ⟶ Y) {t : X ⟶ X} (δ : 𝟙 X ⟶ t) :
    (ρ_ (𝟙 X ⊗ₘ M)).inv ≫
      (𝟙 X ⊗ₘ M) ◁ (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 Y))) ≫
      (blockInterchange t M).hom =
    (λ_ (𝟙 X ⊗ₘ M)).inv ≫
      (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 Y))) ▷ (𝟙 X ⊗ₘ M) := by
  rw [whiskerLeft_comp, Category.assoc, blockInterchange_natural_left, comp_whiskerRight]
  slice_lhs 1 3 => rw [blockInterchange_id_unit]
  simp only [Category.assoc]

end Interchange

section Braid

variable [BraidedMonoidalBicategoryStruct B]

/-- **Cell (t2°).** The insertion `l⁻¹ ; ((ι⁻¹ ; ⊗(𝟙, δ)) ▷ b)` followed by `b_{(𝟙X, t)}` is the insertion
`r⁻¹ ; (b ◁ (ι⁻¹ ; ⊗(δ, 𝟙)))` on the other side of the braiding (step 3 of the node). -/
private theorem lunitInv_insert_comp_braidNat_hom {X Y : B} {t : Y ⟶ Y} (δ : 𝟙 Y ⟶ t) :
    (λ_ (braid X Y)).inv ≫
      (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ δ)) ▷ braid X Y ≫
      (braidNat (𝟙 X) t).hom =
    (ρ_ (braid X Y)).inv ≫
      braid X Y ◁ (((tensorFun B).mapId (Y, X)).inv ≫ (tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 X))) := by
  rw [comp_whiskerRight, Category.assoc, braidNat_natural, braidNat_id_id_hom]
  simp

/-- **Cell (t4°).** The insertion `r⁻¹ ; (b ◁ (ι⁻¹ ; ⊗(𝟙, δ)))` followed by `b_{(t, 𝟙Y)}⁻¹` is the insertion
`l⁻¹ ; ((ι⁻¹ ; ⊗(δ, 𝟙)) ▷ b)` (step 6 of the node). -/
private theorem runitInv_insert_comp_braidNat_inv {X Y : B} {t : X ⟶ X} (δ : 𝟙 X ⟶ t) :
    (ρ_ (braid X Y)).inv ≫
      braid X Y ◁ (((tensorFun B).mapId (Y, X)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ δ)) ≫
      (braidNat t (𝟙 Y)).inv =
    (λ_ (braid X Y)).inv ≫
      (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 Y))) ▷ braid X Y := by
  rw [whiskerLeft_comp, Category.assoc, braidNat_natural_inv, braidNat_id_id_inv]
  simp

end Braid

section Zeta

variable [MonoidalBicategory B]

/-- **Cell (t3°).** For a dual pair `p = (L, R, e, c, α, β)` and a cusp `β'` making `(L, R, e, c, α, β')`
coherent: the insertion `l⁻¹ ; ((ι⁻¹ ; ⊗(α, 𝟙)) ▷ e)` followed by the exchange cell
`(T_L ⊗ 𝟙R) ⊙ e ≅ (𝟙L ⊗ T_R) ⊙ e` (`zigzagEvExchangeMirror` written out) is the insertion
`l⁻¹ ; ((ι⁻¹ ; ⊗(𝟙, β')) ▷ e)`: this is `DualPair.insertTriangleEvR_eq_insertTriangleEvL` for `(p.withCuspR β')`
(step 4 of the node). -/
private theorem insert_cuspL_comp_evExchange {L R : B} (p : DualPair L R)
    (β' : 𝟙 R ≅ triangleOneCell p.coev p.ev) (h : (p.withCuspR β').IsCoherent) :
    (λ_ p.ev).inv ≫
      (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (p.cuspL.hom ×ₘ 𝟙 (𝟙 R))) ▷ p.ev ≫
      ((tensorRightSplit₅ (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L) R).hom ▷
          p.ev ≫
        p.zetaEvL.hom ≫ p.zetaEvR.inv ≫
        (tensorLeftSplit₅ L (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R)).inv ▷
          p.ev) =
    (λ_ p.ev).inv ≫
      (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ β'.hom)) ▷ p.ev := by
  have key : (p.withCuspR β').insertTriangleEvR = (p.withCuspR β').insertTriangleEvL :=
    DualPair.insertTriangleEvR_eq_insertTriangleEvL _ h
  have key' : (λ_ p.ev).inv ≫
      (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ β'.hom) ≫
        (tensorLeftSplit₅ L (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R)).hom) ▷
        p.ev ≫ p.zetaEvR.hom =
      (λ_ p.ev).inv ≫
      (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (p.cuspL.hom ×ₘ 𝟙 (𝟙 R)) ≫
        (tensorRightSplit₅ (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L) R).hom) ▷
        p.ev ≫ p.zetaEvL.hom := key
  simp only [comp_whiskerRight, Category.assoc] at key' ⊢
  rw [reassoc_of% key'.symm]
  simp

/-- **Cell (t6°).** Dually, the insertion `r⁻¹ ; (c ◁ (ι⁻¹ ; ⊗(β', 𝟙)))` followed by the exchange cell
`c ⊙ (T_R ⊗ 𝟙L) ≅ c ⊙ (𝟙R ⊗ T_L)` (`zigzagCoevExchangeMirror` written out) is the insertion
`r⁻¹ ; (c ◁ (ι⁻¹ ; ⊗(𝟙, α)))`: `DualPair.insertTriangleCoevR_eq_insertTriangleCoevL` for `(p.withCuspR β')`
(step 8 of the node). -/
private theorem insert_cuspR_comp_coevExchange {L R : B} (p : DualPair L R)
    (β' : 𝟙 R ≅ triangleOneCell p.coev p.ev) (h : (p.withCuspR β').IsCoherent) :
    (ρ_ p.coev).inv ≫
      p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (β'.hom ×ₘ 𝟙 (𝟙 L))) ≫
      (p.coev ◁
          (tensorRightSplit₅ (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R) L).hom ≫
        p.zetaCoevR.hom ≫ p.zetaCoevL.inv ≫
        p.coev ◁
          (tensorLeftSplit₅ R (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L)).inv) =
    (ρ_ p.coev).inv ≫
      p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.cuspL.hom)) := by
  have key : (p.withCuspR β').insertTriangleCoevR = (p.withCuspR β').insertTriangleCoevL :=
    DualPair.insertTriangleCoevR_eq_insertTriangleCoevL _ h
  have key' : (ρ_ p.coev).inv ≫
      p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (β'.hom ×ₘ 𝟙 (𝟙 L)) ≫
        (tensorRightSplit₅ (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R) L).hom) ≫
      p.zetaCoevR.hom =
      (ρ_ p.coev).inv ≫
      p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.cuspL.hom) ≫
        (tensorLeftSplit₅ R (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L)).hom) ≫
      p.zetaCoevL.hom := key
  simp only [whiskerLeft_comp, Category.assoc] at key' ⊢
  rw [reassoc_of% key']
  simp

end Zeta

section Assembly

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- **The assembly.** In any bicategory, with the seven cells `θ₁, …, θ₇` of the loop and the four
insertions `i₁, …, i₄` satisfying the seven local identities `H1`-`H7` (the cells carry the insertion one
position along the loop), the composite `c ◁ (φ ▷ (b ⊙ e)) ; (θ₁ ⊗≫ ⋯ ⊗≫ θ₇)` is `c ◁ (ψ ▷ (b ⊙ e))`. The proof
rewrites one identity at a time, between coherence steps (`bicategory`). -/
theorem rotation_assembly {I P Q : C} {c : I ⟶ P} {m mt tm t u : P ⟶ P} {b : P ⟶ Q}
    {t' t'' : Q ⟶ Q} {e : Q ⟶ I}
    {φ : m ⟶ mt} {ψ : m ⟶ tm} {i₁ : 𝟙 P ⟶ t} {i₂ : 𝟙 Q ⟶ t'} {i₃ : 𝟙 Q ⟶ t''} {i₄ : 𝟙 P ⟶ u}
    {θ₁ : mt ⟶ m ≫ t} {θ₂ : t ≫ b ⟶ b ≫ t'} {θ₃ : t' ≫ e ⟶ t'' ≫ e} {θ₄ : b ≫ t'' ⟶ u ≫ b}
    {θ₅ : m ≫ u ⟶ u ≫ m} {θ₆ : c ≫ u ⟶ c ≫ t} {θ₇ : t ≫ m ⟶ tm}
    (H1 : φ ≫ θ₁ = (ρ_ m).inv ≫ m ◁ i₁)
    (H2 : (λ_ b).inv ≫ i₁ ▷ b ≫ θ₂ = (ρ_ b).inv ≫ b ◁ i₂)
    (H3 : (λ_ e).inv ≫ i₂ ▷ e ≫ θ₃ = (λ_ e).inv ≫ i₃ ▷ e)
    (H4 : (ρ_ b).inv ≫ b ◁ i₃ ≫ θ₄ = (λ_ b).inv ≫ i₄ ▷ b)
    (H5 : (ρ_ m).inv ≫ m ◁ i₄ ≫ θ₅ = (λ_ m).inv ≫ i₄ ▷ m)
    (H6 : (ρ_ c).inv ≫ c ◁ i₄ ≫ θ₆ = (ρ_ c).inv ≫ c ◁ i₁)
    (H7 : (λ_ m).inv ≫ i₁ ▷ m ≫ θ₇ = ψ) :
    c ◁ (φ ▷ (b ≫ e)) ≫
      (c ◁ (θ₁ ▷ (b ≫ e)) ⊗≫ c ◁ (m ◁ (θ₂ ▷ e)) ⊗≫ c ◁ (m ◁ (b ◁ θ₃)) ⊗≫ c ◁ (m ◁ (θ₄ ▷ e)) ⊗≫
        c ◁ (θ₅ ▷ (b ≫ e)) ⊗≫ θ₆ ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) =
    c ◁ (ψ ▷ (b ≫ e)) := by
  refine Eq.trans (?_ : _ = c ◁ ((φ ≫ θ₁) ▷ (b ≫ e)) ⊗≫ c ◁ (m ◁ (θ₂ ▷ e)) ⊗≫ c ◁ (m ◁ (b ◁ θ₃)) ⊗≫
      c ◁ (m ◁ (θ₄ ▷ e)) ⊗≫ c ◁ (θ₅ ▷ (b ≫ e)) ⊗≫ θ₆ ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) ?_
  · bicategory
  rw [H1]
  refine Eq.trans (?_ : _ = 𝟙 (c ≫ (m ≫ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (((λ_ b).inv ≫ i₁ ▷ b ≫ θ₂) ▷ e)) ⊗≫ c ◁ (m ◁ (b ◁ θ₃)) ⊗≫
      c ◁ (m ◁ (θ₄ ▷ e)) ⊗≫ c ◁ (θ₅ ▷ (b ≫ e)) ⊗≫ θ₆ ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) ?_
  · bicategory
  rw [H2]
  refine Eq.trans (?_ : _ = 𝟙 (c ≫ (m ≫ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (b ◁ ((λ_ e).inv ≫ i₂ ▷ e ≫ θ₃))) ⊗≫
      c ◁ (m ◁ (θ₄ ▷ e)) ⊗≫ c ◁ (θ₅ ▷ (b ≫ e)) ⊗≫ θ₆ ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) ?_
  · bicategory
  rw [H3]
  refine Eq.trans (?_ : _ = 𝟙 (c ≫ (m ≫ (b ≫ e))) ⊗≫
      c ◁ (m ◁ (((ρ_ b).inv ≫ b ◁ i₃ ≫ θ₄) ▷ e)) ⊗≫
      c ◁ (θ₅ ▷ (b ≫ e)) ⊗≫ θ₆ ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) ?_
  · bicategory
  rw [H4]
  refine Eq.trans (?_ : _ = 𝟙 (c ≫ (m ≫ (b ≫ e))) ⊗≫
      c ◁ (((ρ_ m).inv ≫ m ◁ i₄ ≫ θ₅) ▷ (b ≫ e)) ⊗≫
      θ₆ ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) ?_
  · bicategory
  rw [H5]
  refine Eq.trans (?_ : _ = 𝟙 (c ≫ (m ≫ (b ≫ e))) ⊗≫
      ((ρ_ c).inv ≫ c ◁ i₄ ≫ θ₆) ▷ (m ≫ (b ≫ e)) ⊗≫ c ◁ (θ₇ ▷ (b ≫ e))) ?_
  · bicategory
  rw [H6]
  refine Eq.trans (?_ : _ = c ◁ (((λ_ m).inv ≫ i₁ ▷ m ≫ θ₇) ▷ (b ≫ e))) ?_
  · bicategory
  rw [H7]

end Assembly

end LocalCells

end Cattrace

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .upper A) (M : A ⟶ A)

/-- **The rotation identity with the zigzag transport in place of `γ'^{mir}`** (steps 1-8 of the node): the
inserted triangle travels once around the loop of `zigzagTransportMirror`, one cell at a time. The seven local
identities (`map₂_runitInv_comp_tensorLeftComp_inv`, …, `lunitInv_insert_comp_tensorLeftComp_hom`) are glued by
`rotation_assembly`; the two zeta cells use the coherent cusp `β'` of
`DualPair.exists_withCuspR_isCoherent` (Pstrągowski's strictification), which the cells (t3°), (t6°) do not
mention, so the identity holds for `d` as it stands. -/
private theorem triangleRotation_zigzagMirror :
    (mirrorShadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (zigzagTransportMirror d M).hom =
      (mirrorShadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) := by
  obtain ⟨β', h⟩ := d.upperToOneDualizableData.toDualPair.exists_withCuspR_isCoherent
  have key := rotation_assembly
    (map₂_runitInv_comp_tensorLeftComp_inv (X := d.dual) M d.T d.triangle.hom)
    (lunitInv_insert_comp_braidNat_hom (X := d.dual) (Y := A) d.triangle.hom)
    (insert_cuspL_comp_evExchange d.upperToOneDualizableData.toDualPair β' h)
    (runitInv_insert_comp_braidNat_inv (X := d.dual) (Y := A) β'.hom)
    (runitInv_insert_comp_blockInterchange (X := d.dual) (Y := A) M β'.hom)
    (insert_cuspR_comp_coevExchange d.upperToOneDualizableData.toDualPair β' h)
    (lunitInv_insert_comp_tensorLeftComp_hom (X := d.dual) d.T M d.triangle.hom)
  refine Eq.trans ?_ (Eq.trans key ?_)
  · rw [mirrorShadowFunctor_map]
    dsimp only [zigzagTransportMirror, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
      bicategoricalIsoComp, bicategoricalComp, whiskerLeftIso_hom, whiskerRightIso_hom]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · rfl

/-- **(ZZ°) The triangle 2-cell slides around the loop past `M`, on the mirror functor** (DAG node
`lem_shadow_triangle_rotation_upper`, step 9): `Sh°(r°_M⁻¹ ; (M ◁ △)) ; γ'^{mir}_M = Sh°(l°_M⁻¹ ; (△ ▷ M))` as 2-cells
`Sh°(M) ⇒ Sh°(T ⊙ M)` of `B(I, I)`, for an upper one-sided dualizability datum `d` with its two triangle 2-cells and
`M : A ⟶ A`. Here `Sh° = mirrorShadowFunctor d`, `△ = d.triangle`, `T = d.T` and `γ'^{mir}_M = gammaPrimeMirror d M`. The
proof (the module docstring, steps 1-9) replaces `△'` by the cusp coherent with `△` (Pstrągowski's strictification
theorem, in his own direction since the upper datum has his letters unpermuted), carries the inserted triangle
around the loop through the crossing `b_{A',A}` (pseudonaturality of `b`), the Swallowtail zigzag at `E'` for the
upper pair, back through the crossing, past `M` (interchange), the Swallowtail zigzag at `C'` and the unit
constraints — which is the mirrored zigzag transport `zigzagTransportMirror d M` — and uses
`zigzagTransportMirror_eq_gammaPrimeMirror`. The paper covers the lower region of Figure 6.15 by "naturality of
the monoidal symmetry map and the unit maps" (line 1111) and draws nothing for the second shadow (line 1244). -/
@[reassoc]
theorem triangleRotationMirror :
    (mirrorShadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (gammaPrimeMirror d M).hom =
      (mirrorShadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) := by
  rw [← zigzagTransportMirror_eq_gammaPrimeMirror]
  exact triangleRotation_zigzagMirror d M

/-- **(ZZ'°) The mirror rotation on the mirror functor** (DAG node `lem_shadow_triangle_rotation_upper`, step 9):
`Sh°(l°_M⁻¹ ; (△ ▷ M)) ; γ''^{mir}_M = Sh°(r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh°(M) ⇒ Sh°(M ⊙ T)`, with
`γ''^{mir}_M = gammaDoublePrimeMirror d M`. Proof: step 9 of the module docstring — precompose the identity of step 8
(`Sh°(r°_M⁻¹ ; (M ◁ △)) ; zigzagTransportMirror d M = Sh°(l°_M⁻¹ ; (△ ▷ M))`) with
`(zigzagTransportMirror d M).inv = (gammaDoublePrimeMirror d M).hom` (`zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror`). -/
@[reassoc]
theorem triangleRotationMirror' :
    (mirrorShadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (gammaDoublePrimeMirror d M).hom =
      (mirrorShadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) := by
  rw [← zigzagTransportMirror_inv_eq_gammaDoublePrimeMirror, ← triangleRotation_zigzagMirror d M,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **(ZZ) The triangle 2-cell slides around the loop past `M`, upper side** (DAG node
`lem_shadow_triangle_rotation_upper`, first claim; the mirror of `triangleRotation`):
`Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as 2-cells `Sh(M) ⇒ Sh(T ⊙ M)` of `B(I, I)`, for an upper one-sided
dualizability datum `d` and `M : A ⟶ A`, with `Sh = shadowFunctor d` the upper shadow functor (braiding before `M`),
`△ = d.triangle`, `T = d.T` and `γ'_M = gammaPrimeUpper d M` built from the upper rearrangement `gammaUpper`. PROVED from
(ZZ°) `triangleRotationMirror` by the transport along `β = shadowTransportIso d` (the node's step 10):
`γ'_M = β⁻¹_{M⊙T} ; γ'^{mir}_M ; β_{T⊙M}` (`gammaPrimeUpper_eq_transport`), the insertion 2-cell passes `β⁻¹` by
`shadowTransportIso_inv_naturality`, (ZZ°) applies on the mirror functor, and the result passes `β` back by
`shadowTransportIso_naturality`. No `sorry` of its own. -/
theorem triangleRotationUpper :
    (shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (gammaPrimeUpper d M).hom =
      (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) := by
  rw [gammaPrimeUpper_eq_transport]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [shadowTransportIso_inv_naturality_assoc, triangleRotationMirror_assoc,
    shadowTransportIso_naturality, Iso.inv_hom_id_assoc]

/-- **(ZZ') The mirror rotation, upper side** (DAG node `lem_shadow_triangle_rotation_upper`, second claim; the
mirror of `triangleRotation'`): `Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh(M) ⇒ Sh(M ⊙ T)`, with
`γ''_M = gammaDoublePrimeUpper d M`. PROVED from (ZZ'°) `triangleRotationMirror'` by the transport along `β`
(the node's step 10, through `gammaDoublePrimeUpper_eq_transport`). No `sorry` of its own. -/
theorem triangleRotationUpper' :
    (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (gammaDoublePrimeUpper d M).hom =
      (shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) := by
  rw [gammaDoublePrimeUpper_eq_transport]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [shadowTransportIso_inv_naturality_assoc, triangleRotationMirror'_assoc,
    shadowTransportIso_naturality, Iso.inv_hom_id_assoc]

end ShadowDatum

end Cattrace
