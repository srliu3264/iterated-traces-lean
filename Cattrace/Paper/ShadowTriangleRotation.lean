import Cattrace.Paper.ShadowZigzagTransport
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells

/-!
# The triangle 2-cell slides around the loop past `M` (lower side)

DAG node `lem_shadow_triangle_rotation_lower` (G1; the lower side of `lem_shadow_triangle_rotation`, split by
side on the maintainer's ruling). Let `d = (A', C', E', △, △') : Cattrace.ShadowDatum .lower A` be a lower
one-sided dualizability datum for the 0-cell `A` of a symmetric monoidal bicategory `B`
(`def_shadow_functor_either_side`; the paper's side, Proposition 6.11 as written), with both triangle 2-cells
`△ = d.triangle : U_A ≅ T` and `△' = d.triangleDual : U_{A'} ≅ T'` (Definition 6.4, lines 996-1001), triangle
1-cell `T = d.T = L_A^• ⊙ (C' ⊗ U_A) ⊙ a ⊙ (U_A ⊗ E') ⊙ R_A`, shadow functor
`Sh = shadowFunctor d : B(A, A) ⥤ B(I, I)`, `Sh(M) = C' ⊙ (M ⊗ U_{A'}) ⊙ b_{A,A'} ⊙ E'`
(`Cattrace.Paper.ShadowEitherSide`), rearrangement `γ = gammaLower d d` (`def_shadow_rearrangement_either_side`,
`Cattrace.Bicategory.Monoidal.ShadowRearrangement`) and, for `M : A ⟶ A`,

* `γ'_M = gammaPrime d M = Sh(M ◁ r°_T⁻¹) ; γ_{M,U} ; Sh(l°_{T⊙M}) : Sh(M ⊙ T) ≅ Sh(T ⊙ M)`,
* `γ''_M = gammaDoublePrime d M = Sh(l°_{T⊙M}⁻¹) ; γ_{U,M} ; Sh(M ◁ r°_T) : Sh(T ⊙ M) ≅ Sh(M ⊙ T)`

(`Cattrace.Paper.ShadowZigzagTransport`; `lem_shadow_rearrangement_unit_contraction` and its mirror).
Composition is diagrammatic (`f ≫ g` = `f ⊙ g`, "f then g"); `λ_`, `ρ_` are the unitors `l°`, `r°` of `B` for `⊙`,
`◁`, `▷` the whiskerings.

## The claim

(ZZ) `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as 2-cells `Sh(M) ⇒ Sh(T ⊙ M)`
(`ShadowDatum.triangleRotation`), and

(ZZ') `Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh(M) ⇒ Sh(M ⊙ T)`
(`ShadowDatum.triangleRotation'`):

the triangle 2-cell inserted after `M` and carried around the loop by the rearrangement is the triangle 2-cell
inserted before `M`. Equivalently `γ'_M = Sh(c_M)` and `γ''_M = Sh(c_M⁻¹)` for the `△`-conjugated unit swap
`c_M = (M ◁ △⁻¹) ; r°_M ; l°_M⁻¹ ; (△ ▷ M) : M ⊙ T ⇒ T ⊙ M`. This is the identity that the first unit axiom of the
shadow of Proposition 6.11 (`lem_shadow_either_side_unit_lower`) reduces to, and the paper's proof gap: the
region `A2 → A3` (γ) against the two contractions `△⁻¹` of Figure `fig:shadow_isomorphism_unit`
(`II-shadow_isomorphism_unit.tex`; PDF Figure 6.15, p. 21), which line 1111 says "commutes by the naturality of
the monoidal symmetry map and the unit maps". It is NOT a naturality: `△` meets the rearrangement nowhere else
(`lem_shadow_rearrangement_natural`, `lem_shadow_rearrangement_cocycle` do not give it). The second triangle
2-cell `△'` enters the hypotheses only through the datum (it is a field of `ShadowDatum`); the statement itself
does not mention it, and nothing stronger than the datum is assumed (in particular no coherence of `(△, △')` is
assumed: it is produced in the proof). Whether (ZZ) follows from `△` alone, without any cusp on `U_{A'}`, is OPEN
and not assumed anywhere.

## Proof (the node's nine steps; `proof_source.by = "agent"`)

1. *Coherent cusp.* The datum is a dual pair `(L, R, e, c, α, β) = (A', A, E', C', △', △)` in Pstrągowski's
   sense (`pstragowski_defn_dual_pair`; `Cattrace.MonoidalBicategory.DualPair`,
   `OneDualizableData.toDualPair`). By the strictification theorem (`pstragowski_thm_strictification_for_dual_pairs`,
   direction "β given"; `Cattrace.Bicategory.Monoidal.DualPairStrictification`) there is a unique
   `△'_coh : U_{A'} ⇒ T'` making `(A', A, E', C', △'_coh, △)` coherent (`pstragowski_defn_coherent_dual_pair`,
   `DualPair.IsCoherent`: both Swallowtail composites are identities). Replace `△'` by `△'_coh`: nothing in `Sh`,
   `γ`, `γ'`, `γ''` or in (ZZ), (ZZ') involves `△'`, so nothing to be proved changes.
2. *Insertion after `M`, moved to the crossing.* `Sh(r°_M⁻¹ ; (M ◁ △)) ; (t1)` is, by the naturality of the
   tensorator (`lem_tensorator_natural`) and the unit constraint, the 2-cell
   `C' ◁ ((M ⊗ 1) ◁ ((△ ⊗ 1) ▷ (b ⊙ E')))` inserting the block `T ⊗ 1` on the strand `A` between `M ⊗ 1` and `b`,
   `Sh(M) ⇒ C' ⊙ (M ⊗ 1) ⊙ (T ⊗ 1) ⊙ b ⊙ E'`.
3. *Through the crossing.* By the naturality of the pseudonaturality 2-cells of `b` in 2-cells
   (`lem_braiding_naturality_2cell_natural`, at `△ ⊗ 1 : U_A ⊗ 1 ⇒ T ⊗ 1` against the identity of `b`; the
   component at `(U_A, 1)` is the unit axiom of `b`, `mathlib_pseudonatural_transformation_unit_axiom`),
   `[insert T ⊗ 1 before b] ; b_{(T,1)} = [insert 1 ⊗ T after b]`: (step 2) ; (t2) `= C' ◁ ((M ⊗ 1) ◁ (b ◁ ((U_{A'} ⊗ △) ▷ E')))`,
   the triangle of `A` on the strand `A` right before `E'`.
4. *Zigzag exchange at `E'`.* Swallowtail (E) for the coherent pair of step 1
   (`lem_coherent_dual_pair_zigzag_ev`; `Cattrace.Paper.CoherentDualPairZigzagEv`,
   `ShadowDatum.insertTriangleEvR_eq_L_lower`): `(U_{A'} ⊗ △) ▷ E' ; ζ_E^A = (△'_coh ⊗ U_A) ▷ E' ; ζ_E^{A'}`;
   whiskered by `C' ⊙ (M ⊗ 1) ⊙ b`: (step 3) ; (t3) `= C' ◁ ((M ⊗ 1) ◁ (b ◁ ((△'_coh ⊗ U_A) ▷ E')))`, the triangle
   of `A'` on the strand `A'` right before `E'` (`zigzagEvExchange d` is the cusp-free part (t3)).
5. *Back through the crossing.* `lem_braiding_naturality_2cell_natural` at `△'_coh ⊗ U_A`:
   `[insert T' ⊗ U_A after b] ; b_{(1,T')}⁻¹ = [insert U_A ⊗ T' before b]`, so (step 4) ; (t4)
   `= C' ◁ ((M ⊗ 1) ◁ ((U_A ⊗ △'_coh) ▷ (b ⊙ E')))`, the triangle of `A'` between `M ⊗ 1` and `b`.
6. *Past `M`.* `U_A ⊗ △'_coh` acts on the strand `A'` and `M ⊗ 1` on the strand `A`: by the naturality of the
   tensorator (`lem_tensorator_natural`) and the interchange law (`mathlib_whisker_exchange`), both
   `(M ⊗ 1) ⊙ (U_A ⊗ T')` and `(U_A ⊗ T') ⊙ (M ⊗ 1)` are identified with `M ⊗ T'` and the insertion commutes with
   `M`: (step 5) ; (t5) `= C' ◁ ((U_A ⊗ △'_coh) ▷ ((M ⊗ 1) ⊙ b ⊙ E'))`, the triangle of `A'` right after `C'`.
7. *Zigzag exchange at `C'`.* Swallowtail (C) (`lem_coherent_dual_pair_zigzag_coev`;
   `Cattrace.Paper.CoherentDualPairZigzagCoev`): `C' ◁ (U_A ⊗ △'_coh) ; ζ_C^{A'} = C' ◁ (△ ⊗ 1) ; ζ_C^A`;
   whiskered by `(M ⊗ 1) ⊙ b ⊙ E'`: (step 6) ; (t6) `= C' ◁ ((△ ⊗ 1) ▷ ((M ⊗ 1) ⊙ b ⊙ E'))`, the triangle of `A`
   right after `C'`, before `M` (`zigzagCoevExchange d` is the cusp-free part (t6)).
8. *Insertion before `M`.* (step 7) ; (t7) `= Sh(l°_M⁻¹ ; (△ ▷ M))` by the naturality of the tensorator and the
   unit constraint (the mirror of step 2). Altogether `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ°_M = Sh(l°_M⁻¹ ; (△ ▷ M))`, where
   `γ°_M = (t1) ; … ; (t7) = zigzagTransport d M` is the zigzag transport of
   `lem_shadow_zigzag_transport_eq_rearrangement_lower`.
9. *(ZZ) and (ZZ').* By `zigzagTransport_eq_gammaPrime`, `γ°_M = γ'_M`, which gives (ZZ). By
   `zigzagTransport_inv_eq_gammaDoublePrime`, `(γ°_M)⁻¹ = γ''_M`; precomposing the identity of step 8 with it,
   `Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △)) ; γ°_M ; (γ°_M)⁻¹ = Sh(r°_M⁻¹ ; (M ◁ △))`, which is (ZZ').

Sources: Campbell–Ponto, `literature/iterated_traces-src/iterated_traces.tex`, proof of Proposition 6.11, line
1111, and Figure `fig:shadow_isomorphism_unit` (PDF Figure 6.15, p. 21); Pstrągowski, *On dualizable objects in
monoidal bicategories, framed surfaces and the Cobordism Hypothesis* (arXiv:1411.6691,
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`): dual pairs with
cusp isomorphisms (line 668), coherent dual pairs = both Swallowtail composites are identities (line 699,
Figures `fig:axiom_1_coherent_dual_pair`, `fig:axiom_2_coherent_dual_pair`), Theorem
`thm:strictification_for_dual_pairs` (lines 835-843: for any cusp `β` there is a unique `α` coherent with it).

## Lean

`triangleRotation_zigzag` is the identity of steps 1-8 with `zigzagTransport d M` in place of `γ'_M`; the two targets
follow by step 9. Its ingredients: the one-cell identities `rotation_step_insertAfter` (2), `rotation_step_crossing` (3),
`rotation_step_zigzagEv` (4), `rotation_step_crossing_back` (5), `rotation_step_pastM` (6), `rotation_step_zigzagCoev` (7),
`rotation_step_insertBefore` (8); the cusp-free forms of the two Swallowtail equations for a dual pair,
`DualPair.insertCuspR_zigzagEv`, `DualPair.insertCuspR_zigzagCoev`; the unit cases of the block merges,
`rightUnitor_inv_mapId_blockUnitMerge_id`, `leftUnitor_inv_mapId_unitBlockMerge_id` (those of the tensorator are G1's
`tensorRightComp_inv_unit`, `tensorRightComp_inv_unit_right` of `Cattrace.Bicategory.Monoidal.TensoratorUnitCells`); and
the unit axiom of the braiding, `braidNat_id_id_whiskerLeft_mapId_rightUnitor`, with the two insertion lemmas
`lunitInv_insertLeft_comp_braidNat_hom`, `runitInv_insertLeft_comp_braidNat_inv` it gives.

## Upper side

The node is stated for the lower side only (`gammaLower`, `gammaPrime` exist for the lower side; the upper side
is `lem_shadow_triangle_rotation`'s mirror and waits for the mirrored rearrangement).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `r°⁻¹_{f ⊗ U_Y} ; ((f ⊗ U_Y) ◁ ι⁻¹_{X',Y}) ; blockUnitMerge f U_Y = 1_{f ⊗ U_Y}`: inserting `U_{X' ⊗ Y}` after
`f ⊗ U_Y`, splitting it into `U_{X'} ⊗ U_Y` and merging the two blocks `(f ⊗ U_Y) ⊙ (U_{X'} ⊗ U_Y)` into `f ⊗ U_Y`
(`blockUnitMerge f U_Y = χ⁻¹ ; ⊗(r°_f, l°_{U_Y})`, `Cattrace.Bicategory.Monoidal.ShadowRearrangement`) is the identity
(the degenerate case `g = U_Y` of the merge; DAG node `mathlib_pseudofunctor_right_unitor`).

Proof: `l°_{U_Y} = r°_{U_Y}` on a unit 1-cell (`Bicategory.unitors_equal`), so `⊗(r°_f, l°_{U_Y}) = ⊗(r°_{(f, U_Y)})`, the
right unitor of the product bicategory being the pair of right unitors; Mathlib's `Pseudofunctor.map₂_right_unitor`
for `⊗` at `(f, U_Y)` says `⊗(r°_{(f,U_Y)}) = χ_{(f,U_Y),(U_{X'},U_Y)} ; ((f ⊗ U_Y) ◁ ι_{X',Y}) ; r°_{f ⊗ U_Y}`. Substituting,
the left side is `r°⁻¹ ; (◁ ι⁻¹) ; χ⁻¹ ; χ ; (◁ ι) ; r° = 1`. ∎ -/
@[reassoc]
theorem rightUnitor_inv_mapId_blockUnitMerge_id {X X' Y : B} (f : X ⟶ X') :
    (ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫ (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv ≫
        (blockUnitMerge f (𝟙 Y)).hom =
      𝟙 (f ⊗ₘ 𝟙 Y) := by
  have h : (tensorFun B).map₂ ((ρ_ f).hom ×ₘ (ρ_ (𝟙 Y)).hom) =
      ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ 𝟙 Y)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Y)).hom :=
    (tensorFun B).map₂_right_unitor (f ×ₘ 𝟙 Y)
  simp only [blockUnitMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  rw [unitors_equal, h]
  simp

/-- `l°⁻¹_{f ⊗ U_Y} ; (ι⁻¹_{X,Y} ▷ (f ⊗ U_Y)) ; unitBlockMerge f U_Y = 1_{f ⊗ U_Y}`: the mirror of
`rightUnitor_inv_mapId_blockUnitMerge_id`, with `unitBlockMerge f U_Y = χ⁻¹ ; ⊗(l°_f, r°_{U_Y})` (DAG node
`mathlib_pseudofunctor_left_unitor`).

Proof: `r°_{U_Y} = l°_{U_Y}` (`unitors_equal`), so `⊗(l°_f, r°_{U_Y}) = ⊗(l°_{(f,U_Y)})`, and Mathlib's `map₂_left_unitor` at
`(f, U_Y)` says `⊗(l°_{(f,U_Y)}) = χ_{(U_X,U_Y),(f,U_Y)} ; (ι_{X,Y} ▷ (f ⊗ U_Y)) ; l°_{f ⊗ U_Y}`; everything cancels. ∎ -/
@[reassoc]
theorem leftUnitor_inv_mapId_unitBlockMerge_id {X X' Y : B} (f : X ⟶ X') :
    (λ_ (f ⊗ₘ 𝟙 Y)).inv ≫ ((tensorFun B).mapId (X, Y)).inv ▷ (f ⊗ₘ 𝟙 Y) ≫
        (unitBlockMerge f (𝟙 Y)).hom =
      𝟙 (f ⊗ₘ 𝟙 Y) := by
  have h : (tensorFun B).map₂ ((λ_ f).hom ×ₘ (λ_ (𝟙 Y)).hom) =
      ((tensorFun B).mapComp (𝟙 X ×ₘ 𝟙 Y) (f ×ₘ 𝟙 Y)).hom ≫
        ((tensorFun B).mapId (X, Y)).hom ▷ (f ⊗ₘ 𝟙 Y) ≫ (λ_ (f ⊗ₘ 𝟙 Y)).hom :=
    (tensorFun B).map₂_left_unitor (f ×ₘ 𝟙 Y)
  simp only [unitBlockMerge, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  rw [← unitors_equal, h]
  simp

namespace DualPair

variable {L R : B} (p : DualPair L R)

/-- **Swallowtail (E) in cusp-free form**: for a dual pair `p = (L, R, e, c, α, β)` and a cusp `α'` on `L` such that
`(L, R, e, c, α', β)` is coherent, inserting `U_L ⊗ β` before `e` (with the unit constraint `ι⁻¹_{L,R}`) and following
with the cusp-free zigzag exchange `[split ▷ e] ; ζ_E^A ; (ζ_E^{A'})⁻¹ ; [split'⁻¹ ▷ e]` (the cells of
`Cattrace.ShadowDatum.zigzagEvExchange`: `split = tensorLeftSplit₅`, `split' = tensorRightSplit₅`) is inserting
`α' ⊗ U_R` before `e`: `l°_e⁻¹ ; ((ι⁻¹ ; (U_L ⊗ β)) ▷ e) ; [exchange] = l°_e⁻¹ ; ((ι⁻¹ ; (α' ⊗ U_R)) ▷ e)` as 2-cells
`e ⇒ (T_L ⊗ U_R) ⊙ e` (DAG node `lem_coherent_dual_pair_zigzag_ev`, the form `lem_shadow_triangle_rotation_lower`'s
step 4 uses). The cusp `α` of `p` itself plays no role.

Proof: `DualPair.insertTriangleEvR_eq_insertTriangleEvL (p.withCuspL α') h` reads, by definition (`withCuspL` changes
only `α`; `tensorLCuspR = ι⁻¹ ; (U_L ⊗ β) ; split`, `cuspLTensorR = ι⁻¹ ; (α' ⊗ U_R) ; split'`, and `ζ_E^A`, `ζ_E^{A'}` do
not mention the cusps), `l°_e⁻¹ ; ((ι⁻¹ ; (U_L ⊗ β) ; split) ▷ e) ; ζ_E^A = l°_e⁻¹ ; ((ι⁻¹ ; (α' ⊗ U_R) ; split') ▷ e) ; ζ_E^{A'}`.
Distribute the whiskering over the composites (`comp_whiskerRight`), compose both sides on the right with
`(ζ_E^{A'})⁻¹ ; (split'⁻¹ ▷ e)` and cancel `ζ_E^{A'} ; (ζ_E^{A'})⁻¹` and `(split' ▷ e) ; (split'⁻¹ ▷ e)`. ∎ -/
theorem insertCuspR_zigzagEv (α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev)
    (h : (p.withCuspL α').IsCoherent) :
    (λ_ p.ev).inv ≫
        (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ p.cuspR.hom)) ▷ p.ev ≫
        ((tensorLeftSplit₅ L (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev)
            (runit R)).hom ▷ p.ev ≫
          p.zetaEvR.hom ≫ p.zetaEvL.inv ≫
          (tensorRightSplit₅ (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L)
            R).inv ▷ p.ev) =
      (λ_ p.ev).inv ≫
        (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (α'.hom ×ₘ 𝟙 (𝟙 R))) ▷ p.ev := by
  have hE : (λ_ p.ev).inv ≫
        (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ p.cuspR.hom) ≫
          (tensorLeftSplit₅ L (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev)
            (runit R)).hom) ▷ p.ev ≫
        p.zetaEvR.hom =
      (λ_ p.ev).inv ≫
        (((tensorFun B).mapId (L, R)).inv ≫ (tensorFun B).map₂ (α'.hom ×ₘ 𝟙 (𝟙 R)) ≫
          (tensorRightSplit₅ (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L)
            R).hom) ▷ p.ev ≫
        p.zetaEvL.hom :=
    (p.withCuspL α').insertTriangleEvR_eq_insertTriangleEvL h
  simp only [comp_whiskerRight, Category.assoc] at hE ⊢
  rw [reassoc_of% hE]
  simp

/-- **Swallowtail (C) in cusp-free form**: for a dual pair `p = (L, R, e, c, α, β)` and a cusp `α'` on `L` coherent with
`β`, inserting `U_R ⊗ α'` after `c` (with the unit constraint `ι⁻¹_{R,L}`) and following with the cusp-free zigzag exchange
`[c ◁ split] ; ζ_C^{A'} ; (ζ_C^A)⁻¹ ; [c ◁ split'⁻¹]` (the cells of `Cattrace.ShadowDatum.zigzagCoevExchange`) is inserting
`β ⊗ U_L` after `c`: `r°_c⁻¹ ; (c ◁ (ι⁻¹ ; (U_R ⊗ α'))) ; [exchange] = r°_c⁻¹ ; (c ◁ (ι⁻¹ ; (β ⊗ U_L)))` as 2-cells
`c ⇒ c ⊙ (T_R ⊗ U_L)` (DAG node `lem_coherent_dual_pair_zigzag_coev`, the form `lem_shadow_triangle_rotation_lower`'s
step 7 uses).

Proof: `DualPair.insertTriangleCoevR_eq_insertTriangleCoevL (p.withCuspL α') h` reads, by definition
(`cuspRTensorL = ι⁻¹ ; (β ⊗ U_L) ; split'`, `tensorRCuspL = ι⁻¹ ; (U_R ⊗ α') ; split`),
`r°_c⁻¹ ; (c ◁ (ι⁻¹ ; (β ⊗ U_L) ; split')) ; ζ_C^A = r°_c⁻¹ ; (c ◁ (ι⁻¹ ; (U_R ⊗ α') ; split)) ; ζ_C^{A'}`. Distribute the
whiskering (`whiskerLeft_comp`), read the equation from right to left, compose on the right with `(ζ_C^A)⁻¹ ; (c ◁ split'⁻¹)`
and cancel. ∎ -/
theorem insertCuspR_zigzagCoev (α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev)
    (h : (p.withCuspL α').IsCoherent) :
    (ρ_ p.coev).inv ≫
        p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ α'.hom)) ≫
        (p.coev ◁ (tensorLeftSplit₅ R (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L)
            (lunit L)).hom ≫
          p.zetaCoevL.hom ≫ p.zetaCoevR.inv ≫
          p.coev ◁ (tensorRightSplit₅ (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R)
            L).inv) =
      (ρ_ p.coev).inv ≫
        p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 L))) := by
  have hC : (ρ_ p.coev).inv ≫
        p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (p.cuspR.hom ×ₘ 𝟙 (𝟙 L)) ≫
          (tensorRightSplit₅ (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R)
            L).hom) ≫
        p.zetaCoevR.hom =
      (ρ_ p.coev).inv ≫
        p.coev ◁ (((tensorFun B).mapId (R, L)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ α'.hom) ≫
          (tensorLeftSplit₅ R (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L) (p.ev ⊗ₘ 𝟙 L)
            (lunit L)).hom) ≫
        p.zetaCoevL.hom :=
    (p.withCuspL α').insertTriangleCoevR_eq_insertTriangleCoevL h
  simp only [whiskerLeft_comp, Category.assoc] at hC ⊢
  rw [reassoc_of% hC.symm]
  simp

end DualPair

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- **The unit axiom of the pseudonatural braiding at `(X, Y)`, both unit constraints absorbed** (DAG node
`mathlib_pseudonatural_transformation_unit_axiom` for `b`): `b_{(U_X,U_Y)} ; (b_{X,Y} ◁ ι_{Y,X}) ; r°_b = (ι_{X,Y} ▷ b_{X,Y}) ; l°_b`
as 2-cells `(U_X ⊗ U_Y) ⊙ b_{X,Y} ⇒ b_{X,Y}`: carrying the pair of unit 1-cells across `b` and absorbing it on either side by the
unit constraint of `⊗` and the unitor of `B` gives the same 2-cell. (G4's `braidNat_id_id` of `Cattrace.Paper.PenumbraBP7` is
the same axiom with `r°_b⁻¹` on the right side; that module imports this one through `Cattrace.Paper.ShadowUnitContractionLeft`,
so the axiom is derived here again.)

Proof: Mathlib's `StrongTrans.naturality_id` for the strong transformation `(braidEquiv B).hom : ⊗ ⇒ ⊗ ∘ swap` at the 0-cell
`(X, Y)` of `B × B`: `naturality (𝟙 (X, Y))` is `braidNat (𝟙 X) (𝟙 Y)` (the unit 1-cell of the product bicategory is the pair of
unit 1-cells), the source constraint `(tensorFun B).mapId (X, Y)` is `ι_{X,Y}`, and the target constraint is that of the composite
`swap.toPseudofunctor.comp (tensorFun B)`, `(tensorFun B).map₂Iso (swap.mapId (X, Y)) ≪≫ (tensorFun B).mapId (Y, X)`
(`Pseudofunctor.comp_mapId`), whose first factor is the identity because `swap` is strict (`eqToIso rfl`). So
`b_{(U_X,U_Y)} ; (b ◁ ι_{Y,X}) = (ι_{X,Y} ▷ b) ; l°_b ; r°_b⁻¹`; compose on the right with `r°_b`. ∎ -/
@[reassoc]
theorem braidNat_id_id_whiskerLeft_mapId_rightUnitor (X Y : B) :
    (braidNat (𝟙 X) (𝟙 Y)).hom ≫ braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom ≫
        (ρ_ (braid X Y)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom := by
  have e : ((braidTarget B (tensorFun B)).mapId (X, Y)).hom = ((tensorFun B).mapId (Y, X)).hom := by
    show (tensorFun B).map₂ (eqToHom rfl) ≫ ((tensorFun B).mapId (Y, X)).hom =
      ((tensorFun B).mapId (Y, X)).hom
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, Category.id_comp]
  have h := (braidEquiv B).hom.naturality_id (X, Y)
  rw [e] at h
  have h' : (braidNat (𝟙 X) (𝟙 Y)).hom ≫ braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := h
  rw [← Category.assoc, h']
  simp

/-- **An insertion on the left strand carried through the crossing**: for a 2-cell `δ : U_X ⇒ t` of `B(X, X)`,
`l°_b⁻¹ ; ((ι⁻¹_{X,Y} ; (δ ⊗ 1)) ▷ b_{X,Y}) ; b_{(t,U_Y)} = r°_b⁻¹ ; (b_{X,Y} ◁ (ι⁻¹_{Y,X} ; (1 ⊗ δ)))` as 2-cells `b_{X,Y} ⇒ b_{X,Y} ⊙ (U_Y ⊗ t)`:
`δ` inserted on the strand `X` before the crossing and carried through it by the pseudonaturality 2-cell `b_{(t,U_Y)}` is `δ`
inserted on the strand `X` after the crossing (step 3 of `lem_shadow_triangle_rotation_lower`, with `δ = △`; the mirror of
G3's `(t2°)` in `Cattrace.Paper.ShadowTriangleRotationUpper`, which inserts on the right strand).

Proof: the naturality of the pseudonaturality 2-cells of `b` in 2-cells (`braidNat_natural` at `δ ⊗ 1`, DAG node
`lem_braiding_naturality_2cell_natural`): `((δ ⊗ 1) ▷ b) ; b_{(t,U_Y)} = b_{(U_X,U_Y)} ; (b ◁ (1 ⊗ δ))`; then the unit axiom
`braidNat_id_id_whiskerLeft_mapId_rightUnitor` solved for `b_{(U_X,U_Y)} = (ι ▷ b) ; l°_b ; r°_b⁻¹ ; (b ◁ ι⁻¹)`, and the
cancellations `(ι⁻¹ ▷ b) ; (ι ▷ b)`, `l°⁻¹ ; l°`. ∎ -/
theorem lunitInv_insertLeft_comp_braidNat_hom {X Y : B} {t : X ⟶ X} (δ : 𝟙 X ⟶ t) :
    (λ_ (braid X Y)).inv ≫
        (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 Y))) ▷ braid X Y ≫
        (braidNat t (𝟙 Y)).hom =
      (ρ_ (braid X Y)).inv ≫
        braid X Y ◁ (((tensorFun B).mapId (Y, X)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ δ)) := by
  have hu : (braidNat (𝟙 X) (𝟙 Y)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv ≫
        braid X Y ◁ ((tensorFun B).mapId (Y, X)).inv := by
    rw [← cancel_mono (braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom ≫ (ρ_ (braid X Y)).hom),
      braidNat_id_id_whiskerLeft_mapId_rightUnitor]
    simp
  rw [comp_whiskerRight, Category.assoc, braidNat_natural, hu]
  simp

/-- **An insertion on the left strand carried back through the crossing**: for a 2-cell `δ : U_Y ⇒ t` of `B(Y, Y)`,
`r°_b⁻¹ ; (b_{X,Y} ◁ (ι⁻¹_{Y,X} ; (δ ⊗ 1))) ; b_{(U_X,t)}⁻¹ = l°_b⁻¹ ; ((ι⁻¹_{X,Y} ; (1 ⊗ δ)) ▷ b_{X,Y})` as 2-cells
`b_{X,Y} ⇒ (U_X ⊗ t) ⊙ b_{X,Y}`: `δ` inserted on the strand `Y` after the crossing and carried back by the inverse pseudonaturality
2-cell is `δ` inserted on the strand `Y` before the crossing (step 5 of `lem_shadow_triangle_rotation_lower`, with `δ = △'_coh`;
the mirror of G3's `(t4°)`).

Proof: `braidNat_natural_inv` at `1 ⊗ δ`: `(b ◁ (δ ⊗ 1)) ; b_{(U_X,t)}⁻¹ = b_{(U_X,U_Y)}⁻¹ ; ((1 ⊗ δ) ▷ b)`; the unit axiom
`braidNat_id_id_whiskerLeft_mapId_rightUnitor` solved for `b_{(U_X,U_Y)}⁻¹ = (b ◁ ι) ; r°_b ; l°_b⁻¹ ; (ι⁻¹ ▷ b)`; and the
cancellations `(b ◁ ι⁻¹) ; (b ◁ ι)`, `r°⁻¹ ; r°`. ∎ -/
theorem runitInv_insertLeft_comp_braidNat_inv {X Y : B} {t : Y ⟶ Y} (δ : 𝟙 Y ⟶ t) :
    (ρ_ (braid X Y)).inv ≫
        braid X Y ◁ (((tensorFun B).mapId (Y, X)).inv ≫ (tensorFun B).map₂ (δ ×ₘ 𝟙 (𝟙 X))) ≫
        (braidNat (𝟙 X) t).inv =
      (λ_ (braid X Y)).inv ≫
        (((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ δ)) ▷ braid X Y := by
  have hu : (braidNat (𝟙 X) (𝟙 Y)).inv =
      braid X Y ◁ ((tensorFun B).mapId (Y, X)).hom ≫ (ρ_ (braid X Y)).hom ≫ (λ_ (braid X Y)).inv ≫
        ((tensorFun B).mapId (X, Y)).inv ▷ braid X Y := by
    rw [← cancel_epi (braidNat (𝟙 X) (𝟙 Y)).hom, Iso.hom_inv_id,
      braidNat_id_id_whiskerLeft_mapId_rightUnitor_assoc]
    simp
  rw [whiskerLeft_comp, Category.assoc, braidNat_natural_inv, hu]
  simp

end BraidedMonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- **Step 2, insertion after `M` moved to the crossing**: `⊗(r°_M⁻¹ ; (M ◁ △), 1) ; (t1) = r°⁻¹_{M ⊗ 1} ; ((M ⊗ 1) ◁ (ι⁻¹_{A,A'} ; (△ ⊗ 1)))`
as 2-cells `M ⊗ 1 ⇒ (M ⊗ 1) ⊙ (T ⊗ 1)`, where `(t1) = (tensorRightComp M T A')⁻¹` splits `(M ⊙ T) ⊗ 1`. Proof:
`⊗(r°_M⁻¹ ; (M ◁ △), 1) = ⊗(r°_M⁻¹, 1) ; ⊗(M ◁ △, 1)` (`map₂_mkHom_comp_id`); the second factor passes `(t1)` by the
naturality of the tensorator in its second 1-cell (`tensorRightComp_inv_natural_right`), becoming `(M ⊗ 1) ◁ (△ ⊗ 1)` after
`(tensorRightComp M U_A A')⁻¹`; and `⊗(r°_M⁻¹, 1) ; (tensorRightComp M U_A A')⁻¹ = r°⁻¹_{M ⊗ 1} ; ((M ⊗ 1) ◁ ι⁻¹)`
(G1's `tensorRightComp_inv_unit_right`, `Cattrace.Bicategory.Monoidal.TensoratorUnitCells`). ∎ -/
theorem rotation_step_insertAfter :
    (tensorFun B).map₂ (((ρ_ M).inv ≫ M ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorRightComp M d.T d.dual).inv =
      (ρ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))) := by
  rw [← map₂_mkHom_comp_id, Category.assoc, tensorRightComp_inv_natural_right,
    ← Category.assoc, tensorRightComp_inv_unit_right, whiskerLeft_comp, Category.assoc]

/-- **Step 3, through the crossing**: `l°_b⁻¹ ; ((ι⁻¹_{A,A'} ; (△ ⊗ 1)) ▷ b) ; b_{(T,1)} = r°_b⁻¹ ; (b ◁ (ι⁻¹_{A',A} ; (1 ⊗ △)))` as
2-cells `b ⇒ b ⊙ (1 ⊗ T)`, `b = b_{A,A'}`: the triangle inserted before the crossing and carried through it by the
pseudonaturality 2-cell `(t2) = b_{(T,1)}` is the triangle inserted after the crossing. Proof:
`lunitInv_insertLeft_comp_braidNat_hom` at `δ = △` (the naturality of the pseudonaturality 2-cells in 2-cells and the unit
axiom of `b`). ∎ -/
theorem rotation_step_crossing :
    (λ_ (braid A d.dual)).inv ≫
        (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))) ▷ braid A d.dual ≫
        (braidNat d.T (𝟙 d.dual)).hom =
      (ρ_ (braid A d.dual)).inv ≫
        braid A d.dual ◁ (((tensorFun B).mapId (d.dual, A)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.hom)) :=
  lunitInv_insertLeft_comp_braidNat_hom d.triangle.hom

/-- `zigzagEvExchange d` unfolded: `[split ▷ E'] ; ζ_E^A ; (ζ_E^{A'})⁻¹ ; [split'⁻¹ ▷ E']` (by definition). -/
theorem zigzagEvExchange_hom :
    (zigzagEvExchange d).hom =
      (tensorLeftSplit₅ d.dual (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
          (runit A)).hom ▷ d.ev ≫
        d.toOneDualizableData.toDualPair.zetaEvR.hom ≫
        d.toOneDualizableData.toDualPair.zetaEvL.inv ≫
        (tensorRightSplit₅ (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev) (assocInv d.dual A d.dual)
          (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual) A).inv ▷ d.ev :=
  rfl

/-- **Step 4, zigzag exchange at `E'`**: for a cusp `t'` on `A'` coherent with `△`,
`l°⁻¹_{E'} ; ((ι⁻¹_{A',A} ; (1 ⊗ △)) ▷ E') ; (t3) = l°⁻¹_{E'} ; ((ι⁻¹_{A',A} ; (t' ⊗ 1)) ▷ E')` as 2-cells `E' ⇒ (T' ⊗ 1) ⊙ E'`, with
`(t3) = zigzagEvExchange d` the cusp-free part of Swallowtail (E). Proof: `zigzagEvExchange_hom` and
`DualPair.insertCuspR_zigzagEv` for the dual pair `(A', A, E', C', △', △)` of the datum (`toDualPair`) and the cusp `t'`
(`toDualPair_withTriangleDual`: the coherent pair is `p.withCuspL t'`). ∎ -/
theorem rotation_step_zigzagEv (t' : 𝟙 d.dual ≅ d.TDual)
    (h : (d.toOneDualizableData.withTriangleDual t').toDualPair.IsCoherent) :
    (λ_ d.ev).inv ≫
        (((tensorFun B).mapId (d.dual, A)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.hom)) ▷ d.ev ≫
        (zigzagEvExchange d).hom =
      (λ_ d.ev).inv ≫
        (((tensorFun B).mapId (d.dual, A)).inv ≫
          (tensorFun B).map₂ (t'.hom ×ₘ 𝟙 (𝟙 A))) ▷ d.ev := by
  rw [zigzagEvExchange_hom]
  exact d.toOneDualizableData.toDualPair.insertCuspR_zigzagEv t' h

/-- **Step 5, back through the crossing**: `r°_b⁻¹ ; (b ◁ (ι⁻¹_{A',A} ; (t' ⊗ 1))) ; b_{(1,T')}⁻¹ = l°_b⁻¹ ; ((ι⁻¹_{A,A'} ; (1 ⊗ t')) ▷ b)`
as 2-cells `b ⇒ (1 ⊗ T') ⊙ b`: the triangle of `A'` inserted after the crossing and carried back by `(t4) = b_{(1,T')}⁻¹` is
the triangle of `A'` inserted before the crossing. Proof: `runitInv_insertLeft_comp_braidNat_inv` at `δ = t'`
(`braidNat_natural_inv` and the unit axiom of `b`). ∎ -/
theorem rotation_step_crossing_back (t' : 𝟙 d.dual ≅ d.TDual) :
    (ρ_ (braid A d.dual)).inv ≫
        braid A d.dual ◁ (((tensorFun B).mapId (d.dual, A)).inv ≫
          (tensorFun B).map₂ (t'.hom ×ₘ 𝟙 (𝟙 A))) ≫
        (braidNat (𝟙 A) d.TDual).inv =
      (λ_ (braid A d.dual)).inv ≫
        (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ▷ braid A d.dual :=
  runitInv_insertLeft_comp_braidNat_inv t'.hom

/-- **Step 6, past `M`**: `r°⁻¹_{M ⊗ 1} ; ((M ⊗ 1) ◁ (ι⁻¹_{A,A'} ; (1 ⊗ t'))) ; (t5) = l°⁻¹_{M ⊗ 1} ; ((ι⁻¹_{A,A'} ; (1 ⊗ t')) ▷ (M ⊗ 1))` as
2-cells `M ⊗ 1 ⇒ (1 ⊗ T') ⊙ (M ⊗ 1)`, with `(t5) = (blockInterchange M T')⁻¹ = blockUnitMerge M T' ; (unitBlockMerge M T')⁻¹`:
the triangle of `A'` inserted after `M ⊗ 1` and interchanged past it is the triangle inserted before `M ⊗ 1`. Proof:
`(M ⊗ 1) ◁ (1 ⊗ t')` passes `blockUnitMerge` by its naturality in the second block (`blockUnitMerge_natural_right`),
leaving `blockUnitMerge M U_{A'}`, which with `r°⁻¹ ; ((M ⊗ 1) ◁ ι⁻¹)` is the identity
(`rightUnitor_inv_mapId_blockUnitMerge_id`); so the left side is `⊗(1_M, t') ; (unitBlockMerge M T')⁻¹`. On the right,
`(1 ⊗ t') ▷ (M ⊗ 1) = unitBlockMerge M U_{A'} ; ⊗(1_M, t') ; (unitBlockMerge M T')⁻¹` (`unitBlockMerge_natural_right`), and
`l°⁻¹ ; (ι⁻¹ ▷ (M ⊗ 1)) ; unitBlockMerge M U_{A'} = 1` (`leftUnitor_inv_mapId_unitBlockMerge_id`). ∎ -/
theorem rotation_step_pastM (t' : 𝟙 d.dual ≅ d.TDual) :
    (ρ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ≫
        (blockInterchange M d.TDual).inv =
      (λ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫
        (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ▷ (M ⊗ₘ 𝟙 d.dual) := by
  have hu : (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom) ▷ (M ⊗ₘ 𝟙 d.dual) =
      ((unitBlockMerge M (𝟙 d.dual)).hom ≫ (tensorFun B).map₂ (𝟙 M ×ₘ t'.hom)) ≫
        (unitBlockMerge M d.TDual).inv := by
    rw [Iso.eq_comp_inv]
    exact unitBlockMerge_natural_right M t'.hom
  simp only [blockInterchange, Iso.trans_inv, Iso.symm_inv]
  rw [whiskerLeft_comp, Category.assoc, blockUnitMerge_natural_right_assoc,
    rightUnitor_inv_mapId_blockUnitMerge_id_assoc, comp_whiskerRight, hu]
  simp only [Category.assoc]
  rw [leftUnitor_inv_mapId_unitBlockMerge_id_assoc]

/-- `zigzagCoevExchange d` unfolded: `[C' ◁ split] ; ζ_C^{A'} ; (ζ_C^A)⁻¹ ; [C' ◁ split'⁻¹]` (by definition). -/
theorem zigzagCoevExchange_hom :
    (zigzagCoevExchange d).hom =
      d.coev ◁ (tensorLeftSplit₅ A (runitInv d.dual) (𝟙 d.dual ⊗ₘ d.coev) (assocInv d.dual A d.dual)
          (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)).hom ≫
        d.toOneDualizableData.toDualPair.zetaCoevL.hom ≫
        d.toOneDualizableData.toDualPair.zetaCoevR.inv ≫
        d.coev ◁ (tensorRightSplit₅ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev)
          (runit A) d.dual).inv :=
  rfl

/-- **Step 7, zigzag exchange at `C'`**: for a cusp `t'` on `A'` coherent with `△`,
`r°⁻¹_{C'} ; (C' ◁ (ι⁻¹_{A,A'} ; (1 ⊗ t'))) ; (t6) = r°⁻¹_{C'} ; (C' ◁ (ι⁻¹_{A,A'} ; (△ ⊗ 1)))` as 2-cells `C' ⇒ C' ⊙ (T ⊗ 1)`, with
`(t6) = zigzagCoevExchange d` the cusp-free part of Swallowtail (C). Proof: `zigzagCoevExchange_hom` and
`DualPair.insertCuspR_zigzagCoev` for the dual pair of the datum and the cusp `t'`. ∎ -/
theorem rotation_step_zigzagCoev (t' : 𝟙 d.dual ≅ d.TDual)
    (h : (d.toOneDualizableData.withTriangleDual t').toDualPair.IsCoherent) :
    (ρ_ d.coev).inv ≫
        d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ≫
        (zigzagCoevExchange d).hom =
      (ρ_ d.coev).inv ≫
        d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))) := by
  rw [zigzagCoevExchange_hom]
  exact d.toOneDualizableData.toDualPair.insertCuspR_zigzagCoev t' h

/-- **Step 8, insertion before `M`**: `l°⁻¹_{M ⊗ 1} ; ((ι⁻¹_{A,A'} ; (△ ⊗ 1)) ▷ (M ⊗ 1)) ; (t7) = ⊗(l°_M⁻¹ ; (△ ▷ M), 1)` as 2-cells
`M ⊗ 1 ⇒ (T ⊙ M) ⊗ 1`, where `(t7) = tensorRightComp T M A'` merges `(T ⊗ 1) ⊙ (M ⊗ 1)` (the mirror of step 2). Proof:
`(△ ⊗ 1) ▷ (M ⊗ 1)` passes `(t7)` by the naturality of the tensorator in its first 1-cell (`tensorRightComp_natural_left`),
becoming `⊗(△ ▷ M, 1)` after `tensorRightComp U_A M A'`; and `l°⁻¹ ; (ι⁻¹ ▷ (M ⊗ 1)) = ⊗(l°_M⁻¹, 1) ; (tensorRightComp U_A M A')⁻¹`
(G1's `tensorRightComp_inv_unit`, `TensoratorUnitCells`); finally `⊗(l°_M⁻¹, 1) ; ⊗(△ ▷ M, 1) = ⊗(l°_M⁻¹ ; (△ ▷ M), 1)`. ∎ -/
theorem rotation_step_insertBefore :
    (λ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫
        (((tensorFun B).mapId (A, d.dual)).inv ≫
          (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))) ▷ (M ⊗ₘ 𝟙 d.dual) ≫
        (tensorRightComp d.T M d.dual).hom =
      (tensorFun B).map₂ (((λ_ M).inv ≫ d.triangle.hom ▷ M) ×ₘ 𝟙 (𝟙 d.dual)) := by
  rw [comp_whiskerRight, Category.assoc, tensorRightComp_natural_left, ← Category.assoc,
    ← Category.assoc, ← tensorRightComp_inv_unit M d.dual]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [map₂_mkHom_comp_id]

/-- The zigzag transport unfolded into its seven cells glued by `⊗≫`: the two `eqToIso`s of its definition are identities
(`shadowFunctor_lower_obj` holds by `rfl`, so `eqToHom_refl` applies), and `≪⊗≫` is `⊗≫` on the `hom`s. -/
theorem zigzagTransport_hom_eq :
    (zigzagTransport d M).hom =
      d.coev ◁ ((tensorRightComp M d.T d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
      d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat d.T (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
      d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagEvExchange d).hom)) ⊗≫
      d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
      d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
      (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
      d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
  rw [zigzagTransport]
  simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, eqToIso.hom, eqToIso.inv, Category.assoc]
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- **Steps 1-8: the rotation identity with the zigzag transport in place of `γ'`**:
`Sh(r°_M⁻¹ ; (M ◁ △)) ; γ°_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as 2-cells `Sh(M) ⇒ Sh(T ⊙ M)`, where `γ°_M = zigzagTransport d M`
(DAG node `lem_shadow_triangle_rotation_lower`, steps 1-8; the module docstring).

Proof. Step 1: by the strictification theorem (`OneDualizableData.exists_triangleDual_isCoherent`,
`pstragowski_thm_strictification_for_dual_pairs`) there is a cusp `t' : U_{A'} ≅ T'` such that `(A', A, E', C', t', △)` is a
coherent dual pair; nothing in the statement involves `△'`, so `t'` is used in place of it. Then `Sh` is unfolded
(`shadowFunctor_lower_map`) and `γ°_M` into its seven cells (`zigzagTransport_hom_eq`), and the inserted triangle is carried
around the loop by the seven one-cell identities of steps 2-8 (`rotation_step_insertAfter`, `_crossing`, `_zigzagEv`,
`_crossing_back`, `_pastM`, `_zigzagCoev`, `_insertBefore`), each applied to the cell `(tᵢ)` it concerns; between two
applications the whiskered 2-cells are rebracketed by the coherence of `B` (`bicategory`: the two sides differ only by
associators and unitors and by which 1-cells the cells are whiskered with). ∎ -/
theorem triangleRotation_zigzag :
    (shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (zigzagTransport d M).hom =
      (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) := by
  obtain ⟨t', ht'⟩ : ∃ t' : 𝟙 d.dual ≅ d.TDual,
      (d.toOneDualizableData.withTriangleDual t').toDualPair.IsCoherent :=
    d.toOneDualizableData.exists_triangleDual_isCoherent
  rw [shadowFunctor_lower_map, shadowFunctor_lower_map, zigzagTransport_hom_eq]
  calc d.coev ◁ ((tensorFun B).map₂ (((ρ_ M).inv ≫ M ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) ≫
        (d.coev ◁ ((tensorRightComp M d.T d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat d.T (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagEvExchange d).hom)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)))
      = d.coev ◁ (((tensorFun B).map₂ (((ρ_ M).inv ≫ M ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M d.T d.dual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat d.T (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagEvExchange d).hom)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        simp only [bicategoricalComp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = d.coev ◁ (((ρ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)))) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat d.T (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagEvExchange d).hom)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_insertAfter]
    _ = d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((λ_ (braid A d.dual)).inv ≫ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))) ▷ braid A d.dual ≫ (braidNat d.T (𝟙 d.dual)).hom) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagEvExchange d).hom)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((ρ_ (braid A d.dual)).inv ≫ braid A d.dual ◁ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.hom))) ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (zigzagEvExchange d).hom)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_crossing]
    _ = d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((λ_ d.ev).inv ≫ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.hom)) ▷ d.ev ≫ (zigzagEvExchange d).hom))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ ((λ_ d.ev).inv ≫ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (t'.hom ×ₘ 𝟙 (𝟙 A))) ▷ d.ev))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) d.TDual).inv ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_zigzagEv d t' ht']
    _ = d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((ρ_ (braid A d.dual)).inv ≫ braid A d.dual ◁ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (t'.hom ×ₘ 𝟙 (𝟙 A))) ≫ (braidNat (𝟙 A) d.TDual).inv) ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (((λ_ (braid A d.dual)).inv ≫ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ▷ braid A d.dual) ▷ d.ev)) ⊗≫
        d.coev ◁ ((blockInterchange M d.TDual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_crossing_back]
    _ = d.coev ◁ (((ρ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ≫ (blockInterchange M d.TDual).inv) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = d.coev ◁ (((λ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ▷ (M ⊗ₘ 𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        (zigzagCoevExchange d).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_pastM]
    _ = ((ρ_ d.coev).inv ≫ d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ t'.hom)) ≫ (zigzagCoevExchange d).hom) ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = ((ρ_ d.coev).inv ≫ d.coev ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)))) ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((tensorRightComp d.T M d.dual).hom ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_zigzagCoev d t' ht']
    _ = d.coev ◁ (((λ_ (M ⊗ₘ 𝟙 d.dual)).inv ≫ (((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual))) ▷ (M ⊗ₘ 𝟙 d.dual) ≫ (tensorRightComp d.T M d.dual).hom) ▷ (braid A d.dual ≫ d.ev)) := by
        bicategory
    _ = d.coev ◁ ((tensorFun B).map₂ (((λ_ M).inv ≫ d.triangle.hom ▷ M) ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) := by
        rw [rotation_step_insertBefore]

/-- **(ZZ) The triangle 2-cell slides around the loop past `M`** (DAG node `lem_shadow_triangle_rotation_lower`,
first claim): `Sh(r°_M⁻¹ ; (M ◁ △)) ; γ'_M = Sh(l°_M⁻¹ ; (△ ▷ M))` as 2-cells `Sh(M) ⇒ Sh(T ⊙ M)` of `B(I, I)`, for
a lower one-sided dualizability datum `d` with its two triangle 2-cells and `M : A ⟶ A`. Here `Sh = shadowFunctor d`,
`△ = d.triangle`, `T = d.T` and `γ'_M = gammaPrime d M`. The proof (the module docstring, steps 1-9) replaces `△'`
by the cusp coherent with `△` (Pstrągowski's strictification theorem), carries the inserted triangle around the
loop through the crossing (pseudonaturality of `b`), the Swallowtail zigzag at `E'`, back through the crossing,
past `M` (interchange), the Swallowtail zigzag at `C'` and the unit constraints — which is the zigzag transport
`zigzagTransport d M` — and uses `zigzagTransport_eq_gammaPrime`. The paper covers this region of Figure 6.15 by
"naturality of the monoidal symmetry map and the unit maps" (line 1111). -/
theorem triangleRotation :
    (shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) ≫ (gammaPrime d M).hom =
      (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) := by
  rw [← zigzagTransport_eq_gammaPrime]
  exact triangleRotation_zigzag d M

/-- **(ZZ') The mirror rotation** (DAG node `lem_shadow_triangle_rotation_lower`, second claim):
`Sh(l°_M⁻¹ ; (△ ▷ M)) ; γ''_M = Sh(r°_M⁻¹ ; (M ◁ △))` as 2-cells `Sh(M) ⇒ Sh(M ⊙ T)`, with
`γ''_M = gammaDoublePrime d M`. Proof: step 9 of the module docstring — precompose the identity of step 8
(`Sh(r°_M⁻¹ ; (M ◁ △)) ; zigzagTransport d M = Sh(l°_M⁻¹ ; (△ ▷ M))`) with
`(zigzagTransport d M).inv = (gammaDoublePrime d M).hom` (`zigzagTransport_inv_eq_gammaDoublePrime`). -/
theorem triangleRotation' :
    (shadowFunctor d).map ((λ_ M).inv ≫ d.triangle.hom ▷ M) ≫ (gammaDoublePrime d M).hom =
      (shadowFunctor d).map ((ρ_ M).inv ≫ M ◁ d.triangle.hom) := by
  rw [← zigzagTransport_inv_eq_gammaDoublePrime, ← triangleRotation_zigzag d M, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end ShadowDatum

end Cattrace
