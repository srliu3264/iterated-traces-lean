import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Opening4
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Gamma1SlotRNatural
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Gamma2SlotRNatural
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.DualTriangleBridge
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.Final

/-!
# The right composite of the umbra square equals the 3-fold twisting map

DAG node `lem_right_composite_eq_3_fold_twisting` (Campbell–Ponto, *Iterated traces in 2-categories and Lie algebras*,
proof of Theorem 6.18, lines 1265-1292: "the right composite ... is similar"; the paper draws no figure for this
side, its diagram is the mirror image of Figure 7.2, `fig:compare_3_shadows`). Statement: for `M, N, P ∈ B(A, A)` the
right column of the umbra axiom `eq:big_square` (`def_umbra`; the field `Umbra.big_square`, stated for the penumbra of
Theorem 6.18 as `Cattrace.UmbraOfSymmetricMonoidal.big_square` in `Cattrace.Paper.UmbraOfSymmetricMonoidalData`),

  `⟨⟨a_B⟩ ; κ_csh^{(M, N ⊙ P)} ; (id_{⟨M⟩} ⊙ θ'_{N,P}) ; γ_{⟨M⟩, ⟨⟨P ⊙ N⟩⟩} ; λ_esh^{(P ⊙ N, M)} ; ⟨a_B⟩⟩`,

equals the 3-fold twisting map `τ_{M,N,P} = threeFoldTwistingMap (data A) M N P` of `def_3_fold_twisting_map`
(`Cattrace.Paper.ThreeFoldTwistingMap`) as maps `⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨P ⊙ (N ⊙ M)⟩⟩` in `T = B(I, I)`.

The composite is written exactly as the right side of `big_square` is (same bracketing, the same names
`PenumbraFunctorsB.csh/sh/dsh/esh`, `PenumbraMapsB.kappa_csh`, `PenumbraMapsB.lambda_esh`, the monoidal operations
of `T` by name, `γ = (β_ _ _).hom` of `Cattrace.EndMonoidal`), with one abbreviation unfolded: the shadow
isomorphism `θ'_{N,P}` of the second shadow `⟨⟨−⟩⟩` is `ShadowDatum.thetaUpper` at the upper datum
`(data A).upperShadowDatum` of `def_triangle_star`, which is what `thetaDsh data N P` of
`Cattrace.Paper.UmbraOfSymmetricMonoidalData` abbreviates (an `abbrev`; the implicit arguments `Y₁`, `Y₂` of
`whiskerLeft` are fixed to the column's `⟨⟨−⟩⟩`-forms, so that `rw` with this theorem matches the column through the
abbrev). That module is not imported here, so that it can import this module and its left twin
`leftComposite_eq_threeFoldTwistingMap` (`Cattrace.Paper.LeftCompositeEqThreeFoldTwisting`,
`lem_left_composite_eq_3_fold_twisting`, the same variables) and prove `big_square` by rewriting both columns to `τ`;
the source and target of the composite are those of `τ`.

The theorem is proved from the parts `Frames`, `SlotMaps`, `Gamma1SlotRNatural`, `Gamma2SlotRNatural`, `Bridges`, `Opening1`-`Opening4`
of this module and the landed right pentagon instance (`lem_compare_3_shadows_pentagon_right`), with two regions of the chase stated as
the named sorry theorems of their own nodes: `rightComposite_straightening_bridge` (`StraighteningBridge`,
`lem_right_composite_straightening_bridge`) and `rightComposite_dual_triangle` (`DualTriangleBridge`,
`lem_right_composite_dual_triangle_bridge`); the slot-generic decomposition `lem_slot_generic_cells_decompose`
(`Cattrace.Bicategory.Monoidal.SlotGenericCells`) is a node of its own.
-/

universe w v u

open CategoryTheory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal MonoidalCategory

namespace Cattrace

open MonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  (data : ∀ A : B, TwoDualizableData A)

/-- **The right composite of `eq:big_square` is the 3-fold twisting map** (DAG node
`lem_right_composite_eq_3_fold_twisting`; Campbell–Ponto, proof of Theorem 6.18, lines 1265-1292, the mirror image of
Figure 7.2). For `M, N, P : A ⟶ A`,
`⟨⟨a_{M,N,P}⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_{⟨M⟩, ⟨⟨P ⊙ N⟩⟩} ; λ_esh(P ⊙ N, M) ; ⟨a_{P,N,M}⟩⟩ = τ_{M,N,P}`,
where `⟨⟨−⟩ = csh`, `⟨−⟩ = sh`, `⟨⟨−⟩⟩ = dsh`, `⟨−⟩⟩ = esh` are the penumbra functors (`PenumbraFunctorsB`),
`κ_csh = kappa_csh` (the map (H) of `def_penumbra_maps_B`, `[H1]-[H5]`: `tensorRightComp⁻¹`, `λ⁻¹`, `(syllepsis A A*)⁻¹`,
`ρ⁻¹`, `evUnit`), `λ_esh = lambda_esh` ((G), `[G1]-[G6]`: `coevCounit`, `λ`, `tensorRightMerge`, `(braidNat (𝟙 A*) _)⁻¹`,
`syllepsis A* A`, `evDualCounit`), `θ' = ShadowDatum.thetaUpper` at `(data A).upperShadowDatum` (the shadow
isomorphism of `⟨⟨−⟩⟩`, `lem_dual_shadow`, `thetaDsh` of `UmbraOfSymmetricMonoidalData`: `thetaInsert ≪≫ gammaUpper ≪≫
thetaRemove`, `thetaUpper_eq`), `γ = (β_ _ _).hom =
unitEndSymmetry` the Eckmann–Hilton symmetry of `T = B(I, I)` (`Cattrace.EndMonoidal.braiding_hom_def`), and
`τ = threeFoldTwistingMap (data A) M N P = twistStage1.hom ≫ gamma1.hom ≫ twistStage3 ≫ gamma2.hom ≫ twistStage5.hom`
(`δδ ; γ₁ ; (P_C)² ; γ₂ ; ε⁻¹`, `Cattrace.Paper.ThreeFoldTwistingMap`). The last factor, which `def_umbra` writes
`⟨a_B⟩⟩`, is the associator `a_{P,N,M} : (P ⊙ N) ⊙ M ⇒ P ⊙ (N ⊙ M)` of `B(A, A)` carried by `⟨−⟩⟩`.

**Proof** (the node's steps 1-15; the regions (F1')-(F19') of the mirror figure, read in the word model of
`NecklaceMoves`: every triangle `T_A`, `T*_A` on a strand is the factor `X_T`, `X_{T*}`, `Y_T`, `Y_{T*}`, boxes
separated by the splittings `tensorRightComp`/`tensorLeftComp` of `− ⊗ U`, `U ⊗ −`).

1. *Dictionary.* The mirror figure has the nodes of Figure 7.2 with `(C, E, △_A, θ)` replaced by `(E*, C*, △*_A, θ')`;
   labels `△`, `△*`, `△⁻¹`, `(△*)⁻¹` are the triangle 2-cells `d.triangle`, `d.triangleStarIso` inserted or removed on
   a strand segment (`thetaInsert`/`thetaRemove` forms), `P_C` is `pairCancel d.coevDual d.coev d.coevCounit` followed
   by the unitor, carried by `− ⊗ Z`/`Z ⊗ −` when strands pass (`triangleAdjunction`, `lem_triangle_dual_pair`), `C_E` the
   unit `evUnit` likewise, `δ = twistDelta` (`△(△*)`), and `γ` either `unitEndSymmetry` (two closed blocks) or a
   rearrangement of constraint cells (`braidNat`, `assocNat`, unitor naturalities, tensorators, hexagons, `syllepsis`),
   compared with `unitEndSymmetry` only through `unitEndSymmetry_eq_stack_tau_unstack`
   (`lem_unit_endomorphism_symmetry_via_braiding`).
2. *The right composite* is the path `B9 → B9' → Z2' → Z3' → Y3' → X5' → X4' → Y6' → Y6`: `⟨⟨a⟩`, `κ_csh(M, N ⊙ P)`
   inserting `b ⊙ E_6 ⊙ E*_y ⊙ b'` between `X_M` and `X_{N ⊙ P}`, `S ◁ θ'_{N,P}` with `S = ⟨M⟩` fixed (`(θ'1)` insertion of
   `△*_A` between `N` and `P`, `(θ'2) = gammaUpper` the upper rearrangement `κ'(N,P) ; σ' ; κ'(P,N)⁻¹` =
   `shadowTransportIso⁻¹ ≪≫ gammaMirror ≪≫ shadowTransportIso`, `(θ'3)` its removal between `P` and `N`),
   `γ_T = unitEndSymmetry ⟨M⟩ ⟨⟨P ⊙ N⟩⟩`, `λ_esh(P ⊙ N, M)`, `⟨a_{P,N,M}⟩⟩`.
3. *τ* is the path `B9 → C1 → C2 → C4 → C5 ← Y6` with `B9 → C1` split as `B9 →(△*)△(△*) B1' →△ C1` and `C2 → C4` as
   `C2 →P_C C3' →P_C C4` (`twistStage3a`, `twistStage3b` in the other order, immaterial by (F8')); `Y6 → C5` is
   `ε = (△*)△` (`twistStage5⁻¹`: `twistTStarRemove`, `twistTRemove`, `tensorLeftComp₃`); the claim is equivalent to
   `R ; ε = δδ ; γ₁ ; (P_C)² ; γ₂` since `ε` is invertible (`d.triangle`, `d.triangleStarIso`).
4. *The two associators disappear* in the reading with the boxes separate: `⟨⟨a_{M,N,P}⟩ ; [H1] ; (X_M ◁ φ⁻¹_{N,P})` is
   the three-fold splitting followed by the associator of `B` (`tensorRightMerge_assoc`,
   `lem_tensor_interchange_unit_strand_assoc`, the associativity of `(tensorFun B).mapComp`), and dually at the end for
   `U ⊗ −` (`tensorLeftComp₃`, the mirror statement by the same proof); both are absorbed by `mathlib_bicategory_coherence`.
5. *Three triangles commute by definition* ((F1') `δδ` against `(△*)△(△*) ; △`: the two triangle 2-cells on disjoint
   factors of `U_A ⊙ U_A` commute, `whisker_exchange`; (F4'); (F8') the two `pairCancel`s on disjoint pairs commute).
6. *Four squares by the interchange law and the naturality of the splittings* ((F3'), (F7'), (F11'), (F17'):
   `whisker_exchange`, `(tensorFun B).mapComp` natural in its arguments (`lem_tensorator_natural`), `braidNat_natural`,
   the naturality of `α_`, `λ_`, `ρ_`).
7. *Three squares by the naturality of `γ_T` in its second argument* ((F9'), (F12'), (F14'):
   `unitEndSymmetry_naturality_right`, (N) of `lem_unit_endomorphism_symmetric_monoidal`; here `θ'` acts on the second
   factor and `γ_T` carries it to the first place, the mirror of the left composite's use of `_left`).
8. *The square singled out by the paper*, (F6') `B2' →△ C2 →P_C C3'` against `B2' →C_E B3' →(△*)⁻¹ C3'`: the three
   strands `P`'s `A`, `C_1`'s `A*`, `M`'s `A` run into `C*_2`, which consumes the lower two: the 1-cell
   `P* = a• ⊙ (C*_2 ⊗ U_A) ⊙ L_A` of `dualTriangleCompareMirror` (`Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror`,
   `lem_dual_triangle_compare_mirror`, the right-adjoint form of the iterated-mate identity of
   `lem_dual_triangle_compare`), carried by `− ⊗ A*` and whiskered; `△ then P_C` is `F_{A*}(r⁻¹ ; (P* ◁ △_A)) ;
   F_{A*}(a⁻¹ ; (ε_P ▷ Q) ; l)`, `C_E then (△*)⁻¹` is `F_{A*}(l⁻¹ ; (η_Q ▷ P*)) ; F_{A*}(a ; (Q ◁ (△*_A)⁻¹) ; r)`
   (`triangleAdjunction`: `adj_P = adj_L ∘ adj^A_C ∘ adj_a`, `adj_Q = adj^A_E ∘ adj_R`); a pseudofunctor preserves
   vertical composition and whiskering up to its constraint cells, the same on both sides.
9. *(F15')*: naturality of `λ_esh`'s cells in the 1-cell on the strand (`[G1]`, `[G2]`, `[G5]`, `[G6]` on disjoint
   blocks; `[G3]` `tensorRightMerge` and `[G4]` `braidNat` natural: `braidNat_natural`, the naturality of `mapComp`).
10. *(F2'), (F19')*: `gamma1 = ρ'_{T_A}` and `gamma2 = σ'_{U_A}` are composites of constraint cells, each natural in the
    1-cell it transports on the segment of `M`'s strand after `M` (the slot `X₃ = mA` of `lem_3_fold_braid_compat`,
    `tenStrandBraidCompat_natural₃`) resp. of `P`'s strand after `P` (the slot `X₇ = pA`, `sixStrandBraidCompat_natural₇`;
    `braidNat_natural`, `Word.transport`); the interior arrows `ρ'_U : B1' ⇒ B2'` and `σ'_{T*} : B4' ⇒ A6'` are the
    same composites at the other 1-cell, and the squares are the naturality at `△_A : U_A ⇒ T_A`, `(△*_A)⁻¹ : T*_A ⇒ U_A`.
11. *(F5')*: the interior arrow `ρ'' := ρ'_Z ; (syllepsis A* A at each end) ; unitors` for `Z = b ⊙ E_6 ⊙ E*_y ⊙ b'`
    on the pair `(M's A, C_1's A*)`; `[H2]-[H5] ; ρ'' = ρ'_U ; (λ⁻¹ ; C_E)` by the naturality of `ρ'` in `Z` and the
    cancellation of `[H3] (syllepsis A A*)⁻¹` transported through the braiding against `syllepsis A* A`
    (`braidNat_conjugate`, (S2) of `lem_braiding_naturality_conjugate`).
12. *(F13')*: the interior arrows `Z4' → Z5'` (the transport, the stages `(k1')-(k4')` of `kappaMirror` bringing `C*_7`
    to the end of the block, the assembly cell `u'` stacking `C*_7 ⊙ C_1` under the strands of `C*_2`, then `P_C ; l`)
    and `Z5' → Y5' := Ψ'_1 ; [G2]-[G6]`, where `Ψ'_Z` is the slot-generic family of the remaining cells `(k5')`, `σ'`,
    `κ'(P,N)⁻¹` at the slot `Z`; the identity `u' ; Ψ'_{Z₀} = [rest']` for `Z₀ = C*_7 ⊙ C_1` is instance (ii) of
    `lem_slot_generic_cells_decompose` (`Cattrace.Bicategory.Monoidal.SlotGenericCells`: `Z₁ = C*_7 = coevDual`,
    `Z₂ = C_1 = coev`, `K' = C*_2`, the upper-strand frames), and the naturality of `Ψ'` in `Z` at `P_C ; l : Z₀ ⇒ U`
    gives the square.
13. *(F16'), (F18')*: `str' := str'_0` at the 1-cells `T*_A`, `T_A` in the segments (natural, step 9-10's lemmas), and
    `A5' → B4' := str' ; σ'_{T*}⁻¹` by definition.
14. *(F10') the pentagon* `ρ'' ; P_C = γ_T ; P_C ; str' ; σ'_{T*}⁻¹ : A3' ⇒ B4'`, the one region that is neither a
    definition nor naturality: `lem_compare_3_shadows_pentagon_right` (the mirror of `lem_compare_3_shadows_pentagon`,
    a node of its own).
15. *Assembly*: the chase through the nineteen regions, `R ; ε = δδ ; γ₁ ; (P_C)² ; γ₂ = τ ; ε`, then `ε⁻¹`. -/
theorem rightComposite_eq_threeFoldTwistingMap {A : B} (M N P : A ⟶ A) :
    (PenumbraFunctorsB.csh data A).map (Bicategory.associator M N P).hom ≫
        PenumbraMapsB.kappa_csh data M (N ≫ P) ≫
        MonoidalCategoryStruct.whiskerLeft (Y₁ := (PenumbraFunctorsB.dsh data A).obj (N ≫ P))
          (Y₂ := (PenumbraFunctorsB.dsh data A).obj (P ≫ N)) ((PenumbraFunctorsB.sh data A).obj M)
          (ShadowDatum.thetaUpper (data A).upperShadowDatum (data A).upperShadowDatum N P).hom ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj M) ((PenumbraFunctorsB.dsh data A).obj (P ≫ N))).hom ≫
        PenumbraMapsB.lambda_esh data (P ≫ N) M ≫
        (PenumbraFunctorsB.esh data A).map (Bicategory.associator P N M).hom =
      threeFoldTwistingMap (data A) M N P := by
  -- notation: d, the upper datum (the abbreviations unfold; the monoidal whiskering of T stays as in the statement)
  set d := data A with hd
  change d.csh.map (Bicategory.associator M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
      MonoidalCategoryStruct.whiskerLeft (Y₁ := d.dsh.obj (N ≫ P)) (Y₂ := d.dsh.obj (P ≫ N)) (d.sh.obj M)
        (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom ≫
      (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (Bicategory.associator P N M).hom =
    (twistStage1 d M N P).hom ≫ (gamma1 d M N P).hom ≫ twistStage3 d M N P ≫ (gamma2 d M N P).hom ≫
      (twistStage5 d M N P).hom
  -- (S ◁ θ') = (S ◁ θ'1) ≫ (S ◁ θ'2) ≫ (S ◁ θ'3); then (F14'), (F12'), (F9'): the naturality of the symmetry γ_T of T in its second argument
  have hnat3 := BraidedCategory.braiding_naturality_right (d.sh.obj M) (pentRTheta3 d N P).hom
  have hnat2 := BraidedCategory.braiding_naturality_right (d.sh.obj M) (pentRTheta2 d N P).hom
  have hnatι : (β_ (d.sh.obj M) (d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)))).hom =
      MonoidalCategoryStruct.whiskerLeft (d.sh.obj M) (pentRIota d M N P).hom ≫
        MonoidalCategoryStruct.whiskerRight (pentRSOpen d M N P).hom (pentRQplus d M N P) ≫
        (β_ (pentRS d M N P) (pentRQplus d M N P)).hom ≫
        MonoidalCategoryStruct.whiskerLeft (pentRQplus d M N P) (pentRSOpen d M N P).inv ≫
        MonoidalCategoryStruct.whiskerRight (pentRIota d M N P).inv (d.sh.obj M) := by
    have e1 := BraidedCategory.braiding_naturality_right (d.sh.obj M) (pentRIota d M N P).hom
    have e2 := BraidedCategory.braiding_naturality_left (pentRSOpen d M N P).hom (pentRQplus d M N P)
    rw [reassoc_of% e2, MonoidalCategory.whiskerLeft_hom_inv_assoc, ← Category.assoc, e1, Category.assoc,
      MonoidalCategory.hom_inv_whiskerRight, Category.comp_id]
  -- (F15'): the naturality of λ_esh in its first argument at (θ'3) = dsh.map (removeTriangle)
  have hlam : ((pentRTheta3 d N P).hom ▷ d.sh.obj M) ≫ d.lambdaEsh (P ≫ N) M =
      d.lambdaEsh (P ≫ (d.upperShadowDatum.T ≫ N)) M ≫ d.esh.map (pentRRemoveT d N P ▷ M) := by
    rw [pentRTheta3_hom]; exact d.lambdaEsh_natural_left (pentRRemoveT d N P) M
  -- (F19'): the naturality of σ' at △*⁻¹ and γ₂ = σ' at the closed slot
  have hσ : pentRB4ToC4 d M N P ≫ (gamma2 d M N P).hom =
      (pentRB4ToC4Slot d M N P).hom ≫ (gamma2SlotR d M N P d.TStar).hom ≫ pentRA6ToC5 d M N P := by
    have e' : (unitBoxC4R d M N P).hom ≫ (gamma2 d M N P).hom =
        (gamma2SlotR d M N P (𝟙 A)).hom ≫ (unitBoxC5R d M N P).hom := by
      rw [gamma2SlotR_eq]; simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have n := gamma2SlotR_natural d M N P (d.triangleStarIso).inv
    rw [pentRB4ToC4, pentRA6ToC5, Category.assoc, Category.assoc, e', reassoc_of% n]
  -- the right pentagon (lem_compare_3_shadows_pentagon_right)
  have hpent := compareThreeShadows_pentagonRight d M N P
  -- the closed-slot identity of γ₁ and the naturality of ρ' at △ ⊗ 𝟙 and at [H3]-[H5]
  have hγ₁ : (gamma1SlotR d M N P (gamma1SlotRZ1 d)).hom ≫ (gamma1SlotRBOpen d M N P).hom =
      (gamma1SlotRC1Open d M N P).hom ≫ (gamma1Stage1 d M N P).inv ≫ (gamma1 d M N P).hom := by
    have e := congrArg Iso.hom (gamma1SlotR_eq d M N P)
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using e
  have hρ₁ := gamma1SlotR_natural d M N P (pentRTriangleTensor d).hom
  have hρ₀ := gamma1SlotR_natural d M N P (pentRPiZ0 d)
  -- (F17'): the removal of the carried T' and ⟨a⟩⟩ against ε⁻¹, through the reading of the esh word as C5^{T*}
  have hesh : d.esh.map (pentRRemoveT d N P ▷ M) ≫ d.esh.map (Bicategory.associator P N M).hom =
      (pentREshT d M N P).hom ≫ pentRA6ToC5 d M N P ≫ (twistStage5 d M N P).hom := by
    rw [← Category.assoc]; exact (Iso.comp_inv_eq _).mp (by rw [Category.assoc]; exact rightComposite_esh_triangles d M N P)
  -- assembly, part 1: (F14'), (F12'), (F9') and (F15'), (F17')
  simp only [Cattrace.EndMonoidal.whiskerRight_def, Cattrace.EndMonoidal.whiskerLeft_def] at hnat3 hnat2 hnatι hlam hesh
  rw [pentRTheta_eq]
  change d.csh.map (Bicategory.associator M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
      Bicategory.whiskerLeft (d.sh.obj M) ((pentRTheta1 d N P).hom ≫ (pentRTheta2 d N P).hom ≫ (pentRTheta3 d N P).hom) ≫
      (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M ≫ d.esh.map (Bicategory.associator P N M).hom = _
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    reassoc_of% hnat3, reassoc_of% hnat2, hnatι]
  simp only [Category.assoc]
  rw [reassoc_of% hlam, hesh]
  -- part 2: the straightening bridge (F11'), (F13'), (F16'), then (F19') and the pentagon (F10')
  rw [reassoc_of% (rightComposite_straightening_bridge d M N P), ← reassoc_of% hσ]
  rw [show (β_ (pentRS d M N P) (pentRQplus d M N P)).hom = pentRGammaT d M N P from rfl, ← reassoc_of% hpent]
  -- part 3: the head (F1')-(F8'): the opening, the naturality of ρ', the closed-slot identity of γ₁, the mirror dual triangle
  have h1 : (gamma1SlotR d M N P (𝟙 (A ⊗ d.dual))).hom =
      twistC1SlotRMap d M N P (pentRTriangleTensor d).hom ≫ (gamma1SlotR d M N P (gamma1SlotRZ1 d)).hom ≫
        twistBSlotRMap d M N P (pentRTriangleTensor d).inv := by
    rw [reassoc_of% hρ₁, twistBSlotRMap_hom_inv, Category.comp_id]
  have hγ₁' : (gamma1SlotR d M N P (gamma1SlotRZ1 d)).hom =
      ((gamma1SlotRC1Open d M N P).hom ≫ (gamma1Stage1 d M N P).inv ≫ (gamma1 d M N P).hom) ≫
        (gamma1SlotRBOpen d M N P).inv :=
    (Iso.eq_comp_inv _).mpr hγ₁
  have hhead : d.csh.map (Bicategory.associator M N P).hom ≫ d.kappaCsh M (N ≫ P) ≫
      Bicategory.whiskerLeft (d.sh.obj M) (pentRTheta1 d N P).hom ≫
      Bicategory.whiskerLeft (d.sh.obj M) (pentRIota d M N P).hom ≫
      Bicategory.whiskerRight (pentRSOpen d M N P).hom (pentRQplus d M N P) ≫
        (pentRRho d M N P).hom ≫ pentRPCB3 d M N P ≫ pentRB4ToC4 d M N P =
      (twistStage1 d M N P).hom ≫ (gamma1 d M N P).hom ≫ twistStage3 d M N P := by
    simp only [pentRRho, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (rightComposite_opening d M N P), reassoc_of% hρ₀, h1, hγ₁']
    simp only [Category.assoc]
    rw [reassoc_of% (twistC1SlotRMap_inv_hom d M N P (pentRTriangleTensor d)), Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, rightComposite_dual_triangle]
  rw [reassoc_of% hhead]

end TwoDualizableData

end Cattrace
