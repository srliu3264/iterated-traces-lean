import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Opening4
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Gamma1SlotNatural
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Gamma2SlotNatural
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangleBridge
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Final

/-!
# The left composite of the umbra square equals the 3-fold twisting map

DAG node `lem_left_composite_eq_3_fold_twisting` (Campbell–Ponto, Theorem 6.18, lines 1265-1282; Figure 7.2,
`fig:compare_3_shadows`). For `M, N, P ∈ B(A, A)` the left column of the umbra axiom `eq:big_square`
(`UmbraOfSymmetricMonoidal.big_square` of `Cattrace.Paper.UmbraOfSymmetricMonoidalData`, left-hand side, word for
word up to the abbreviation `UmbraOfSymmetricMonoidal.theta data M N = ShadowDatum.thetaLower` at the lower datum
`(data A).toOneDualizableData.toShadowDatum`, written out here because that module will prove `big_square` by rewriting
with this theorem and so cannot be imported):

`κ_csh^{(M ⊙ N, P)} ; (θ_{M,N} ⊗ id_{⟨⟨P⟩⟩}) ; γ_{⟨N ⊙ M⟩, ⟨⟨P⟩⟩} ; λ_esh^{(P, N ⊙ M)} : ⟨⟨(M ⊙ N) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩`

equals the 3-fold twisting map `τ_{M,N,P} = threeFoldTwistingMap (data A) M N P` of `def_3_fold_twisting_map`
(`Cattrace.Paper.ThreeFoldTwistingMap`). Together with the mirror statement `lem_right_composite_eq_3_fold_twisting`
(the right column equals `τ`), `big_square` follows by rewriting both columns to `τ`.

The proof is the chase of the node's 14 steps, recorded in the docstring of the theorem with the landed name of every cell
and lemma it uses; its bridges are the parts `LeftCompositeEqThreeFoldTwisting.Frames`, `.SlotMaps`, `.Bridges`, `.Opening1`-`.Opening4`
((F17) and (F1)/(F3)/(F4) proved there) and the modules of four nodes of their own: `.Gamma1SlotNatural`, `.Gamma2SlotNatural`
(`lem_slot_family_gamma1_natural`, `lem_slot_family_gamma2_natural`, proved), `.StraighteningBridge`
(`lem_left_composite_straightening_bridge`, stated) and `.DualTriangleBridge` (`lem_left_composite_dual_triangle_bridge`, stated).
-/

universe w v u

open CategoryTheory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal

namespace Cattrace

open MonoidalBicategory

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  (data : ∀ A : B, TwoDualizableData A)

/-- **The left composite of `eq:big_square` is the 3-fold twisting map** (DAG node
`lem_left_composite_eq_3_fold_twisting`; Figure 7.2 of Campbell–Ponto): for `M, N, P : A ⟶ A`,
`κ_csh ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ ; λ_esh = τ_{M,N,P}` as 2-cells `⟨⟨(M ⊙ N) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` of `T = B(I, I)`.
The left-hand side is the left column of `UmbraOfSymmetricMonoidal.big_square` word for word through the abbreviation
`UmbraOfSymmetricMonoidal.theta data M N = ShadowDatum.thetaLower …` (`κ_csh` at `(M ⊙ N, P)`, `θ = thetaLower` at the
lower datum `(data A).toOneDualizableData.toShadowDatum`, `γ = (β_ _ _).hom = unitEndSymmetry` the symmetry of
`T`, `λ_esh` at `(P, N ⊙ M)`); the right-hand side is `threeFoldTwistingMap (data A) M N P`.

**Proof** (the node's 14 steps; the path `B9 → Z2 → Z3 → Y3 → X5 → X4 → Y6` of Figure 7.2 against the path
`B9 → C1 → C2 → C4 → C5 ← Y6`; each equation names its region of the figure):

1. *Dictionary.* The 24 nodes of Figure 7.2 are words of `B(I, I)` (the boxes `C_1, C*_2, C_5, E_6, C*_a, E*_b,
   C_c, E_d, C*_7, E*_8, E_x`, `M, N, P`, the crossings), the triangles `T_A = d.T`, `T*_A = d.TStar` on a strand read
   as `X_T = T ⊗ U`, `Y_T = U ⊗ T`; its arrows are the triangle 2-cells `△ = d.triangle`, `△* = d.triangleStarIso`
   inserted or removed at a segment (`f ◁ (l°⁻¹ ; (△ ▷ g))` and its mirror), `P_C = d.coevCounit` on an adjacent pair
   `C* ⊙ C` (carried by `− ⊗ Z`, `Z ⊗ −` when strands pass: `tensorFun B` with its `mapComp`, `mapId`), `C_E = d.evUnit`,
   `δ = twistDelta` (`△(△*)`), and `γ`: the symmetry `unitEndSymmetry` of `T` when two closed blocks change places,
   otherwise a rearrangement by constraint 2-cells of `B` (`braidNat`, the pseudonaturality of `L, R, a`, the
   tensorator, `hexRVar₁/hexSVar₁`, the syllepsis, `α_, λ_, ρ_`).
2. *The left composite.* `L = κ_csh ; ((θ1) ▷ Q) ; ((θ2) ▷ Q) ; ((θ3) ▷ Q) ; γ_T ; λ_esh` with `Q = ⟨⟨P⟩⟩ = dsh.obj P`:
   `κ_csh = PenumbraMapsB.kappa_csh data (M ≫ N) P = (data A).kappaCsh` ([H1] `φ⁻¹`, [H2] `l⁻¹`, [H3] `ν⁻¹`, [H4]
   `r_b⁻¹`, [H5] `C_E`); `θ_{M,N} = UmbraOfSymmetricMonoidal.theta data M N = ShadowDatum.thetaLower …`
   `= thetaInsert ≪≫ gammaLower ≪≫ thetaRemove` ((θ1) the insertion of `△_A` after `M`, (θ2) the rearrangement
   `γ_{M,N} = κ ; σ ; κ⁻¹` of `def_shadow_rearrangement_either_side` (`ShadowDatum.gammaLower`, `kappaLower`,
   `sigmaLower`), (θ3) the removal of `△_A` before `M`); `γ_T = (β_ (sh.obj (N ≫ M)) (dsh.obj P)).hom`
   (`Cattrace.EndMonoidal.braiding_hom_def`); `λ_esh = PenumbraMapsB.lambda_esh data P (N ≫ M) = (data A).lambdaEsh`
   ([G1] `P_C` on `C*_2 ⊙ C_5`, [G2] `l`, [G3] `φ`, [G4] `β = braidNat⁻¹`, [G5] `ν`, [G6] `l_E`).
3. *The 3-fold twisting map.* `τ = threeFoldTwistingMap (data A) M N P = twistStage1.hom ≫ gamma1.hom ≫ twistStage3 ≫`
   `gamma2.hom ≫ twistStage5.hom` (`Cattrace.Paper.ThreeFoldTwistingMap`): `δδ = twistStage1` (the interchange and
   `twistDelta` between `M, N` and `N, P`: `B9 → C1`), `γ_1 = gamma1 : twistC1 ≅ twistC2` (`C1 → C2`),
   `(P_C)² = twistStage3 = twistStage3a ≫ twistStage3b` (`C2 → C3 → C4`), `γ_2 = gamma2 : twistC4 ≅ twistC5`
   (`C4 → C5`), `ε = (△*)△ = (twistStage5 (data A) M N P).symm` (`Y6 → C5`, invertible by `d.triangle` and
   `triangleStarIso`, `lem_triangle_star_invertible`). So the claim `L = τ` is `L ; ε = δδ ; γ_1 ; (P_C)² ; γ_2` as
   2-cells `B9 ⇒ C5`, and step 14 chases it.
4. *(F1), (F4), (F8): composite labels.* `△(△*)△(△*) = △(△*)△ ; △*` and `△(△*)△ = △ ; (△*)△` (2-cells on disjoint
   blocks commute: `Bicategory.whisker_exchange`; whiskering is functorial); `(P_C)² = twistStage3a ≫ twistStage3b`
   by definition.
5. *(F3), (F7), (F11), (F17): interchange law and the naturality of the tensorator and unitors* (the splitting
   `φ⁻¹ = (tensorRightComp _ _ _).inv` is natural: `Cattrace.tensorRightComp_inv_natural_left/right` of
   `PenumbraMapsBNatural`; `Bicategory.whisker_exchange`; Mathlib's naturality of `α_, λ_, ρ_`).
6. *(F9), (F12), (F14): naturality of the symmetry `γ_T` of `T` in its first argument*
   (`BraidedCategory.braiding_naturality_left` for `Cattrace.EndMonoidal.unitEndBraidedCategory`;
   `Cattrace.MonoidalBicategory.unitEndSymmetry_symmetry` of `lem_unit_endomorphism_symmetric_monoidal`).
7. *(F6): the square the paper singles out* — `P_C` after `△*_A` equals `△_A⁻¹` after `C_E` on the triangle
   `(C_1, E_x)`: `Cattrace.TwoDualizableData.dualTriangleCompare` (`lem_dual_triangle_compare`, Figure 6.25, with
   `splitP, splitPStar, splitQ, splitQStar` and the dual pairs of `triangleAdjunction`), carried by the pseudofunctor
   `− ⊗ A*` (`tensorFun B`) and whiskered by `C_c` on the left and the rest of the word on the right.
8. *(F15): naturality of `λ_esh`'s cells in the 1-cell on the strand* (`Cattrace.PenumbraFunctorsB.lambda_esh_natural_right`,
   `braidNat_natural` of `lem_braiding_naturality_2cell_natural`, `tensorRightComp_inv_natural_*`).
9. *(F2), (F19): naturality of `γ_1`, `γ_2` in the transported 1-cell.* Every brick of `gamma1` (`NecklaceMoves`,
   `NecklaceSinkMoves`, `Word.transport`, `rebr`) and of `gamma2` is natural in the 1-cells on the strands
   (`braidNat_natural`, `StrongTrans.naturality_naturality`, `tensorRightComp_inv_natural_*`, the naturality
   `tenStrandBraidCompat_natural₇` of `Ξ` in the strand `7 = e8A` and its six-strand analogue); the families
   `ρ_Z` (the composite of `gamma1` with any `Z : A ⟶ A` in the place of `T*_A` on the segment of `C_c`'s `A`
   before `P`), `ρ_U := ρ_{𝟙 A} : B1 ⇒ B2`, and `σ_Z` (that of `gamma2` with `Z` in the place of `𝟙 A` between the
   triangle `(C_c, E_d)` and `M`), `σ_T := σ_{T_A} : B4 ⇒ A6`, are the same generated composites at the other 1-cell
   (`lem_compare_3_shadows_rearrangement_compat` and its mirror hold these slots); (F2) is the naturality of `ρ` at
   `△*_A`, (F19) that of `σ` at `△_A⁻¹`.
10. *(F5): the arrow `ρ' : A3 ⇒ B3`* := `ρ_Z` at `Z = b ⊙ E_x ⊙ E*_8 ⊙ b'` followed by the syllepsis on the two
    `b' ⊙ b` and unitors; `[H2]-[H5] ; ρ' = ρ_U ; (l⁻¹ ; C_E)` by the naturality of `ρ` in `Z` and
    `Cattrace.SymmetricMonoidalBicategory.braidNat_conjugate` (`lem_braiding_naturality_conjugate`).
11. *(F13): the arrows `Z4 → Z5`, `Z5 → Y5` and the naturality of the rearrangement in the cancelled pair.*
    With `pre := (k1) ; (k2) ; u` (`u` the assembly cell of `C*_2 ⊙ C_5` under `C_1`: `unitorsAgreeIso` of
    `lem_unit_equivalences_agree`, the pseudonaturality of `R` at `C*_2` solved by `Bicategory.leftCancelIso`,
    the tensorator, `λ_`), the slot-generic family `Ψ⁰_Z : 𝔚(Z) ⇒ 𝔙(Z)` (the cells `(k3), (k4), (k5), (s1)-(s4),
    κ⁻¹` of `gammaLower` with `Z` in the slot) is natural in `Z`, and `Z4 → Z5 := pre ; (P_C ⊗ 1_{C_1})^`,
    `str_0 := Ψ⁰_{𝟙} ; [G2]-[G6]`. The two paths agree by the naturality of `Ψ⁰` at `P_C` and the identity
    `u ; Ψ⁰_{C*_2 ⊙ C_5} = [rest]`, which is `lem_slot_generic_cells_decompose` at `Z₁ = C*_2`, `Z₂ = C_5`, `K = C_1`:
    forthcoming as `Cattrace.Bicategory.Monoidal.SlotGenericCells` (another G4 worker), with the intended declarations
    `slotGenericComposite` (the family `Ψ_Z` of a list of cells of kinds (α)-(ε)), `slotAssembly` (the cell
    `u_{Z₁,Z₂}`) and `slotGenericCells_decompose` (the claim `(Λ ◁ u_{Z₁,Z₂} ▷ Π) ; Ψ_{Z₁ ⊙ Z₂} = Ψ^{(2)}_{Z₂}`); the
    naturality of `Ψ⁰` is `lem_compare_3_shadows_pentagon` step 4 (ii).
12. *(F16), (F18): the arrows `A5 → A6`, `A5 → B4`.* `str := str_0` at `T*_A`, `T_A` in the two segments (natural in
    those 1-cells, the same lemmas as steps 8-9), and `A5 → B4 := str ; σ_T⁻¹`; (F16) is the naturality of `str_0`
    at the insertions `(△*)△`, (F18) holds by definition.
13. *(F10): the pentagon `A3 → B3 → B4` against `A3 → A4 → A5 → B4`*, `ρ' ; P_C = γ_T ; (pre ; (P_C ⊗ 1)^) ; str ; σ_T⁻¹`:
    the one region that is neither naturality nor interchange, the coherence of the fixed rearrangements around one
    `P_C`: `lem_compare_3_shadows_pentagon` (no Lean yet).
14. *Assembly.* `L ; ε` is rewritten along the regions (F14), (F15), (F17), (F12), (F13), (F16), (F11), (F9), (F4), (F3),
    (F18), (F19), (F10), (F5), (F7), (F6), (F2), (F1), (F8) in this order into `δδ ; γ_1 ; (P_C)² ; γ_2 = τ ; ε`,
    and `ε` is cancelled (step 3). -/
theorem leftComposite_eq_threeFoldTwistingMap {A : B} (M N P : A ⟶ A) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (X₁ := (PenumbraFunctorsB.sh data A).obj (M ≫ N))
          (X₂ := (PenumbraFunctorsB.sh data A).obj (N ≫ M))
          (ShadowDatum.thetaLower (data A).toOneDualizableData.toShadowDatum
            (data A).toOneDualizableData.toShadowDatum M N).hom
          ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      threeFoldTwistingMap (data A) M N P := by
  set d := data A with hd
  change d.kappaCsh (M ≫ N) P ≫ MonoidalCategoryStruct.whiskerRight (X₁ := d.sh.obj (M ≫ N)) (X₂ := d.sh.obj (N ≫ M))
      (ShadowDatum.thetaLower (lowerDatum d) (lowerDatum d) M N).hom (pentLQplus d M N P) ≫
      (β_ (d.sh.obj (N ≫ M)) (pentLQplus d M N P)).hom ≫ d.lambdaEsh P (N ≫ M) =
    (twistStage1 d M N P).hom ≫ (gamma1 d M N P).hom ≫ twistStage3 d M N P ≫ (gamma2 d M N P).hom ≫
      (twistStage5 d M N P).hom
  have hnat3 := BraidedCategory.braiding_naturality_left (pentLTheta3 d M N).hom (pentLQplus d M N P)
  have hnat2 := BraidedCategory.braiding_naturality_left (pentLTheta2 d M N).hom (pentLQplus d M N P)
  have hnatι : (β_ (d.sh.obj (M ≫ (d.T ≫ N))) (pentLQplus d M N P)).hom =
      MonoidalCategoryStruct.whiskerRight (pentLIota d M N P).hom (pentLQplus d M N P) ≫
        (β_ (pentLS d M N P) (pentLQplus d M N P)).hom ≫
        MonoidalCategoryStruct.whiskerLeft (pentLQplus d M N P) (pentLIota d M N P).inv := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hlam : Bicategory.whiskerLeft (pentLQplus d M N P) (pentLTheta3 d M N).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.lambdaEsh P (N ≫ (d.T ≫ M)) ≫ d.esh.map (Bicategory.whiskerLeft P (pentLRemoveT d M N)) := by
    rw [pentLTheta3_hom]; exact d.lambdaEsh_natural_right P (pentLRemoveT d M N)
  have hσ : pentLB4ToC4 d M N P ≫ (gamma2 d M N P).hom =
      (pentLB4ToC4Slot d M N P).hom ≫ (gamma2Slot d M N P d.T).hom ≫ pentLA6ToC5 d M N P := by
    have e' : (unitBoxC4 d M N P).hom ≫ (gamma2 d M N P).hom =
        (gamma2Slot d M N P (𝟙 A)).hom ≫ (unitBoxC5 d M N P).hom := by
      rw [gamma2Slot_eq]; simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have n := gamma2Slot_natural d M N P (d.triangle).inv
    rw [pentLB4ToC4, pentLA6ToC5, Category.assoc, Category.assoc, e', reassoc_of% n]
  have hpent := compareThreeShadows_pentagon d M N P
  have hγ₁ : (gamma1Slot d M N P (gamma1SlotZ1 d)).hom ≫ (gamma1SlotBOpen d M N P).hom =
      (gamma1SlotC1Open d M N P).hom ≫ (gamma1Stage1 d M N P).inv ≫ (gamma1 d M N P).hom := by
    have e := congrArg Iso.hom (gamma1Slot_eq d M N P)
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using e
  have hρ₁ := gamma1Slot_natural d M N P (triangleStarTensor d).hom
  have hρ₀ := gamma1Slot_natural d M N P (pentLPiZ0 d)
  simp only [Cattrace.EndMonoidal.whiskerRight_def, Cattrace.EndMonoidal.whiskerLeft_def] at hnat3 hnat2 hnatι
  rw [pentLTheta_eq]
  change d.kappaCsh (M ≫ N) P ≫
      Bicategory.whiskerRight ((pentLTheta1 d M N).hom ≫ (pentLTheta2 d M N).hom ≫ (pentLTheta3 d M N).hom)
        (pentLQplus d M N P) ≫
      (β_ (d.sh.obj (N ≫ M)) (pentLQplus d M N P)).hom ≫ d.lambdaEsh P (N ≫ M) = _
  rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Category.assoc, Category.assoc, reassoc_of% hnat3,
    reassoc_of% hnat2, hnatι]
  have hesh : d.esh.map (Bicategory.whiskerLeft P (pentLRemoveT d M N)) =
      (pentLEshT d M N P).hom ≫ pentLA6ToC5 d M N P ≫ (twistStage5 d M N P).hom := by
    rw [← Category.assoc]; exact (Iso.comp_inv_eq _).mp (leftComposite_esh_triangles d M N P)
  simp only [Category.assoc]
  rw [hlam, hesh]
  rw [reassoc_of% (leftComposite_straightening_bridge d M N P), ← reassoc_of% hσ]
  rw [show (β_ (pentLS d M N P) (pentLQplus d M N P)).hom = pentLGammaT d M N P from rfl, ← reassoc_of% hpent]
  have h1 : (gamma1Slot d M N P (𝟙 (A ⊗ d.dual))).hom =
      twistC1SlotMap d M N P (triangleStarTensor d).hom ≫ (gamma1Slot d M N P (gamma1SlotZ1 d)).hom ≫
        twistBSlotMap d M N P (triangleStarTensor d).inv := by
    rw [reassoc_of% hρ₁, twistBSlotMap_hom_inv, Category.comp_id]
  have hγ₁' : (gamma1Slot d M N P (gamma1SlotZ1 d)).hom =
      ((gamma1SlotC1Open d M N P).hom ≫ (gamma1Stage1 d M N P).inv ≫ (gamma1 d M N P).hom) ≫
        (gamma1SlotBOpen d M N P).inv :=
    (Iso.eq_comp_inv _).mpr hγ₁
  have hhead : d.kappaCsh (M ≫ N) P ≫ Bicategory.whiskerRight (pentLTheta1 d M N).hom (pentLQplus d M N P) ≫
      Bicategory.whiskerRight (pentLIota d M N P).hom (pentLQplus d M N P) ≫ (pentLRho d M N P).hom ≫ pentLPCB3 d M N P ≫
        pentLB4ToC4 d M N P =
      (twistStage1 d M N P).hom ≫ (gamma1 d M N P).hom ≫ twistStage3 d M N P := by
    simp only [pentLRho, Iso.trans_hom, Category.assoc]
    rw [reassoc_of% (leftComposite_opening d M N P), reassoc_of% hρ₀, h1, hγ₁']
    simp only [Category.assoc]
    rw [reassoc_of% (twistC1SlotMap_inv_hom d M N P (triangleStarTensor d)), Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, leftComposite_dual_triangle]
  rw [reassoc_of% hhead]

end TwoDualizableData

end Cattrace
