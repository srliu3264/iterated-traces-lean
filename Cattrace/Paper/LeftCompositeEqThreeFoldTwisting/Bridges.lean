import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.SlotMaps
import Cattrace.Paper.CompareThreeShadowsPentagon
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.UnitInsertRemove
import Cattrace.Paper.CompositeBridgeLemmas
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism

/-!
# The bridges of the left composite's chase (`lem_left_composite_eq_3_fold_twisting`, part)

The 2-cells that the chase of the node's 14 steps names beyond the landed ones, the identities proved here, and the ones stated:
* `pentLIota`: the insertion `(△*)△` of the second triangle's `T*_A` and of `T_A` after `N` on `⟨M ⊙ T ⊙ N⟩`, landing in `S` (the
  figure's `Z3 → A3` without `Q`); `pentLPiZ0 : 𝟙 ⟶ Z₀ = b ⊙ E_x ⊙ E*_8 ⊙ b'`, the cells `[H3]-[H5]` of `κ_csh` on the pair;
  `pentLEshT`: the esh word at `P ⊙ (N ⊙ (T ⊙ M))` as `C5^{T_A}` (the figure's `Y5 ≅ A6`).
* The four identities the chase names beyond the landed cells are stated in modules of their own importing this one
  (one module per node): `Gamma1SlotNatural`, `Gamma2SlotNatural` (the slot families `ρ_Z`, `σ_Z` natural in the slot,
  `lem_slot_family_gamma1_natural`, `lem_slot_family_gamma2_natural`, proved from the natural isomorphisms `gamma1SlotNat`,
  `gamma2SlotNat` of the naturality sets), `StraighteningBridge` (`lem_left_composite_straightening_bridge`, stated) and
  `DualTriangleBridge` (`lem_left_composite_dual_triangle_bridge`, stated).
* Proved in place: (F17) `leftComposite_esh_triangles` (the removal of the carried `T_A` against `ε⁻¹`, through `insertRemove` and
  `leftComposite_removeT_core`); the cores `leftComposite_insertD1_core`, `leftComposite_removeTStar_core` of the opening bridge
  (F1)/(F3)/(F4), whose proof `leftComposite_opening` is the parts `Opening1`-`Opening4`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The lower shadow datum of `d` (the datum at which `θ = thetaLower` and `γ_{M,N} = gammaLower` are taken). -/
abbrev lowerDatum : ShadowDatum .lower A := d.toOneDualizableData.toShadowDatum


/-- `(θ1)`: the insertion of `△_A` after `M`, read on `d.sh` (`thetaInsert` at the lower datum). -/
def pentLTheta1 : d.sh.obj (M ≫ N) ≅ d.sh.obj (M ≫ (d.T ≫ N)) :=
  ShadowDatum.thetaInsert (lowerDatum d) (lowerDatum d) M N

/-- `(θ2) = γ_{M,N} = κ ; σ ; κ⁻¹`, the rearrangement of the shadow isomorphism, read on `d.sh` (`gammaLower` at the lower datum). -/
def pentLTheta2 : d.sh.obj (M ≫ (d.T ≫ N)) ≅ d.sh.obj (N ≫ (d.T ≫ M)) :=
  ShadowDatum.gammaLower (lowerDatum d) (lowerDatum d) M N

/-- The 2-cell removing `△_A` before `M`: `N ⊙ (T ⊙ M) ⇒ N ⊙ M` (`removeTriangle` at the lower datum). -/
def pentLRemoveT : N ≫ (d.T ≫ M) ⟶ N ≫ M := (ShadowDatum.removeTriangle (lowerDatum d) N M).hom

/-- `(θ3)`: the removal of `△_A` before `M`, read on `d.sh` (`thetaRemove` at the lower datum). -/
def pentLTheta3 : d.sh.obj (N ≫ (d.T ≫ M)) ≅ d.sh.obj (N ≫ M) :=
  ShadowDatum.thetaRemove (lowerDatum d) (lowerDatum d) M N

/-- `θ = (θ1) ; (θ2) ; (θ3)` (the definition of `thetaLower`), read on `d.sh`. -/
theorem pentLTheta_eq :
    (ShadowDatum.thetaLower (lowerDatum d) (lowerDatum d) M N).hom =
      (pentLTheta1 d M N).hom ≫ (pentLTheta2 d M N).hom ≫ (pentLTheta3 d M N).hom := by
  rfl

/-- `(θ3)` is `⟨−⟩` applied to the removal of the triangle. -/
theorem pentLTheta3_hom : (pentLTheta3 d M N).hom = d.sh.map (pentLRemoveT d M N) := rfl

/-- `△_A` as an isomorphism of 1-cells `U_{A} ⊗ U_{A*} ≅ T_A ⊗ U_{A*}` (the unit constraint of `⊗`). -/
def triangleTensor : 𝟙 (A ⊗ d.dual) ≅ d.T ⊗ₘ 𝟙 d.dual :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangle (Iso.refl (𝟙 d.dual)))

/-- `ι : ⟨M ⊙ T ⊙ N⟩ ≅ S = ⟨M ⊙ D ⊙ N ⊙ T⟩` (the figure's `(△*)△ : Z3 → A3` without `Q`): the block `X_{M ⊙ (T ⊙ N)}` split
(`tensorRightComp`), `△*_A` inserted after the first `T_A` (so `D = T ⊙ T*`) and `△_A` after `N`. -/
def pentLIota : d.sh.obj (M ≫ (d.T ≫ N)) ≅ pentLS d M N P :=
  eqToIso (d.sh_obj _) ≪≫
    whiskerLeftIso d.coev (whiskerRightIso
      ((tensorRightComp M (d.T ≫ N) d.dual).symm ≪≫
        whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (tensorRightComp d.T N d.dual).symm)
      (braid A d.dual ≫ d.ev)) ≪⊗≫
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (whiskerRightIso
      (tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual)
      ((N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))) ≪⊗≫
    whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (whiskerLeftIso ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) (whiskerRightIso
      ((ρ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (triangleTensor d))
      (braid A d.dual ≫ d.ev)))) ≪⊗≫
    Iso.refl _

/-- `[H3]-[H5]` of `κ_csh` on the pair `(ccA, c1A*)`: `ν⁻¹_{A,A*}` inserting `b ⊙ b'`, then `C_E` inserting `E_x ⊙ E*_8` between them:
`𝟙 ⟶ Z₀ = b ⊙ E_x ⊙ E*_8 ⊙ b'`. -/
def pentLPiZ0 : 𝟙 (A ⊗ d.dual) ⟶ pentLZ0 d :=
  (syllepsis A d.dual).inv ⊗≫ braid A d.dual ◁ (d.evUnit ▷ braid d.dual A) ⊗≫ 𝟙 _

/-- The esh word at `P ⊙ (N ⊙ (T_A ⊙ M))` as `C5^{T_A} = E*_8 ⊙ Y_P ⊙ Y_{T*} ⊙ Y_N ⊙ Y_T ⊙ Y_T ⊙ Y_M ⊙ E_6` (the figure's `Y5 ≅ A6`): the
block split (`tensorLeftComp`), `△*_A` inserted between `P` and `N` and `△_A` between `N` and the carried `T_A` (`ε`'s insertions, the
carried `T_A` being the slot of `C5^Z`). -/
def pentLEshT : d.esh.obj (P ≫ (N ≫ (d.T ≫ M))) ≅ twistC5Slot d M N P d.T :=
  eqToIso (d.esh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerRightIso
      ((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).symm ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ P) ((tensorLeftComp d.dual N (d.T ≫ M)).symm ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ N) (tensorLeftComp d.dual d.T M).symm))
      d.ev) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerRightIso
      ((λ_ (𝟙 d.dual ⊗ₘ N)).symm ≪≫ whiskerRightIso (twistTStarRemove d).symm (𝟙 d.dual ⊗ₘ N))
      ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (whiskerLeftIso (𝟙 d.dual ⊗ₘ N)
      ((λ_ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).symm ≪≫
        whiskerRightIso (twistTRemove d).symm ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))))) ≪⊗≫
    Iso.refl _


/-- `△*_A ⊗ U_{A*}`: the closed slot `Z₁ = T*_A ⊗ U` of `lem_3_fold_twisting_gamma1_eq_slot` reached from the unit slot. -/
def triangleStarTensor : 𝟙 (A ⊗ d.dual) ≅ gamma1SlotZ1 d :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangleStarIso (Iso.refl (𝟙 d.dual)))

/-- `A6 = C5^{T_A} → C5`: the slot's `T_A` removed by `△_A⁻¹` and the unit box removed (the figure's `△⁻¹ : A6 → C5`). -/
noncomputable def pentLA6ToC5 : twistC5Slot d M N P d.T ⟶ twistC5 d M N P :=
  twistC5SlotMap d M N P d.triangle.inv ≫ (unitBoxC5 d M N P).hom

/-- `B4 → C4`: `B4` as `C4^{T_A}`, the slot's `T_A` removed by `△_A⁻¹`, the unit box removed (the figure's `△⁻¹ : B4 → C4`). -/
noncomputable def pentLB4ToC4 : pentLB4 d M N P ⟶ twistC4 d M N P :=
  (pentLB4ToC4Slot d M N P).hom ≫ twistC4SlotMap d M N P d.triangle.inv ≫ (unitBoxC4 d M N P).hom

/-- `A6 → C5` on the nose: `twistTRemove` on the slot's `U ⊗ T_A`, then `λ`. -/
theorem pentLA6ToC5_eq :
    pentLA6ToC5 d M N P =
      d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((𝟙 d.dual ⊗ₘ d.T) ◁
        ((twistTRemove d).hom ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≫ (λ_ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom))))) := by
  rw [pentLA6ToC5, twistC5SlotMap, twistC5SlotF_map, twistTRemove_hom]
  simp only [unitBoxC5, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The core of (F17): removing `T_A` from `P ⊙ N ⊙ T_A ⊙ M` under `U_{A*} ⊗ −` and then splitting by the tensorator equals
splitting first and removing the segment `U ⊗ T_A` by `twistTRemove` (the naturality of `tensorLeftComp⁻¹` in both arguments
and its unit cell `tensorLeftComp_inv_unit_left`). -/
theorem leftComposite_removeT_core :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (P ◁ (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)))) ≫
        (tensorLeftComp₃ d.dual P N M).inv =
      (tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁ ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫
        (𝟙 d.dual ⊗ₘ N) ◁ ((tensorLeftComp d.dual d.T M).inv ≫ (twistTRemove d).hom ▷ (𝟙 d.dual ⊗ₘ M) ≫
          (λ_ (𝟙 d.dual ⊗ₘ M)).hom)) := by
  have hsplit : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) =
      (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (d.triangle.inv ▷ M)) ≫
        (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (λ_ M).hom) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hc : (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (λ_ M).hom) ≫
      (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (λ_ M).inv) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hlam : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ M).hom) =
      (tensorLeftComp d.dual (𝟙 A) M).inv ≫ ((tensorFun B).mapId (d.dual, A)).hom ▷ (𝟙 d.dual ⊗ₘ M) ≫
        (λ_ (𝟙 d.dual ⊗ₘ M)).hom := by
    have hu := congrArg (fun z => (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ M).hom) ≫ z ≫
      ((tensorFun B).mapId (d.dual, A)).hom ▷ (𝟙 d.dual ⊗ₘ M) ≫ (λ_ (𝟙 d.dual ⊗ₘ M)).hom)
      (tensorLeftComp_inv_unit_left d.dual M)
    simpa only [Category.assoc, reassoc_of% hc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      Category.comp_id] using hu.symm
  rw [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv, ← Category.assoc, tensorLeftComp_inv_natural_right,
    Category.assoc, ← whiskerLeft_comp, tensorLeftComp_inv_natural_right, hsplit, hlam,
    ← Category.assoc ((tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (d.triangle.inv ▷ M))),
    DualPair.tensorLeftComp_inv_natural_left, Category.assoc,
    ← Category.assoc ((tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ d.triangle.inv) ▷ (𝟙 d.dual ⊗ₘ M)),
    ← comp_whiskerRight, ← twistTRemove_hom]


/-- (F17): the removal of the carried `T_A` on the esh word against `ε⁻¹ = twistStage5⁻¹` equals reading the word as `C5^{T_A}` and
removing the slot's `T_A`: the two triangle cells act on disjoint segments (the interchange law, the naturality of the tensorator
`tensorLeftComp` and of the unitors). Proved in place. -/
theorem leftComposite_esh_triangles :
    d.esh.map (P ◁ pentLRemoveT d M N) ≫ (twistStage5 d M N P).inv =
      (pentLEshT d M N P).hom ≫ pentLA6ToC5 d M N P := by
  have hL : d.esh.map (P ◁ pentLRemoveT d M N) ≫ (twistStage5 d M N P).inv = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁
          ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual d.T M).inv)) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).inv ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫ 𝟙 (twistC5 d M N P) := by
    calc _ = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
          d.evDual ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (P ◁ (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)))) ≫
            (tensorLeftComp₃ d.dual P N M).inv) ▷ d.ev) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).inv ▷
            ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫ 𝟙 (twistC5 d M N P) := by
          simp only [esh_map, twistStage5, pentLRemoveT, ShadowDatum.removeTriangle, OneDualizableData.toShadowDatum_triangle,
            bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
            whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.inv, Category.assoc]
          rw [eqToHom_esh_comp]
          bicategory
      _ = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
          d.evDual ◁ (((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁
            ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual d.T M).inv)) ▷ d.ev) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ (((twistTRemove d).hom ≫ (twistTRemove d).inv) ▷
            ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).inv ▷
            ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫ 𝟙 (twistC5 d M N P) := by
          rw [leftComposite_removeT_core]
          bicategory
      _ = _ := by
          simp only [Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          bicategory
  have hR : (pentLEshT d M N P).hom ≫ pentLA6ToC5 d M N P = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁
          ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual d.T M).inv)) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).inv ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫ 𝟙 (twistC5 d M N P) := by
    calc _ = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
          d.evDual ◁ (((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁
            ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual d.T M).inv)) ▷ d.ev) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).inv ▷
            ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
            ((λ_ ((𝟙 d.dual ⊗ₘ d.T) ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))).inv ≫
              (twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ d.T) ≫ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫
              (𝟙 d.dual ⊗ₘ d.T) ◁ ((twistTRemove d).hom ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫
              (𝟙 d.dual ⊗ₘ d.T) ◁ (λ_ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom)))) ⊗≫ 𝟙 (twistC5 d M N P) := by
          rw [pentLA6ToC5_eq]
          simp only [pentLEshT, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, eqToIso.hom, Category.assoc]
          rw [eqToHom_esh_comp]
          bicategory
      _ = _ := by
          rw [insertRemove]
          simp only [whiskerLeft_id]
          bicategory
  exact hL.trans hR.symm

/-- (θ1) on the nose: `⟨M ◁ (l°_N⁻¹ ; (△_A ▷ N))⟩`. -/
theorem pentLTheta1_hom : (pentLTheta1 d M N).hom = d.sh.map (M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) := rfl

/-- `triangleTensor` on the nose: `ι⁻¹ ; (△ ⊗ U)`. -/
theorem triangleTensor_hom :
    (triangleTensor d).hom = ((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) := rfl

/-- `triangleStarTensor⁻¹` on the nose: `(△*⁻¹ ⊗ U) ; ι`. -/
theorem triangleStarTensor_inv :
    (triangleStarTensor d).inv = (tensorFun B).map₂ (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId (A, d.dual)).hom := rfl

/-- The `⊗ U`-whiskered `r°⁻¹ ; (T ◁ △*)` on the nose. -/
theorem pentLIota_tri_hom :
    (tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).hom = (tensorFun B).map₂ (((ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) := rfl

/-- The core of (F1)/(F3): inserting `T_A` after `M` by (θ1) on `X_{M ⊙ N}`, splitting (`φ⁻¹` twice) and completing `T` to
`D = T ⊙ T*` (`ι`'s second piece) equals splitting `X_{M ⊙ N}` and inserting `δ_A ⊗ U` after `X_M` (`twistStage1`'s cell): the
naturality of `tensorRightComp⁻¹` in both arguments and its unit cell `tensorRightComp_inv_unit`. -/
theorem leftComposite_insertD1_core :
    ((tensorFun B).map₂ ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M (d.T ≫ N) d.dual).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.T N d.dual).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ ((tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).hom ▷ (N ⊗ₘ 𝟙 d.dual))) =
      (tensorRightComp M N d.dual).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (twistDeltaTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual)) := by
  have hsplit : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (((λ_ N).inv ≫ d.triangle.hom ▷ N) ×ₘ 𝟙 (𝟙 d.dual)) =
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((λ_ N).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.triangle.hom ▷ N) ×ₘ 𝟙 (𝟙 d.dual)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hmerge : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (((ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) =
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual))
        ((d.triangle.hom ≫ (ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [← Category.assoc, tensorRightComp_inv_natural_right, Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  congr 2
  rw [hsplit]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.triangle.hom ▷ N) ×ₘ 𝟙 (𝟙 d.dual))),
    tensorRightComp_inv_natural_left]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((λ_ N).inv ×ₘ 𝟙 (𝟙 d.dual))),
    tensorRightComp_inv_unit]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, pentLIota_tri_hom, Category.assoc, hmerge, ← twistDeltaTensor_hom]

/-- The core of (F3)/(F4) on the second triangle: inserting `δ_A ⊗ U` after `X_N` (`twistStage1`), opening `D` into its events
(`gamma1Stage1`), closing the `T*` again (`gamma1SlotC1Open⁻¹`) and removing it by `△*⁻¹` and `ι` (the slot cell) equals
inserting `T` alone (`triangleTensor`) and opening it: the naturality of `tensorRightComp⁻¹`, its unit cell
`tensorRightComp_inv_unit_right`, the interchange law and the naturality of `r°`. -/
theorem leftComposite_removeTStar_core :
    ((twistDeltaTensor d).hom ≫ ((tensorRightComp d.T d.TStar d.dual).inv ≫ (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).inv ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (triangleStarTensor d).inv ≫ (ρ_ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))).hom) = (triangleTensor d).hom ≫ (lowerTriangleOpen d d.dual).hom := by
  have hc : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangleStarIso.inv ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext d.triangleStarIso.hom_inv_id (by simp)
  have hsplit : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual))
      ((d.triangle.hom ≫ (ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) =
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((ρ_ d.T).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [← Category.assoc ((lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual)), ← whisker_exchange (lowerTriangleOpen d d.dual).hom (triangleStarTensor d).inv, Category.assoc, rightUnitor_naturality,
    twistDeltaTensor_hom, triangleTensor_hom, triangleStarTensor_inv, hsplit]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual))),
    tensorRightComp_inv_natural_right, Category.assoc,
    ← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((ρ_ d.T).inv ×ₘ 𝟙 (𝟙 d.dual))),
    tensorRightComp_inv_unit_right]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, reassoc_of% hc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    Iso.inv_hom_id_assoc]



end TwoDualizableData

end Cattrace
