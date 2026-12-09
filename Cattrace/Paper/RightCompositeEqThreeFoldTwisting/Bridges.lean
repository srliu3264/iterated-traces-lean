import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.Frames
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.SlotMaps
import Cattrace.Paper.CompareThreeShadowsPentagonRight
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Bicategory.Monoidal.ShadowIsomorphismUpper
import Cattrace.Bicategory.Monoidal.TensorInterchangeLeft
import Cattrace.Paper.CompositeBridgeLemmas

/-!
# The bridges of the right composite's chase (`lem_right_composite_eq_3_fold_twisting`, part)

The mirror of `Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges`: the 2-cells that the chase of the node's 15 steps names
beyond the landed ones, and the three identities stated here.
* `pentRIota`: the insertion `(△*)△` of `T*_A` before `N` and of `T_A` before the triangle `T*_A` already between `N` and `P`, on
  `⟨⟨N ⊙ T* ⊙ P⟩⟩`, landing in `Q₊` (the mirror figure's `Z3' → A3'` without `S`); `pentRPiZ0 : 𝟙 ⟶ Z₀' = b ⊙ E_6 ⊙ E*_y ⊙ b'`, the cells
  `[H3]-[H5]` of `κ_csh` on the pair `(mA, c1A*)`; `pentREshT`: the esh word at `(P ⊙ (T* ⊙ N)) ⊙ M` as `C5^{T*_A}` (the mirror
  figure's `Y5' ≅ A6'`).
* The frame maps are in `SlotMaps`; the two naturalities in `Gamma1SlotRNatural`, `Gamma2SlotRNatural`; the two stated identities
  `rightComposite_straightening_bridge`, `rightComposite_dual_triangle` in `StraighteningBridge`, `DualTriangleBridge`; the opening
  identity `rightComposite_opening` in the parts `Opening1`-`Opening4` (from the cores below).
* `rightComposite_esh_triangles` ((F17'), proved): the carried `T'_A` removed through the tensorator (`rightComposite_removeT_core`,
  `tensorLeftComp₃_inv_assoc`), `△*⁻¹ : A6' → C5` as one cell (`pentRA6ToC5_eq`), and the general `insertRemoveMirror_core`,
  `removeInsert_exchange`, `insertRemoveMirror`: a triangle removed and re-inserted around a cell on the rest of the word.
* The cores of `rightComposite_opening` ((F1'), (F3'), (F4'); proved in the parts `Opening1`-`Opening4`): `rightComposite_insertD2_core`
  (`(θ'1)` and `ι'`'s completion of `T'` against `twistStage1`'s `δ ⊗ U` after `X_N`), `rightComposite_removeTSlot_core` (`twistStage1`'s
  `δ ⊗ U` after `X_M`, opened, its `T` closed and removed, against `ι'`'s `T* ⊗ U` opened) and `rightComposite_split_assoc` (the two
  splittings of `X_{(M ⊙ N) ⊙ P}`); -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section InsertRemoveMirror

variable {B : Type u} [Bicategory.{w, v} B]

/-- The mirror of `insertRemove_core`: `f` inserted on the right by `e⁻¹` and the original `f` removed on the left by `e`. -/
theorem insertRemoveMirror_core {a : B} {f : a ⟶ a} (e : f ≅ 𝟙 a) :
    (ρ_ f).inv ≫ f ◁ e.inv ≫ e.hom ▷ f ≫ (λ_ f).hom = 𝟙 f := by
  rw [← Category.assoc (f ◁ e.inv), whisker_exchange, Category.assoc, leftUnitor_naturality,
    ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, unitors_equal, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

/-- `f` removed on the left by `e`, a cell `ψ` on the rest, `f` re-inserted by `e⁻¹`: together `f ◁ ψ` (the interchange law, the
naturality of `λ`). -/
theorem removeInsert_exchange {a b : B} {f : a ⟶ a} (e : f ≅ 𝟙 a) {r r' : a ⟶ b} (ψ : r ⟶ r') :
    e.hom ▷ r ≫ (λ_ r).hom ≫ ψ ≫ (λ_ r').inv ≫ e.inv ▷ r' = f ◁ ψ := by
  rw [← Category.assoc (λ_ r).hom ψ, ← leftUnitor_naturality, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← whisker_exchange, Category.assoc, hom_inv_whiskerRight, Category.comp_id]

/-- The second copy of `f` inserted after the first by `e⁻¹`, a cell `ψ` on the rest, the first copy removed by `e`: together
`f ◁ ψ` (`insertRemoveMirror_core` whiskered, the interchange law, the naturality of `λ`). -/
theorem insertRemoveMirror {a b : B} {f : a ⟶ a} (e : f ≅ 𝟙 a) {r r' : a ⟶ b} (ψ : r ⟶ r') :
    ((ρ_ f).inv ≫ f ◁ e.inv) ▷ r ≫ (α_ f f r).hom ≫ f ◁ (f ◁ ψ) ≫ e.hom ▷ (f ≫ r') ≫ (λ_ (f ≫ r')).hom = f ◁ ψ := by
  rw [← Category.assoc (f ◁ (f ◁ ψ)), whisker_exchange, Category.assoc, leftUnitor_naturality]
  calc _ = ((ρ_ f).inv ≫ f ◁ e.inv ≫ e.hom ▷ f ≫ (λ_ f).hom) ▷ r ≫ f ◁ ψ := by bicategory
    _ = f ◁ ψ := by rw [insertRemoveMirror_core, id_whiskerRight, Category.id_comp]

end InsertRemoveMirror

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- `(θ'1)`: the insertion of the upper triangle `T'_A = T*_A` after `N`, read on `d.dsh` (`thetaInsert` at the upper datum). -/
def pentRTheta1 : d.dsh.obj (N ≫ P) ≅ d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) :=
  ShadowDatum.thetaInsert d.upperShadowDatum d.upperShadowDatum N P

/-- `(θ'2) = γ'_{N,P}`, the rearrangement of the upper shadow isomorphism, read on `d.dsh` (`gammaUpper` at the upper datum). -/
def pentRTheta2 : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≅ d.dsh.obj (P ≫ (d.upperShadowDatum.T ≫ N)) :=
  ShadowDatum.gammaUpper d.upperShadowDatum d.upperShadowDatum N P

/-- The 2-cell removing `T'_A` between `P` and `N`: `P ⊙ (T' ⊙ N) ⇒ P ⊙ N` (`removeTriangle` at the upper datum). -/
def pentRRemoveT : P ≫ (d.upperShadowDatum.T ≫ N) ⟶ P ≫ N := (ShadowDatum.removeTriangle d.upperShadowDatum P N).hom

/-- `(θ'3)`: the removal of `T'_A` between `P` and `N`, read on `d.dsh` (`thetaRemove` at the upper datum). -/
def pentRTheta3 : d.dsh.obj (P ≫ (d.upperShadowDatum.T ≫ N)) ≅ d.dsh.obj (P ≫ N) :=
  ShadowDatum.thetaRemove d.upperShadowDatum d.upperShadowDatum N P

/-- `θ' = (θ'1) ; (θ'2) ; (θ'3)` (the definition of `thetaUpper`), read on `d.dsh`. -/
theorem pentRTheta_eq :
    (ShadowDatum.thetaUpper d.upperShadowDatum d.upperShadowDatum N P).hom =
      (pentRTheta1 d N P).hom ≫ (pentRTheta2 d N P).hom ≫ (pentRTheta3 d N P).hom := by
  rfl

/-- `(θ'3)` is `⟨⟨−⟩⟩` applied to the removal of the triangle. -/
theorem pentRTheta3_hom : (pentRTheta3 d N P).hom = d.dsh.map (pentRRemoveT d N P) := rfl

/-- The upper datum's triangle 1-cell `T'_A` is `T*_A` up to the associators of `⊙` (`triangleOneCellDual d.evDual d.coevDual`
right-nested against `d.TStar`). -/
def pentRTStar : d.upperShadowDatum.T ≅ d.TStar :=
  (bicategoricalIso d.TStar (MonoidalBicategory.triangleOneCellDual d.evDual d.coevDual)).symm

/-- `⟨M⟩` as the word `S = pentRS` (`sh_obj`, an equality of 1-cells; the conversion cell at which the chase passes from the
functor's `d.sh.obj M` to the pentagon's word `pentRS`, so that every composite is typed syntactically). -/
def pentRSOpen : d.sh.obj M ≅ pentRS d M N P := eqToIso (d.sh_obj M)

/-- `△_A ⊗ U_{A*}`: the closed slot `Z₁' = T_A ⊗ U` of `lem_3_fold_twisting_gamma1_eq_slot_right` reached from the unit slot. -/
def pentRTriangleTensor : 𝟙 (A ⊗ d.dual) ≅ gamma1SlotRZ1 d :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangle (Iso.refl (𝟙 d.dual)))

/-- `△*_A ⊗ U_{A*}` as an isomorphism of 1-cells `U_A ⊗ U_{A*} ≅ T*_A ⊗ U_{A*}` (the unit constraint of `⊗`). -/
def pentRTStarTensor : 𝟙 (A ⊗ d.dual) ≅ d.TStar ⊗ₘ 𝟙 d.dual :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangleStarIso (Iso.refl (𝟙 d.dual)))

/-- `ι' : ⟨⟨N ⊙ T' ⊙ P⟩⟩ ≅ Q₊ = ⟨⟨T* ⊙ N ⊙ D ⊙ P⟩⟩` (the mirror figure's `(△*)△ : Z3' → A3'` without `S`): the block `X_{N ⊙ (T' ⊙ P)}`
split (`tensorRightComp`), `△*_A` inserted before `N` and `△_A` before the triangle `T'` (read as `T*_A`), so `D = T ⊙ T*`. -/
def pentRIota : d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ≅ pentRQplus d M N P :=
  eqToIso (d.dsh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerRightIso
      ((tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).symm ≪≫
        whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp d.upperShadowDatum.T P d.dual).symm)
      d.coevDual)) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerRightIso
      ((λ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerRightIso (pentRTStarTensor d) (N ⊗ₘ 𝟙 d.dual))
      ((d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (d.TStar ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (N ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso
        (tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫
          whiskerLeftIso d.T (pentRTStar d)) d.dual)
        ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ≪⊗≫
    Iso.refl _

/-- `[H3]-[H5]` of `κ_csh` on the pair `(mA, c1A*)`: `ν⁻¹_{A,A*}` inserting `b ⊙ b'`, then `C_E` inserting `E_6 ⊙ E*_y` between them:
`𝟙 ⟶ Z₀' = b ⊙ E_6 ⊙ E*_y ⊙ b'`. -/
def pentRPiZ0 : 𝟙 (A ⊗ d.dual) ⟶ pentRZ0 d :=
  (syllepsis A d.dual).inv ⊗≫ braid A d.dual ◁ (d.evUnit ▷ braid d.dual A) ⊗≫ 𝟙 _

/-- The esh word at `(P ⊙ (T' ⊙ N)) ⊙ M` as `C5^{T*_A} = E*_8 ⊙ Y_P ⊙ Y_{T*} ⊙ Y_{T*} ⊙ Y_N ⊙ Y_T ⊙ Y_M ⊙ E_6` (the mirror figure's
`Y5' ≅ A6'`): the block split (`tensorLeftComp`), the carried `T'` read as `T*_A` (the slot of `C5^Z`), `△*_A` inserted after it and `△_A`
between `N` and `M` (`ε`'s insertions). -/
def pentREshT : d.esh.obj ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M) ≅ twistC5SlotR d M N P d.TStar :=
  eqToIso (d.esh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerRightIso
      ((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).symm ≪≫
        whiskerRightIso ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).symm ≪≫
          whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (tensorLeftComp d.dual d.upperShadowDatum.T N).symm) (𝟙 d.dual ⊗ₘ M))
      d.ev) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerRightIso
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (pentRTStar d)) ≪≫ (ρ_ (𝟙 d.dual ⊗ₘ d.TStar)).symm ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (twistTStarRemove d).symm)
      ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) (whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar)
      (whiskerLeftIso (𝟙 d.dual ⊗ₘ N)
        ((λ_ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)).symm ≪≫ whiskerRightIso (twistTRemove d).symm ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))))) ≪⊗≫
    Iso.refl _

/-- `A6' = C5^{T*_A} → C5`: the slot's `T*_A` removed by `△*_A⁻¹` and the unit box removed (the mirror figure's `△*⁻¹ : A6' → C5`). -/
noncomputable def pentRA6ToC5 : twistC5SlotR d M N P d.TStar ⟶ twistC5 d M N P :=
  twistC5SlotRMap d M N P d.triangleStarIso.inv ≫ (unitBoxC5R d M N P).hom

/-- `B4' → C4`: `B4'` as `C4^{T*_A}`, the slot's `T*_A` removed by `△*_A⁻¹`, the unit box removed (the mirror figure's `△*⁻¹ : B4' → C4`). -/
noncomputable def pentRB4ToC4 : pentRB4 d M N P ⟶ twistC4 d M N P :=
  (pentRB4ToC4Slot d M N P).hom ≫ twistC4SlotRMap d M N P d.triangleStarIso.inv ≫ (unitBoxC4R d M N P).hom

/-- the upper datum's triangle, inverted: through `T' ≅ T*` then `△*⁻¹`. -/
theorem upperTriangle_inv :
    d.upperShadowDatum.triangle.inv = (pentRTStar d).hom ≫ d.triangleStarIso.inv := rfl

/-- `△*⁻¹ : A6' → C5` as one cell: the slot's `T*_A` removed by `twistTStarRemove` and the left unitor, under `E*_d ⊙ (U ⊗ P)`. -/
theorem pentRA6ToC5_eq :
    pentRA6ToC5 d M N P =
      d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁
        ((twistTStarRemove d).hom ▷ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≫
          (λ_ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom)) := by
  rw [pentRA6ToC5, twistC5SlotRMap, twistC5SlotRF_map, twistTStarRemove_hom]
  simp only [unitBoxC5R, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- associativity of the tensorator: `(U ⊗ a_{P,N,M}) ; χ₃⁻¹` against the two binary splittings and the bicategory's associator. -/
theorem tensorLeftComp₃_inv_assoc :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (α_ P N M).hom) ≫ (tensorLeftComp₃ d.dual P N M).inv =
      (tensorLeftComp d.dual (P ≫ N) M).inv ≫ (tensorLeftComp d.dual P N).inv ▷ (𝟙 d.dual ⊗ₘ M) ≫
        (α_ (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ M)).hom := by
  have h := tensorLeftMerge_assoc P N M d.dual
  simp only [tensorLeftMerge_eq_tensorLeftComp_hom] at h
  have hα : (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (α_ P N M).inv) ≫
      (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (α_ P N M).hom) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [tensorLeftComp₃, Iso.trans_inv, whiskerLeftIso_inv]
  rw [← cancel_epi ((tensorLeftComp d.dual P N).hom ▷ (𝟙 d.dual ⊗ₘ M) ≫ (tensorLeftComp d.dual (P ≫ N) M).hom),
    ← cancel_mono ((𝟙 d.dual ⊗ₘ P) ◁ (tensorLeftComp d.dual N M).hom ≫ (tensorLeftComp d.dual P (N ≫ M)).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h, hα, Category.comp_id]

/-- The core of (F17'): removing `T'` from `(P ⊙ (T' ⊙ N)) ⊙ M` under `U_{A*} ⊗ −`, reassociating and splitting by the tensorator equals
splitting first and removing the segment `U ⊗ T'` through `T' ≅ T*` and `twistTStarRemove` (the naturality of `tensorLeftComp⁻¹` in both
arguments, its unit cell and its associativity). -/
theorem rightComposite_removeT_core :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) ▷ M)) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (α_ P N M).hom) ≫ (tensorLeftComp₃ d.dual P N M).inv =
      (tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫
        ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁
          ((tensorLeftComp d.dual d.upperShadowDatum.T N).inv ≫
            ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (pentRTStar d).hom) ≫ (twistTStarRemove d).hom) ▷ (𝟙 d.dual ⊗ₘ N) ≫
            (λ_ (𝟙 d.dual ⊗ₘ N)).hom)) ▷ (𝟙 d.dual ⊗ₘ M) ≫
        (α_ (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ N) (𝟙 d.dual ⊗ₘ M)).hom := by
  have hsplit : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) =
      (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (d.upperShadowDatum.triangle.inv ▷ N)) ≫
        (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (λ_ N).hom) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hc : (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (λ_ N).hom) ≫
      (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (λ_ N).inv) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hlam : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ N).hom) =
      (tensorLeftComp d.dual (𝟙 A) N).inv ≫ ((tensorFun B).mapId (d.dual, A)).hom ▷ (𝟙 d.dual ⊗ₘ N) ≫
        (λ_ (𝟙 d.dual ⊗ₘ N)).hom := by
    have hu := congrArg (fun z => (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (λ_ N).hom) ≫ z ≫
      ((tensorFun B).mapId (d.dual, A)).hom ▷ (𝟙 d.dual ⊗ₘ N) ≫ (λ_ (𝟙 d.dual ⊗ₘ N)).hom)
      (tensorLeftComp_inv_unit_left d.dual N)
    simpa only [Category.assoc, reassoc_of% hc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
      Category.comp_id] using hu.symm
  have htri : (tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ d.upperShadowDatum.triangle.inv) ≫
      ((tensorFun B).mapId (d.dual, A)).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (pentRTStar d).hom) ≫ (twistTStarRemove d).hom := by
    rw [twistTStarRemove_hom, ← Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by rw [upperTriangle_inv]; rfl)
  rw [tensorLeftComp₃_inv_assoc, ← Category.assoc, DualPair.tensorLeftComp_inv_natural_left, Category.assoc,
    ← comp_whiskerRight_assoc, tensorLeftComp_inv_natural_right, hsplit, hlam,
    ← Category.assoc ((tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (d.upperShadowDatum.triangle.inv ▷ N))),
    DualPair.tensorLeftComp_inv_natural_left, Category.assoc, ← comp_whiskerRight_assoc, htri]

/-- (F17'): the removal of the carried `T'_A` on the esh word, the associator `⟨a⟩⟩` and `ε⁻¹ = twistStage5⁻¹` against reading the word as
`C5^{T*_A}` and removing the slot's `T*_A`: the triangle cells act on disjoint segments (the interchange law, the naturality of the
tensorator `tensorLeftComp` and of the unitors). Proved in place. -/
theorem rightComposite_esh_triangles :
    d.esh.map (pentRRemoveT d N P ▷ M) ≫ d.esh.map (α_ P N M).hom ≫ (twistStage5 d M N P).inv =
      (pentREshT d M N P).hom ≫ pentRA6ToC5 d M N P := by
  have hL : d.esh.map (pentRRemoveT d N P ▷ M) ≫ d.esh.map (α_ P N M).hom ≫ (twistStage5 d M N P).inv =
      𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((P ◁ (d.upperShadowDatum.triangle.inv ▷ N ≫ (λ_ N).hom)) ▷ M)) ≫
          (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (α_ P N M).hom) ≫ (tensorLeftComp₃ d.dual P N M).inv) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).inv ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫ 𝟙 (twistC5 d M N P) := by
    simp only [esh_map, twistStage5, pentRRemoveT, ShadowDatum.removeTriangle, bicategoricalIsoComp, Iso.trans_inv,
      Iso.trans_hom, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.inv,
      Category.assoc]
    rw [eqToHom_esh_comp]
    bicategory
  have hL' : d.esh.map (pentRRemoveT d N P ▷ M) ≫ d.esh.map (α_ P N M).hom ≫ (twistStage5 d M N P).inv = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫
          ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv ≫
            (𝟙 d.dual ⊗ₘ P) ◁ (tensorLeftComp d.dual d.upperShadowDatum.T N).inv) ▷ (𝟙 d.dual ⊗ₘ M)) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (pentRTStar d).hom) ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
          ((twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))))) ⊗≫ 𝟙 (twistC5 d M N P) := by
    rw [hL, rightComposite_removeT_core]
    calc _ = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫
          ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv ≫
            (𝟙 d.dual ⊗ₘ P) ◁ (tensorLeftComp d.dual d.upperShadowDatum.T N).inv) ▷ (𝟙 d.dual ⊗ₘ M)) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (pentRTStar d).hom) ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((twistTStarRemove d).hom ▷ ((𝟙 d.dual ⊗ₘ N) ≫ 𝟙 (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≫
            (λ_ ((𝟙 d.dual ⊗ₘ N) ≫ 𝟙 (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom ≫
            (𝟙 d.dual ⊗ₘ N) ◁ ((twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)) ≫
            (λ_ ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).inv ≫
            (twistTStarRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫ 𝟙 (twistC5 d M N P) := by bicategory
      _ = _ := by rw [removeInsert_exchange]
  have hR : (pentREshT d M N P).hom ≫ pentRA6ToC5 d M N P = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫
          ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv ≫
            (𝟙 d.dual ⊗ₘ P) ◁ (tensorLeftComp d.dual d.upperShadowDatum.T N).inv) ▷ (𝟙 d.dual ⊗ₘ M)) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (pentRTStar d).hom) ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
          ((twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev))))) ⊗≫ 𝟙 (twistC5 d M N P) := by
    rw [pentRA6ToC5_eq]
    simp only [pentREshT, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, eqToIso.hom, Category.assoc]
    rw [eqToHom_esh_comp]
    calc _ = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ ((P ≫ (d.upperShadowDatum.T ≫ N)) ≫ M)) ≫ d.ev)) ⊗≫
        d.evDual ◁ (((tensorLeftComp d.dual (P ≫ (d.upperShadowDatum.T ≫ N)) M).inv ≫
          ((tensorLeftComp d.dual P (d.upperShadowDatum.T ≫ N)).inv ≫
            (𝟙 d.dual ⊗ₘ P) ◁ (tensorLeftComp d.dual d.upperShadowDatum.T N).inv) ▷ (𝟙 d.dual ⊗ₘ M)) ▷ d.ev) ⊗≫
        d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (pentRTStar d).hom) ▷
          ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
          d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ (((ρ_ (𝟙 d.dual ⊗ₘ d.TStar)).inv ≫ (𝟙 d.dual ⊗ₘ d.TStar) ◁ (twistTStarRemove d).inv) ▷
              ((𝟙 d.dual ⊗ₘ N) ≫ 𝟙 (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≫
            (α_ (𝟙 d.dual ⊗ₘ d.TStar) (𝟙 d.dual ⊗ₘ d.TStar) ((𝟙 d.dual ⊗ₘ N) ≫ 𝟙 (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom ≫
            (𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁ ((twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ M) ≫ d.ev)))) ≫
            (twistTStarRemove d).hom ▷ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev) ≫
            (λ_ ((𝟙 d.dual ⊗ₘ d.TStar) ≫ (𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).hom)) ⊗≫ 𝟙 (twistC5 d M N P) := by bicategory
      _ = _ := by rw [insertRemoveMirror]
  exact hL'.trans hR.symm

/-- `eqToHom` of the (definitional) value of `⟨⟨−⟩⟩` on objects, absorbed into the following cell (the unwhiskered form of
`whiskerLeft_eqToHom_dsh_comp`). -/
theorem eqToHom_dsh_comp {X : A ⟶ A} (p : d.dsh.obj X = d.evDual ≫ (braid d.dual A ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))
    {Y : unitObj B ⟶ unitObj B} (g : d.evDual ≫ (braid d.dual A ≫ ((X ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ⟶ Y) : eqToHom p ≫ g = g :=
  Category.id_comp g

/-- `(θ'1)` on the nose: `⟨⟨N ◁ (l°_P⁻¹ ; (△'_A ▷ P))⟩⟩`. -/
theorem pentRTheta1_hom :
    (pentRTheta1 d N P).hom = d.dsh.map (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P)) := rfl

/-- `pentRTStarTensor` on the nose: `ι⁻¹ ; (△* ⊗ U)`. -/
theorem pentRTStarTensor_hom :
    (pentRTStarTensor d).hom =
      ((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 d.dual)) := rfl

/-- `pentRTriangleTensor⁻¹` on the nose: `(△⁻¹ ⊗ U) ; ι`. -/
theorem pentRTriangleTensor_inv :
    (pentRTriangleTensor d).inv =
      (tensorFun B).map₂ (d.triangle.inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId (A, d.dual)).hom := rfl

/-- The `⊗ U`-whiskered `l°⁻¹ ; (△ ▷ T') ; (T ◁ (T' ≅ T*))` of `ι'` on the nose. -/
theorem pentRIota_tri_hom :
    (tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual).hom =
      (tensorFun B).map₂ (((λ_ d.upperShadowDatum.T).inv ≫ d.triangle.hom ▷ d.upperShadowDatum.T ≫ d.T ◁ (pentRTStar d).hom) ×ₘ
        𝟙 (𝟙 d.dual)) := rfl

/-- The upper datum's triangle 2-cell: `△*` then `T* ≅ T'`. -/
theorem upperTriangle_hom : d.upperShadowDatum.triangle.hom = d.triangleStarIso.hom ≫ (pentRTStar d).inv := rfl

/-- The triangle `△'` of the upper datum inserted and completed to `D = T ⊙ T*` by `ι'`'s cell is `δ = △ ; r°⁻¹ ; (T ◁ △*)`
(`twistDelta`): `△' = △* ; (T* ≅ T')`, the naturality of `l°`, the interchange law and `l°_U = r°_U`. -/
theorem rightTriangleInsert_eq :
    d.upperShadowDatum.triangle.hom ≫
        ((λ_ d.upperShadowDatum.T).inv ≫ d.triangle.hom ▷ d.upperShadowDatum.T ≫ d.T ◁ (pentRTStar d).hom) =
      d.triangle.hom ≫ (ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom := by
  have e1 : (pentRTStar d).inv ≫ (λ_ d.upperShadowDatum.T).inv ≫ d.triangle.hom ▷ d.upperShadowDatum.T ≫
      d.T ◁ (pentRTStar d).hom = (λ_ d.TStar).inv ≫ d.triangle.hom ▷ d.TStar := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (𝟙 A ◁ (pentRTStar d).inv),
      whisker_exchange, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  rw [upperTriangle_hom, Category.assoc, e1, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange,
    ← Category.assoc d.triangle.hom, rightUnitor_inv_naturality, Category.assoc, unitors_inv_equal]

/-- The core of (F3') on the second triangle: inserting `T'_A` after `N` by `(θ'1)` on `X_{N ⊙ P}`, splitting (`φ⁻¹` twice) and
completing `T'` to `D = T ⊙ T*` (`ι'`'s cell) equals splitting `X_{N ⊙ P}` and inserting `δ_A ⊗ U` after `X_N` (`twistStage1`'s cell):
the naturality of `tensorRightComp⁻¹` in both arguments, its unit cell `tensorRightComp_inv_unit` and `rightTriangleInsert_eq`
(the mirror of `leftComposite_insertD1_core`). -/
theorem rightComposite_insertD2_core :
    ((tensorFun B).map₂ ((N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P)) ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).inv ≫
        (N ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.upperShadowDatum.T P d.dual).inv ≫
        (N ⊗ₘ 𝟙 d.dual) ◁ ((tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual))) =
      (tensorRightComp N P d.dual).inv ≫
        (N ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (P ⊗ₘ 𝟙 d.dual)).inv ≫ (twistDeltaTensor d).hom ▷ (P ⊗ₘ 𝟙 d.dual)) := by
  have hsplit : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P) ×ₘ 𝟙 (𝟙 d.dual)) =
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((λ_ P).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.upperShadowDatum.triangle.hom ▷ P) ×ₘ 𝟙 (𝟙 d.dual)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hmerge : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.upperShadowDatum.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (((λ_ d.upperShadowDatum.T).inv ≫ d.triangle.hom ▷ d.upperShadowDatum.T ≫ d.T ◁ (pentRTStar d).hom) ×ₘ
        𝟙 (𝟙 d.dual)) =
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.triangle.hom ≫ (ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (rightTriangleInsert_eq d) (by simp)
  rw [← Category.assoc, tensorRightComp_inv_natural_right, Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
  congr 2
  rw [hsplit]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.upperShadowDatum.triangle.hom ▷ P) ×ₘ 𝟙 (𝟙 d.dual))),
    tensorRightComp_inv_natural_left]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((λ_ P).inv ×ₘ 𝟙 (𝟙 d.dual))), tensorRightComp_inv_unit]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, pentRIota_tri_hom, Category.assoc, hmerge, ← twistDeltaTensor_hom]

/-- `rightComposite_insertD2_core` under `− ▷ C*_2`, with `ι'`'s insertion of `T* ⊗ U` before `N` interleaved (the interchange law
moves it past the completion of `T'`): the exact shape of the cells in the opened left side. -/
theorem rightComposite_insertD2_core' :
    ((tensorFun B).map₂ ((N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P)) ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).inv ≫
        (N ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.upperShadowDatum.T P d.dual).inv) ▷ d.coevDual ≫
      (((λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (pentRTStarTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual)) ▷
        ((d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual ≫
      (((d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual)) ◁ ((tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual =
    ((tensorRightComp N P d.dual).inv ≫
        (N ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (P ⊗ₘ 𝟙 d.dual)).inv ≫ (twistDeltaTensor d).hom ▷ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual ≫
      (((λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (pentRTStarTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual)) ▷
        (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual))) ▷ d.coevDual := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight]
  congr 1
  rw [← whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% (rightComposite_insertD2_core d N P)]

/-- The core of (F3')/(F4') on the first triangle: inserting `δ_A ⊗ U` after `X_M` (`twistStage1`), opening `D` into its events
(`gamma1Stage1`), closing the `T` again (`gamma1SlotRC1Open⁻¹`) and removing it by `△⁻¹` and `ι` (the slot cell) equals inserting
`T*` alone (`pentRTStarTensor`) and opening it: the interchange law, the naturality of `tensorRightComp⁻¹`, its unit cell
`tensorRightComp_inv_unit_right` and the naturality of the unitors (the mirror of `leftComposite_removeTStar_core`). -/
theorem rightComposite_removeTSlot_core :
    (twistDeltaTensor d).hom ≫ (tensorRightComp d.T d.TStar d.dual).inv ≫
        (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫
        ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom ≫
        (lowerTriangleOpen d d.dual).inv ▷ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫
        (pentRTriangleTensor d).inv ▷ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫
        (λ_ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))).hom =
      (pentRTStarTensor d).hom ≫ (upperTriangleOpen d d.dual).hom := by
  have hc : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangle.inv ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext d.triangle.hom_inv_id (by simp)
  have hsplit : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.triangle.hom ≫ (ρ_ d.T).inv ≫ d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) =
      (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) (d.triangle.hom ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((ρ_ d.T).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫
        (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual)) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have hpre : (lowerTriangleOpen d d.dual).hom ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫
      ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (upperTriangleOpen d d.dual).hom ≫
      (lowerTriangleOpen d d.dual).inv ▷ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫
      (pentRTriangleTensor d).inv ▷ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (λ_ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))).hom =
      (pentRTriangleTensor d).inv ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (λ_ (d.TStar ⊗ₘ 𝟙 d.dual)).hom ≫
        (upperTriangleOpen d d.dual).hom := by
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, hom_inv_whiskerRight_assoc, ← Category.assoc, whisker_exchange,
      Category.assoc, leftUnitor_naturality]
  rw [hpre]
  suffices h : (twistDeltaTensor d).hom ≫ (tensorRightComp d.T d.TStar d.dual).inv ≫
      (pentRTriangleTensor d).inv ▷ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (λ_ (d.TStar ⊗ₘ 𝟙 d.dual)).hom = (pentRTStarTensor d).hom by
    rw [← h]; simp only [Category.assoc]
  rw [twistDeltaTensor_hom, pentRTriangleTensor_inv, pentRTStarTensor_hom, hsplit]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.T ◁ d.triangleStarIso.hom) ×ₘ 𝟙 (𝟙 d.dual))), tensorRightComp_inv_natural_right]
  simp only [Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((ρ_ d.T).inv ×ₘ 𝟙 (𝟙 d.dual))), tensorRightComp_inv_unit_right]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc]
  rw [← Category.assoc ((d.T ⊗ₘ 𝟙 d.dual) ◁ (((tensorFun B).mapId (A, d.dual)).inv ≫
      (tensorFun B).map₂ (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 d.dual)))), whisker_exchange, Category.assoc,
    ← Category.assoc (ρ_ (d.T ⊗ₘ 𝟙 d.dual)).inv, ← rightUnitor_inv_naturality, Category.assoc, Category.assoc,
    reassoc_of% hc, Iso.inv_hom_id_assoc, ← unitors_inv_equal, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The two splittings of `X_{(M ⊙ N) ⊙ P}`: through `a_{M,N,P}` then `φ⁻¹_{M, N ⊙ P}` and `φ⁻¹_{N,P}` (the left side's `κ_csh` and
`ι'`) against `φ⁻¹_{M ⊙ N, P}` and `φ⁻¹_{M,N}` (`twistStage1`) and the associator of `⊙`: the tensorator's associativity
(`tensorRightMerge_assoc`). -/
theorem rightComposite_split_assoc :
    (tensorFun B).map₂ ((α_ M N P).hom ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp M (N ≫ P) d.dual).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N P d.dual).inv =
      (tensorRightComp (M ≫ N) P d.dual).inv ≫ (tensorRightComp M N d.dual).inv ▷ (P ⊗ₘ 𝟙 d.dual) ≫
        (α_ (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual) (P ⊗ₘ 𝟙 d.dual)).hom := by
  have h := tensorRightMerge_assoc M N P d.dual
  simp only [tensorRightMerge_eq_tensorRightComp_hom] at h
  have hα : (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((α_ M N P).inv ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((α_ M N P).hom ×ₘ 𝟙 (𝟙 d.dual)) = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_id]
    congr 1
    exact Prod.ext (by simp) (by simp)
  rw [← cancel_mono (α_ (M ⊗ₘ 𝟙 d.dual) (N ⊗ₘ 𝟙 d.dual) (P ⊗ₘ 𝟙 d.dual)).inv,
    ← cancel_epi ((tensorRightComp M N d.dual).hom ▷ (P ⊗ₘ 𝟙 d.dual) ≫ (tensorRightComp (M ≫ N) P d.dual).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% h, reassoc_of% hα]
  simp only [Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, hom_inv_whiskerRight]

end TwoDualizableData

end Cattrace
