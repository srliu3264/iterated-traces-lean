import Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNaturalProof
import Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkComp
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The target frames agree: `MidTargetFrame` from the passenger at a composite box, for every conversion `μK`

Six theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). `d : TwoDualizableData A`, `M N P : A ⟶ A`,
`K = (bigSqEvK d).T`, and `μK : b_{A*,A} ⊙ d.coevDual ≅ (U_{A*} ⊗ K) ⊙ d.ev` an arbitrary isomorphism.

* `midTargetFrame_of_passLoSnkComp d M N P μK (hLC : Cattrace.ZigzagBraided.PassLoSnkComp P K d.coev d.ev) : MidTargetFrame d M N P μK`. The conclusion
  is the proposition of `Cattrace.Paper.UmbraSquareBWeak.FramesAgreeSourceOfCocycle`, unchanged: for the braided events of `upperEvents d`, the
  shadow of `bigSqBeta3 d M P μK` whiskered by `(lowerEvents d).T ≫ N` equals the shadow of a re-bracketing, `bigSqMidB2 d M N P μK`,
  `nuOpen` inverted, the zigzag isomorphism of `genSourceEvents d M` inverted in the box, and `bigSqNuTgt d M N P`. The hypothesis is the
  proposition of `Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkComp`: the passenger `Cattrace.ZigzagBraided.passLoSnk` at the composite box
  `P ≫ K` is the paste of the passengers at `K` and at `P`.
* `midTargetFrame_passenger_abs` — over an arbitrary bicategory (Mathlib only): the passenger of `Q` followed by the sink conversion of `Q` is, through
  `β2 : P ⊙ K ≅ Q`, the passenger of `K` followed by the sink conversion of `K`, under `P ◁ −`; from a factorization of the conversion
  (`hF`), the naturality of the passenger in its box (`hNB`) and in its sink (`hNS`), and the passenger at the composite (`hLC`).
* `midTargetFrame_box_abs` — over an arbitrary bicategory: the box identity, given the conclusion of `midTargetFrame_passenger_abs`; re-bracketing only.
* `midTargetFrame_frame_chase` — over an arbitrary category: two naturality squares of an opening turn two upper box maps into lower ones.
* `zbLoMapSnkIso_trans`, `zbLoMapSnk_map₂_inv` — the sink map `Cattrace.ZigzagBraided.zbLoMapSnkIso` of the lower zigzag is functorial on isomorphisms of
  the sink, and its value at `(U ⊗ θ⁻¹) ▷ e` is the inverse of its value at the isomorphism `(U ⊗ θ) ▷ e`.

**The class.** The statements about the monoidal bicategory bind `SymmetricMonoidalBicategoryWeak`.

**Proof.** The hypotheses of `midTargetFrame_passenger_abs` are closed by the definition of `bigSqMuF` with `zbLoMapSnkIso_trans` (three times),
`Cattrace.ZigzagBraided.passLoSnk_natural_box` at `bigSqBeta2 d P` inverted (with `zbLoMapSnk_map₂_inv`), `Cattrace.ZigzagBraided.passLoSnk_natural_snk` at `μK`
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`) and `hLC`. `midTargetFrame_box_abs` then gives an equation of 2-cells of boxes; the shadow
`Cattrace.ScalarBox.shLoMap` of the braided events is applied to it (`Cattrace.ScalarBox.shLoMap_comp`, `Cattrace.Bicategory.Monoidal.ScalarBoxNatural`), and
`midTargetFrame_frame_chase` with `nuOpen_natural_box`, twice (`Cattrace.Paper.UmbraSquareBWeak.Leaves.NuOpenNaturalProof`), brings the right side
to the form of the statement.

**Source.** No document states it; it is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.PassLoSnkCompProof`, which removes the
hypothesis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas -/

/-- The passenger square behind the box identity (any bicategory):
the passenger of `Q` followed by the sink conversion of `Q` is, through `β2 : P ⊙ K ≅ Q`, the passenger of `K`
followed by the sink conversion of `K`, under `P ◁ −` — from the factorization `hF` of the conversion, the naturality of the passenger in
its box (`hNB`) and in its sink (`hNS`), and the passenger at the composite `P ⊙ K` (`hLC`). -/
theorem midTargetFrame_passenger_abs {B' : Type u} [Bicategory.{w, v} B'] {x : B'}
    {P K Q T ZK ZP1 ZPK' ZPK ZQ : x ⟶ x}
    (s1 : Q ≅ ZP1) (m1 : ZP1 ≅ ZPK') (t1 : ZPK' ≅ ZPK) (b1 : ZPK ≅ ZQ) (zbF : Q ≅ ZQ) (zbK : K ≅ ZK)
    (plsQ : Q ≫ T ≅ ZQ) (plsPK : (P ≫ K) ≫ T ≅ ZPK) (plsK : K ≫ T ≅ ZK) (plsP' : P ≫ ZK ≅ ZPK') (plsP : P ≫ K ≅ ZP1)
    (β2 : P ≫ K ≅ Q)
    (hF : zbF = s1 ≪≫ m1 ≪≫ t1 ≪≫ b1) (hβ : β2.inv = s1.hom ≫ plsP.inv)
    (hNB : β2.inv ▷ T ≫ plsPK.hom = plsQ.hom ≫ b1.inv)
    (hLC : plsPK.hom = (α_ P K T).hom ≫ P ◁ plsK.hom ≫ plsP'.hom ≫ t1.hom)
    (hNS : P ◁ zbK.hom ≫ plsP'.hom = plsP.hom ≫ m1.hom) :
    plsQ.hom ≫ zbF.inv ≫ β2.inv = β2.inv ▷ T ≫ (α_ P K T).hom ≫ P ◁ (plsK.hom ≫ zbK.inv) := by
  have h1 : plsP'.hom ≫ m1.inv ≫ plsP.inv = P ◁ zbK.inv := by
    have : plsP'.hom = P ◁ zbK.inv ≫ plsP.hom ≫ m1.hom := by
      rw [← hNS, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rw [this]
    simp
  have h2 : plsQ.hom ≫ b1.inv = β2.inv ▷ T ≫ plsPK.hom := hNB.symm
  have h3 : plsQ.hom ≫ zbF.inv ≫ β2.inv = plsQ.hom ≫ b1.inv ≫ t1.inv ≫ m1.inv ≫ plsP.inv := by
    subst hF
    simp only [Iso.trans_inv, Category.assoc]
    rw [hβ, Iso.inv_hom_id_assoc]
  rw [h3, reassoc_of% h2, hLC]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
  rw [h1]

/-- The box identity of `MidTargetFrame` (any bicategory), in the text of `bigSqBeta3`, `bigSqMidB2`, `bigSqNuTgt`: given
the conclusion `hstar` of `midTargetFrame_passenger_abs`, both sides are
the same cells in the same order; coherence. -/
theorem midTargetFrame_box_abs {B' : Type u} [Bicategory.{w, v} B'] {x : B'}
    {P K Q T M V ZK ZP1 ZQ ZM ZGh ZupG : x ⟶ x}
    (s1 : Q ≅ ZP1) (plsP : P ≫ K ≅ ZP1) (β2 : P ≫ K ≅ Q) (zbFs : ZQ ≅ Q) (zbF : Q ≅ ZQ) (zbK : K ≅ ZK)
    (plsQ : Q ≫ T ≅ ZQ) (plsK : K ≫ T ≅ ZK) (plcM : K ≫ M ≅ ZM) (zbS : ZM ≅ ZGh) (ζG : ZupG ≅ ZGh)
    (hβ : β2.inv = s1.hom ≫ plsP.inv) (hzbFs : zbFs.hom = zbF.inv)
    (hstar : plsQ.hom ≫ zbF.inv ≫ β2.inv = β2.inv ▷ T ≫ (α_ P K T).hom ≫ P ◁ (plsK.hom ≫ zbK.inv)) :
    (whiskerRightIso ((α_ Q T M).symm ≪≫ whiskerRightIso (plsQ ≪≫ zbFs) M ≪≫
        (whiskerRightIso (s1 ≪≫ plsP.symm) M ≪≫ α_ P K M ≪≫ whiskerLeftIso P (plcM ≪≫ zbS ≪≫ ζG.symm))) V).hom =
      (α_ Q (T ≫ M) V ≪≫ whiskerLeftIso Q (α_ T M V)).hom ≫
        (whiskerRightIso β2 (T ≫ (M ≫ V))).inv ≫
        (whiskerLeftIso P (whiskerRightIso plsK.symm (M ≫ V) ≪≫ α_ K T (M ≫ V)) ≪≫ (α_ P K (T ≫ (M ≫ V))).symm).inv ≫
        (whiskerLeftIso P (whiskerRightIso zbK (M ≫ V))).inv ≫
        (whiskerLeftIso P (whiskerRightIso plcM.symm V ≪≫ α_ K M V)).inv ≫
        (whiskerLeftIso P (whiskerRightIso zbS V)).hom ≫
        (whiskerLeftIso P (whiskerRightIso ζG.symm V)).hom ≫ (α_ P ZupG V).symm.hom := by
  have hL : (whiskerRightIso ((α_ Q T M).symm ≪≫ whiskerRightIso (plsQ ≪≫ zbFs) M ≪≫
        (whiskerRightIso (s1 ≪≫ plsP.symm) M ≪≫ α_ P K M ≪≫ whiskerLeftIso P (plcM ≪≫ zbS ≪≫ ζG.symm))) V).hom =
      𝟙 _ ⊗≫ ((plsQ.hom ≫ zbF.inv ≫ β2.inv) ▷ M) ▷ V ⊗≫ P ◁ (plcM.hom ▷ V) ⊗≫ P ◁ (zbS.hom ▷ V) ⊗≫ P ◁ (ζG.inv ▷ V) ⊗≫
        𝟙 ((P ≫ ZupG) ≫ V) := by
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hzbFs, hβ]
    bicategory
  rw [hL, hstar]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv]
  bicategory

/-- The frame of `MidTargetFrame` (any category): the two naturality squares `h7`, `h8` of the opening `n` turn the upper box maps
`u7`, `u8` between `n₁⁻¹` and `n₂` into the lower box maps `l7`, `l8`. -/
theorem midTargetFrame_frame_chase {C : Type*} [Category C] {X0 X1 X2 X3 X4 X5 X6 X7 X8 U6 U7 U8 : C}
    {a0 : X0 ⟶ X8} {a1 : X0 ⟶ X1} {b2 : X1 ⟶ X2} {b3 : X2 ⟶ X3} {b4 : X3 ⟶ X4} {b5 : X4 ⟶ X5} {b6 : X5 ⟶ X6}
    (n1 : U6 ≅ X6) {u7 : U6 ⟶ U7} {n1' : U7 ⟶ X7} {l7 : X6 ⟶ X7} {u8 : U7 ⟶ U8} {n2 : U8 ⟶ X8} {l8 : X7 ⟶ X8}
    (h7 : u7 ≫ n1' = n1.hom ≫ l7) (h8 : u8 ≫ n2 = n1' ≫ l8)
    (hbox : a0 = a1 ≫ b2 ≫ b3 ≫ b4 ≫ b5 ≫ b6 ≫ l7 ≫ l8) :
    a0 = a1 ≫ (b2 ≫ b3 ≫ b4 ≫ b5 ≫ b6) ≫ n1.inv ≫ u7 ≫ (u8 ≫ n2) := by
  rw [hbox, h8, reassoc_of% h7]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The sink map of the lower zigzag is functorial on isomorphisms of the sink (`map₂_id_mkHom_comp` under the whiskerings). -/
theorem zbLoMapSnkIso_trans {A A' : B} (ĉ : unitObj B ⟶ A ⊗ A') {ê ê' ê'' : A' ⊗ A ⟶ unitObj B} (φ : ê ≅ ê') (ψ : ê' ≅ ê'') :
    Cattrace.ZigzagBraided.zbLoMapSnkIso ĉ (φ ≪≫ ψ) = Cattrace.ZigzagBraided.zbLoMapSnkIso ĉ φ ≪≫ Cattrace.ZigzagBraided.zbLoMapSnkIso ĉ ψ := by
  ext
  rw [Iso.trans_hom, Cattrace.ZigzagBraided.zbLoMapSnkIso_hom, Cattrace.ZigzagBraided.zbLoMapSnkIso_hom, Cattrace.ZigzagBraided.zbLoMapSnkIso_hom, Iso.trans_hom]
  unfold Cattrace.ZigzagBraided.zbLoMapSnk
  rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp,
    ← Bicategory.comp_whiskerRight, map₂_id_mkHom_comp]

/-- The sink map of the lower zigzag at `(U ⊗ θ⁻¹) ▷ e` is the inverse of its version on the isomorphism `(U ⊗ θ) ▷ e` (by
definition; stated for an arbitrary `θ` so that no cell is unfolded). -/
theorem zbLoMapSnk_map₂_inv {A A' : B} (ĉ : unitObj B ⟶ A ⊗ A') (e : A' ⊗ A ⟶ unitObj B) {f f' : A ⟶ A} (θ : f' ≅ f) :
    Cattrace.ZigzagBraided.zbLoMapSnk ĉ ((tensorFun B).map₂ (𝟙 (𝟙 A') ×ₘ θ.inv) ▷ e) =
      (Cattrace.ZigzagBraided.zbLoMapSnkIso ĉ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A')) θ)) e)).inv :=
  rfl

variable {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)
  (μK : braid d.dual A ≫ d.coevDual ≅ (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)

/-- **The target frames agree, from the passenger at a composite box**:
 `MidTargetFrame d M N P μK` follows, for every conversion `μK`, from the passenger at
the composite box `P ⊙ K̂` (`Cattrace.ZigzagBraided.PassLoSnkComp P K̂ C E`). Steps: `midTargetFrame_passenger_abs` (`passLoSnk_natural_box`,
`passLoSnk_natural_snk`, `zbLoMapSnkIso_trans`), `midTargetFrame_box_abs`, the functoriality of `Sh_P̂`, `nuOpen_natural_box` twice (`midTargetFrame_frame_chase`). -/
theorem midTargetFrame_of_passLoSnkComp (hLC : Cattrace.ZigzagBraided.PassLoSnkComp P (bigSqEvK d).T d.coev d.ev) :
    MidTargetFrame d M N P μK := by
  have hμ : bigSqMuF d P μK =
      bigSqSinkPass d P ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ P) μK ≪≫
        ((α_ (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) d.ev).symm ≪≫
          whiskerRightIso (tensorLeftComp d.dual P (bigSqEvK d).T) d.ev) ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (bigSqBeta2 d P))) d.ev := by
    ext
    simp only [bigSqMuF, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
  have hF : Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK) =
      Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqSinkPass d P) ≪≫
        Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) μK) ≪≫
        Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev ((α_ (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) d.ev).symm ≪≫
          whiskerRightIso (tensorLeftComp d.dual P (bigSqEvK d).T) d.ev) ≪≫
        Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (bigSqBeta2 d P))) d.ev) := by
    rw [hμ, zbLoMapSnkIso_trans, zbLoMapSnkIso_trans, zbLoMapSnkIso_trans]
  have hβ : (bigSqBeta2 d P).inv =
      (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqSinkPass d P)).hom ≫
        (Cattrace.ZigzagBraided.passLoSnk P d.coev (braid d.dual A ≫ d.coevDual)).inv := rfl
  have hzbFs : (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK).symm).hom =
      (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK)).inv := rfl
  have hNB : (bigSqBeta2 d P).inv ▷ (lowerEvents d).T ≫ (Cattrace.ZigzagBraided.passLoSnk (P ≫ (bigSqEvK d).T) d.coev d.ev).hom =
      (Cattrace.ZigzagBraided.passLoSnk ((genSinkEvents d P).T) d.coev d.ev).hom ≫
        (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev
          (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (bigSqBeta2 d P))) d.ev)).inv := by
    rw [← zbLoMapSnk_map₂_inv]
    exact Cattrace.ZigzagBraided.passLoSnk_natural_box (bigSqBeta2 d P).inv d.coev d.ev
  have hNS : P ◁ (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev μK).hom ≫
        (Cattrace.ZigzagBraided.passLoSnk P d.coev ((𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)).hom =
      (Cattrace.ZigzagBraided.passLoSnk P d.coev (braid d.dual A ≫ d.coevDual)).hom ≫
        (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (whiskerLeftIso (𝟙 d.dual ⊗ₘ P) μK)).hom := by
    rw [Cattrace.ZigzagBraided.zbLoMapSnkIso_hom, Cattrace.ZigzagBraided.zbLoMapSnkIso_hom, whiskerLeftIso_hom]
    exact Cattrace.ZigzagBraided.passLoSnk_natural_snk P d.coev μK.hom
  have hLC' : (Cattrace.ZigzagBraided.passLoSnk (P ≫ (bigSqEvK d).T) d.coev d.ev).hom =
      (α_ P (bigSqEvK d).T (lowerEvents d).T).hom ≫ P ◁ (Cattrace.ZigzagBraided.passLoSnk (bigSqEvK d).T d.coev d.ev).hom ≫
        (Cattrace.ZigzagBraided.passLoSnk P d.coev ((𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)).hom ≫
        (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev ((α_ (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) d.ev).symm ≪≫
          whiskerRightIso (tensorLeftComp d.dual P (bigSqEvK d).T) d.ev)).hom := by
    have h := congrArg Iso.hom hLC
    simpa only [Iso.trans_hom, whiskerLeftIso_hom] using h
  have hstar := midTargetFrame_passenger_abs _ _ _ _ _ _ _ _ _ _ _ _ hF hβ hNB hLC' hNS
  have hbox := midTargetFrame_box_abs (M := M) (V := (lowerEvents d).T ≫ N) _ _ _ _ _ _ _ _
    (Cattrace.ZigzagBraided.passLoSrc d.coev (braid d.dual A ≫ d.coevDual) M)
    (Cattrace.ZigzagBraided.zbLoMapSrcIso (bigSqSrcNu d M) (braid d.dual A ≫ d.coevDual)) (genSourceEvents d M).zigzagIso
    hβ hzbFs hstar
  have h := congrArg (Cattrace.ScalarBox.shLoMap (upperEvents d).braided.coev (upperEvents d).braided.ev) hbox
  simp only [Cattrace.ScalarBox.shLoMap_comp] at h
  exact midTargetFrame_frame_chase ((upperEvents d).nuOpen (P ≫ ((genSourceEvents d M).braided.T ≫ (d.T ≫ N))))
    (ShadowEventsUpper.nuOpen_natural_box (upperEvents d)
      (whiskerLeftIso P (whiskerRightIso (genSourceEvents d M).zigzagIso.symm (d.T ≫ N))).hom)
    (ShadowEventsUpper.nuOpen_natural_box (upperEvents d) (α_ P (genSourceEvents d M).T (d.T ≫ N)).symm.hom)
    h

end TwoDualizableData

end Cattrace
