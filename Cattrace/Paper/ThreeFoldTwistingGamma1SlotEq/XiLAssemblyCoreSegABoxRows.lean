import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegASrcRows
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `XiLAssemblyCoreSegABoxRows`: SEG-A, the box passage — every factor is a cast

G3 worker (K5B_T35) for the SEG-A hand (left holder of `gamma1Slot_xi`), 2026-10-30; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegABoxRows` (prefix `xlcb_`). The rows for the second block square of SEG-A,
`xlc_segA_boxBlock` (γ₁'s Jumps 38–41 carrying `P` through the carried braid block, then `σ_A⁻¹` and `xlc_segJ`, against the regrouping of
the block and the transport-form carry `xlc_boxThrough`), as its docstring says: under the quasistrict fields (`coord/changes/quasistrict.md`)
every factor of both sides is a cast. The square itself is `xlc_segA_boxBlockP` of `XiLAssemblyCoreSegABox` (`IsCastIso.ext`); Blocks (the
re-land `XiLAssemblyCoreSegABlocks`) imports that module and closes its `sorry` by it. Shared rows come from T1OPEN's `XiLAssemblyCoreSegASrcRows`
(`xlc_isCast_tlComp₂₂`, `xlc_isCast_conj`, `xlc_isCast_homIdIso`, the letter words `xlc_segA_wβ3core`, `xlc_segA_wβ2core`), `rebr_isCast` from
G4's `EvalIsCast`; the three transport instances the square needs (`IsCastIso (Word.transport (xla_boxIns d P) (xL_A1W0 d))`,
`IsCastIso (gamma1JAux19 d P)`, `IsCastIso (gamma1JAux20 d P)`) are HYPOTHESES of the lemmas that use them, in the exact forms of the shared
`XiLAssemblyCoreSegAStubs` (`xlcs_transport_isCast_boxIns/jaux19/jaux20`), which Blocks supplies.

* LEFT factors: the interchangers `blockInterchange P E` with the braid letters `E = β3, β2` of `gamma1PiJWord` in the SECOND argument
  (D2's `isCast_blockInterchange_eval_snd`, `SlotUnitForms/XiRebrConjCastIc2`), under `tlComp₂₂`; the bookkeeping transports
  `gamma1JAux19/20 = Word.transport P w'` of the box across `β4`, `β1`; the `tlWhisk`/`mapId` repackagings of the box's strand
  (`xlcb_isCast_chain`); `σ_A⁻¹` and `xlc_segJ`: `rebr` under the frame's whiskerings (`xlcb_isCast_frameIso`).
* RIGHT factors: `xlc_boxThrough`: the one-hole transport `Word.transport (xla_boxIns d P) (xL_A1W0 d)` and the box conversions
  `xlc_boxConvT/S` (`assocNat`, `assocInvNat`, `tensorLeftComp(₃)`, `Obj.homIdIso` under `tlComp₂₂`/`tlComp₃₃`, each `≪⊗≫` taken apart as
  `e ≪≫ ⊗𝟙 ≪≫ e'` with the coherence cell of the strict `B` by `xqs_coh`).
* Also: Shapes' regroupings `xlc_reg4`/`xlc_regZ` are casts (`xlcb_isCast_reg4/regZ`), and the left holder's `xlc_segA_Zmid` is a cast
  (`xlcb_isCast_Zmid`, `rebr_isCast` at the literal type — the fill/subst identification paid once here).
* Every proof is an explicit cast term (no search): the Jump lemmas cost < 0.5 s each. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Rows

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `tlComp₃₃` of a cast is a cast. -/
theorem xlcb_isCast_tlComp₃₃ (X : B) {Y Z₁ Z₂ Z₁' Z₂' W : B} {a : Y ⟶ Z₁} {b : Z₁ ⟶ Z₂} {c : Z₂ ⟶ W} {a' : Y ⟶ Z₁'} {b' : Z₁' ⟶ Z₂'}
    {c' : Z₂' ⟶ W} {h : a ≫ b ≫ c ≅ a' ≫ b' ≫ c'} (hh : IsCastIso h) : IsCastIso (tlComp₃₃ X h) := by
  unfold tlComp₃₃
  exact (isCast_tensorLeftComp₃ X a b c).trans ((isCast_tlWhisk X hh).trans (isCast_tensorLeftComp₃ X a' b' c').symm)
end Rows

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- Shapes' regrouping `xlc_reg4` (three inverse associators under whiskerings) is a cast in a strict 2-category. -/
theorem xlcb_isCast_reg4 {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C] {x₀ x₁ x₂ x₃ x₄ y : C} (b₁ : x₀ ⟶ x₁) (b₂ : x₁ ⟶ x₂) (b₄ : x₂ ⟶ x₃)
    (b₃ : x₃ ⟶ x₄) (R : x₄ ⟶ y) : IsCastIso (xlc_reg4 b₁ b₂ b₄ b₃ R) :=
  (IsCastIso.whiskerLeftIso _ ((IsCastIso.whiskerLeftIso _ (IsCastIso.associator _ _ _).symm).trans (IsCastIso.associator _ _ _).symm)).trans
    (IsCastIso.associator _ _ _).symm

/-- Shapes' `xlc_regZ Z R` is a cast when the identification `Z` of the block is. -/
theorem xlcb_isCast_regZ {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C] {x₀ x₁ x₂ x₃ x₄ y : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₄ : x₂ ⟶ x₃}
    {b₃ : x₃ ⟶ x₄} {blk : x₀ ⟶ x₄} {Z : b₁ ≫ (b₂ ≫ (b₄ ≫ b₃)) ≅ blk} (hZ : IsCastIso Z) (R : x₄ ⟶ y) : IsCastIso (xlc_regZ Z R) :=
  (xlcb_isCast_reg4 b₁ b₂ b₄ b₃ R).trans (IsCastIso.whiskerRightIso hZ R)

/-- A braid-level cast re-typed onto the explicit endpoints is a cast (`xra_retype` copies the structure field by field). -/
theorem xlcb_isCast_retype (d : TwoDualizableData A) {w₁ w₂ : xra_TenWord d} {η : w₁.eval ≅ w₂.eval} (h : IsCastIso η) :
    IsCastIso (xra_retype d η) := h

/-- A cast of braid factors whiskered into the explicit frame is a cast. -/
theorem xlcb_isCast_frameIso' (d : TwoDualizableData A) (M N P : A ⟶ A) {f g : xra_tenSrc d ⟶ xra_tenTgt d} {η : f ≅ g}
    (h : IsCastIso η) : IsCastIso (xra_frameIso' d M N P η) := by
  unfold xra_frameIso'
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerRightIso h _))))))))

theorem xlcb_isCast_frameIso (d : TwoDualizableData A) (M N P : A ⟶ A) {w₁ w₂ : xra_TenWord d} {η : w₁.eval ≅ w₂.eval}
    (h : IsCastIso η) : IsCastIso (xra_frameIso d M N P η) :=
  xlcb_isCast_frameIso' d M N P (xlcb_isCast_retype d h)


/-- One level of the box strand's repackaging in Jumps 39/41: `ι⁻¹ ≪≫ tlWhisk X e`, `ι` the unit constraint at `(X, Y)`. -/
theorem xlcb_isCast_chain (X Y : B) {b : Y ⟶ Y} {e : 𝟙 Y ≅ b} (he : IsCastIso e) :
    IsCastIso (((tensorFun B).mapId (X, Y)).symm ≪≫ tlWhisk X e) :=
  (isCast_mapId _).symm.trans (isCast_tlWhisk X he)

set_option maxHeartbeats 4000000 in
/-- **(BT)** is a cast: `Obj.homIdIso` at the box, `assocNat`, `tlComp₂₂`, the `≪⊗≫` coherence cells. -/
theorem xlcb_isCast_boxConvT (d : TwoDualizableData A) (P : A ⟶ A) : IsCastIso (xlc_boxConvT d P) := by
  have hI : IsCastIso (xlc_idR7box d P) := xlc_isCast_homIdIso _ _
  unfold xlc_boxConvT xlc_boxCoreT
  refine (IsCastIso.whiskerRightIso (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) hI) _).trans ?_
  refine IsCastIso.trans (IsCastIso.refl _) (IsCastIso.trans (by xqs_coh) ?_)
  refine IsCastIso.trans (IsCastIso.whiskerRightIso (isCast_assocNat _ _ _) _) (IsCastIso.trans (by xqs_coh) ?_)
  exact IsCastIso.trans (IsCastIso.whiskerLeftIso _ (xlc_isCast_tlComp₂₂ _ (isCast_assocNat _ _ _)))
    (IsCastIso.trans (by xqs_coh) (IsCastIso.refl _))

set_option maxHeartbeats 4000000 in
/-- **(BS)** is a cast: `tlComp₃₃` of the depth-4 core (`tlComp₂₂`, `assocInvNat`, `Obj.homIdIso`), then `α_`. -/
theorem xlcb_isCast_boxConvS (d : TwoDualizableData A) (P : A ⟶ A) : IsCastIso (xlc_boxConvS d P) := by
  have hI : IsCastIso (xlc_idR3box d P) := xlc_isCast_homIdIso _ _
  unfold xlc_boxConvS xlc_boxCoreS
  refine (xlcb_isCast_tlComp₃₃ _ (xlcb_isCast_tlComp₃₃ _ (xlcb_isCast_tlComp₃₃ _ (xlcb_isCast_tlComp₃₃ _ ?_)))).trans
    (IsCastIso.associator _ _ _).symm
  refine IsCastIso.trans (IsCastIso.refl _) (IsCastIso.trans (by xqs_coh) ?_)
  refine IsCastIso.trans (IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (isCast_assocInvNat _ _ _)) _) (IsCastIso.trans (by xqs_coh) ?_)
  exact IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_assocInvNat _ _ _)) (IsCastIso.trans (by xqs_coh)
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) hI.symm))))

set_option maxHeartbeats 4000000 in
/-- The transport-form box passage is a cast: the one-hole transport `Word.transport (xla_boxIns d P) (xL_A1W0 d)` (a hypothesis, the
shared stub `xlcs_transport_isCast_boxIns`) between the two conversions, under `α_`. -/
theorem xlcb_isCast_boxThrough (d : TwoDualizableData A) (P : A ⟶ A) (hT : IsCastIso (Word.transport (xla_boxIns d P) (xL_A1W0 d))) :
    IsCastIso (xlc_boxThrough d P (xL_A1W0 d)) := by
  have hCT := xlcb_isCast_boxConvT d P
  have hCS := xlcb_isCast_boxConvS d P
  unfold xlc_boxThrough
  exact (IsCastIso.associator _ _ _).trans ((IsCastIso.whiskerLeftIso _ ((IsCastIso.associator _ _ _).trans
    ((IsCastIso.whiskerLeftIso _ hCT.symm).trans ((IsCastIso.associator _ _ _).symm.trans
    ((IsCastIso.whiskerRightIso hT.symm _).trans (IsCastIso.associator _ _ _)))))).trans
    ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso hCS.symm _).trans (IsCastIso.associator _ _ _))))


set_option maxHeartbeats 4000000 in
/-- The left holder's `xlc_segA_Zmid` (`rebr gamma1PiJWord xlc_WA` at the literal type of the block) is a cast: the fill/subst
identification is paid once, here (the words given explicitly). -/
theorem xlcb_isCast_Zmid (d : TwoDualizableData A) : IsCastIso (xlc_segA_Zmid d) :=
  rebr_isCast (gamma1PiJWord d) (xlc_WA d)
    ((show (gamma1PiJWord d).braids = (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A).braids from rfl).trans (xlc_brJA d))

set_option maxHeartbeats 4000000 in
/-- `σ_A` at `tenWordJ` is a cast: `rebr tenWordJ gamma1PiJWord` whiskered, then three `α_`. -/
theorem xlcb_isCast_sigmaA (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (xiRSigmaA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) rfl) := by
  have hr : IsCastIso (rebr (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) (gamma1PiJWord d) rfl) := rebr_isCast _ _ _
  unfold xiRSigmaA
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    ((IsCastIso.whiskerRightIso hr _).trans (IsCastIso.symm ((IsCastIso.whiskerLeftIso _
      ((IsCastIso.whiskerLeftIso _ (IsCastIso.associator _ _ _).symm).trans (IsCastIso.associator _ _ _).symm)).trans
      (IsCastIso.associator _ _ _).symm))))))))))

/-- `xlc_segJ` is a cast: `xra_frameIso` of `rebr tenWordJ xlc_WA`. -/
theorem xlcb_isCast_segJ (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xlc_segJ d M N P) :=
  xlcb_isCast_frameIso d M N P (rebr_isCast _ _ _)

set_option maxHeartbeats 4000000 in
/-- Jump 38 (`P` past `β3`) is a cast: the interchanger at the braid letter `β3` (second argument), under `tlComp₂₂`. -/
theorem xlcb_isCast_step38 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1JStep38 d M N P) := by
  have hb : IsCastIso (blockInterchange P (xlc_segA_wβ3core d).eval) := isCast_blockInterchange_eval_snd P (xlc_segA_wβ3core d)
  unfold gamma1JStep38
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (xlc_isCast_conj (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ hb))))))))))))

set_option maxHeartbeats 4000000 in
/-- Jump 39 (`P` across `β4`) is a cast: the transport `gamma1JAux19` (one hole; a hypothesis, the shared stub `xlcs_transport_isCast_jaux19`)
and the `tlWhisk`/`mapId` repackagings. -/
theorem xlcb_isCast_step39 (d : TwoDualizableData A) (M N P : A ⟶ A) (hA : IsCastIso (gamma1JAux19 d P)) :
    IsCastIso (gamma1JStep39 d M N P) := by
  have c0 : ∀ Q : B × B, IsCastIso ((tensorFun B).mapId Q).symm := fun Q => (isCast_mapId Q).symm
  unfold gamma1JStep39
  exact
    IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj
    ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (xlcb_isCast_chain _ _
    (xlcb_isCast_chain _ _ (xlcb_isCast_chain _ _ (xlcb_isCast_chain _ _ (xlcb_isCast_chain _ _ (c0 _)))))))))).trans ((hA.symm).trans
    (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod
    (IsCastIso.refl _) (xlcb_isCast_chain _ _ (xlcb_isCast_chain _ _ (xlcb_isCast_chain _ _ (c0 _)))))))))) _))))))))))))

set_option maxHeartbeats 4000000 in
/-- Jump 40 (`P` past `β2`) is a cast. -/
theorem xlcb_isCast_step40 (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (gamma1JStep40 d M N P) := by
  have hb : IsCastIso (blockInterchange P (xlc_segA_wβ2core d).eval) := isCast_blockInterchange_eval_snd P (xlc_segA_wβ2core d)
  unfold gamma1JStep40
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (xlc_isCast_conj (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ hb))))))))))))

set_option maxHeartbeats 4000000 in
/-- Jump 41 (`P` across `β1`) is a cast (the transport `gamma1JAux20` a hypothesis, the shared stub `xlcs_transport_isCast_jaux20`). -/
theorem xlcb_isCast_step41 (d : TwoDualizableData A) (M N P : A ⟶ A) (hA : IsCastIso (gamma1JAux20 d P)) :
    IsCastIso (gamma1JStep41 d M N P) := by
  have c0 : ∀ Q : B × B, IsCastIso ((tensorFun B).mapId Q).symm := fun Q => (isCast_mapId Q).symm
  unfold gamma1JStep41
  exact
    IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _
    (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ ((IsCastIso.whiskerLeftIso _
    (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (xlcb_isCast_chain _ _ (xlcb_isCast_chain _ _ (xlcb_isCast_chain _
    _ (c0 _)))))))).trans ((hA.symm).trans (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _
    (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (xlcb_isCast_chain _ _ (c0 _)))))))) _))))))))))))


end

end TwoDualizableData
end Cattrace
