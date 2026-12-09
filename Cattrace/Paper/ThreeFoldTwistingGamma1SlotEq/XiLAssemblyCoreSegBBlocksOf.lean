import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBZ
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLFactors
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells4
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBCells5
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBRows
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast

/-! # `XiLAssemblyCoreSegBBlocksOf`: the three block squares of SEG-B, proved (`lem_gamma1_slot_xi`, the left Ξ core)

G2 hand for the SEG-B block squares (hand-off from the G3 left holder), 2026-10-31; module
`Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBBlocksOf` (prefix `xlcB_`; no `sorry`). The three named sorries of
`XiLAssemblyCoreSegBBlocks` — the source passage `xlc_segB_srcBlock`, the box passage `xlc_segB_boxBlock`, the `G1` reordering and end
identification `xlc_segB_icBlock` — are proved here as `xlc_segB_srcBlock_of`, `xlc_segB_boxBlock_of`, `xlc_segB_icBlock_of`, by the recipe of
their docstrings (SEG-A's `xlc_segA_srcBlockP_of`/`xlc_segA_boxBlockP_of`): under the quasistrict fields both sides of each square are casts
between the same 1-cells, hence equal by `IsCastIso.ext`. The module lists the atoms:

* the regroupings `xlc_reg10`/`xlc_regZ10` of a ten-letter block (`xlcB_isCast_reg10`, `xlcB_isCast_regZ10`: nine associators and the block
  identification `Z`), the identifications `xlc_segB_Z0` (`gamma1SlotPiPrime_eq = Iso.refl`, `rebr`) and `xlc_segB_Zmid` (`rebr`), hence the
  regrouping cells `xlc_segB_rho3/13/22/32/34`;
* the 22 cells of the three squares (`xlc_sB_C63 … C153`, `C234 … C324`, `C334, C344`): each is `whiskerLeftIso^n` of the conjugate
  `(α_).symm ≪≫ whiskerRightIso κ _ ≪≫ α_` (`xlc_isCast_conj`) of a core κ under `tlComp₂₂` towers (`xlc_isCast_tlComp₂₂`): `srcBottomPast d.evDual E`
  or `blockInterchange P E` with `E` one of the braid letters `s8, s7, s5, G1` of `xL_B1W0` in G4's bracketing, written as coherence words
  `xlcB_w_s8/s7/s5/g1` (`xlc_isCast_srcBottomPast_word`, `isCast_blockInterchange_eval_snd`); the source across-bricks `g1eBSrc*Across*`
  (`XiLAssemblyCoreSegBRows`); the bookkeeping transports `xlc_sB_aux2 … aux9` (`Word.transport_isCast`) between tensorator casts (`tlWhisk`,
  `map₂Iso`, `mapId`);
* the right factors: `xlc_segL_F4 … (xL_B1W0 d)` = `whiskerLeftIso^6` of the conjugate of `xlc_srcThrough d (xL_B1W0 d)`
  (`xlc_isCast_srcThrough_of` at the one-hole transport), `xlc_segL_F14 … (xL_B1W0 d)` = `whiskerLeftIso^7` of the conjugate of
  `xlc_boxThrough d P (xL_B1W0 d)` (`xlcB_isCast_boxThrough`), `xlc_segIC` (`xra_frameIso` of a `rebr` and `xL_reorderIC`: two `rebrConj`s of
  `ctxIso`-framed `icW'` cells — `rebr_isCast`, `isCast_rebrConj`, `isCast_ctxIso`, `isCast_icW'`, `xlcb_isCast_frameIso`), and the end frame
  `xra_frameIso … (rebr …)`.

The `_of` theorems take transport rows as hypotheses, as SEG-A's do: the one-hole transports of `XiLAssemblyCoreSegBRows`
(`xlcB_transport_isCast_srcIns`, `xlcB_transport_isCast_boxIns`) for the two passages, the bookkeeping transports of the `G1` passes
(`xlcB_isCast_sBaux8`, `xlcB_isCast_sBaux9`, below) for the end block. Strictness is activated per section by
`attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never globally. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData


section Rows

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The regroupings of a ten-letter block -/

/-- The nine inverse associators regrouping a ten-letter block are a cast. -/
theorem xlcB_isCast_reg10 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : B} (b₁ : x₀ ⟶ x₁) (b₂ : x₁ ⟶ x₂) (b₃ : x₂ ⟶ x₃) (b₄ : x₃ ⟶ x₄) (b₅ : x₄ ⟶ x₅)
    (b₆ : x₅ ⟶ x₆) (b₇ : x₆ ⟶ x₇) (b₈ : x₇ ⟶ x₈) (b₉ : x₈ ⟶ x₉) (b₁₀ : x₉ ⟶ x₁₀) (R : x₁₀ ⟶ y) :
    IsCastIso (xlc_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R) := by
  unfold xlc_reg10
  apply_rules (maxDepth := 60) [IsCastIso.trans, IsCastIso.symm, IsCastIso.whiskerLeftIso, IsCastIso.associator]

/-- The regrouping followed by a cast block identification is a cast. -/
theorem xlcB_isCast_regZ10 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y : B} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅}
    {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {b₉ : x₈ ⟶ x₉} {b₁₀ : x₉ ⟶ x₁₀} {blk : x₀ ⟶ x₁₀}
    {Z : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ (b₈ ≫ (b₉ ≫ (b₁₀))))))))) ≅ blk} (hZ : IsCastIso Z) (R : x₁₀ ⟶ y) :
    IsCastIso (xlc_regZ10 Z R) :=
  (xlcB_isCast_reg10 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ R).trans (IsCastIso.whiskerRightIso hZ R)


/-! ### The braid letters passed by the two blocks, as coherence words -/

/-- The braid letter `s8` of `xL_B1W0` in G4's bracketing (the 1-cell passed in `xlc_sB_C63`/`xlc_sB_C234`), as a coherence word. -/
abbrev xlcB_w_s8 (d : TwoDualizableData A) := Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.assocInv (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual))))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.tensor (Obj.atom d.dual) (Obj.tensor (Obj.atom A) (Obj.atom d.dual)))))))

/-- The braid letter `s7` of `xL_B1W0` in G4's bracketing (the 1-cell passed in `xlc_sB_C73`/`xlc_sB_C244`), as a coherence word. -/
abbrev xlcB_w_s7 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)))) (Word.assocInv (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Obj.atom d.dual))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.tensor (Obj.tensor (Obj.atom d.dual) (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))))

/-- The braid letter `s5` of `xL_B1W0` in G4's bracketing (the 1-cell passed in `xlc_sB_C93`/`xlc_sB_C264`), as a coherence word. -/
abbrev xlcB_w_s5 (d : TwoDualizableData A) := Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))

/-- The braid letter `g1` of `xL_B1W0` in G4's bracketing (the 1-cell passed in `xlc_sB_C153`/`xlc_sB_C324`), as a coherence word. -/
abbrev xlcB_w_g1 (d : TwoDualizableData A) := Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (Word.whiskerR (Word.braid (Obj.atom d.dual) (Obj.atom d.dual)) (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A))

/-! ### The block identifications and the regrouping cells -/

theorem xlcB_isCast_segB_Z0 : IsCastIso (xlc_segB_Z0 d) := by
  unfold xlc_segB_Z0 gamma1SlotPiPrime_eq
  exact (IsCastIso.refl _).trans (rebr_isCast _ _ _)

theorem xlcB_isCast_segB_Zmid : IsCastIso (xlc_segB_Zmid d) := by
  unfold xlc_segB_Zmid
  exact rebr_isCast _ _ _

theorem xlcB_isCast_rho3 : IsCastIso (xlc_segB_rho3 d M N P) := by
  unfold xlc_segB_rho3
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlcB_isCast_regZ10 (xlcB_isCast_segB_Z0 d) _))))))

theorem xlcB_isCast_rho13 : IsCastIso (xlc_segB_rho13 d M N P) := by
  unfold xlc_segB_rho13
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlcB_isCast_regZ10 (xlcB_isCast_segB_Zmid d) _)))))))

theorem xlcB_isCast_rho22 : IsCastIso (xlc_segB_rho22 d M N P) := by
  unfold xlc_segB_rho22
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlcB_isCast_regZ10 (xlcB_isCast_segB_Zmid d) _)))))))

theorem xlcB_isCast_rho32 : IsCastIso (xlc_segB_rho32 d M N P) := by
  unfold xlc_segB_rho32
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlcB_isCast_regZ10 (xlcB_isCast_segB_Zmid d) _))))))))

theorem xlcB_isCast_rho34 : IsCastIso (xlc_segB_rho34 d M N P) := by
  unfold xlc_segB_rho34
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlcB_isCast_reg10 _ _ _ _ _ _ _ _ _ _ _))))))))

/-! ### The bookkeeping transports of the reordered paths (`Word.transport` on one-hole templates) -/

theorem xlcB_isCast_sBaux1 : IsCastIso (xlc_sB_aux1 d M N P) := by
  unfold xlc_sB_aux1; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux2 : IsCastIso (xlc_sB_aux2 d M N P) := by
  unfold xlc_sB_aux2; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux3 : IsCastIso (xlc_sB_aux3 d M N P) := by
  unfold xlc_sB_aux3; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux4 : IsCastIso (xlc_sB_aux4 d M N P) := by
  unfold xlc_sB_aux4; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux5 : IsCastIso (xlc_sB_aux5 d M N P) := by
  unfold xlc_sB_aux5; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux6 : IsCastIso (xlc_sB_aux6 d M N P) := by
  unfold xlc_sB_aux6; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux7 : IsCastIso (xlc_sB_aux7 d M N P) := by
  unfold xlc_sB_aux7; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux8 : IsCastIso (xlc_sB_aux8 d M N P) := by
  unfold xlc_sB_aux8; exact Word.transport_isCast _ _
theorem xlcB_isCast_sBaux9 : IsCastIso (xlc_sB_aux9 d M N P) := by
  unfold xlc_sB_aux9; exact Word.transport_isCast _ _

/-! ### The ten cells of the source passage -/

theorem xlcB_isCast_C63 : IsCastIso (xlc_sB_C63 d M N P) := by
  unfold xlc_sB_C63
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_srcBottomPast_word d.evDual (xlcB_w_s8 d))) _).trans (IsCastIso.associator _ _ _)))))))))))))))))
theorem xlcB_isCast_C73 : IsCastIso (xlc_sB_C73 d M N P) := by
  unfold xlc_sB_C73
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_srcBottomPast_word d.evDual (xlcB_w_s7 d))) _).trans (IsCastIso.associator _ _ _))))))))))))))))
theorem xlcB_isCast_C83 : IsCastIso (xlc_sB_C83 d M N P) := by
  unfold xlc_sB_C83
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlcB_isCast_g1eBSrcWAcross6 d M N P) _).trans (IsCastIso.associator _ _ _)))))))))))))))
theorem xlcB_isCast_C93 : IsCastIso (xlc_sB_C93 d M N P) := by
  unfold xlc_sB_C93
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_srcBottomPast_word d.evDual (xlcB_w_s5 d))))) _).trans (IsCastIso.associator _ _ _))))))))))))))
theorem xlcB_isCast_C103 : IsCastIso (xlc_sB_C103 d M N P) := by
  unfold xlc_sB_C103
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlcB_isCast_g1eBSrcZAcross2 d M N P)) _).trans (IsCastIso.associator _ _ _)))))))))))))
theorem xlcB_isCast_C113 : IsCastIso (xlc_sB_C113 d M N P) := by
  unfold xlc_sB_C113
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlcB_isCast_g1eBSrcWAcross3 d M N P)) _).trans (IsCastIso.associator _ _ _))))))))))))
theorem xlcB_isCast_C123 : IsCastIso (xlc_sB_C123 d M N P) := by
  unfold xlc_sB_C123
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlcB_isCast_g1eBSrcZAcross1 d M N P))) _).trans (IsCastIso.associator _ _ _)))))))))))
theorem xlcB_isCast_C133 : IsCastIso (xlc_sB_C133 d M N P) := by
  unfold xlc_sB_C133
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlcB_isCast_g1eBSrcWAcross2 d M N P))) _).trans (IsCastIso.associator _ _ _))))))))))
theorem xlcB_isCast_C143 : IsCastIso (xlc_sB_C143 d M N P) := by
  unfold xlc_sB_C143
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlcB_isCast_g1eBSrcWAcross1 d M N P))) _).trans (IsCastIso.associator _ _ _)))))))))
theorem xlcB_isCast_C153 : IsCastIso (xlc_sB_C153 d M N P) := by
  unfold xlc_sB_C153
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_srcBottomPast_word d.evDual (xlcB_w_g1 d))))))) _).trans (IsCastIso.associator _ _ _))))))))

/-! ### The ten cells of the box passage -/

theorem xlcB_isCast_C234 : IsCastIso (xlc_sB_C234 d M N P) := by
  unfold xlc_sB_C234
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (isCast_blockInterchange_eval_snd P (xlcB_w_s8 d)))) _).trans (IsCastIso.associator _ _ _))))))))))))))))))
theorem xlcB_isCast_C244 : IsCastIso (xlc_sB_C244 d M N P) := by
  unfold xlc_sB_C244
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (isCast_blockInterchange_eval_snd P (xlcB_w_s7 d)))) _).trans (IsCastIso.associator _ _ _)))))))))))))))))
theorem xlcB_isCast_C254 : IsCastIso (xlc_sB_C254 d M N P) := by
  unfold xlc_sB_C254
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm))))))))))))))).trans (((xlcB_isCast_sBaux2 d M N P).symm).trans (IsCastIso.whiskerRightIso ((isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))))).symm) _))) _).trans (IsCastIso.associator _ _ _))))))))))))))))
theorem xlcB_isCast_C264 : IsCastIso (xlc_sB_C264 d M N P) := by
  unfold xlc_sB_C264
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (isCast_blockInterchange_eval_snd P (xlcB_w_s5 d)))))) _).trans (IsCastIso.associator _ _ _)))))))))))))))
theorem xlcB_isCast_C274 : IsCastIso (xlc_sB_C274 d M N P) := by
  unfold xlc_sB_C274
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))))).trans (((xlcB_isCast_sBaux3 d M N P).symm).trans (IsCastIso.whiskerRightIso ((isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))))).symm) _)))) _).trans (IsCastIso.associator _ _ _))))))))))))))
theorem xlcB_isCast_C284 : IsCastIso (xlc_sB_C284 d M N P) := by
  unfold xlc_sB_C284
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm))))))))))))).trans (((xlcB_isCast_sBaux4 d M N P).symm).trans (IsCastIso.whiskerRightIso ((isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))).symm) _)))) _).trans (IsCastIso.associator _ _ _)))))))))))))
theorem xlcB_isCast_C294 : IsCastIso (xlc_sB_C294 d M N P) := by
  unfold xlc_sB_C294
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))).trans (((xlcB_isCast_sBaux5 d M N P).symm).trans (IsCastIso.whiskerRightIso ((isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))).symm) _))))) _).trans (IsCastIso.associator _ _ _))))))))))))
theorem xlcB_isCast_C304 : IsCastIso (xlc_sB_C304 d M N P) := by
  unfold xlc_sB_C304
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm))))))))))).trans (((xlcB_isCast_sBaux6 d M N P).symm).trans (IsCastIso.whiskerRightIso ((isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm))))))))).symm) _))))) _).trans (IsCastIso.associator _ _ _)))))))))))
theorem xlcB_isCast_C314 : IsCastIso (xlc_sB_C314 d M N P) := by
  unfold xlc_sB_C314
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ ((IsCastIso.whiskerLeftIso _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))))).trans (((xlcB_isCast_sBaux7 d M N P).symm).trans (IsCastIso.whiskerRightIso ((isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (isCast_tlWhisk _ (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (((isCast_mapId _).symm).trans (isCast_tlWhisk _ ((isCast_mapId _).symm)))))))).symm) _))))) _).trans (IsCastIso.associator _ _ _))))))))))
theorem xlcB_isCast_C324 : IsCastIso (xlc_sB_C324 d M N P) := by
  unfold xlc_sB_C324
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (isCast_blockInterchange_eval_snd P (xlcB_w_g1 d)))))))) _).trans (IsCastIso.associator _ _ _)))))))))

/-! ### The two `G1` passes of the end block, given the rows of their bookkeeping transports -/

theorem xlcB_isCast_C334_of (h8 : IsCastIso (xlc_sB_aux8 d M N P)) : IsCastIso (xlc_sB_C334 d M N P) := by
  unfold xlc_sB_C334
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (h8))) _).trans (IsCastIso.associator _ _ _))))))))))
theorem xlcB_isCast_C344_of (h9 : IsCastIso (xlc_sB_aux9 d M N P)) : IsCastIso (xlc_sB_C344 d M N P) := by
  unfold xlc_sB_C344
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (((IsCastIso.associator _ _ _).symm).trans ((IsCastIso.whiskerRightIso (xlc_isCast_tlComp₂₂ _ (xlc_isCast_tlComp₂₂ _ (h9))) _).trans (IsCastIso.associator _ _ _)))))))))))

/-! ### The right factors -/

/-- `xlc_segL_F4 … (xL_B1W0 d)`, the fourth factor of the carry, is a cast once the one-hole transport `Word.transport (xL_srcIns d) (xL_B1W0 d)` is. -/
theorem xlcB_isCast_F4_of (hT : IsCastIso (Word.transport (xL_srcIns d) (xL_B1W0 d))) : IsCastIso (xlc_segL_F4 d M N P (xL_B1W0 d)) := by
  unfold xlc_segL_F4
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj (xlc_isCast_srcThrough_of d _ hT)))))))

/-- `xlc_segL_F14 … (xL_B1W0 d)`, the last factor of the carry, is a cast once the one-hole transport `Word.transport (xla_boxIns d P) (xL_B1W0 d)` is. -/
theorem xlcB_isCast_F14_of (hB : IsCastIso (Word.transport (xla_boxIns d P) (xL_B1W0 d))) : IsCastIso (xlc_segL_F14 d M N P (xL_B1W0 d)) := by
  have hbox : IsCastIso (xlc_boxThrough d P (xL_B1W0 d)) := by
    have hCT := xlcb_isCast_boxConvT d P
    have hCS := xlcb_isCast_boxConvS d P
    unfold xlc_boxThrough
    exact (IsCastIso.associator _ _ _).trans ((IsCastIso.whiskerLeftIso _ ((IsCastIso.associator _ _ _).trans
      ((IsCastIso.whiskerLeftIso _ hCT.symm).trans ((IsCastIso.associator _ _ _).symm.trans
      ((IsCastIso.whiskerRightIso hB.symm _).trans (IsCastIso.associator _ _ _)))))).trans
      ((IsCastIso.associator _ _ _).symm.trans ((IsCastIso.whiskerRightIso hCS.symm _).trans (IsCastIso.associator _ _ _))))
  unfold xlc_segL_F14
  exact IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (IsCastIso.whiskerLeftIso _ (xlc_isCast_conj hbox)))))))

/-- G3's `G1`-to-third reordering core `xL_reorderIC` is a cast: two `rebrConj`s (`rebr`s, casts) of `ctxIso`-framed `icW'` cells (casts). -/
theorem xlcB_isCast_reorderIC (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xL_reorderIC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xL_reorderIC
  exact (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _).trans (isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _)

/-- `xlc_segIC` (`XiLAssemblyCoreDefs`) is a cast: the frame of a `rebr` followed by `xL_reorderIC`. -/
theorem xlcB_isCast_segIC : IsCastIso (xlc_segIC d M N P) := by
  unfold xlc_segIC
  exact xlcb_isCast_frameIso d M N P ((rebr_isCast _ _ _).trans (xlcB_isCast_reorderIC _ _ _ _ _ _ _ _ _ _))

/-! ### The three block squares -/

set_option maxHeartbeats 4000000 in
/-- **SEG-B, the source passage** (`xlc_segB_srcBlock` of `XiLAssemblyCoreSegBBlocks`), given the one-hole transport row: `IsCastIso.ext`. -/
theorem xlc_segB_srcBlock_of (hT : IsCastIso (Word.transport (xL_srcIns d) (xL_B1W0 d))) :
    xlc_sB_C63 d M N P ≪≫ xlc_sB_C73 d M N P ≪≫ xlc_sB_C83 d M N P ≪≫ xlc_sB_C93 d M N P ≪≫ xlc_sB_C103 d M N P ≪≫ xlc_sB_C113 d M N P ≪≫ xlc_sB_C123 d M N P ≪≫ xlc_sB_C133 d M N P ≪≫ xlc_sB_C143 d M N P ≪≫ xlc_sB_C153 d M N P ≪≫ xlc_segB_rho13 d M N P =
      xlc_segB_rho3 d M N P ≪≫ xlc_segL_F4 d M N P (xL_B1W0 d) :=
  IsCastIso.ext
    ((xlcB_isCast_C63 d M N P).trans ((xlcB_isCast_C73 d M N P).trans ((xlcB_isCast_C83 d M N P).trans ((xlcB_isCast_C93 d M N P).trans ((xlcB_isCast_C103 d M N P).trans ((xlcB_isCast_C113 d M N P).trans ((xlcB_isCast_C123 d M N P).trans ((xlcB_isCast_C133 d M N P).trans ((xlcB_isCast_C143 d M N P).trans ((xlcB_isCast_C153 d M N P).trans (xlcB_isCast_rho13 d M N P)))))))))))
    ((xlcB_isCast_rho3 d M N P).trans (xlcB_isCast_F4_of d M N P hT))

set_option maxHeartbeats 4000000 in
/-- **SEG-B, the box passage** (`xlc_segB_boxBlock` of `XiLAssemblyCoreSegBBlocks`), given the one-hole transport row: `IsCastIso.ext`. -/
theorem xlc_segB_boxBlock_of (hB : IsCastIso (Word.transport (xla_boxIns d P) (xL_B1W0 d))) :
    xlc_sB_C234 d M N P ≪≫ xlc_sB_C244 d M N P ≪≫ xlc_sB_C254 d M N P ≪≫ xlc_sB_C264 d M N P ≪≫ xlc_sB_C274 d M N P ≪≫ xlc_sB_C284 d M N P ≪≫ xlc_sB_C294 d M N P ≪≫ xlc_sB_C304 d M N P ≪≫ xlc_sB_C314 d M N P ≪≫ xlc_sB_C324 d M N P ≪≫ xlc_segB_rho32 d M N P =
      xlc_segB_rho22 d M N P ≪≫ xlc_segL_F14 d M N P (xL_B1W0 d) :=
  IsCastIso.ext
    ((xlcB_isCast_C234 d M N P).trans ((xlcB_isCast_C244 d M N P).trans ((xlcB_isCast_C254 d M N P).trans ((xlcB_isCast_C264 d M N P).trans ((xlcB_isCast_C274 d M N P).trans ((xlcB_isCast_C284 d M N P).trans ((xlcB_isCast_C294 d M N P).trans ((xlcB_isCast_C304 d M N P).trans ((xlcB_isCast_C314 d M N P).trans ((xlcB_isCast_C324 d M N P).trans (xlcB_isCast_rho32 d M N P)))))))))))
    ((xlcB_isCast_rho22 d M N P).trans (xlcB_isCast_F14_of d M N P hB))

set_option maxHeartbeats 4000000 in
/-- **SEG-B, the `G1` reordering and the end identification** (`xlc_segB_icBlock` of `XiLAssemblyCoreSegBBlocks`), given the rows of the two
bookkeeping transports of the `G1` passes (`xlcB_isCast_sBaux8`, `xlcB_isCast_sBaux9`): `IsCastIso.ext`. -/
theorem xlc_segB_icBlock_of (h8 : IsCastIso (xlc_sB_aux8 d M N P)) (h9 : IsCastIso (xlc_sB_aux9 d M N P)) :
    xlc_sB_C334 d M N P ≪≫ xlc_sB_C344 d M N P ≪≫ xlc_segB_rho34 d M N P =
      xlc_segB_rho32 d M N P ≪≫ xlc_segIC d M N P ≪≫
        xra_frameIso d M N P (rebr (xcLAZ_W0 (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.atom A)) (xcLS1_W39braid d)
          (by simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]) : _ ≅ _) :=
  IsCastIso.ext
    ((xlcB_isCast_C334_of d M N P h8).trans ((xlcB_isCast_C344_of d M N P h9).trans (xlcB_isCast_rho34 d M N P)))
    ((xlcB_isCast_rho32 d M N P).trans ((xlcB_isCast_segIC d M N P).trans (xlcb_isCast_frameIso d M N P (rebr_isCast _ _ _))))

end Rows

end TwoDualizableData

end Cattrace
