import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRChainDefsChain
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCast
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastD2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-! # XiRReorderCastChain — the slot-order chain `xrs_slotChainW` is a cast (cast route for `xrs_reorderW`; G2, 2026-10-30)

Under the quasistrict ruling R0 every atom of the slot-order chain (XiRChainDefsXJ / C1 / C1B / Tail1–6 / TailBlk / Chain) is a cast, so the
chain is a cast; `xrs_reorderW` then follows from `IsCastIso.ext` with `XiRReorderCastLadder.isCast_xrs_ladderW`. Generated (scripts/gen.py)
from the atom definitions: one lemma per atom, block and link, closing the following constructors with the following lemmas — the COMPLETE
list of what occurs in the chain (checked by the generator; any other constructor is reported):
* `rebrConj a b η h₁ h₂` — `isCast_rebrConj` (XiRebrConjCast v2; `rebr_isCast` of EvalIsCast for its two `rebr`s);
* `ctxIso pre η post` — `isCast_ctxIso`; `tlW P η` — `isCast_tlW`; `trW η Q` — `isCast_trW` (XiRebrConjCast v2);
* `wlIso u η` — `isCast_wlIso`; `wrIso η u` — `isCast_wrIso` (XiRebrConjCast v2);
* `hexRVar₁W X Y Z` — `isCast_hexRVar₁W`; `hexSVar₁W X Y Z` — `isCast_hexSVar₁W` (QS.1 hexagon casts, XiRebrConjCast v2 / XiUnitLeafCasts);
* `nuW X Y` — `isCast_nuW` (the syllepsis block σ, XiRebrConjCast v2);
* `icW u v`, `icW' u v` — `isCast_icW`, `isCast_icW'` (G3's XiRebrConjCastIc: block interchanges of any two coherence words);
* `ybW X Y Z`, `ybW' X Y Z` — `isCast_ybW`, `isCast_ybW'` (QS.2 at an identity, XiRebrConjCastD2);
* `rebr w₁ w₂ h` (the block links) — `rebr_isCast` (EvalIsCast);
* `e.symm` — `IsCastIso.symm`; `e ≪≫ e'` — `IsCastIso.trans`; the K1b leaves `xcK1b_nf_eta<i>` (XiCoreK1bNF, abbrevs of `tlW`/`trW` of hexagons)
  get their own lemmas `isCast_xcK1b_nf_eta<i>`.
Main result: `isCast_xrs_slotChainW (d) : IsCastIso (xrs_slotChainW d)`. -/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

theorem isCast_xcK1b_nf_eta1 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta1 d) := by
  unfold xcK1b_nf_eta1
  exact isCast_trW (isCast_hexSVar₁W _ _ _) _

theorem isCast_xcK1b_nf_eta2 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta2 d) := by
  unfold xcK1b_nf_eta2
  exact isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)

theorem isCast_xcK1b_nf_eta3 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta3 d) := by
  unfold xcK1b_nf_eta3
  exact isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)

theorem isCast_xcK1b_nf_eta4 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta4 d) := by
  unfold xcK1b_nf_eta4
  exact isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)

theorem isCast_xcK1b_nf_eta5 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta5 d) := by
  unfold xcK1b_nf_eta5
  exact isCast_trW (isCast_hexRVar₁W _ _ _) _

theorem isCast_xcK1b_nf_eta6 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta6 d) := by
  unfold xcK1b_nf_eta6
  exact isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)

theorem isCast_xcK1b_nf_eta7 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta7 d) := by
  unfold xcK1b_nf_eta7
  exact isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)

theorem isCast_xcK1b_nf_eta8 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta8 d) := by
  unfold xcK1b_nf_eta8
  exact isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)

theorem isCast_xcK1b_nf_eta9 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta9 d) := by
  unfold xcK1b_nf_eta9
  exact isCast_icW' _ _

theorem isCast_xcK1b_nf_eta10 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta10 d) := by
  unfold xcK1b_nf_eta10
  exact isCast_icW' _ _

theorem isCast_xcK1b_nf_eta11 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta11 d) := by
  unfold xcK1b_nf_eta11
  exact isCast_icW' _ _

theorem isCast_xcK1b_nf_eta12 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta12 d) := by
  unfold xcK1b_nf_eta12
  exact isCast_icW' _ _

theorem isCast_xcK1b_nf_eta13 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta13 d) := by
  unfold xcK1b_nf_eta13
  exact isCast_icW' _ _

theorem isCast_xcK1b_nf_eta14 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta14 d) := by
  unfold xcK1b_nf_eta14
  exact isCast_icW' _ _

theorem isCast_xcK1b_nf_eta15 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta15 d) := by
  unfold xcK1b_nf_eta15
  exact isCast_tlW _ (isCast_trW (isCast_nuW _ _) _)

theorem isCast_xcK1b_nf_eta16 (d : TwoDualizableData A) : IsCastIso (xcK1b_nf_eta16 d) := by
  unfold xcK1b_nf_eta16
  exact isCast_tlW _ (isCast_trW (isCast_nuW _ _) _)

theorem isCast_xrs_xj1 (d : TwoDualizableData A) : IsCastIso (xrs_xj1 d) := by
  unfold xrs_xj1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_tlW _ (isCast_tlW _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_nuW _ _)) _)))))) _) _ _

theorem isCast_xrs_c1a1 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a1 d q) := by
  unfold xrs_c1a1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta1 _))) _) _ _

theorem isCast_xrs_c1a2 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a2 d q) := by
  unfold xrs_c1a2
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta2 _))) _) _ _

theorem isCast_xrs_c1a3 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a3 d q) := by
  unfold xrs_c1a3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta3 _))) _) _ _

theorem isCast_xrs_c1a4 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a4 d q) := by
  unfold xrs_c1a4
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta4 _))) _) _ _

theorem isCast_xrs_c1a5 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a5 d q) := by
  unfold xrs_c1a5
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta5 _))) _) _ _

theorem isCast_xrs_c1a6 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a6 d q) := by
  unfold xrs_c1a6
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta6 _))) _) _ _

theorem isCast_xrs_c1a7 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a7 d q) := by
  unfold xrs_c1a7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta7 _))) _) _ _

theorem isCast_xrs_c1a8 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a8 d q) := by
  unfold xrs_c1a8
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta8 _))) _) _ _

theorem isCast_xrs_c1a9 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a9 d q) := by
  unfold xrs_c1a9
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta9 _))) _) _ _

theorem isCast_xrs_c1a10 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a10 d q) := by
  unfold xrs_c1a10
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta10 _))) _) _ _

theorem isCast_xrs_c1a11 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a11 d q) := by
  unfold xrs_c1a11
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta11 _))) _) _ _

theorem isCast_xrs_c1a12 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a12 d q) := by
  unfold xrs_c1a12
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta12 _))) _) _ _

theorem isCast_xrs_c1a13 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a13 d q) := by
  unfold xrs_c1a13
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta13 _))) _) _ _

theorem isCast_xrs_c1a14 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a14 d q) := by
  unfold xrs_c1a14
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta14 _))) _) _ _

theorem isCast_xrs_c1a15 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a15 d q) := by
  unfold xrs_c1a15
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta15 _))) _) _ _

theorem isCast_xrs_c1a16 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1a16 d q) := by
  unfold xrs_c1a16
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (isCast_xcK1b_nf_eta16 _))) _) _ _

theorem isCast_xrs_rebr_c1A_c1B (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_rebr_c1A_c1B d q) := by
  unfold xrs_rebr_c1A_c1B
  exact rebr_isCast _ _ _

theorem isCast_xrs_c1ba1 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba1 d q) := by
  unfold xrs_c1ba1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_trW (isCast_nuW _ _) _)))) _) _ _

theorem isCast_xrs_c1ba2 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba2 d q) := by
  unfold xrs_c1ba2
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_trW (isCast_hexSVar₁W _ _ _) _)))) _) _ _

theorem isCast_xrs_c1ba3 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba3 d q) := by
  unfold xrs_c1ba3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_trW (IsCastIso.symm (isCast_ybW' _ _ _)) _)))) _) _ _

theorem isCast_xrs_c1ba4 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba4 d q) := by
  unfold xrs_c1ba4
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)))) _) _ _

theorem isCast_xrs_c1ba5 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba5 d q) := by
  unfold xrs_c1ba5
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _))))) _) _ _

theorem isCast_xrs_c1ba6 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba6 d q) := by
  unfold xrs_c1ba6
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_ybW' _ _ _)) _))))) _) _ _

theorem isCast_xrs_c1ba7 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba7 d q) := by
  unfold xrs_c1ba7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _))))) _) _ _

theorem isCast_xrs_c1ba8 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba8 d q) := by
  unfold xrs_c1ba8
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _))))) _) _ _

theorem isCast_xrs_c1ba9 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba9 d q) := by
  unfold xrs_c1ba9
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_ybW' _ _ _)) _))))) _) _ _

theorem isCast_xrs_c1ba10 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba10 d q) := by
  unfold xrs_c1ba10
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _))))) _) _ _

theorem isCast_xrs_c1ba11 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba11 d q) := by
  unfold xrs_c1ba11
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _)))) _) _ _

theorem isCast_xrs_c1ba12 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba12 d q) := by
  unfold xrs_c1ba12
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _)))) _) _ _

theorem isCast_xrs_c1ba13 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba13 d q) := by
  unfold xrs_c1ba13
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _)))) _) _ _

theorem isCast_xrs_c1ba14 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba14 d q) := by
  unfold xrs_c1ba14
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _))))) _) _ _

theorem isCast_xrs_c1ba15 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba15 d q) := by
  unfold xrs_c1ba15
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_trW (isCast_hexRVar₁W _ _ _) _)))) _) _ _

theorem isCast_xrs_c1ba16 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba16 d q) := by
  unfold xrs_c1ba16
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _))))) _) _ _

theorem isCast_xrs_c1ba17 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba17 d q) := by
  unfold xrs_c1ba17
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _))))) _) _ _

theorem isCast_xrs_c1ba18 (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_c1ba18 d q) := by
  unfold xrs_c1ba18
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_tlW _ (IsCastIso.symm (isCast_trW (isCast_hexRVar₁W _ _ _) _)))) _) _ _

theorem isCast_xrs_t1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t1
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)) _) _ _

theorem isCast_xrs_t2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t2
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (isCast_hexSVar₁W _ _ _) _) _) _ _

theorem isCast_xrs_t3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t3
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (isCast_hexRVar₁W _ _ _) _) _) _ _

theorem isCast_xrs_t4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t4
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t5 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t5
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t6
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (isCast_hexRVar₁W _ _ _) _) _) _ _

theorem isCast_xrs_t7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t7 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t7
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t8 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t8
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)) _) _ _

theorem isCast_xrs_t9 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t9 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t9
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xrs_t10 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t10
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexRVar₁W _ _ _) _)) _) _ _

theorem isCast_xrs_t11 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t11 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t11
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xrs_t12 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t12
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _) _) _ _

theorem isCast_xrs_t13 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t13
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xrs_t14 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t14
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t15 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t15
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t16 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t16
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_hexRVar₁W _ _ _)) _) _ _

theorem isCast_xrs_t17 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t17
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t18 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t18 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t18
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_hexSVar₁W _ _ _)) _) _ _

theorem isCast_xrs_t19 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t19 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t19
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t20 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t20 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t20
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xrs_t21 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t21 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t21
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t22 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t22 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t22
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t23 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t23
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t24 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t24
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t25 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t25
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_nuW _ _)) _)) _) _ _

theorem isCast_xrs_t26 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t26 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t26
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t27 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t27
  exact isCast_rebrConj (isCast_ctxIso _ (IsCastIso.symm (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t28 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t28 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t28
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t29 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t29
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_ybW' _ _ _)) _)) _) _ _

theorem isCast_xrs_t30 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t30 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t30
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xrs_t31 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t31 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t31
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (isCast_hexSVar₁W _ _ _) _)) _) _ _

theorem isCast_xrs_t32 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t32 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t32
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t33 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t33
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t34 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t34 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t34
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t35 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t35 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t35
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t36 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t36 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t36
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t37 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t37 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t37
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t38 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t38
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexRVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t39 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t39
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_hexRVar₁W _ _ _))) _) _ _

theorem isCast_xrs_t40 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t40
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_nuW _ _)) _)) _) _ _

theorem isCast_xrs_t41 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t41 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t41
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t42 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t42 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t42
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_icW' _ _)) _) _ _

theorem isCast_xrs_t43 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t43 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t43
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t44 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t44 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t44
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_nuW _ _)) _)) _) _ _

theorem isCast_xrs_t45 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t45 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t45
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_t46 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t46 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t46
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (IsCastIso.symm (isCast_icW' _ _))) _) _ _

theorem isCast_xrs_t47 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t47
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_icW' _ _) _) _ _

theorem isCast_xrs_t48 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_t48 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_t48
  exact isCast_rebrConj (isCast_ctxIso _ (isCast_tlW _ (isCast_trW (IsCastIso.symm (isCast_hexSVar₁W _ _ _)) _)) _) _ _

theorem isCast_xrs_tBlk (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : Obj B) : IsCastIso (xrs_tBlk X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) := by
  unfold xrs_tBlk
  exact IsCastIso.trans (isCast_xrs_t1 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t2 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t3 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t4 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t5 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t6 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t7 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t8 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t9 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t10 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t11 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t12 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t13 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t14 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t15 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t16 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t17 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t18 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t19 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t20 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t21 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t22 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t23 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t24 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t25 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t26 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t27 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t28 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t29 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t30 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t31 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t32 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t33 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t34 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t35 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t36 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t37 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t38 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t39 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t40 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t41 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t42 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t43 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t44 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t45 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t46 _ _ _ _ _ _ _ _ _ _) (IsCastIso.trans (isCast_xrs_t47 _ _ _ _ _ _ _ _ _ _) (isCast_xrs_t48 _ _ _ _ _ _ _ _ _ _)))))))))))))))))))))))))))))))))))))))))))))))

theorem isCast_xrs_blkTail (d : TwoDualizableData A) : IsCastIso (xrs_blkTail d) := by
  unfold xrs_blkTail
  exact isCast_xrs_tBlk _ _ _ _ _ _ _ _ _ _

theorem isCast_xrs_blkXJ (d : TwoDualizableData A) : IsCastIso (xrs_blkXJ d) := by
  unfold xrs_blkXJ
  exact isCast_xrs_xj1 _

theorem isCast_xrs_blkC1A (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_blkC1A d q) := by
  unfold xrs_blkC1A
  exact IsCastIso.trans (isCast_xrs_c1a1 _ _) (IsCastIso.trans (isCast_xrs_c1a2 _ _) (IsCastIso.trans (isCast_xrs_c1a3 _ _) (IsCastIso.trans (isCast_xrs_c1a4 _ _) (IsCastIso.trans (isCast_xrs_c1a5 _ _) (IsCastIso.trans (isCast_xrs_c1a6 _ _) (IsCastIso.trans (isCast_xrs_c1a7 _ _) (IsCastIso.trans (isCast_xrs_c1a8 _ _) (IsCastIso.trans (isCast_xrs_c1a9 _ _) (IsCastIso.trans (isCast_xrs_c1a10 _ _) (IsCastIso.trans (isCast_xrs_c1a11 _ _) (IsCastIso.trans (isCast_xrs_c1a12 _ _) (IsCastIso.trans (isCast_xrs_c1a13 _ _) (IsCastIso.trans (isCast_xrs_c1a14 _ _) (IsCastIso.trans (isCast_xrs_c1a15 _ _) (isCast_xrs_c1a16 _ _)))))))))))))))

theorem isCast_xrs_blkC1B (d : TwoDualizableData A) (q : Word ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)) : IsCastIso (xrs_blkC1B d q) := by
  unfold xrs_blkC1B
  exact IsCastIso.trans (isCast_xrs_c1ba1 _ _) (IsCastIso.trans (isCast_xrs_c1ba2 _ _) (IsCastIso.trans (isCast_xrs_c1ba3 _ _) (IsCastIso.trans (isCast_xrs_c1ba4 _ _) (IsCastIso.trans (isCast_xrs_c1ba5 _ _) (IsCastIso.trans (isCast_xrs_c1ba6 _ _) (IsCastIso.trans (isCast_xrs_c1ba7 _ _) (IsCastIso.trans (isCast_xrs_c1ba8 _ _) (IsCastIso.trans (isCast_xrs_c1ba9 _ _) (IsCastIso.trans (isCast_xrs_c1ba10 _ _) (IsCastIso.trans (isCast_xrs_c1ba11 _ _) (IsCastIso.trans (isCast_xrs_c1ba12 _ _) (IsCastIso.trans (isCast_xrs_c1ba13 _ _) (IsCastIso.trans (isCast_xrs_c1ba14 _ _) (IsCastIso.trans (isCast_xrs_c1ba15 _ _) (IsCastIso.trans (isCast_xrs_c1ba16 _ _) (IsCastIso.trans (isCast_xrs_c1ba17 _ _) (isCast_xrs_c1ba18 _ _)))))))))))))))))

theorem isCast_xrs_rebr_xj_c1A (d : TwoDualizableData A) : IsCastIso (xrs_rebr_xj_c1A d) := by
  unfold xrs_rebr_xj_c1A
  exact rebr_isCast _ _ _

theorem isCast_xrs_rebr_c1B_tail (d : TwoDualizableData A) : IsCastIso (xrs_rebr_c1B_tail d) := by
  unfold xrs_rebr_c1B_tail
  exact rebr_isCast _ _ _

theorem isCast_xrs_rebr_tail_c2 (d : TwoDualizableData A) : IsCastIso (xrs_rebr_tail_c2 d) := by
  unfold xrs_rebr_tail_c2
  exact rebr_isCast _ _ _

theorem isCast_xrs_slotChainW (d : TwoDualizableData A) : IsCastIso (xrs_slotChainW d) := by
  unfold xrs_slotChainW
  exact IsCastIso.trans (isCast_xrs_blkXJ _) (IsCastIso.trans (isCast_xrs_rebr_xj_c1A _) (IsCastIso.trans (isCast_xrs_blkC1A _ _) (IsCastIso.trans (isCast_xrs_rebr_c1A_c1B _ _) (IsCastIso.trans (isCast_xrs_blkC1B _ _) (IsCastIso.trans (isCast_xrs_rebr_c1B_tail _) (IsCastIso.trans (isCast_xrs_blkTail _) (isCast_xrs_rebr_tail_c2 _)))))))

end TwoDualizableData
end Cattrace
