import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreFrames
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyEvSq
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegTTools
-- `XiLAssemblyCoreSegTTools` (`xlc_T2_gen`, `xlc_T4_gen`): the generic whisker shapes of T2 and T4, imported for their proofs only.

/-! # `XiLAssemblyCoreSegT`: SEG-T — the tail and frame identities of the left Ξ core (v2 of `xla_core`)

G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegT`; prefix `xlc_`.
The bookkeeping identities that let `xla_core`'s `rw` chain move between G4's words and the frames of XiLAssemblyCoreFrames:
* T1 `xlc_slotXiOpen_eq`: `xla_slotXiOpen = xlc_openT_A ≪≫ xlc_whiskT slotBraidCompat ≪≫ xlc_openT_B⁻¹` (the slot's cell at the opened words
  through the opened slot frame);
* T2 `xlc_whiskerOf_eq`: `xcLS1_whiskerOf θ = xlc_regroup39 ≪≫ xlc_whiskEPc θ ≪≫ xlc_regroup52⁻¹` (S1Id's whisker through the C7-first frame);
* T3 `xlc_s4Tail_eq`: `gamma1S4Step53 ≪≫ 54 ≪≫ 55 = xlc_regroup52 ≪≫ xlc_c7ToEnd _ ≪≫ xlc_regroup55⁻¹` (the three `C7` passes under the eleven
  braid factors are the passes under the block: the naturality `xlc_natB11` of the eleven-factor regroup in the tail);
* T4 `xlc_sigmaB_symm_eq`: `(xiRSigmaB tenWordC2 rfl)⁻¹ = xlc_regroup55 ≪≫ xra_frameIso (rebr gamma1PiPrimeWord tenWordC2)`;
* T5 `xlc_c7ToEnd_nat`: `xlc_c7ToEnd f ≪≫ xra_frameIso' θ = xlc_whiskEPc θ ≪≫ xlc_c7ToEnd g` (`whisker_exchange`: the passes are on the tail, `θ` on the block).
T1, T5 and the generic `xlc_natB11` are PROVED (whisker algebra: `xla_tailOpen_wl_trans`, `xra_wL/wR_trans/symm`, `xla_evSq`; `bicategory`);
T2, T3, T4 are named sorries (pure whisker/regroup bookkeeping; the route and the holder's obstacle are in each docstring). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- `whiskerRightIso` of a trans (the splitting direction of `xra_wR_trans`). -/
theorem xlc_wR_trans' {a b c : C} {f g h : a ⟶ b} (η : f ≅ g) (θ : g ≅ h) (k : b ⟶ c) :
    whiskerRightIso (η ≪≫ θ) k = whiskerRightIso η k ≪≫ whiskerRightIso θ k := by
  ext; simp [whiskerRightIso_hom, Bicategory.comp_whiskerRight]

/-- **The eleven-factor regroup is natural in the tail**: a cell `θ` on the tail under the eleven factors, then the ten inverse associators at `t'`,
is the ten inverse associators at `t`, then `θ` under the block `g1 ≫ … ≫ g11`. -/
theorem xlc_natB11 {x0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 x4 y : C}
    (g1 : x0 ⟶ z1) (g2 : z1 ⟶ z2) (g3 : z2 ⟶ z3) (g4 : z3 ⟶ z4) (g5 : z4 ⟶ z5) (g6 : z5 ⟶ z6) (g7 : z6 ⟶ z7) (g8 : z7 ⟶ z8)
    (g9 : z8 ⟶ z9) (g10 : z9 ⟶ z10) (g11 : z10 ⟶ x4) {t t' : x4 ⟶ y} (θ : t ≅ t') :
    whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 (whiskerLeftIso g10 (whiskerLeftIso g11 (θ))))))))))) ≪≫ (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 ((α_ g10 g11 t').symm) ≪≫ (α_ g9 (g10 ≫ g11) t').symm) ≪≫ (α_ g8 (g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g7 (g8 ≫ g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t').symm) ≪≫ (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t').symm) =
      (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 (whiskerLeftIso g9 ((α_ g10 g11 t).symm) ≪≫ (α_ g9 (g10 ≫ g11) t).symm) ≪≫ (α_ g8 (g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g7 (g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) t).symm) ≪≫ whiskerLeftIso (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10 ≫ g11) θ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  bicategory

end Generic

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- **T1**: the slot's `Ξ^Z` at the opened words through the opened slot frame. -/
theorem xlc_slotXiOpen_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xla_slotXiOpen d M N P = xlc_openT_A d M N P ≪≫ xlc_whiskT d M N P (slotBraidCompat d) ≪≫ (xlc_openT_B d M N P).symm := by
  simp only [xla_slotXiOpen, xlc_openT_A, xlc_openT_B, xlc_whiskT, xla_tailOpen_wl_trans, xlc_wR_trans', xra_wL_symm, xra_wR_symm,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

set_option maxHeartbeats 4000000 in
/-- **T2**: S1Id's whisker shape through the C7-first frame. Proof: unfold both sides (`xcLS1_whiskerOf` is `WL^8 (reg₁₀ ≪≫ wR θ ≪≫ reg₁₁⁻¹)`, the right side `WL^8 reg₁₀ ≪≫ WL^8 (wR θ) ≪≫ (WL^8 reg₁₁)⁻¹` with the
same associator nestings) and normalize the whisker algebra (`xla_tailOpen_wl_trans`, `xra_wL_symm`, `Iso.trans_symm`, `Iso.trans_assoc`); the holder's
`simp only` attempts left the two sides differing in the nesting of one `whiskerLeftIso` of the `G2a^Z` factor — finish with `ext` and the hom-level
`whiskerLeft_comp`/`Category.assoc` normal form, or with `xra_wL_trans` in the merging direction after re-associating. -/
theorem xlc_whiskerOf_eq (d : TwoDualizableData A) (M N P : A ⟶ A) (θ : (xcLS1_W39braid d).eval ≅ (xcLS1_W52braid d).eval) :
    xcLS1_whiskerOf d M N P θ = xlc_regroup39 d M N P ≪≫ xlc_whiskEPc d M N P θ ≪≫ (xlc_regroup52 d M N P).symm := by
  apply xlc_T2_gen

/-- **T5**: `xlc_c7ToEnd` is natural in the block (`whisker_exchange`). -/
theorem xlc_c7ToEnd_nat (d : TwoDualizableData A) (M N P : A ⟶ A) {f g : xra_tenSrc d ⟶ xra_tenTgt d} (θ : f ≅ g) :
    xlc_c7ToEnd d M N P f ≪≫ xra_frameIso' d M N P θ = xlc_whiskEPc d M N P θ ≪≫ xlc_c7ToEnd d M N P g := by
  simp only [xlc_c7ToEnd, xra_frameIso', xlc_whiskEPc, xra_wL_trans]
  rw [← xla_evSq]

set_option maxHeartbeats 4000000 in
/-- **T4**: `σ_B⁻¹` at `tenWordC2` is the regroup of `gamma1S4Word55` into γ₁'s frame followed by the bookkeeping cell to `tenWordC2`
(the inverse of `σ_B`'s `rebr tenWordC2 gamma1PiPrimeWord`). Proof: `xiRSigmaB` is `WL^8 (wR (rebr …) ≪≫ reg₁₁⁻¹)` with the same eleven-factor
nesting as `xlc_regroup55`; take `symm` through (`Iso.trans_symm`, `xra_wL_symm`, `xra_wR_symm`), unfold `xra_frameIso = WL^8 (wR (xra_retype η))`
(`xra_retype η = η` by structure eta) and split `WL^8 (a ≪≫ b)` (`xla_tailOpen_wl_trans`); the holder's `simp only` attempts left a residual
`(…).symm.symm` on one side — finish at the hom level (`ext`, `Iso.symm_inv`, `whiskerLeft_comp`). -/
theorem xlc_sigmaB_symm_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (xiRSigmaB d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) rfl).symm =
      xlc_regroup55 d M N P ≪≫ xra_frameIso d M N P (rebr (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) (gamma1PiPrimeWord d) rfl : _ ≅ _).symm := by
  apply xlc_T4_gen

/-- **T3**: the three `C7` passes of `gamma1S4Step53–55` (under the eleven braid factors) are `xlc_c7ToEnd` (under the block) between the regroups. Proof: `simp only [gamma1S4Step53, gamma1S4Step54, gamma1S4Step55, xra_wL_trans, xra_wL_symm]`
merges both sides into `WL^8 (…)` (the three passes `p₅₃ ≪≫ WL _ (p₅₄ ≪≫ WL _ p₅₅)` under the eleven factors resp. under the block), then
`xlc_natB11` at the eleven braid factors of `gamma1S4Word52` with `θ` the composite pass; `rw` is blocked by the implicit-transparency typing of
`(xcLS1_W52braid d).eval` (`(Obj.tensor …).eval` vs `xra_tenSrc`): restate the block through an ascribed abbrev `xlc_W52 : xra_tenSrc d ⟶ xra_tenTgt d`
(or `show` the goal in that form) before rewriting with `← xlc_natB11`, or prove at the hom level (`ext`, then `bicategory` after `dsimp`). -/
theorem xlc_s4Tail_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    gamma1S4Step53 d M N P ≪≫ gamma1S4Step54 d M N P ≪≫ gamma1S4Step55 d M N P =
      xlc_regroup52 d M N P ≪≫ xlc_c7ToEnd d M N P (xcLS1_W52braid d).eval ≪≫ (xlc_regroup55 d M N P).symm := by
  simp only [gamma1S4Step53, gamma1S4Step54, gamma1S4Step55, xlc_regroup52, xlc_regroup55, xlc_c7ToEnd, xra_wL_trans, xra_wL_symm, Iso.trans_assoc]
  dsimp only [Word.eval, Obj.eval]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  bicategory

end

end TwoDualizableData

end Cattrace
