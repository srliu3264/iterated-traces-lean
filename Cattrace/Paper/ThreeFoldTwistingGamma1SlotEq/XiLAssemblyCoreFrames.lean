import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyTailOpen
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Id.Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyFrame

/-! # `XiLAssemblyCoreFrames`: the frames of the left Ξ core (v2 of `xla_core`), part 2 — the opened slot frame and the C7-first frame

DEFINITIONS MODULE (G3 left holder of `gamma1Slot_xi`, 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreFrames`;
prefix `xlc_`; 0 sorry). G4's words with the braid block abstracted to ONE 1-cell, so that the carries and the braid-level cells can be stated
generically in the block:
* `xlc_frameT g` — the OPENED slot frame (`g1eAOpen35`/`g1eBOpen39` with the braid factors replaced by `g : xlc_src8 ⟶ xlc_tgt8`, the 8-strand
  objects): the six prefix events `Cc C1 Eb C5 M N`, then `g`, then the tail `E6 Ca Ed E8 C7 P C2` (E8, C7, P at the tail). `xlc_openT_A`
  (`xlc_openT_B`) regroups the four (ten) braid factors of `g1eAOpen35` (`g1eBOpen39`) into one and identifies it with `gamma1SlotPiJ`
  (`gamma1SlotPiPrime`) by `gamma1SlotPiJ_eq` (`gamma1SlotPiPrime_eq`), exactly as `xla_slotXiOpen` does: `xla_slotXiOpen = xlc_openT_A ≪≫
  xlc_whiskT slotBraidCompat ≪≫ xlc_openT_B⁻¹` (SEG-F).
* `xra_frameOf f` (a0426's, XiRAssemblyFrame) — γ₁'s frame: `Cc E8 C1 Eb C5 M N P`, then `f : xra_tenSrc ⟶ xra_tenTgt` (ten strands), then
  `E6 Ca Ed C7 C2`; `xiRWordA w = xra_frameOf w.eval` definitionally.
* `xlc_frameEPc f` — γ₁'s frame with the sink `C7` FIRST in the tail (`C7 E6 Ca Ed C2`): the shape of `xcLS1_Word39b` and `gamma1S4Word52`
  (`xlc_regroup39`, `xlc_regroup52` regroup their ten resp. eleven braid factors into one); `xlc_c7ToEnd f : xlc_frameEPc f ≅ xra_frameOf f`
  moves `C7` past `E6, Ca, Ed` (the three `sinkBottomPast` passes of `gamma1S4Step53–55`, generic in `f`); `xlc_regroup55` regroups
  `gamma1S4Word55` into `xra_frameOf`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The 8-strand source object of the slot's braid words (`c5A c5A* c1A c1A* ccA ccA* ebA* ebA`). -/
abbrev xlc_src8 (d : TwoDualizableData A) : B := A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))

/-- The 8-strand target object of the slot's braid words. -/
abbrev xlc_tgt8 (d : TwoDualizableData A) : B := A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))

/-- **The opened slot frame**: `g1eAOpen35`/`g1eBOpen39` with the braid block as one factor `g` (E8, C7, P at the tail). -/
abbrev xlc_frameT (d : TwoDualizableData A) (M N P : A ⟶ A) (g : xlc_src8 d ⟶ xlc_tgt8 d) : unitObj B ⟶ unitObj B :=
  d.coev ≫
    (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))) ≫
    g ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫
    (P ⊗ₘ 𝟙 d.dual) ≫
    d.coevDual

/-- A braid-level iso whiskered into the opened slot frame. -/
def xlc_whiskT (d : TwoDualizableData A) (M N P : A ⟶ A) {g g' : xlc_src8 d ⟶ xlc_tgt8 d} (θ : g ≅ g') :
    xlc_frameT d M N P g ≅ xlc_frameT d M N P g' :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso θ _))))))

/-- `g1eAOpen35` into the opened slot frame at `gamma1SlotPiJ`: the four `β` factors regrouped (three associators) and identified by `gamma1SlotPiJ_eq`. -/
def xlc_openT_A (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eAOpen35 d M N P ≅ xlc_frameT d M N P (gamma1SlotPiJ d) :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (gamma1SlotPiJ_eq d) _))))))

/-- `g1eBOpen39` into the opened slot frame at `gamma1SlotPiPrime`: the ten factors `G1 G2a G2b s2 … s8` regrouped (nine associators) and identified by `gamma1SlotPiPrime_eq`. -/
def xlc_openT_B (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eBOpen39 d M N P ≅ xlc_frameT d M N P (gamma1SlotPiPrime d) :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso (gamma1SlotPiPrime_eq d) _))))))

/-- **γ₁'s frame with the sink `C7` first in the tail** (`C7 E6 Ca Ed C2`): the shape of `xcLS1_Word39b` and `gamma1S4Word52` with the braid block as one factor. -/
abbrev xlc_frameEPc (d : TwoDualizableData A) (M N P : A ⟶ A) (f : xra_tenSrc d ⟶ xra_tenTgt d) : unitObj B ⟶ unitObj B :=
  d.coev ≫
    (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫
    f ≫
    (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫ lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) ≫
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫
    d.coevDual

/-- A braid-level iso whiskered into the C7-first frame. -/
def xlc_whiskEPc (d : TwoDualizableData A) (M N P : A ⟶ A) {f f' : xra_tenSrc d ⟶ xra_tenTgt d} (θ : f ≅ f') :
    xlc_frameEPc d M N P f ≅ xlc_frameEPc d M N P f' :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso θ _))))))))

/-- `xcLS1_Word39b` into the C7-first frame: its ten braid factors regrouped into `(xcLS1_W39braid d).eval`. -/
def xlc_regroup39 (d : TwoDualizableData A) (M N P : A ⟶ A) : xcLS1_Word39b d M N P ≅ xlc_frameEPc d M N P (xcLS1_W39braid d).eval :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm))))))))

/-- `gamma1S4Word52` into the C7-first frame: its eleven braid factors regrouped into `(xcLS1_W52braid d).eval` (= `(gamma1PiPrimeWord d).eval`). -/
def xlc_regroup52 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word52 d M N P ≅ xlc_frameEPc d M N P (xcLS1_W52braid d).eval :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm))))))))

/-- `gamma1S4Word55` into γ₁'s frame: its eleven braid factors regrouped into `(xcLS1_W52braid d).eval`. -/
def xlc_regroup55 (d : TwoDualizableData A) (M N P : A ⟶ A) : gamma1S4Word55 d M N P ≅ xra_frameOf d M N P (xcLS1_W52braid d).eval :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm))))))))

/-- **`C7` to the end of the tail**, generic in the braid block: the three `sinkBottomPast` passes of `gamma1S4Step53`, `54`, `55` (`C7` past `E6`, `Ca`, `Ed`). -/
def xlc_c7ToEnd (d : TwoDualizableData A) (M N P : A ⟶ A) (f : xra_tenSrc d ⟶ xra_tenTgt d) : xlc_frameEPc d M N P f ≅ xra_frameOf d M N P f :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))))))).symm _ ≪≫ α_ _ _ _) ≪≫ whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))))).symm _ ≪≫ α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))).symm _ ≪≫ α_ _ _ _)))))))))))

end

end TwoDualizableData

end Cattrace
