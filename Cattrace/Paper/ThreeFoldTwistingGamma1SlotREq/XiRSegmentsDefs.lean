import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyBridges
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRAssemblyChain
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegAB
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegC
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegD1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegD2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegE3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegE1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRSegE2

/-! # XiRSegmentsDefs — the segments of the right Ξ core at the frame level, and the reduction to the two frame chains (Defs module)

G3 worker a0426, 2026-10-27 (v2 of the segment layer: v0 + the frame level of the segments AB, C (a7c52) and the γ₁-literal D1, D2, E3; STATIONS_PLAN.md, SEGMENTS_FORMS.md). The core identity `xra_core` of XiRAssembly,
`xra_bA ≪≫ xiRCore tenWordJ tenWordC2 = gamma1SlotRXi Z₁' ≪≫ xra_bB`, is — through `xra_gammaXi_frame` and the two bridges — the equality of two
isos `xiRWordA tenWordJ ≅ xiRWordA tenWordC2`: the γ₁ chain `xra_gammaChain = xra_gE3 ≪≫ … ≪≫ xra_gA` (XiRAssemblyChain) and the slot chain
conjugated into the frame, `xrs_slotChain₀ := xra_bA⁻¹ ≪≫ gamma1SlotRXi Z₁' ≪≫ xra_bB`. `xrs_core_of_chains` is that reduction (Iso algebra);
`xra_chains_eq` is the ONE named sorry of the layer — the station ladder of STATIONS_PLAN §1/§6, in a3502's three pieces:
`xrs_slotChain₀ = xrs_slotChainFrame` (step (1): the slot cells on the frame words in the slot order — the openings' XCELLs, the Compare cells
lifted `X₁ ◁ X₂ ◁ ·`, the Steps 26–55 readings — against the carries, cell by cell by the xrc_ squares), `xrs_slotChainFrame = xra_sE3 ≪≫ xra_sE2 ≪≫
xra_sE1 ≪≫ xra_sD2 ≪≫ xra_sD1 ≪≫ xra_sC ≪≫ xra_sAB` (the reordering, `rebrConj_exchange`), and the seven segment identities `xra_gX = xra_sX`
(the cores: AB a7c52 — K4, K5a; C a7c52 — K5b∪K4'; D1 — K2 + the s8 merge; D2 — K3; E1 — K1 + beta1's hexagons; E2 — beta4; E3 — C4).
Each `xra_sX` is `xra_frameIso` of the Word-level segment `xrs_sX` (ruling (α): braid-level only). `xra_chains_eq` itself lives in XiRSegments, which imports this
module and the two pieces (XiRFrameTransport, XiRReorder) and XiRChainsOfPieces; this Defs-first split (2026-10-27 11:30Z) breaks the import cycle. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The slot program's `Ξ'^Z` conjugated into the frame by the two bridges: the slot chain as an iso between the frame's end stations. -/
def xrs_slotChain₀ (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  (xra_bA d M N P).symm ≪≫ gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ xra_bB d M N P

/-- The core identity in the shape XiRAssembly states it follows from the equality of the two frame chains (Iso algebra). -/
theorem xrs_core_of_chains (d : TwoDualizableData A) (M N P : A ⟶ A)
    (h : xra_gammaChain d M N P = xrs_slotChain₀ d M N P) :
    xra_bA d M N P ≪≫ xra_gammaChain d M N P = gamma1SlotRXi d M N P (gamma1SlotRZ1 d) ≪≫ xra_bB d M N P := by
  rw [h]
  simp only [xrs_slotChain₀, Iso.self_symm_id_assoc]

/-- Segment E1 at the frame level: `xra_frameIso` of the slot segment `xrs_sE1` (XiRSegE1; γ₁-literal placeholder, lead's (a) of 07:56Z). -/
def xra_sE1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterE1 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterD2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sE1 d)

/-- The segment identity of E1: the γ₁ station iso `xra_gE1` is the frame iso of the slot segment. -/
theorem xra_segE1 (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gE1 d M N P = xra_sE1 d M N P := by
  rw [xra_gE1, xrs_E1]; rfl

/-- Segment E2 at the frame level: `xra_frameIso` of a7c52's slot segment `xrs_sE2` (XiRSegE2: A31's HS, the lifted Compare-2 row 4,
the 3-row's HR, an IC, HS⁻¹, then the five ICs). -/
def xra_sE2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterE2 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterE1 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sE2 d)

/-- The segment identity of E2: the γ₁ station iso `xra_gE2` is the frame iso of the slot segment (through a7c52's `xrs_E2`). -/
theorem xra_segE2 (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gE2 d M N P = xra_sE2 d M N P := by
  rw [xra_gE2, xrs_E2]; rfl



/-! ## The segments at the frame level (ruling (α): braid-level only; a7c52's Word-level pieces XiRSegAB, XiRSegC) -/

/-- Segment AB (parts A and B, rows 0–34): the slot side's iso between the stations `tenWordAfterB` and `tenWordC2`, a7c52's `xrs_sAB` in the frame. -/
def xra_sAB (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterB A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordC2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sAB d)

/-- The segment identity of AB at the frame level: the γ₁ parts B then A are the slot segment (from a7c52's Word-level `xrs_AB`). -/
theorem xra_segAB (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gB d M N P ≪≫ xra_gA d M N P = xra_sAB d M N P := by
  rw [xra_gB, xra_gA, xra_frameIso_trans, ← Iso.trans_symm, xrs_AB]
  rfl

/-- Segment C (rows 35–50): a7c52's `xrs_sC` in the frame. -/
def xra_sC (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterC A d.dual A d.dual A d.dual A d.dual d.dual A) ≅
      xiRWordA d M N P (tenWordAfterB A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sC d)

/-- The segment identity of C at the frame level (from a7c52's Word-level `xrs_C`). -/
theorem xra_segC (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gC d M N P = xra_sC d M N P := by
  rw [xra_gC, xrs_C]
  rfl


/-- Segment D1 (rows 51–85; γ₁-literal under ruling (α), XiRSegD1): the slot side's iso between `tenWordAfterD1` and `tenWordAfterC` in the frame. -/
def xra_sD1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterD1 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (tenWordAfterC A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sD1 d)

/-- The segment identity of D1 at the frame level (from `xrs_D1`). -/
theorem xra_segD1 (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gD1 d M N P = xra_sD1 d M N P := by
  rw [xra_gD1, xrs_D1]
  rfl

/-- Segment D2 (rows 86–114; γ₁-literal under ruling (α), XiRSegD2): the slot side's iso between `tenWordAfterD2` and `tenWordAfterD1` in the frame. -/
def xra_sD2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordAfterD2 A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (tenWordAfterD1 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sD2 d)

/-- The segment identity of D2 at the frame level (from `xrs_D2`). -/
theorem xra_segD2 (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gD2 d M N P = xra_sD2 d M N P := by
  rw [xra_gD2, xrs_D2]
  rfl

/-- Segment E3 (rows 165–218; γ₁-literal under ruling (α), XiRSegE3): the slot side's iso between `tenWordJ` and `tenWordAfterE2` in the frame. -/
def xra_sE3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    xiRWordA d M N P (tenWordJ A d.dual A d.dual A d.dual A d.dual d.dual A) ≅ xiRWordA d M N P (tenWordAfterE2 A d.dual A d.dual A d.dual A d.dual d.dual A) :=
  xra_frameIso d M N P (xrs_sE3 d)

/-- The segment identity of E3 at the frame level (from `xrs_E3`). -/
theorem xra_segE3 (d : TwoDualizableData A) (M N P : A ⟶ A) : xra_gE3 d M N P = xra_sE3 d M N P := by
  rw [xra_gE3, xrs_E3]
  rfl

end

end TwoDualizableData


end Cattrace
