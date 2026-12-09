import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.XrsFaces
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.XrsBoxes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRACarry46Step13
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRACarry46Step15
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRACarry46Step17
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.Hx.G1eRBCarry16Step8
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.K.P1
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.K.P27
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# F1 (`xrs_frame_transport`), the bridges' equation (G4 Σ hand, 2026-10-31; DAG `lem_xrs_frame_transport_bridges`).
`xrs_frame_transport_bridges_of`: the L chain (the three box bridges between the segment casts) equals the R chain (B8, B27, B36 between
the segment casts), for any proofs of the segment equalities. The R side: B8's seven sink cells `U` at height 4, the HEIGHT equality,
the four box moves and the sink loop `V` at height 0; the box moves far-commute to the END (`xrsEnd_boxes_far`), the seven faces
(`xrsFace1`–`7`) write `V` as a cast conjugate of the loop `y₁ … y₇` at height 4, which is `U⁻¹` (`xrsB8H4_reorder`); what remains
on both sides is `cast ≫ Σ(P,C5) ≫ cast ≫ Σ(N,C5) ≫ cast ≫ Σ(M,C5) ≫ cast` with the three box faces `xrsBoxP/N/M`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.CastConj

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The casts -/

/-- The L bridge's cast cell `xrsb_cast13` is a cast: its core `g1eRACarry46U12Aux1` is a word transport. -/
theorem xrsb_cast13_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrsb_cast13 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U12Aux1 d M N P) := by
    unfold g1eRACarry46U12Aux1
    exact Word.transport_isCast _ _
  unfold xrsb_cast13
  kit_closure

/-- The L bridge's cast cell `xrsb_cast15` is a cast: its core `g1eRACarry46U14Aux1` is a word transport. -/
theorem xrsb_cast15_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrsb_cast15 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U14Aux1 d M N P) := by
    unfold g1eRACarry46U14Aux1
    exact Word.transport_isCast _ _
  unfold xrsb_cast15
  kit_closure

/-- The L bridge's cast cell `xrsb_cast17` is a cast: its core `g1eRACarry46U16Aux1` is a word transport. -/
theorem xrsb_cast17_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrsb_cast17 d M N P) := by
  have h1 : IsCastIso (g1eRACarry46U16Aux1 d M N P) := by
    unfold g1eRACarry46U16Aux1
    exact Word.transport_isCast _ _
  unfold xrsb_cast17
  kit_closure

/-- The END hybrid's source-past-`G2a` cell is a cast. -/
theorem xrsEnd_kR9Step6_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrsEnd_kR9Step6 d M N P) := by
  unfold xrsEnd_kR9Step6
  kit_closure

/-! ## §2 The box faces: `xrsBoxP`, `xrsBoxN`, `xrsBoxM` (XrsBoxes) -/

/-! ## §3 The assembly -/

set_option maxHeartbeats 4000000 in
/-- **The bridges' equation**, for any proofs of the six segment equalities (the Fold's `xrs_frame_transport_hZ…`). -/
theorem xrs_frame_transport_bridges_of (d : TwoDualizableData A) (M N P : A ⟶ A)
    (hZL1 : kL0Word5 d M N P = kL12Word1 d M N P) (hZL4 : kL17Word2 d M N P = kL44Word0 d M N P)
    (hZR1 : kL0Word5 d M N P = kR8Word11 d M N P) (hZR2 : kR9Word10 d M N P = kR19Word1 d M N P)
    (hZR3 : kR20Word6 d M N P = kR28Word3 d M N P) (hZR4 : kR29Word7 d M N P = kL44Word0 d M N P) :
    eqToHom hZL1 ≫ (Bridge_g1eRACarry46Step13 d M N P).hom ≫ (Bridge_g1eRACarry46Step15 d M N P).hom ≫
        (Bridge_g1eRACarry46Step17 d M N P).hom ≫ eqToHom hZL4 =
      eqToHom hZR1 ≫ (Bridge_g1eRBCarry16Step8 d M N P).hom ≫ eqToHom hZR2 ≫ (Bridge_gamma1S4Step27 d M N P).hom ≫
        eqToHom hZR3 ≫ (Bridge_gamma1S4Step36 d M N P).hom ≫ eqToHom hZR4 := by
  -- the seven faces: the hybrid cells as cast conjugates of the loop cells
  obtain ⟨p1, q1, h1⟩ := xrsFace1 d M N P
  obtain ⟨p2, q2, h2⟩ := xrsFace2 d M N P
  obtain ⟨p3, q3, h3⟩ := xrsFace3 d M N P
  obtain ⟨p4, q4, h4⟩ := xrsFace4 d M N P
  obtain ⟨p5, q5, h5⟩ := xrsFace5 d M N P
  obtain ⟨p6, q6, h6⟩ := xrsFace6 d M N P
  obtain ⟨p7, q7, h7⟩ := xrsFace7 d M N P
  simp only [xrsHybCell_kR9Step10, xrsHybCell_B27S1, xrsHybCell_B27S2, xrsHybCell_B27S3, xrsHybCell_B36S1, xrsHybCell_B36S2,
    xrsHybCell_B36S3, whiskerLeftIso_hom] at h1 h2 h3 h4 h5 h6 h7
  -- the casts
  obtain ⟨c13, hc13⟩ := xrsb_cast13_isCast d M N P
  obtain ⟨c15, hc15⟩ := xrsb_cast15_isCast d M N P
  obtain ⟨c17, hc17⟩ := xrsb_cast17_isCast d M N P
  obtain ⟨c6, hc6⟩ := xrsEnd_kR9Step6_isCast d M N P
  obtain ⟨pP, qP, hP⟩ := xrsBoxP d M N P
  obtain ⟨pN, qN, hN⟩ := xrsBoxN d M N P
  obtain ⟨pM, qM, hM⟩ := xrsBoxM d M N P
  -- the R side: the box moves to the END, the sink loop as the loop at height 4
  have e2 : eqToHom hZR2 = eqToHom (xrsT1_full d M N P) := rfl
  have e3 : eqToHom hZR3 = eqToHom (xrsT3_full d M N P) := rfl
  simp only [Bridge_g1eRACarry46Step13, Bridge_g1eRACarry46Step15, Bridge_g1eRACarry46Step17, Bridge_g1eRBCarry16Step8,
    Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [e2, e3, reassoc_of% (xrsEnd_boxes_far d M N P)]
  simp only [xrsVTail, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom', Category.assoc]
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% (xrsB8H4_reorder d M N P)]
  simp only [bridge8Step1, bridge8Step2, bridge8Step3, bridge8Step4, bridge8Step5, bridge8Step6, bridge8Step7, Iso.symm_hom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [hc6, hP, hN, hM, hc13, hc15, hc17]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
