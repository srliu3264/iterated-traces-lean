import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreFrames
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreDefs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyEvSq

/-! # `XiLAssemblyCoreSegTTools`: generic whisker-algebra shapes for SEG-T (`xlc_whiskerOf_eq`, `xlc_sigmaB_symm_eq`)

G2 worker (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegTTools`.
The concrete identities of `XiLAssemblyCoreSegT` mix two spellings of the same 0-cells (`(Obj.tensor …).eval` from the braid words' `Word.eval`
against `xra_tenSrc d`, and G4's words against the frames), equal only by unfolding `Obj.eval`/`Word.eval`; `simp`/`rw` match at instances
transparency and never fire on the mixed pieces, so the identities are proved here generically in uniformly typed 1-cells and instantiated by
`exact` (which unifies at default transparency). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Generic T2**: a cell `θ` between the regrouped braid blocks, whiskered under the eight prefix factors inside one `whiskerLeftIso`
chain with the two regroups, equals the chain of the three whiskered pieces (`xla_tailOpen_wl_trans`, `xra_wL_symm`). Uniformly typed, so
that `simp` sees every `Iso.trans`; the concrete `xlc_whiskerOf_eq` is this at the words' factors (`exact`, which unifies up to `Word.eval`). -/
theorem xlc_T2_gen {o0 o1 o2 o3 o4 o5 o6 o7 o8 z1 z2 z3 z4 z5 z6 z7 z8 z9 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 x4 y : C}
    (c1 : o0 ⟶ o1) (c2 : o1 ⟶ o2) (c3 : o2 ⟶ o3) (c4 : o3 ⟶ o4) (c5 : o4 ⟶ o5) (c6 : o5 ⟶ o6) (c7 : o6 ⟶ o7) (c8 : o7 ⟶ o8) (g1 : o8 ⟶ z1) (g2 : z1 ⟶ z2) (g3 : z2 ⟶ z3) (g4 : z3 ⟶ z4) (g5 : z4 ⟶ z5) (g6 : z5 ⟶ z6) (g7 : z6 ⟶ z7) (g8 : z7 ⟶ z8) (g9 : z8 ⟶ z9) (g10 : z9 ⟶ x4) (h1 : o8 ⟶ w1) (h2 : w1 ⟶ w2) (h3 : w2 ⟶ w3) (h4 : w3 ⟶ w4) (h5 : w4 ⟶ w5) (h6 : w5 ⟶ w6) (h7 : w6 ⟶ w7) (h8 : w7 ⟶ w8) (h9 : w8 ⟶ w9) (h10 : w9 ⟶ w10) (h11 : w10 ⟶ x4) (t : x4 ⟶ y)
    (θ : (g1 ≫ g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) ≅ (h1 ≫ h2 ≫ h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11)) :
    whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 ((whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 ((α_ g9 g10 t).symm) ≪≫ (α_ g8 (g9 ≫ g10) t).symm) ≪≫ (α_ g7 (g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ whiskerRightIso θ t ≪≫ (whiskerLeftIso h1 (whiskerLeftIso h2 (whiskerLeftIso h3 (whiskerLeftIso h4 (whiskerLeftIso h5 (whiskerLeftIso h6 (whiskerLeftIso h7 (whiskerLeftIso h8 (whiskerLeftIso h9 ((α_ h10 h11 t).symm) ≪≫ (α_ h9 (h10 ≫ h11) t).symm) ≪≫ (α_ h8 (h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h7 (h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h6 (h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h5 (h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h4 (h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h3 (h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h2 (h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h1 (h2 ≫ h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm).symm)))))))) =
      whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso g1 (whiskerLeftIso g2 (whiskerLeftIso g3 (whiskerLeftIso g4 (whiskerLeftIso g5 (whiskerLeftIso g6 (whiskerLeftIso g7 (whiskerLeftIso g8 ((α_ g9 g10 t).symm) ≪≫ (α_ g8 (g9 ≫ g10) t).symm) ≪≫ (α_ g7 (g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g6 (g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g5 (g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g4 (g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g3 (g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g2 (g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm) ≪≫ (α_ g1 (g2 ≫ g3 ≫ g4 ≫ g5 ≫ g6 ≫ g7 ≫ g8 ≫ g9 ≫ g10) t).symm)))))))) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerRightIso θ t)))))))) ≪≫ (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso h1 (whiskerLeftIso h2 (whiskerLeftIso h3 (whiskerLeftIso h4 (whiskerLeftIso h5 (whiskerLeftIso h6 (whiskerLeftIso h7 (whiskerLeftIso h8 (whiskerLeftIso h9 ((α_ h10 h11 t).symm) ≪≫ (α_ h9 (h10 ≫ h11) t).symm) ≪≫ (α_ h8 (h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h7 (h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h6 (h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h5 (h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h4 (h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h3 (h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h2 (h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h1 (h2 ≫ h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm))))))))).symm := by
  simp only [xla_tailOpen_wl_trans, TwoDualizableData.xra_wL_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- **Generic T4**: the inverse of `(ρ ▷ t) ≪≫ R11⁻¹` under the eight whiskers is `WL^8 R11 ≪≫ WL^8 (ρ⁻¹ ▷ t)`. -/
theorem xlc_T4_gen {o0 o1 o2 o3 o4 o5 o6 o7 o8 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 x4 y : C}
    (c1 : o0 ⟶ o1) (c2 : o1 ⟶ o2) (c3 : o2 ⟶ o3) (c4 : o3 ⟶ o4) (c5 : o4 ⟶ o5) (c6 : o5 ⟶ o6) (c7 : o6 ⟶ o7) (c8 : o7 ⟶ o8) (h1 : o8 ⟶ w1) (h2 : w1 ⟶ w2) (h3 : w2 ⟶ w3) (h4 : w3 ⟶ w4) (h5 : w4 ⟶ w5) (h6 : w5 ⟶ w6) (h7 : w6 ⟶ w7) (h8 : w7 ⟶ w8) (h9 : w8 ⟶ w9) (h10 : w9 ⟶ w10) (h11 : w10 ⟶ x4) (t : x4 ⟶ y) {F : o8 ⟶ x4} (ρ : F ≅ (h1 ≫ h2 ≫ h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11)) :
    (whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerRightIso ρ t ≪≫ (whiskerLeftIso h1 (whiskerLeftIso h2 (whiskerLeftIso h3 (whiskerLeftIso h4 (whiskerLeftIso h5 (whiskerLeftIso h6 (whiskerLeftIso h7 (whiskerLeftIso h8 (whiskerLeftIso h9 ((α_ h10 h11 t).symm) ≪≫ (α_ h9 (h10 ≫ h11) t).symm) ≪≫ (α_ h8 (h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h7 (h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h6 (h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h5 (h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h4 (h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h3 (h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h2 (h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h1 (h2 ≫ h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm).symm))))))))).symm =
      whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso h1 (whiskerLeftIso h2 (whiskerLeftIso h3 (whiskerLeftIso h4 (whiskerLeftIso h5 (whiskerLeftIso h6 (whiskerLeftIso h7 (whiskerLeftIso h8 (whiskerLeftIso h9 ((α_ h10 h11 t).symm) ≪≫ (α_ h9 (h10 ≫ h11) t).symm) ≪≫ (α_ h8 (h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h7 (h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h6 (h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h5 (h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h4 (h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h3 (h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h2 (h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm) ≪≫ (α_ h1 (h2 ≫ h3 ≫ h4 ≫ h5 ≫ h6 ≫ h7 ≫ h8 ≫ h9 ≫ h10 ≫ h11) t).symm)))))))) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerRightIso ρ.symm t)))))))) := by
  simp only [xla_tailOpen_wl_trans, TwoDualizableData.xra_wL_symm, TwoDualizableData.xra_wR_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

end Generic

end Cattrace
