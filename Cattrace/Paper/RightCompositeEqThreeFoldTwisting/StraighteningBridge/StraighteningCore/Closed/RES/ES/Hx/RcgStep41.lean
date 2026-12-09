import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RES.ES.K.P116
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarPartner
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# rcrRES: the bridge of `rcgStep41` (G1 hand I; plan (b′) 2026-10-31)
The CAST step `rcgStep41` slides the sink `Ca` under the strand `d*` (`slideUnderT d.coevDual d* (A ⊗ d*)`: `𝟙 d* ⊗ Ca = t2 ≫ Ca′`, the crossing
`t2` of the strand over `Ca`'s pair). κ(w) = `kR62` carries `Ed` past `𝟙 d* ⊗ Ca` (one Σ-step); κ(w′) = `kR63` carries `Ed` past `Ca′` (after `t2`)
and then swaps `Ca′` with the second `Ed` (two Σ-steps). The two κ-ends differ as 1-cells: κ(w′)'s has the crossing `t2` and the last two sinks in
the other order. The Bridge is the cast `kR62Word1 = kR63Word1` (the slide `𝟙 d* ⊗ Ca = t2 ≫ Ca′` and `t2` carried past `Ed`, both casts),
followed by κ(w′)'s second Σ-step `Σ(Ca′, Ed)` (`kR63Step2`). The hex: κ(w)'s Σ-step and κ(w′)'s first Σ-step are conjugate by the casts
(`star_partner_sink` with the slide as the partner relation), and the step itself is a cast.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace RcrRES

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The step is a cast (`slideUnderT` is a cast, whiskered into the word). -/
theorem rcgStep41_aux_isCast (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (rcgStep41 d M N P) := by
  kit_closure

/-- **The cast of the Bridge** (a 1-cell equation): κ(w)'s end word equals the word after κ(w′)'s first Σ-step — the slide
`𝟙 d* ⊗ Ca = t2 ≫ Ca′` (`isCast_slideUnderT`) and the crossing `t2` carried past the sink `Ed` (`sinkBottomPast d.ev t2`, a cast). -/
theorem rcgStep41_aux_hW (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcrRES.kR62Word1 d M N P = Cattrace.TwoDualizableData.RcrRES.kR63Word1 d M N P := by
  have hs := congrArg (fun z => 𝟙 A ⊗ₘ z) (isCast_slideUnderT d.coevDual d.dual (A ⊗ d.dual)).choose
  have hp := congrArg (fun z => 𝟙 A ⊗ₘ z)
    (show IsCastIso (sinkBottomPast d.ev ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) by kit_closure).choose
  dsimp only [kR62Word1, kR63Word1]
  simp only [id_tensorHom_comp, Category.assoc] at hs hp ⊢
  rw [reassoc_of% hs, ← reassoc_of% hp]

/-- **κ(w)'s Σ-step against κ(w′)'s first Σ-step**: the sink `Ed` carried past `Ca` spelled under the strand `d*` (κ(w)) is conjugate to the
crossing `t2` followed by `Ed` carried past the slid `Ca′` (κ(w′)): `star_partner_sink` with the slide as the partner relation, lifted into
the words (`CastConj.inner_lift`, the 12 common letters). -/
theorem rcgStep41_aux_cc (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (Cattrace.TwoDualizableData.RcrRES.kR62Step1 d M N P).hom (Cattrace.TwoDualizableData.RcrRES.kR63Step1 d M N P).hom := by
  have hslide : ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))) ≫ (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual))) = 𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) :=
    (isCast_slideUnderT d.coevDual d.dual (A ⊗ d.dual)).choose.symm
  have hc : IsCastIso (blockInterchange d.ev ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual)))))) := by kit_closure
  have K := star_partner_sink [A] d.ev (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) (assocInv A d.dual (d.dual ⊗ (A ⊗ d.dual)) ≫ (d.coevDual ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))) ≫ lunit (d.dual ⊗ (A ⊗ d.dual))) ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))) hslide hc
    (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((((𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual))) ≫ (assocInv d.dual (A ⊗ d.dual) (A ⊗ d.dual))) ≫ ((braid d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ ((assoc (A ⊗ d.dual) d.dual (A ⊗ d.dual)) ≫ (assoc A d.dual (d.dual ⊗ (A ⊗ d.dual))))))) (heq_id_id_tensorHom d.dual A _).symm
  simp only [nestComp₂₂, nestHom] at K
  unfold kR62Step1 kR63Step1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  iterate 12 (refine CastConj.whiskerLeft_congr rfl ?_)
  exact CastConj.inner_lift _ _ K

/-- **Bridge of `rcgStep41`**: κ(w)'s end word ≅ κ(w′)'s end word — the cast `kR62Word1 = kR63Word1` (the slide and `t2` past `Ed`), then
κ(w′)'s second Σ-step `Σ(Ca′, Ed)`. -/
noncomputable def Bridge_rcgStep41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    Cattrace.TwoDualizableData.RcrRES.kR62Word1 d M N P ≅ Cattrace.TwoDualizableData.RcrRES.kR63Word2 d M N P :=
  eqToIso (rcgStep41_aux_hW d M N P) ≪≫ Cattrace.TwoDualizableData.RcrRES.kR63Step2 d M N P

/-- **The hex square of `rcgStep41`**: the step followed by κ(w′) equals κ(w) followed by the Bridge. The step is a cast
(`rcgStep41_aux_isCast`); κ(w)'s Σ-step and κ(w′)'s first Σ-step are conjugate by the casts (`rcgStep41_aux_cc`); κ(w′)'s second Σ-step is the
Bridge's. -/
@[reassoc]
theorem hex_rcgStep41 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcgStep41 d M N P).hom ≫ (Cattrace.TwoDualizableData.RcrRES.kR63C d M N P).hom = (Cattrace.TwoDualizableData.RcrRES.kR62C d M N P).hom ≫ (Bridge_rcgStep41 d M N P).hom := by
  obtain ⟨p, q, e⟩ := rcgStep41_aux_cc d M N P
  obtain ⟨h₀, e₀⟩ := rcgStep41_aux_isCast d M N P
  simp only [kR63C, kR62C, Bridge_rcgStep41, Iso.trans_hom, eqToIso.hom]
  rw [e₀, e]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end

end RcrRES

end TwoDualizableData

end Cattrace
