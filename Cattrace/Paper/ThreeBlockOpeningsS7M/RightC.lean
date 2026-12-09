import Cattrace.Paper.ThreeBlockOpeningsS7M.RightB

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.RightC`: the (F) slide of R8 back through the mirrored cyclic shift (G1 hand G)

PLAN_MIRROR.md §6.4: R8 = `o⁻¹ = Σ_{E'_S, bc°_P R ⊗ U_{R'}}⁻¹` acts AFTER `P^{mir}_{W,S} = a ⊙ b_{R',S⊗(S'⊗W)} ⊙ a ⊙ (U ⊗ a) ⊙ a•` (`W = P ⊗ (P' ⊗ R)`),
on the block `(S ⊗ S') ⊗ W` that the braid's mover `R'` passes. `s7m_slide_R8` slides it back: the three associators after the braid are the
cast `(a• ⊗ U_{R'}) ⊙ a` (`s7m_frame_shift3`), under which the letter is `(D-i)` the right-slot cell `Σ_{E'_S, bc°}⁻¹ ⊗ U_{R'}` (`s7_di_inv`,
`s7_tr_whiskerLeft`); (F) `s7_slide_braid_snd` moves it through the braid into the left slot `U_{R'} ⊗ −`; the descent `s7_tl_whiskerLeft` and
(D-ii) `s7_dii_inv` give the outer letter `Σ_{U_{R'} ⊗ E'_S, bc°_P R}⁻¹` before the braid, whose right frame is
`a_{R',I,R} ⊙ b_{R',I⊗R} ⊙ a_{I,R,R'} ⊙ (U_I ⊗ E'_R) ⊙ R_I`. `s7m_split_R8n_frame` then erases the casts of `bc°` (`…S7M.SplitsR.s7m_split_R8n`),
leaving `o⁻¹ = Σ_{U_{R'} ⊗ E'_S, E'_P ⊗ U_R}⁻¹` in the flattened style. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section RightC
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The three associators of the mirrored shift after its braid are the cast `(a•_{S,S',W} ⊗ U_{R'}) ⊙ a_{S⊗S',W,R'}`. -/
theorem s7m_frame_shift3 :
    assoc S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) dR.dual ≫ (𝟙 S ⊗ₘ assoc dS.dual (P ⊗ dP.dual ⊗ R) dR.dual) ≫ assocInv S dS.dual ((P ⊗ dP.dual ⊗ R) ⊗ dR.dual) = (assocInv S dS.dual (P ⊗ dP.dual ⊗ R) ⊗ₘ 𝟙 dR.dual) ≫ assoc (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) dR.dual := by
  simp only [
    assoc_eqToHom, assocInv_eqToHom, 
    id_tensorHom_eqToHom, eqToHom_tensorHom_id, eqToHom_trans]

/-- **R8 slid back through the shift.** -/
theorem s7m_slide_R8 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (cyclicShiftMirror (P ⊗ dP.dual ⊗ R) dR.dual S dS.dual ◁ ((interchanger dS.ev (dP.blockCloseMirror R ⊗ₘ 𝟙 dR.dual)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ◁ (assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.blockCloseMirror R)).inv ▷ (assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))) := by
  -- the shift unfolded into its five factors
  refine (((CastWord₁.comp_whiskerLeft (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R))) _ _).trans ((CastWord₁.s7_unflat₄ (braid dR.dual (S ⊗ (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)))) (assoc S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) dR.dual) ((𝟙 S ⊗ₘ assoc dS.dual (P ⊗ dP.dual ⊗ R) dR.dual)) (assocInv S dS.dual ((P ⊗ dP.dual ⊗ R) ⊗ dR.dual)) _).whiskerLeft _)).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  -- the three associators after the braid as one cast, split as `(a• ⊗ U) ⊙ a`
  refine ((((CastWord₁.s7_flat₃ _ _ _ _).trans (CastWord₁.whiskerLeft_congr (s7m_frame_shift3 dR dS dP) _)).trans
    (CastWord₁.comp_whiskerLeft _ _ _)).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  -- (D-i) under `a`: the letter is the right-slot cell `Σ_{E'_S, bc°}⁻¹ ⊗ U_{R'}` (its own `a•_{I,R,R'}` re-conjugated into the tail)
  refine (((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans
    ((s7_reconj_right (assocInv (unitObj B) R dR.dual) (assoc (unitObj B) R dR.dual) (assocInv_comp_assoc (unitObj B) R dR.dual) _).whiskerRight _)).trans
    (CastWord₁.whiskerRight_comp' _ _ _)).trans ((s7_di_inv dS.ev (dP.blockCloseMirror R) dR.dual).symm.whiskerRight _)).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  -- the cast `a• ⊗ U_{R'}` into the slot cell
  refine ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans ((s7_tr_whiskerLeft (assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ((interchanger dS.ev (dP.blockCloseMirror R)).inv) dR.dual).symm.whiskerRight _))).whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  -- (F): through the braid into the left slot
  refine ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans ((s7_slide_braid_snd (assocInv S dS.dual (P ⊗ dP.dual ⊗ R) ◁ (interchanger dS.ev (dP.blockCloseMirror R)).inv)).symm.whiskerRight _)).trans
    (CastWord₁.whiskerRight_comp' _ _ _)).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  -- the descent through `a•` and (D-ii)
  refine ((((s7_tl_whiskerLeft dR.dual (assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ((interchanger dS.ev (dP.blockCloseMirror R)).inv)).trans ((s7_dii_inv dR.dual dS.ev (dP.blockCloseMirror R)).whiskerLeft _)).whiskerRight _).whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  -- flattening
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans (((CastWord₁.whiskerRight_comp' _ _ _).trans
    (CastWord₁.whiskerLeft_whiskerRight _ _ _)).whiskerLeft _)).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  exact (((CastWord₁.whiskerRight_congr _ (by simp only [])).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _

/-- **R8's casts erased** in the slid frame (flattened): the bare `o⁻¹`. -/
theorem s7m_split_R8n_frame :
    CastWord₁
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ◁ (assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.blockCloseMirror R)).inv ▷ (assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ◁ (assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (assocInv P dP.dual R)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).inv ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))))))) :=
  ((((s7m_split_R8n dR dS dP).whiskerRight _).trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans
    ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _))).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _

end RightC
end ShadowDatum
end Cattrace
