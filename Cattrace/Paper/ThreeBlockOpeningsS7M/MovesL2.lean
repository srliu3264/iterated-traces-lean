import Cattrace.Paper.ThreeBlockOpeningsS7M.MovesL
import Cattrace.Paper.ThreeBlockOpeningsS7.ExchangesR

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.MovesL2`: the LEFT moves of the (O°) S7° sorting, part 2 (G1 hand G)

PLAN_MIRROR.md §6.2 / §11 R0 (5): after `L1 · L3` cancels (`…S7M.MovesL`), the LEFT word is `f L4 L5 L6 L7` with `f = L2` in `L3`'s target frame
(`s7m_exch_L2_L3`'s output `L2′`); `W = h j b a d f l` puts `f` after `L4 = h`, `L5 = j` and the whole `L6 = b a d`. Three exchanges
(`CastWord₂.s7_exchange_under`, PLAN.md §8.10's flattened style via `CastWord₁.s7_flat₄/₆`): `f` passes `L4`, `L5`, `L6` in turn; at each the
common 1-cell is the word up to the `P`-coevaluation `C'_P` (the frame equations `s7m_frame_fL4`, `s7m_frame_L4L5`, `s7m_frame_L5L6` of
`…S7M.Frames`) and the common tail is `f`'s target tail (`s7m_frame_L3tail`). First every letter's shifted right frame
`P^{mir} ⊙ (E'_P ⊗ E'_R) ⊙ R_I` is unshifted (`s7m_unshift_L4…L7`, by `s7m_core_shift`). The equations are in OQ6 form (PLAN.md §10) with a continuation `k` (`reassoc`), the inner cast a hypothesis and the outer
casts the `_src`/`_tgt` word equations (cast normal form, PLAN.md §8.16), so that one `simp only` applies them in the assembly. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section Left2
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `L4` (phase-A letter `Σ_{𝟙R'⊗M, C'_S}.hom`) with its right frame unshifted. -/
theorem s7m_unshift_L4 :
    CastWord₁
      (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))
      (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))) :=
  (((((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `L5` (phase-A letter `Σ_{𝟙R'⊗E'_S, N}.hom`) with its right frame unshifted. -/
theorem s7m_unshift_L5 :
    CastWord₁
      (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (assocInv dR.dual (S ⊗ dS.dual) S ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))))))
      (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (assocInv dR.dual (S ⊗ dS.dual) S ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))))))) :=
  ((((((((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `L6` (phase-A letter `Σ_{h₆, C'_P}.hom`, whole) with its right frame unshifted. -/
theorem s7m_unshift_L6 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))
      (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) :=
  (((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `L7` (phase-A letter `Σ_{𝟙R'⊗bc°_S P, 𝟙P'⊗Q}.hom`) with its right frame unshifted. -/
theorem s7m_unshift_L7 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) (𝟙 dP.dual ⊗ₘ Q)).hom ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))
      (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P) (𝟙 dP.dual ⊗ₘ Q)).hom ▷ (assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))) :=
  (((((CastWord₁.whiskerRight_congr _ (by rw [s7m_core_shift])).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **E (f, L4).** `f` (in `L3`'s target frame) then the unshifted `L4` is `L4′` (on `f`'s source tail) then `f` after `L4`'s target word. -/
theorem s7m_exch_f_L4 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))
      (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))))) :
    CastWord₂ ω
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact (CastWord₁.whiskerLeft_congr (by rw [s7m_frame_fL4 dR dS dP M N]; simp only [Category.assoc]) _).whiskerLeft _
  · exact ((CastWord₁.s7_flat₄ _ _ _ _ _).trans ((((CastWord₁.whiskerRight_congr _ (by rw [s7m_frame_L3tail]; simp only [Category.assoc])).trans
      (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _))).whiskerLeft _

/-- The source words of **E (f, L4)**: `f` and `L4′` start at the same 1-cell (cast normal form). -/
theorem s7m_exch_f_L4_src :
    runitInv (unitObj B) ≫ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ dS.coev)) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  simp only [ShadowDatum.T, ShadowSide.triangleOneCell, MonoidalBicategory.triangleOneCellDual, ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The target words of **E (f, L4)**: `f` after `L4` and the unshifted `L4` end at the same 1-cell (cast normal form). -/
theorem s7m_exch_f_L4_tgt :
    runitInv (unitObj B) ≫ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ ((𝟙 (dR.dual ⊗ (P ⊗ dP.dual)) ⊗ₘ Q) ≫ ((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev := by
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **E (f, L4) as an equation** (OQ6, `reassoc` form for `simp only`): `h` the cast between `f` and the unshifted `L4`; the outer casts are
`s7m_exch_f_L4_src`/`_tgt`. -/
theorem s7m_exch_f_L4_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (k : _ ⟶ Z) :
    (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (((𝟙 dR.dual ⊗ₘ (M ≫ dS.T ≫ N)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (dR.coev ◁ ((𝟙 dR.dual ⊗ₘ runitInv R) ◁ (assocInv dR.dual R (unitObj B) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ k =
      eqToHom (s7m_exch_f_L4_src dR dS dP M N Q) ≫ (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) dS.coev).hom ▷ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom (s7m_exch_f_L4_tgt dR dS dP M N Q) ≫ k := by
  obtain ⟨p', q', r', e⟩ := s7m_exch_f_L4 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  have e' := congrArg (fun z => z ≫ k) e
  simp only [Category.assoc, eqToHom_refl, Category.id_comp] at e'
  exact e'

/-- **E (f, L5).** `f` (after `L4`) then the unshifted `L5` is `L5′` (on `f`'s source tail) then `f` after `L5`'s target word. -/
theorem s7m_exch_f_L5 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))
      (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (assocInv dR.dual (S ⊗ dS.dual) S ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))))))) :
    CastWord₂ ω
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact (CastWord₁.whiskerLeft_congr (by simp only [Category.assoc, s7m_frame_L4L5 dR dS dP M N]) _).whiskerLeft _
  · exact ((((CastWord₁.s7_flat₆ _ _ _ _ _ _ _).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
      ((((CastWord₁.whiskerRight_congr _ (by rw [s7m_frame_L3tail]; simp only [Category.assoc])).trans
      (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _))).whiskerLeft _

/-- The source words of **E (f, L5)**: `f` and `L5′` start at the same 1-cell (cast normal form). -/
theorem s7m_exch_f_L5_src :
    runitInv (unitObj B) ≫ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 S) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ N)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  rw [tensorHom_eq_comp dR.coev dS.coev]
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The target words of **E (f, L5)**: `f` after `L5` and the unshifted `L5` end at the same 1-cell (cast normal form). -/
theorem s7m_exch_f_L5_tgt :
    runitInv (unitObj B) ≫ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ ((𝟙 (dR.dual ⊗ (P ⊗ dP.dual)) ⊗ₘ Q) ≫ ((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S ≫ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev := by
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **E (f, L5) as an equation** (OQ6, `reassoc` form for `simp only`): `h` the cast between `f` and the unshifted `L5`; the outer casts are
`s7m_exch_f_L5_src`/`_tgt`. -/
theorem s7m_exch_f_L5_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (k : _ ⟶ Z) :
    (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ dR.coev ≫ (𝟙 dR.dual ⊗ₘ runitInv R) ≫ assocInv dR.dual R (unitObj B)) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S))) ≫ (assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ (𝟙 dR.dual ⊗ₘ dS.ev ⊗ₘ 𝟙 S) ≫ (𝟙 dR.dual ⊗ₘ lunit S) ≫ (𝟙 dR.dual ⊗ₘ N) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ (runit (unitObj B) ◁ (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ (assoc dR.dual S (dS.dual ⊗ S) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ◁ (assocInv dR.dual (S ⊗ dS.dual) S ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))))))) ≫ k =
      eqToHom (s7m_exch_f_L5_src dR dS dP M N Q) ≫ (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) N).hom ▷ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom (s7m_exch_f_L5_tgt dR dS dP M N Q) ≫ k := by
  obtain ⟨p', q', r', e⟩ := s7m_exch_f_L5 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  have e' := congrArg (fun z => z ≫ k) e
  simp only [Category.assoc, eqToHom_refl, Category.id_comp] at e'
  exact e'

/-- **E (f, L6).** `f` (after `L5`) then the unshifted whole `L6` is `L6′` (on `f`'s source tail) then `f` after `L6`'s target word. -/
theorem s7m_exch_f_L6 {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))
      (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) :
    CastWord₂ ω
      (runitInv (unitObj B) ◁ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ◁ (interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) := by
  refine CastWord₂.s7_exchange_under _ ((hw.congr_left ?_).congr_right ?_)
  · exact (CastWord₁.whiskerLeft_congr (by simp only [Category.assoc, s7m_frame_L5L6 dR dS dP M N]) _).whiskerLeft _
  · exact ((CastWord₁.comp_whiskerLeft' _ _ _).trans (((CastWord₁.whiskerRight_congr _ (by rw [s7m_frame_L3tail]; simp only [Category.assoc])).whiskerLeft _).trans
      (CastWord₁.whiskerLeft_whiskerRight' _ _ _))).whiskerLeft _

/-- The source words of **E (f, L6)**: `f` and `L6′` start at the same 1-cell (cast normal form). -/
theorem s7m_exch_f_L6_src :
    runitInv (unitObj B) ≫ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) := by
  rw [tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)]
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The target words of **E (f, L6)**: `f` after `L6` and the unshifted `L6` end at the same 1-cell (cast normal form). -/
theorem s7m_exch_f_L6_tgt :
    runitInv (unitObj B) ≫ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ≫ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ ((𝟙 (dR.dual ⊗ (P ⊗ dP.dual)) ⊗ₘ Q) ≫ ((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 R)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))) =
      runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ≫ ((𝟙 ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev := by
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_id, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **E (f, L6) as an equation** (OQ6, `reassoc` form for `simp only`): `h` the cast between `f` and the unshifted `L6`; the outer casts are
`s7m_exch_f_L6_src`/`_tgt`. -/
theorem s7m_exch_f_L6_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (k : _ ⟶ Z) :
    (runitInv (unitObj B) ◁ (((runit (unitObj B) ≫ runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ assoc dR.dual S (dS.dual ⊗ S) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S) ≫ assocInv dR.dual (S ⊗ dS.dual) S) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ N) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 P)) ≫ (assoc dR.dual (unitObj B) P ≫ (𝟙 dR.dual ⊗ₘ lunit P) ≫ runitInv (dR.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ P) ⊗ₘ dP.coev)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ ((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B)) ◁ ((interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dR.dual P (dP.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dP.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) ≫ k =
      eqToHom (s7m_exch_f_L6_src dR dS dP M N Q) ≫ (runitInv (unitObj B) ◁ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ◁ (interchanger (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) dP.coev).hom) ▷ (assoc dR.dual P (dP.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ≫ assocInv dR.dual (P ⊗ dP.dual) P ≫ (((𝟙 dR.dual ⊗ₘ dP.ev) ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ Q)) ≫ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) ≫ (runitInv (unitObj B) ◁ ((((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 ((dR.dual ⊗ R) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror P)) ⊗ₘ 𝟙 (dP.dual ⊗ P)))) ◁ (assoc dR.dual P (dP.dual ⊗ P) ◁ ((𝟙 dR.dual ⊗ₘ assocInv P dP.dual P) ◁ (assocInv dR.dual (P ⊗ dP.dual) P ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) ≫ eqToHom (s7m_exch_f_L6_tgt dR dS dP M N Q) ≫ k := by
  obtain ⟨p', q', r', e⟩ := s7m_exch_f_L6 dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  have e' := congrArg (fun z => z ≫ k) e
  simp only [Category.assoc, eqToHom_refl, Category.id_comp] at e'
  exact e'

end Left2
end ShadowDatum
end Cattrace
