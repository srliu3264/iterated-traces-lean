import Cattrace.Paper.ThreeBlockOpeningsS7M.RightD
import Cattrace.Paper.ThreeBlockOpeningsS7M.Generic
import Cattrace.Paper.ThreeBlockOpeningsS7.Exchanges3

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.RightE`: `o⁻¹` passes `d` (G1 hand G)

PLAN_MIRROR.md §11 R3 (a), the third E move: the shallow `d = Σ_{U_{R'} ⊗ M, U_{S'⊗S} ⊗ C'_P}.hom` (events `M, C'_P`) and the deep slid
`o⁻¹ = Σ_{U_{R'} ⊗ E'_S, E'_P ⊗ U_R}⁻¹` (events `E'_S, E'_P`) exchange by `CastWord₂.s7_exchange_under'` under the common `R•_I`; the
common split object `X₀ ⊗ ((P ⊗ P') ⊗ R)` is reached by a cast in `d`'s tail (the block `m'` opened by `id_tensorHom_comp`). Frame
equations in the cast normal form (PLAN.md §8.16). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section RightE
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `d`'s tail passes the split object `X₀ ⊗ ((P ⊗ P') ⊗ R)`: its head up to there, the cast, then `o⁻¹`'s source tail (cast normal form). -/
theorem s7m_frame_do_tail :
    (𝟙 (dR.dual ⊗ S) ⊗ₘ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev = ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 (unitObj B ⊗ R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))) := by
  rw [DualPair.tensorHom_id_cast (𝟙 dR.dual ⊗ₘ dS.ev) (unit_tensorObj R)]
  simp only [s7m_braid_unit_snd_assoc, ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `o⁻¹`'s prefix after `R•_I` is `d`'s target word up to the split object (cast normal form). -/
theorem s7m_frame_do :
    (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ≫ (𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ≫ assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (assocInv P dP.dual R)) = ((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc]))) := by
  rw [tensorHom_eq_comp dR.coev (dS.coev ⊗ₘ dP.coev), tensorHom_eq_comp dS.coev dP.coev, tensorHom_eq_comp dR.coev dS.coev,
    tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q), tensorHom_eq_comp (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q),
    DualPair.tensorHom_id_cast dR.coev (unit_tensorObj (unitObj B))]
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **E (d, o⁻¹): o⁻¹ passes d.** -/
theorem s7m_exch_d_o {W₀ W₁ : unitObj B ⟶ unitObj B} {ω : W₀ ⟶ W₁}
    (hw : CastWord₂ ω
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ◁ (assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (assocInv P dP.dual R)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).inv ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))))) :
    CastWord₂ ω
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ unitObj B)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).inv ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ▷ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ R)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))))) := by
  have hw' : CastWord₂ ω
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ▷ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 (unitObj B ⊗ R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))
      (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).inv ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))))) :=
    (hw.congr_left ((((CastWord₁.comp_whiskerLeft' _ _ _))).trans ((((CastWord₁.whiskerRight_congr _ (s7m_frame_do_tail dR dS dP N Q)).trans
      (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _)) |>.whiskerLeft _)).congr_right
      (((((((((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))).trans (CastWord₁.whiskerLeft_congr (s7m_frame_do dR dS dP M N Q) _)).whiskerLeft _)
  exact CastWord₂.s7_exchange_under' _ hw'

/-- The source words of **E (d, o⁻¹)** (cast normal form). -/
theorem s7m_exch_d_o_src :
    runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ unitObj B)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) =
      runitInv (unitObj B) ≫ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ unitObj B)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ≫ (((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R)) ≫ ((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 (unitObj B ⊗ R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))) := by
  rw [DualPair.tensorHom_id_cast (𝟙 dR.dual ⊗ₘ dS.ev) (unit_tensorObj R)]
  simp only [s7m_braid_unit_snd_assoc, ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The target words of **E (d, o⁻¹)** (cast normal form). -/
theorem s7m_exch_d_o_tgt :
    runitInv (unitObj B) ≫ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ (((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P)))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ≫ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ R)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))) =
      runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ≫ (assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ≫ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (assocInv P dP.dual R)) ≫ (((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ R)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))))))) := by
  rw [tensorHom_eq_comp dR.coev (dS.coev ⊗ₘ dP.coev), tensorHom_eq_comp dS.coev dP.coev, tensorHom_eq_comp dR.coev dS.coev,
    tensorHom_eq_comp (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q), tensorHom_eq_comp (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q),
    DualPair.tensorHom_id_cast dR.coev (unit_tensorObj (unitObj B))]
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **E (d, o⁻¹) as an equation** (OQ6, reassoc form). -/
theorem s7m_exch_d_o_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (κ : _ ⟶ Z) :
    (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ (assoc dR.dual S (dS.dual ⊗ (P ⊗ dP.dual ⊗ R)) ◁ ((𝟙 dR.dual ⊗ₘ assocInv S dS.dual (P ⊗ dP.dual ⊗ R)) ◁ (assocInv dR.dual (S ⊗ dS.dual) (P ⊗ dP.dual ⊗ R) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (assocInv P dP.dual R)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).inv ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B)))))))))))) ≫ κ =
      eqToHom (s7m_exch_d_o_src dR dS dP M N Q) ≫ (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ unitObj B)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).inv ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≫ (runitInv (unitObj B) ◁ ((((dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S)))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ R)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ R) by simp only [tensorObj_assoc])))) ▷ ((((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ R)) ≫ (𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ (dP.ev ⊗ₘ 𝟙 R))) ≫ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ braid dR.dual (unitObj B ⊗ R) ≫ assoc (unitObj B) R dR.dual ≫ (𝟙 (unitObj B) ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ≫ eqToHom (s7m_exch_d_o_tgt dR dS dP M N Q) ≫ κ := by
  obtain ⟨p', q', r', e⟩ := s7m_exch_d_o dR dS dP M N Q (CastWord₂.s7_of_cast _ _ h)
  have e' := congrArg (fun z => z ≫ κ) e
  simp only [Category.assoc, eqToHom_refl, Category.id_comp] at e'
  exact e'

end RightE
end ShadowDatum
end Cattrace
