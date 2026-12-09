import Cattrace.Paper.ThreeBlockOpeningsS7M.SplitsR
import Cattrace.Paper.ThreeBlockOpeningsS7M.UnwrapZ
import Cattrace.Paper.ThreeBlockOpeningsS7.ExchangesR
import Cattrace.Paper.PairSwapWordEquationMirrorCasts

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.RightB`: the pulled R3 re-split, R6 · R7 merged and cancelled (G1 hand G)

PLAN_MIRROR.md §6.3 / §11 R3 (d): after the pulls the RIGHT carries `Σ_{𝟙R'⊗M, k₅'}.hom · R6 · R7` with `k₅' = R•_{S'⊗S} ⊙ (U_{S'⊗S} ⊗ C'_P) ⊙ m'`.
`s7m_split_R3q_frame` splits it (C-right) into `d = Σ_{𝟙R'⊗M, U_{S'⊗S} ⊗ C'_P}.hom` and the block letter `Σ_{𝟙R'⊗M, m'}.hom` in the goal frame
(flattened style); `s7m_merge_R6` puts R6's frame factor `a` into its letter, `s7m_merge_R67` merges R6 · R7 (C-right, `s7_splitR_inv` read
backwards) into `Σ_{𝟙R'⊗M, k₇ ⊙ k₆}⁻¹`, and `s7m_cancel_R3_R67_eq` cancels the block letter against it (`CastWord₂.isCast_of_inv`; the frames
and `m' = k₇ ⊙ k₆` by the cast normal form). The equations are in the reassoc form with a continuation (PLAN.md §8.16). -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section RightB
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The pulled R3 re-split in its frame** (flattened): `d` then the block letter. -/
theorem s7m_split_R3q_frame :
    CastWord₂
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (runitInv (dS.dual ⊗ S) ≫ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ≫ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)).hom ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) := by
  refine ((((s7m_split_R3q dR dS dP M N Q).whiskerRight _).whiskerLeft _).whiskerLeft _).congr_left ?_ |>.congr_right ?_
  · exact (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _).whiskerLeft _
  · exact (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _)).whiskerLeft _).whiskerLeft _

/-- **R6 with its frame factor `U ⊗ a` merged into the letter** (`s7m_split_R6c` backwards). -/
theorem s7m_merge_R6 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) :=
  (((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans ((s7m_split_R6c dR dS dP M).symm.whiskerRight _)).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- R7's right frame: `(U ⊗ a) ⊙ (U ⊗ (U ⊗ bc°)) ⊙ shu = (U ⊗ (a ⊙ (U ⊗ bc°))) ⊙ shu`. -/
theorem s7m_frame_R7tail :
    (𝟙 (dR.dual ⊗ S) ⊗ₘ ((assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)))) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev = (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev := by
  rw [id_tensorHom_comp]; simp only [Category.assoc]

/-- **R6 · R7 merged** (C-right backwards): `Σ_{𝟙R'⊗M, k₇ ⊙ k₆}⁻¹` in the common frame. -/
theorem s7m_merge_R67 :
    CastWord₂
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q)).inv ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) := by
  refine (((((s7_splitR_inv (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) (assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).congr_left ?_ |>.congr_right ?_
  · exact (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _
  · exact ((((CastWord₁.whiskerRight_comp' _ _ _).trans (CastWord₁.whiskerRight_congr _ (s7m_frame_R7tail dR dS dP))).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- The frames of the block letter and of the merged R6 · R7 agree (cast normal form). -/
theorem s7m_frame_R67 :
    runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) = runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) := by
  rw [tensorHom_eq_comp dR.coev (dS.coev ⊗ₘ dP.coev), tensorHom_eq_comp dS.coev dP.coev, tensorHom_eq_comp dR.coev dS.coev,
    DualPair.tensorHom_id_cast dR.coev (unit_tensorObj (unitObj B))]
  simp only [ShadowSide.pair, 
    s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_comp, 
    runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- The block `m'` is `k₇ ⊙ k₆` (the box pair split by `tensorHom_eq_comp`, cast normal form). -/
theorem s7m_frame_mp :
    ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R) = ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R) := by
  rw [tensorHom_eq_comp (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q)]
  simp only [ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The block letter starts where the merged R6 · R7 ends (cast normal form). -/
theorem s7m_cancel_R3_R67_src :
    runitInv (unitObj B) ≫ ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ≫ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) ≫ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) =
      runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ≫ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 ((dS.dual ⊗ S) ⊗ (dP.dual ⊗ P))) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R)))) ≫ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))) := by
  rw [tensorHom_eq_comp dR.coev (dS.coev ⊗ₘ dP.coev), tensorHom_eq_comp dS.coev dP.coev, tensorHom_eq_comp dR.coev dS.coev,
    tensorHom_eq_comp (𝟙 dS.dual ⊗ₘ N) (𝟙 dP.dual ⊗ₘ Q), DualPair.tensorHom_id_cast dR.coev (unit_tensorObj (unitObj B))]
  simp only [ShadowSide.pair, ShadowDatum.blockCloseMirror,
    tensorHom_assoc, s7_id_tensorObj_tensorHom, tensorHom_id, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **Cancellation of the block letter against R6 · R7**: `Σ_{𝟙R'⊗M, m'}.hom ≫ cast ≫ Σ_{𝟙R'⊗M, k₇ ⊙ k₆}⁻¹ ≫ κ = cast ≫ κ`. -/
theorem s7m_cancel_R3_R67_eq (h : _ = _) {Z : unitObj B ⟶ unitObj B} (κ : _ ⟶ Z) :
    (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) ≫ κ = eqToHom (s7m_cancel_R3_R67_src dR dS dP M N Q) ≫ κ := by
  have h1 : CastWord₁ (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))) :=
    CastWord₁.s7_flat₄ _ _ _ _ _
  have h3 : CastWord₁ (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))) ((runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))) :=
    ((CastWord₁.s7_flat₃ _ _ _ _).trans (CastWord₁.whiskerLeft_congr (s7m_frame_R67 dR dS dP) _)).trans
      (((s7_interchanger_congr_snd_inv _ (s7m_frame_mp dS dP N Q)).whiskerRight _).whiskerLeft _)
  have hc : IsCast ((runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ◁ ((𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))).hom ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) ≫ eqToHom h ≫ (runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ ((dR.coev ⊗ₘ dS.coev ⊗ₘ dP.coev) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ M) (((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 dP.dual ⊗ₘ Q) ≫ assoc dS.dual P (dP.dual ⊗ R) ≫ (𝟙 dS.dual ⊗ₘ dP.blockCloseMirror R))).inv ▷ (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))))) :=
    CastWord₂.isCast_of_inv (e := whiskerLeftIso (runitInv (unitObj B) ≫ (dR.coev ⊗ₘ dS.coev) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (runitInv (dS.dual ⊗ S))) ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev))) (whiskerRightIso (interchanger (𝟙 dR.dual ⊗ₘ M) ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ assoc dS.dual P (dP.dual ⊗ P) ≫ (𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ ((𝟙 dS.dual ⊗ₘ 𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 R)) ≫ (𝟙 dS.dual ⊗ₘ lunit R)))) (assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev)))
      (by simpa only [whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv] using
        ((CastWord₂.s7_of_cast _ _ h).congr_left h1).congr_right h3)
  obtain ⟨p, e⟩ := hc
  have e' := congrArg (fun z => z ≫ κ) e
  simp only [Category.assoc] at e'
  exact e'

end RightB
end ShadowDatum
end Cattrace
