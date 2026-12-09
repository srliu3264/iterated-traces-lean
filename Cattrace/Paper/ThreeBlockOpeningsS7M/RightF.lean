import Cattrace.Paper.ThreeBlockOpeningsS7M.RightE
import Cattrace.Paper.ThreeBlockOpeningsS7.Generic1

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7M.RightF`: the hexagon `(o, l, f′) → (f′, l, o)` as a GM1 pull (G1 hand G)

PLAN_MIRROR.md §6.5 / §11 R0 (3): the three letters `o = Σ_{f₀, E'_P ⊗ U_P}.hom`, `l = Σ_{f₀, Q}.hom` (`f₀ = U_{R'} ⊗ E'_S`) and
`f′ = Σ_{U_{R'⊗S} ⊗ (U_{S'} ⊗ E'_P), Q}.hom` share their events pairwise; the hexagon is the GM1 square once `o · l` is the one letter
`Σ_{f₀, (E'_P ⊗ U_P) ⊙ L_P ⊙ Q}.hom` ((C-right) backwards, `s7m_merge_ol_frame`) and `f′` the slot cell `U_{X₀} ⊗ (Σ_{E'_P, Q}.hom ▷ L_R)` on
its second argument (`s7m_fslot`: the first argument re-bracketed to `U_{X₀} ⊗ E'_P` by `s7_interchanger_congr_fst_hom` and the cast split
`s7m_split_fcast`, then (D-ii) backwards `s7_dii_hom`, the tail `L_R` into the slot by `s7_tl_whiskerRight`). The pull is G2's
`s7_nstep_second_hom_framed₂` (applied in the assembly on the flattened frames `s7m_flat_ol`, `s7m_flat_f`); its output `Σ_{f₀, k'}.hom` is
split back into `l′ · o′` (`s7m_split_kp_frame`) and the pulled `f′` un-flattened (`s7m_unflat_f`). All 1-cell equations in the cast normal form. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace ShadowDatum
open MonoidalBicategory BraidedMonoidalBicategory
section RightF
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `l`'s prefix (after `a′` passed it) is `o`'s prefix followed by `o`'s two factors (cast normal form). -/
theorem s7m_frame_l1 :
    ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ lunit P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ P) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ P by simp only [tensorObj_assoc]))) = (((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (lunit P)) := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **`l` in `o`'s frame.** -/
theorem s7m_respell_l1 :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ lunit P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ P) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ P by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (lunit P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))) :=
  ((((CastWord₁.whiskerLeft_congr (s7m_frame_l1 dR dS dP N) _).trans (CastWord₁.s7_unflat₃ _ _ _ _)).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **`o · l` merged** (C-right backwards). -/
theorem s7m_merge_ol_frame :
    CastWord₂
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) ((dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q)).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 P)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ lunit P ≫ Q) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (dP.ev ⊗ₘ 𝟙 P)) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (lunit P)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) Q).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))))) := by
  refine (((((s7m_split_ol dR dS dP Q).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.congr_left ?_ |>.congr_right ?_
  · exact (((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _
  · exact ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _)).whiskerLeft _).whiskerLeft _).whiskerLeft _
    |>.whiskerLeft _

/-- The merged second argument re-spelled to the slot cell's source `(E'_P ⊗ U_P) ⊙ (U_I ⊗ Q) ⊙ L_R` (cast normal form). -/
theorem s7m_frame_k :
    (dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q = ((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R := by
  simp only [ShadowSide.pair, 
    id_tensorHom, 
    lunit_eqToHom, 
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **The merged letter re-spelled.** -/
theorem s7m_respell_ol :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) ((dP.ev ⊗ₘ 𝟙 P) ≫ lunit P ≫ Q)).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) :=
  ((((s7_interchanger_congr_snd_hom _ (s7m_frame_k dP Q)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _

/-- `f′`'s first argument as `U_{X₀} ⊗ E'_P` between two casts (cast normal form). -/
theorem s7m_frame_fcast :
    (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.ev) = eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ (P ⊗ dP.dual)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ (P ⊗ dP.dual) by simp only [tensorObj_assoc]) ≫ (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ dP.ev) ≫ eqToHom (show (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ unitObj B = (dR.dual ⊗ S) ⊗ (dS.dual ⊗ unitObj B) by simp only [tensorObj_assoc]) := by
  simp only [ShadowSide.pair, 
    s7_id_tensorObj_tensorHom, id_tensorHom_comp, 
    id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- `f′`'s prefix with the first cast is `o`'s prefix followed by `a•_{X₀,P⊗P',P}` (cast normal form). -/
theorem s7m_frame_fpre :
    (𝟙 (dR.dual ⊗ S) ⊗ₘ runitInv (dS.dual ⊗ S)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual (P ⊗ dP.dual) P) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ P ⊗ dP.dual) P ≫ (eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ (P ⊗ dP.dual)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ (P ⊗ dP.dual) by simp only [tensorObj_assoc]) ⊗ₘ 𝟙 P) = (((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ≫ assocInv (dR.dual ⊗ (S ⊗ dS.dual)) (P ⊗ dP.dual) P := by
  simp only [ShadowSide.pair, 
    tensorHom_assoc, s7_id_tensorObj_tensorHom, id_tensorHom_comp, comp_tensorHom_id,
    assoc_eqToHom, assocInv_eqToHom, runitInv_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- `f′`'s tail with the second cast, behind `a•_{X₀,I,R}`, is `(U_{X₀} ⊗ L_R) ⊙ (f₀ ⊗ U_R) ⊙ T_l` (cast normal form). -/
theorem s7m_frame_ftail :
    assocInv (dR.dual ⊗ (S ⊗ dS.dual)) (unitObj B) R ≫ (eqToHom (show (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ unitObj B = (dR.dual ⊗ S) ⊗ (dS.dual ⊗ unitObj B) by simp only [tensorObj_assoc]) ⊗ₘ 𝟙 R) ≫ assoc (dR.dual ⊗ S) (dS.dual ⊗ unitObj B) R ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual (unitObj B) R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ lunit R) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev = (𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ lunit R) ≫ (((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 R) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev) := by
  simp only [ShadowDatum.blockCloseMirror,
    tensorHom_assoc, id_tensorHom_comp, 
    assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans_assoc]

/-- **`f′` as the slot cell** `U_{X₀} ⊗ (Σ_{E'_P, Q}.hom ▷ L_R)` after `o`'s prefix. -/
theorem s7m_fslot :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ runitInv (dS.dual ⊗ S)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 (dS.dual ⊗ S) ⊗ₘ dP.coev) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ◁ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual (P ⊗ dP.dual) P) ◁ (assocInv (dR.dual ⊗ S) (dS.dual ⊗ P ⊗ dP.dual) P ◁ ((interchanger (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ dP.ev) Q).hom ▷ (assoc (dR.dual ⊗ S) (dS.dual ⊗ unitObj B) R ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual (unitObj B) R) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ lunit R) ≫ assoc dR.dual S (dS.dual ⊗ R) ≫ (𝟙 dR.dual ⊗ₘ dS.blockCloseMirror R) ≫ braid dR.dual R ≫ dR.ev))))))))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ (S ⊗ dS.dual))) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 R) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))) := by
  refine ((((s7_interchanger_congr_fst_hom (s7m_frame_fcast dR dS dP) Q).trans (s7m_split_fcast dR dS dP Q)).whiskerRight _).whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  refine (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  refine (((((((((((((((((CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))).trans (CastWord₁.whiskerLeft_congr (s7m_frame_fpre dR dS dP N) _)).trans (CastWord₁.comp_whiskerLeft _ _ _)
    |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _).trans ?_
  refine ((((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).trans
    ((s7_reconj_right (assoc (dR.dual ⊗ (S ⊗ dS.dual)) (unitObj B) R) (assocInv (dR.dual ⊗ (S ⊗ dS.dual)) (unitObj B) R) (assoc_comp_assocInv (dR.dual ⊗ (S ⊗ dS.dual)) (unitObj B) R) _).whiskerRight _)).trans
    (CastWord₁.whiskerRight_comp' _ _ _)).trans ((s7_dii_hom (dR.dual ⊗ (S ⊗ dS.dual)) dP.ev Q).symm.whiskerRight _)).trans
    (((CastWord₁.whiskerRight_congr _ (s7m_frame_ftail dR dS)).trans (CastWord₁.whiskerRight_comp _ _ _)).trans
    ((s7_tl_whiskerRight (dR.dual ⊗ (S ⊗ dS.dual)) (interchanger dP.ev Q).hom (lunit R)).symm.whiskerRight _))).whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _ |>.whiskerLeft _)

/-- The merged letter with its frame flattened to two whiskers (for `s7_nstep_second_hom_framed₂`). -/
theorem s7m_flat_ol :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (((dP.ev ⊗ₘ 𝟙 P) ≫ (𝟙 (unitObj B) ⊗ₘ Q)) ≫ lunit R)).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  (CastWord₁.s7_flat₃ _ _ _ _).whiskerLeft _

/-- The slot cell with its frame flattened to two whiskers. -/
theorem s7m_flat_f :
    CastWord₁
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ (S ⊗ dS.dual))) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 R) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ (S ⊗ dS.dual))) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 R) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))) :=
  (CastWord₁.s7_flat₃ _ _ _ _).whiskerLeft _

/-- The pulled `f′` (in the `U_{R'⊗I}` slot after `f₀ ⊗ U`) un-flattened. -/
theorem s7m_unflat_f :
    CastWord₁
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ (((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ unitObj B)) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev)))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ (((𝟙 dR.dual ⊗ₘ dS.ev) ⊗ₘ 𝟙 ((P ⊗ dP.dual) ⊗ P)) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (dR.dual ⊗ unitObj B)) ×ₘ ((interchanger dP.ev Q).hom ▷ lunit R)) ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) :=
  (CastWord₁.s7_unflat₃ _ _ _ _).whiskerLeft _

/-- **The hexagon's output split back**: `Σ_{f₀, k'}.hom` (flattened frame) is `l′ · o′` (nested frame, flattened style). -/
theorem s7m_split_kp_frame :
    CastWord₂
      (runitInv (unitObj B) ◁ (((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (((𝟙 (P ⊗ dP.dual) ⊗ₘ Q) ≫ (dP.ev ⊗ₘ 𝟙 R)) ≫ lunit R)).hom ▷ (assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (𝟙 (P ⊗ dP.dual) ⊗ₘ Q)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((dP.ev ⊗ₘ 𝟙 R) ≫ (lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))
      (runitInv (unitObj B) ◁ ((dR.coev ⊗ₘ dS.coev) ◁ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ◁ ((((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ runitInv S) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assocInv dS.dual S (unitObj B)) ≫ assocInv (dR.dual ⊗ S) (dS.dual ⊗ S) (unitObj B)) ≫ (((𝟙 ((dR.dual ⊗ S) ⊗ (dS.dual ⊗ S)) ⊗ₘ dP.coev) ≫ ((𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ N) ⊗ₘ 𝟙 (dP.dual ⊗ P))) ≫ (assoc (dR.dual ⊗ S) (dS.dual ⊗ P) (dP.dual ⊗ P) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ P)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ 𝟙 dS.dual ⊗ₘ assocInv P dP.dual P) ≫ eqToHom (show (dR.dual ⊗ S) ⊗ (dS.dual ⊗ ((P ⊗ dP.dual) ⊗ P)) = (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ ((P ⊗ dP.dual) ⊗ P) by simp only [tensorObj_assoc])))) ◁ ((𝟙 (dR.dual ⊗ (S ⊗ dS.dual)) ⊗ₘ (𝟙 (P ⊗ dP.dual) ⊗ₘ Q)) ◁ ((interchanger (𝟙 dR.dual ⊗ₘ dS.ev) (dP.ev ⊗ₘ 𝟙 R)).hom ▷ ((𝟙 (dR.dual ⊗ unitObj B) ⊗ₘ ((lunit R))) ≫ assoc dR.dual (unitObj B) R ≫ (𝟙 dR.dual ⊗ₘ lunit R) ≫ braid dR.dual R ≫ dR.ev))))))) := by
  refine ((((s7m_split_kp dR dS dP Q).whiskerRight _).whiskerLeft _).whiskerLeft _).congr_left ?_ |>.congr_right ?_
  · exact (((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _).trans (CastWord₁.s7_unflat₃ _ _ _ _)).whiskerLeft _
  · exact ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _).trans
      (CastWord₁.s7_unflat₃ _ _ _ _)).whiskerLeft _

end RightF
end ShadowDatum
end Cattrace
