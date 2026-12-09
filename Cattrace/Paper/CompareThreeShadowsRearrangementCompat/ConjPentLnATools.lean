import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenCells
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkWalk
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The conjugation ladder of `rcL_conjPentLnA`: the hand's generic tools

The opening of a bare slot under two strands into the top-pair sink and the top-insert source (`rcLg1c_topOpen`, the rung cast of the words
where the content's pair is the top of the stacking with no rest); the generic square of a slot move at the slot's position from its brick identity
(`rcLg1c_slotSq3`), the flip of `slotPast_sinkSrc` into that orientation (`rcLg1c_flipE`), the lift of the brick identity one strand down
(`rcLg1c_liftH`: `U_x ⊗ −` preserves it), the square of a re-nest/across/re-open triple (`rcLg1c_renestSq`); the whisker towers for a square whose
right side has two or three steps, the glue variants of `xlc_glue` for one or two landed steps against two, three or four replayed steps, and the
assembly of two interleaved steps (`rcLg1c_blockA`). SCOPE_CONJ.md §2–3
(G1 hand CL, 2026-10-31). Every statement but `rcLg1c_topOpen` holds in every bicategory / category.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Open

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The core of `rcLg1c_topOpen` at the pair's lower strand `y`: `U_y ⊗ (F ⊙ S) ≅ ((U_y ⊗ F) ⊙ R_y) ⊙ (R•_y ⊙ (U_y ⊗ S))` (the tensorator and
the unit of `R` at `y`; a cast under the quasistrict fields). -/
def rcLg1c_topOpenCore (y : B) {Z : B} (F : Z ⟶ unitObj B) (S : unitObj B ⟶ Z) :
    𝟙 y ⊗ₘ (F ≫ S) ≅ ((𝟙 y ⊗ₘ F) ≫ runit y) ≫ (runitInv y ≫ (𝟙 y ⊗ₘ S)) :=
  (tensorLeftComp y F S).symm ≪≫
    whiskerLeftIso (𝟙 y ⊗ₘ F) ((λ_ (𝟙 y ⊗ₘ S)).symm ≪≫
      whiskerRightIso (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) y) (𝟙 y ⊗ₘ S) ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm

/-- The opening of a bare slot `F ⊙ S` whose pair `(x, y)` is the top of the stacking, under its two strands, into the top-pair sink `F` and the
top-insert source `S`: `U_x ⊗ (U_y ⊗ (F ⊙ S)) ≅ (U_x ⊗ ((U_y ⊗ F) ⊙ R_y)) ⊙ (U_x ⊗ (R•_y ⊙ (U_y ⊗ S)))` (`rcLg1c_topOpenCore` under `x`; a cast
under the quasistrict fields). -/
def rcLg1c_topOpen (x y : B) (F : x ⊗ y ⟶ unitObj B) (S : unitObj B ⟶ x ⊗ y) :
    𝟙 x ⊗ₘ (𝟙 y ⊗ₘ (F ≫ S)) ≅ sinkTopEv x y F ≫ srcTopEv x y S :=
  tlComp₁₂ x (rcLg1c_topOpenCore y F S)

end Open

section Towers

variable {C : Type u} [Bicategory.{w, v} C]

/-- The flip of a slot-move identity in the forward orientation (`slotPast_sinkSrc`'s) into the orientation of the landed and replayed steps. -/
theorem rcLg1c_flipE {X X' M M' : C} {s : X ⟶ X} {g : X ⟶ X'} {s' : X' ⟶ X'} {c : X ⟶ M} {d : M ⟶ X} {c' : X' ⟶ M'} {d' : M' ⟶ X'} {g₁ : M ⟶ M'}
    {Pf : g ≫ s' ≅ s ≫ g} {O : s ≅ c ≫ d} {O' : s' ≅ c' ≫ d'} {Q₂f : g ≫ c' ≅ c ≫ g₁} {Q₁f : g₁ ≫ d' ≅ d ≫ g}
    (h : Pf ≪≫ whiskerRightIso O g = whiskerLeftIso g O' ≪≫ (α_ g c' d').symm ≪≫ whiskerRightIso Q₂f d' ≪≫ α_ c g₁ d' ≪≫
      whiskerLeftIso c Q₁f ≪≫ (α_ c d g).symm) :
    Pf.symm ≪≫ whiskerLeftIso g O' = whiskerRightIso O g ≪≫ α_ c d g ≪≫ whiskerLeftIso c Q₁f.symm ≪≫ (α_ c g₁ d').symm ≪≫
      whiskerRightIso Q₂f.symm d' ≪≫ α_ g c' d' := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h'
  have h'' : Pf.inv ≫ (g ◁ O'.hom ≫ (α_ g c' d').inv ≫ Q₂f.hom ▷ d' ≫ (α_ c g₁ d').hom ≫ c ◁ Q₁f.hom ≫ (α_ c d g).inv) = O.hom ▷ g :=
    (Iso.inv_comp_eq Pf).mpr h'.symm
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← h'']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The square of a slot move at the slot's position, from its brick identity: the slot's letter `s` and the passing event `g` against the
content's two letters `c ≫ d` passing `g` one by one (`Q₁`, then `Q₂`), across the openings `O`, `O'`, with the rest `R`. -/
theorem rcLg1c_slotSq3 {X X' M M' W : C} {s : X ⟶ X} {g : X ⟶ X'} {s' : X' ⟶ X'} {c : X ⟶ M} {d : M ⟶ X} {c' : X' ⟶ M'} {d' : M' ⟶ X'} {g₁ : M ⟶ M'}
    {P : s ≫ g ≅ g ≫ s'} {O : s ≅ c ≫ d} {O' : s' ≅ c' ≫ d'} {Q₁ : d ≫ g ≅ g₁ ≫ d'} {Q₂ : c ≫ g₁ ≅ g ≫ c'}
    (h : P ≪≫ whiskerLeftIso g O' = whiskerRightIso O g ≪≫ α_ c d g ≪≫ whiskerLeftIso c Q₁ ≪≫ (α_ c g₁ d').symm ≪≫
      whiskerRightIso Q₂ d' ≪≫ α_ g c' d') (R : X' ⟶ W) :
    ((α_ s g R).symm ≪≫ whiskerRightIso P R ≪≫ α_ g s' R) ≪≫ whiskerLeftIso g (whiskerRightIso O' R ≪≫ α_ c' d' R) =
      (whiskerRightIso O (g ≫ R) ≪≫ α_ c d (g ≫ R)) ≪≫
        (whiskerLeftIso c ((α_ d g R).symm ≪≫ whiskerRightIso Q₁ R ≪≫ α_ g₁ d' R) ≪≫
          ((α_ c g₁ (d' ≫ R)).symm ≪≫ whiskerRightIso Q₂ (d' ≫ R) ≪≫ α_ g c' (d' ≫ R))) := by
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at h'
  have hP : P.hom = (O.hom ▷ g ≫ (α_ c d g).hom ≫ c ◁ Q₁.hom ≫ (α_ c g₁ d').inv ≫ Q₂.hom ▷ d' ≫ (α_ g c' d').hom) ≫ g ◁ O'.inv := by
    rw [← h']; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  have hc : ∀ {K : X ⟶ W} (k : g ≫ ((c' ≫ d') ≫ R) ⟶ K), (g ◁ O'.inv) ▷ R ≫ (α_ g s' R).hom ≫ g ◁ (O'.hom ▷ R) ≫ k = (α_ g (c' ≫ d') R).hom ≫ k := by
    intro K k
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, hP, comp_whiskerRight, whiskerLeft_comp]
  rw [hc]
  bicategory

/-- The square of a step whose replay re-nests the content (`ρ.symm`), does the same step, and re-opens it (the rung after). -/
theorem rcLg1c_renestSq {X Y : C} {u v w z : X ⟶ Y} (ρ : u ≅ v) (A : u ≅ w) (ρ' : w ≅ z) : A ≪≫ ρ' = ρ ≪≫ (ρ.symm ≪≫ (A ≪≫ ρ')) := by
  rw [Iso.self_symm_id_assoc]


/-- A square under one more left whisker, its right side two steps. -/
theorem rcLg1c_wl_sq2 {a b c : C} (u : a ⟶ b) {f g f' g₁ g' : b ⟶ c} {X : f ≅ g} {FB : g ≅ g'} {FA : f ≅ f'} {X₁ : f' ≅ g₁} {X₂ : g₁ ≅ g'}
    (h : X ≪≫ FB = FA ≪≫ (X₁ ≪≫ X₂)) :
    whiskerLeftIso u X ≪≫ whiskerLeftIso u FB = whiskerLeftIso u FA ≪≫ (whiskerLeftIso u X₁ ≪≫ whiskerLeftIso u X₂) := by
  rw [← whiskerLeftIso_trans', ← whiskerLeftIso_trans', ← whiskerLeftIso_trans', h]

/-- A square under one more left whisker, its right side three steps. -/
theorem rcLg1c_wl_sq3 {a b c : C} (u : a ⟶ b) {f g f' g₁ g₂ g' : b ⟶ c} {X : f ≅ g} {FB : g ≅ g'} {FA : f ≅ f'} {X₁ : f' ≅ g₁}
    {X₂ : g₁ ≅ g₂} {X₃ : g₂ ≅ g'} (h : X ≪≫ FB = FA ≪≫ (X₁ ≪≫ X₂ ≪≫ X₃)) :
    whiskerLeftIso u X ≪≫ whiskerLeftIso u FB =
      whiskerLeftIso u FA ≪≫ (whiskerLeftIso u X₁ ≪≫ whiskerLeftIso u X₂ ≪≫ whiskerLeftIso u X₃) := by
  rw [← whiskerLeftIso_trans', ← whiskerLeftIso_trans', ← whiskerLeftIso_trans', ← whiskerLeftIso_trans', h]

end Towers

section Lift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `U_x ⊗ −` on a whiskered cell `ψ ▷ b` (the two-letter tensorator form). -/
theorem rcLg1c_tlComp₂₂_wr (x : B) {Y Z V : B} {a a' : Y ⟶ Z} (ψ : a ≅ a') (b : Z ⟶ V) :
    tlComp₂₂ x (whiskerRightIso ψ b) = whiskerRightIso (tlWhisk x ψ) (𝟙 x ⊗ₘ b) := by
  have e := tlComp₂₂_whiskerRight x ψ (Iso.refl (a' ≫ b))
  rwa [Iso.trans_refl, tlComp₂₂_refl, Iso.trans_refl] at e

/-- `U_x ⊗ −` on a whiskered cell `a ◁ φ` (the two-letter tensorator form). -/
theorem rcLg1c_tlComp₂₂_wl (x : B) {Y Z V : B} (a : Y ⟶ Z) {b b' : Z ⟶ V} (φ : b ≅ b') :
    tlComp₂₂ x (whiskerLeftIso a φ) = whiskerLeftIso (𝟙 x ⊗ₘ a) (tlWhisk x φ) := by
  have e := tlComp₂₂_whiskerLeft x (Iso.refl (a ≫ b)) φ
  rwa [Iso.refl_trans, tlComp₂₂_refl, Iso.refl_trans] at e

/-- The brick identity of a slot move lifted one strand down (`tlComp₂₂ x`, `tlComp₁₂ x`): the pseudofunctor `U_x ⊗ −` preserves it. -/
theorem rcLg1c_liftH (x : B) {X X' M M' : B} {s : X ⟶ X} {g : X ⟶ X'} {s' : X' ⟶ X'} {c : X ⟶ M} {d : M ⟶ X} {c' : X' ⟶ M'} {d' : M' ⟶ X'}
    {g₁ : M ⟶ M'} {P : s ≫ g ≅ g ≫ s'} {O : s ≅ c ≫ d} {O' : s' ≅ c' ≫ d'} {Q₁ : d ≫ g ≅ g₁ ≫ d'} {Q₂ : c ≫ g₁ ≅ g ≫ c'}
    (h : P ≪≫ whiskerLeftIso g O' = whiskerRightIso O g ≪≫ α_ c d g ≪≫ whiskerLeftIso c Q₁ ≪≫ (α_ c g₁ d').symm ≪≫
      whiskerRightIso Q₂ d' ≪≫ α_ g c' d') :
    tlComp₂₂ x P ≪≫ whiskerLeftIso (𝟙 x ⊗ₘ g) (tlComp₁₂ x O') =
      whiskerRightIso (tlComp₁₂ x O) (𝟙 x ⊗ₘ g) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 x ⊗ₘ c) (tlComp₂₂ x Q₁) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tlComp₂₂ x Q₂) (𝟙 x ⊗ₘ d') ≪≫ α_ _ _ _ := by
  have e := congrArg (tlComp₂₂ x) h
  rw [tlComp₂₂_whiskerLeft, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, tlComp₂₂_trans, rcLg1c_tlComp₂₂_wr,
    rcLg1c_tlComp₂₂_wl, rcLg1c_tlComp₂₂_wr, tlComp₂₂_symm, tlComp₂₂_assoc, tlComp₂₂_assoc, tlComp₂₂_assoc] at e
  unfold tlComp₁₂
  rw [whiskerLeftIso_trans', ← Iso.trans_assoc, e]
  simp only [tlComp₂₂, Iso.trans_assoc, Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_trans', whiskerRightIso_trans',
    whiskerLeftIso_symm_eq, whiskerRightIso_symm_eq, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc, Iso.trans_refl, Iso.refl_trans]
  simp only [← whiskerLeftIso_trans', Iso.self_symm_id, whiskerLeftIso_refl', Iso.trans_refl]

end Lift

section Glue

variable {D : Type u} [Category D]

/-- The ladder's rung for one landed step against two replayed steps. -/
theorem rcLg1c_glue_1_2 {X Y Y' Z₁ Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z} {Tail : Z ≅ W}
    {ρ₁ : Y ≅ Z} (h : L ≪≫ ρ₁ = ρ₀ ≪≫ (R₁ ≪≫ R₂)) (ih : Rest = ρ₁ ≪≫ Tail) : L ≪≫ Rest = ρ₀ ≪≫ R₁ ≪≫ R₂ ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc, h]; simp only [Iso.trans_assoc]

/-- The ladder's rung for one landed step against three replayed steps. -/
theorem rcLg1c_glue_1_3 {X Y Y' Z₁ Z₂ Z W : D} {L : X ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z₂} {R₃ : Z₂ ≅ Z}
    {Tail : Z ≅ W} {ρ₁ : Y ≅ Z} (h : L ≪≫ ρ₁ = ρ₀ ≪≫ (R₁ ≪≫ R₂ ≪≫ R₃)) (ih : Rest = ρ₁ ≪≫ Tail) :
    L ≪≫ Rest = ρ₀ ≪≫ R₁ ≪≫ R₂ ≪≫ R₃ ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc, h]; simp only [Iso.trans_assoc]

/-- The ladder's rung for two landed steps against four replayed steps. -/
theorem rcLg1c_glue_2_4 {X Y₁ Y Y' Z₁ Z₂ Z₃ Z W : D} {L₁ : X ≅ Y₁} {L₂ : Y₁ ≅ Y} {Rest : Y ≅ W} {ρ₀ : X ≅ Y'} {R₁ : Y' ≅ Z₁} {R₂ : Z₁ ≅ Z₂}
    {R₃ : Z₂ ≅ Z₃} {R₄ : Z₃ ≅ Z} {Tail : Z ≅ W} {ρ₁ : Y ≅ Z} (h : L₁ ≪≫ L₂ ≪≫ ρ₁ = ρ₀ ≪≫ (R₁ ≪≫ R₂ ≪≫ R₃ ≪≫ R₄))
    (ih : Rest = ρ₁ ≪≫ Tail) : L₁ ≪≫ L₂ ≪≫ Rest = ρ₀ ≪≫ R₁ ≪≫ R₂ ≪≫ R₃ ≪≫ R₄ ≪≫ Tail := by
  rw [ih, ← Iso.trans_assoc, ← Iso.trans_assoc, Iso.trans_assoc L₁, h]; simp only [Iso.trans_assoc]


/-- A square in the form that rewrites inside a right-nested chain. -/
theorem rcLg1c_sqa {X₀ X₁ X₂ X₃ T : D} {X : X₀ ≅ X₁} {Y : X₁ ≅ X₃} {X' : X₀ ≅ X₂} {Y' : X₂ ≅ X₃} (h : X ≪≫ Y = X' ≪≫ Y') (t : X₃ ≅ T) :
    X ≪≫ (Y ≪≫ t) = X' ≪≫ (Y' ≪≫ t) := by
  rw [← Iso.trans_assoc, h, Iso.trans_assoc]

/-- Two landed steps whose replays interleave: from the two slot squares and the exchange of the middle cells. -/
theorem rcLg1c_blockA {X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₁ Z₂ Z₃ : D} {L₁ : X₀ ≅ X₁} {L₂ : X₁ ≅ X₂} {ρ₀ : X₀ ≅ Y₀} {ρ₁ : X₁ ≅ Y₁} {ρ₂ : X₂ ≅ Y₂}
    {a : Y₀ ≅ Z₁} {b : Z₁ ≅ Y₁} {a' : Y₁ ≅ Z₂} {b' : Z₂ ≅ Y₂} {a₂ : Z₁ ≅ Z₃} {b₂ : Z₃ ≅ Z₂}
    (h₁ : L₁ ≪≫ ρ₁ = ρ₀ ≪≫ (a ≪≫ b)) (h₂ : L₂ ≪≫ ρ₂ = ρ₁ ≪≫ (a' ≪≫ b')) (hx : b ≪≫ a' = a₂ ≪≫ b₂) :
    L₁ ≪≫ L₂ ≪≫ ρ₂ = ρ₀ ≪≫ (a ≪≫ a₂ ≪≫ b₂ ≪≫ b') := by
  rw [h₂, ← Iso.trans_assoc, h₁]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc b, hx]
  simp only [Iso.trans_assoc]

end Glue

end TwoDualizableData
end Cattrace
