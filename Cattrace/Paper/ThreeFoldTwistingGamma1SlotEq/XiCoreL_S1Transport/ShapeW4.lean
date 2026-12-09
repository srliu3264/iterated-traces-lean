import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW2
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW3
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_iface
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt

/-! # `XiCoreL_S1Transport.ShapeW4`: the W shape, piece A — the middle typed on the strands; 𝕋 and 𝔼 natural in the idle rest

HELPER MODULE (G1 worker, 2026-10-27; prefix `xcLS1_tw_`). (1) The middle of the brick (`compNat` of `N₁ … N₄`, ShapeW1's
`xcLS1_tw_mid`) with every piece under a strand-typed name (`xcLS1_tw_hcS`/`hcY`/`hmS`/`hmY` for `Obj.homComp`/`Obj.homMapIso` on the two
stackings, `xcLS1_tw_BK₄` the bookkeeping block, `xcLS1_tw_𝕋₂₅`/`𝔼₂₅` the four block squares): `xcLS1_tw_mid_t`, and the B7 interface's
`ξ₆` in these names (`xcLS1_tw_B7_ξ₆_eq`). (2) The three remaining square naturalities (`xcLS1_tw_E₁_conj`, `E₆_conj`, `E₇_conj`) and the
totals `xcLS1_tw_𝕋_conj`, `xcLS1_tw_𝔼_conj` (the seven-square pastings at `e` are the conjugates of those at `e'` by the cells at the two
ends), the sink form under two strands at a conjugated unit constraint (`xcLS1_tw_sinkD2_cocycle`), the nested unit constraints split
(`xcLS1_tw_ι₃_split`, `xcLS1_tw_ι₁_split`). No `sorry`; standard axioms. -/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Mid
variable (Z₁ Z₂ T : B)

/-- The letters of the block template `xcLS1_tw_m` filled with `X` (`((xcLS1_tw_m Z₁ Z₂ T).fill X).eval`, by `rfl`). -/
abbrev xcLS1_tw_mL (X : B) : Z₁ ⊗ (Z₂ ⊗ (X ⊗ T)) ⟶ X ⊗ ((Z₁ ⊗ Z₂) ⊗ T) :=
  ((assocInv Z₁ Z₂ (X ⊗ T) ≫ assocInv (Z₁ ⊗ Z₂) X T) ≫ (braid (Z₁ ⊗ Z₂) X ⊗ₘ 𝟙 T)) ≫ assoc X (Z₁ ⊗ Z₂) T

/-- `Obj.homComp` on the source stacking, typed on the strands. -/
def xcLS1_tw_hcS {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ ((f ≫ g) ⊗ₘ 𝟙 T)) ≅ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (f ⊗ₘ 𝟙 T))) ≫ (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (g ⊗ₘ 𝟙 T))) :=
  Obj.homComp f g (xcLS1_tw_ms Z₁ Z₂ T)

/-- `Obj.homComp` on the target stacking, typed on the strands. -/
def xcLS1_tw_hcY {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    (f ≫ g) ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T ≅ (f ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) ≫ (g ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) :=
  Obj.homComp f g (xcLS1_tw_mt Z₁ Z₂ T)

/-- `Obj.homMapIso` on the source stacking, typed on the strands. -/
def xcLS1_tw_hmS {X X' : B} {f f' : X ⟶ X'} (φ : f ≅ f') :
    𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (f ⊗ₘ 𝟙 T)) ≅ 𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (f' ⊗ₘ 𝟙 T)) :=
  Obj.homMapIso φ (xcLS1_tw_ms Z₁ Z₂ T)

/-- `Obj.homMapIso` on the target stacking, typed on the strands. -/
def xcLS1_tw_hmY {X X' : B} {f f' : X ⟶ X'} (φ : f ≅ f') :
    f ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T ≅ f' ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T :=
  Obj.homMapIso φ (xcLS1_tw_mt Z₁ Z₂ T)

theorem xcLS1_tw_hcS_eq {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    xcLS1_tw_hcS Z₁ Z₂ T f g =
      tlIso Z₁ (tlIso Z₂ (tensorRightComp f g T).symm) ≪≫ (xcLS1_tw_tlc₂ Z₁ Z₂ (f ⊗ₘ 𝟙 T) (g ⊗ₘ 𝟙 T)).symm := by
  unfold xcLS1_tw_hcS; exact xcLS1_tw_homComp_ms Z₁ Z₂ T f g

theorem xcLS1_tw_hmS_eq {X X' : B} {f f' : X ⟶ X'} (φ : f ≅ f') :
    xcLS1_tw_hmS Z₁ Z₂ T φ = tlIso Z₁ (tlIso Z₂ (trIso φ T)) :=
  Iso.ext rfl

variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (W : B)

/-- The bookkeeping block: the transport of the block template along the pair-grouping associator, typed on the strands. -/
def xcLS1_tw_BK₄ :
    (𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ (assocInv y₁ y₂ W ⊗ₘ 𝟙 T))) ≫ xcLS1_tw_mL Z₁ Z₂ T ((y₁ ⊗ y₂) ⊗ W) ≅
      xcLS1_tw_mL Z₁ Z₂ T (y₁ ⊗ (y₂ ⊗ W)) ≫ (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) :=
  Word.transport (assocInv y₁ y₂ W) (xcLS1_tw_m Z₁ Z₂ T)

/-- 𝕋's four block squares `T₂ … T₅` at the idle rest `U_T`. -/
abbrev xcLS1_tw_𝕋₂₅ :=
  compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) (𝟙 T)))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) (𝟙 T))) (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T))

/-- 𝔼's four block squares `E₂ … E₅` at the idle rest `U_T` (at `ℓ = (U_I ⊗ U_W) ⊙ L_W`). -/
abbrev xcLS1_tw_𝔼₂₅ :=
  compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (xcLS1_tw_ℓ W ⊗ₘ 𝟙 T)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W) (𝟙 T)))
    (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (xcLS1_tw_ℓ W)) (𝟙 T))) (assocNat (xcLS1_tw_ℓ W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T))

/-- **The middle, typed on the strands**: `xcLS1_tw_mid` with every piece under a strand-typed name. -/
theorem xcLS1_tw_mid_t :
    compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (sinkAtF F W ⊗ₘ 𝟙 T))
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W) (𝟙 T)))
      (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (sinkAtF F W)) (𝟙 T))) (assocNat (sinkAtF F W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (𝟙 T)) =
      whiskerRightIso (xcLS1_tw_hcS Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W)) _ ≪≫
        squarePaste (xcLS1_tw_BK₄ Z₁ Z₂ T W)
          (whiskerRightIso (xcLS1_tw_hcS Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W)) _ ≪≫
            squarePaste (xcLS1_tw_𝕋₂₅ Z₁ Z₂ T F W)
              (whiskerRightIso (xcLS1_tw_hmS Z₁ Z₂ T (xcLS1_tw_ℓIso W)).symm _ ≪≫ xcLS1_tw_𝔼₂₅ Z₁ Z₂ T W ≪≫
                whiskerLeftIso _ (xcLS1_tw_hmY Z₁ Z₂ T (xcLS1_tw_ℓIso W))) ≪≫
            whiskerLeftIso _ (xcLS1_tw_hcY Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W)).symm) ≪≫
        whiskerLeftIso _ (xcLS1_tw_hcY Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W)).symm := by
  rw [xcLS1_tw_mid_eq_transport, xcLS1_tw_mid, xcLS1_tw_transport_lunit]
  rfl

/-- The B7 interface's `ξ₆` in the strand-typed names (by definition). -/
theorem xcLS1_tw_B7_ξ₆_eq :
    xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T =
      xcLS1_tw_hcY Z₁ Z₂ T (assocInv y₁ y₂ W) ((F ⊗ₘ 𝟙 W) ≫ lunit W) ≪≫
        whiskerLeftIso _ (xcLS1_tw_hcY Z₁ Z₂ T (F ⊗ₘ 𝟙 W) (lunit W) ≪≫
          whiskerLeftIso _ (xcLS1_tw_hmY Z₁ Z₂ T (xcLS1_tw_ℓIso W)).symm) :=
  rfl

end Mid

section Squares2
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W : B) {T : B} {e e' : T ⟶ T} (κ : e ≅ e')

/-- 𝔼's first square: natural in the idle rest. -/
theorem xcLS1_tw_E₁_conj :
    whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
          (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) e) _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) e).symm)) =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) (xcLS1_tw_ins (𝟙 W) κ)) (lunit (W ⊗ T))))) _ ≪≫
        whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
          (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) e') _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) e').symm)) ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (xcLS1_tw_ins (xcLS1_tw_ℓ W) κ))).symm := by
  rw [xcLS1_tw_assocInvNat_conj (𝟙 (unitObj B)) (𝟙 W) κ, xcLS1_tw_eraseTensR_conj (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) κ,
    xcLS1_tw_E₁shape_conj, xcLS1_tw_whiskerNatLeft_conj, xcLS1_tw_whiskerNatLeft_conj]

/-- 𝔼's sixth square: natural in the idle rest. -/
theorem xcLS1_tw_E₆_conj :
    (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e) ≪≫
              whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)) _ ≪≫ α_ _ _ _) =
      whiskerRightIso (xcLS1_tw_ins (xcLS1_tw_ℓ W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)) _ ≪≫
        (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e') ≪≫
              whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e')) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)))
          (lunit (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)))).symm := by
  rw [xcLS1_tw_eraseTensR_conj (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ),
    xcLS1_tw_assocNat_conj (𝟙 (unitObj B)) (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ)]
  exact xcLS1_tw_E₆shape_conj _ _ _ _ _ _ _ _ _

/-- 𝔼's seventh square: natural in the idle rest. -/
theorem xcLS1_tw_E₇_conj :
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e))) _ ≪≫
              α_ _ _ _) =
      whiskerRightIso (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) κ))) (lunit (W ⊗ ((Z₁ ⊗ Z₂) ⊗ T)))) _ ≪≫
        (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e'))) _ ≪≫
              α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) κ))))
          (lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))))).symm := by
  rw [xcLS1_tw_assocNat_conj (𝟙 Z₁) (𝟙 Z₂) κ, xcLS1_tw_whiskerNatLeft_conj, xcLS1_tw_whiskerNatLeft_conj,
    xcLS1_tw_E₇shape_conj]

/-- **𝕋 is natural in the idle rest**: the seven-square pasting at `e` is the conjugate of the pasting at `e'`. -/
theorem xcLS1_tw_𝕋_conj :
    compNat (compNat (compNat (compNat
        (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) e)))
        (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ e)))
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) e))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) e))
        (compNat (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
          (compNat (assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e))
            (whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e))))) =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (xcLS1_tw_ins F (xcLS1_tw_ins (𝟙 W) κ)))) _ ≪≫
        compNat (compNat (compNat (compNat
        (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂) (assocInvNat F (𝟙 W) e')))
        (assocInvNat (𝟙 Z₁) (𝟙 Z₂) ((F ⊗ₘ 𝟙 W) ⊗ₘ e')))
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W) e'))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) (F ⊗ₘ 𝟙 W)) e'))
        (compNat (assocNat (F ⊗ₘ 𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e')
          (compNat (assocNat F (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e'))
            (whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e'))))) ≪≫
        whiskerLeftIso _ (xcLS1_tw_ins F (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) κ)))).symm := by
  rw [xcLS1_tw_T₁_conj F Z₁ Z₂ W κ, xcLS1_tw_T₂_conj F Z₁ Z₂ W κ, xcLS1_tw_T₃_conj F Z₁ Z₂ W κ, xcLS1_tw_T₄_conj F Z₁ Z₂ W κ,
    xcLS1_tw_T₅_conj F Z₁ Z₂ W κ, xcLS1_tw_T₆_conj F Z₁ Z₂ W κ, xcLS1_tw_T₇_conj F Z₁ Z₂ W κ]
  simp only [xcLS1_tw_compNat_conj]

/-- **𝔼 is natural in the idle rest.** -/
theorem xcLS1_tw_𝔼_conj :
    compNat (compNat (compNat (compNat
        (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
          (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) e) _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) e).symm)))
        (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ e)))
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) e))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W)) e))
        (compNat (assocNat ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e)
          (compNat
            (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e) ≪≫
              whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e)) _ ≪≫ α_ _ _ _)
            (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e))) _ ≪≫
              α_ _ _ _))) =
      whiskerRightIso (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) (xcLS1_tw_ins (𝟙 W) κ)) (lunit (W ⊗ T))))) _ ≪≫
        compNat (compNat (compNat (compNat
        (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Z₂)
          (ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL W T) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (assocInvNat (𝟙 (unitObj B)) (𝟙 W) e') _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ (Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) e').symm)))
        (assocInvNat (𝟙 Z₁) (𝟙 Z₂) (((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) ⊗ₘ e')))
        (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) e'))
        (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W)) e'))
        (compNat (assocNat ((𝟙 (unitObj B) ⊗ₘ 𝟙 W) ≫ lunit W) (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) e')
          (compNat
            (ρ_ _ ≪≫ Word.eraseTensR (𝟙 (unitObj B) ⊗ₘ 𝟙 W) (lunit W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e') ≪≫
              whiskerLeftIso _ (leftTwoUnitor W ((Z₁ ⊗ Z₂) ⊗ T)) ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (assocNat (𝟙 (unitObj B)) (𝟙 W) ((𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ e')) _ ≪≫ α_ _ _ _)
            (α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerNatLeft (𝟙 (unitObj B)) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) e'))) _ ≪≫
              α_ _ _ _))) ≪≫
        whiskerLeftIso _ (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) (xcLS1_tw_ins (𝟙 W) (xcLS1_tw_ins (𝟙 Z₁) (xcLS1_tw_ins (𝟙 Z₂) κ))))
          (lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T))))).symm := by
  rw [xcLS1_tw_E₁_conj Z₁ Z₂ W κ, xcLS1_tw_E₂_conj Z₁ Z₂ W κ, xcLS1_tw_E₃_conj Z₁ Z₂ W κ, xcLS1_tw_E₄_conj Z₁ Z₂ W κ,
    xcLS1_tw_E₅_conj Z₁ Z₂ W κ, xcLS1_tw_E₆_conj Z₁ Z₂ W κ, xcLS1_tw_E₇_conj Z₁ Z₂ W κ]
  simp only [xcLS1_tw_compNat_conj]

end Squares2

section Sink2
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The sink form under two strands at a conjugated unit constraint. -/
theorem xcLS1_tw_sinkD2_cocycle (P₁ P₂ : B) {R : B} {e e' : R ⟶ R} (κ : e ≅ e') (ι' : e' ≅ 𝟙 R) :
    xcLS1_tSinkD2 P₁ P₂ F e (κ ≪≫ ι') =
      whiskerRightIso (tlIso P₁ (tlIso P₂ (xcLS1_tw_ins F κ))) _ ≪≫
        whiskerLeftIso _ (tlIso P₁ (tlIso P₂ (whiskerRightIso (xcLS1_tw_ins (𝟙 (unitObj B)) κ) (lunit R)))) ≪≫
        xcLS1_tSinkD2 P₁ P₂ F e' ι' := by
  simp only [xcLS1_tSinkD2, xcLS1_tSinkD1, xcLS1_tw_sinkBr_cocycle, tlIso_eq_tlWhisk, tlWhisk_trans, tlWhisk_whiskerRightIso,
    tlWhisk_whiskerLeftIso, Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id_assoc]

/-- The three-fold nested unit constraint splits off the inner conversion. -/
theorem xcLS1_tw_ι₃_split (Z₁ Z₂ W : B) {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T) :
    xcLS1_tιCons W (xcLS1_tιCons Z₁ (xcLS1_tιCons Z₂ ι)) =
      tlIso W (tlIso Z₁ (tlIso Z₂ ι)) ≪≫ xcLS1_tιCons W (xcLS1_tιCons Z₁ (xcLS1_tιCons Z₂ (Iso.refl (𝟙 T)))) := by
  conv_lhs => rw [← Iso.trans_refl ι]
  rw [xcLS1_tw_ιCons_split Z₂, xcLS1_tw_ιCons_split Z₁, xcLS1_tw_ιCons_split W]

theorem xcLS1_tw_ι₁_split (W : B) {T : B} {e : T ⟶ T} (ι : e ≅ 𝟙 T) :
    xcLS1_tιCons W ι = tlIso W ι ≪≫ xcLS1_tιCons W (Iso.refl (𝟙 T)) := by
  conv_lhs => rw [← Iso.trans_refl ι]
  rw [xcLS1_tw_ιCons_split W]

end Sink2

end
end TwoDualizableData
end Cattrace
