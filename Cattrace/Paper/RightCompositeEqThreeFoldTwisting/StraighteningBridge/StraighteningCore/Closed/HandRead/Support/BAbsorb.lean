import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.BraidingUnitUTensor
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkSlideCore
import Cattrace.Bicategory.Monoidal.SlotUnitForms.ZsOpen
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit

/-!
# The sink and the unit slot across the block crossing (`lem_right_hand_sink_absorb_cross`)

The generic core of the right hand program's rows B1', B2' (rung `hsR_B2` of `lem_right_composite_closed_core`): a sink `F` on the
pair `(y₁, y₂)` below the bundle `Z ⊗ T` fires after the block crossing `b_{y₁⊗y₂, Z⊗T}` in the hand's word; the hand reads this as
`b_{(F, U_{Z⊗T})}⁻¹` (the pseudonaturality of the braiding at `F`) followed by the braiding–unit law `u_{Z⊗T} : b_{I,Z⊗T} ⊙ R ≅ L`
(`braidUnitUIso`); the engine splits the block crossing by the hexagon `R̂(Y, Z, T)` (`hexRVar₁`) and slides the sink back over `T`
(`slideOverTop`, under `Z`) and then over `Z` (`slideOverT`), each slide using the single-strand `b_{(F,U)}` and `u`. The dictionary's
sink pieces (`tensorIdLeft`, `(a•)_{(U,U,F)}`, Stay's `ρ_{Z,T}` solved along `a`, the tensorator) relate the hand's sink form
`(U_{Z⊗T} ⊗ F) ⊙ R_{Z⊗T}` to the engine's top form `U_Z ⊗ ((U_T ⊗ F) ⊙ R_T)`. The mirror of the left's `hsGen_sinksAbsorbCross`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

variable (y₁ y₂ Z T : B) (F : y₁ ⊗ y₂ ⟶ unitObj B)

/-- The hand's window before rows B1', B2': `a•`, the block crossing, the sink on the lower pair (top form after the crossing), `R`. -/
abbrev hsRGenAbsorbW0 : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ T :=
  assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ (𝟙 (Z ⊗ T) ⊗ₘ F) ≫ runit (Z ⊗ T)
/-- The window after: the sink fires first, `L`. -/
abbrev hsRGenAbsorbW1 : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ T :=
  assocInv y₁ y₂ (Z ⊗ T) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T)) ≫ lunit (Z ⊗ T)
/-- The window with the unit of `a_{Z,T,Y}` inserted after the crossing (the dictionary's intermediate form). -/
abbrev hsRGenAbsorbWMid : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ T :=
  ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T)) ≫ assoc Z T (y₁ ⊗ y₂)) ≫
    (assocInv Z T (y₁ ⊗ y₂) ≫ (𝟙 (Z ⊗ T) ⊗ₘ F) ≫ runit (Z ⊗ T))
/-- The engine's form of the window before: the crossing event, the sink in the engine's top form under `Z`. -/
abbrev hsRGenAbsorbWE : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ T :=
  ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T)) ≫ assoc Z T (y₁ ⊗ y₂)) ≫ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T))
/-- The engine's first crossing factor after the hexagon split: the pair crosses `Z` under `T`, the bundle regrouped. -/
abbrev hsRGenAbsorbC1 : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) :=
  (((assocInv y₁ y₂ (Z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) Z T)) ≫ ((braid (y₁ ⊗ y₂) Z) ⊗ₘ 𝟙 T)) ≫
    ((assoc Z (y₁ ⊗ y₂) T) ≫ (𝟙 Z ⊗ₘ (assoc y₁ y₂ T)))

/-- The hand's rows B1', B2' on the window: `b_{(F, U_{Z⊗T})}⁻¹`, then `u_{Z⊗T}`. -/
def hsRGenAbsorbHand : hsRGenAbsorbW0 y₁ y₂ Z T F ≅ hsRGenAbsorbW1 y₁ y₂ Z T F :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerRightIso (braidNat F (𝟙 (Z ⊗ T))).symm (runit (Z ⊗ T))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ (F ⊗ₘ 𝟙 (Z ⊗ T))) (braidUnitUIso (Z ⊗ T)) ≪⊗≫ Iso.refl _

/-- The dictionary's first window piece: the unit of `a_{Z,T,Y}` after the crossing. -/
def hsRGenAbsorbConv1 : hsRGenAbsorbW0 y₁ y₂ Z T F ≅ hsRGenAbsorbWMid y₁ y₂ Z T F :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T))
      ((λ_ _).symm ≪≫ whiskerRightIso (assocUnit Z T (y₁ ⊗ y₂)) ((𝟙 (Z ⊗ T) ⊗ₘ F) ≫ runit (Z ⊗ T))) ≪⊗≫ Iso.refl _

/-- The dictionary's sink pieces: `tensorIdLeft`, `(a•)_{(U,U,F)}`, Stay's `ρ_{Z,T}` solved along `a` (`rightTwoUnitorAssocInv`), the
tensorator. -/
def hsRGenAbsorbConv2 : hsRGenAbsorbWMid y₁ y₂ Z T F ≅ hsRGenAbsorbWE y₁ y₂ Z T F :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂))
      (whiskerRightIso (whiskerLeftIso (assocInv Z T (y₁ ⊗ y₂)) (tensorIdLeft Z T F).symm ≪≫
        (assocInvNat (𝟙 Z) (𝟙 T) F).symm) (runit (Z ⊗ T))) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ (𝟙 T ⊗ₘ F)))
      (rightTwoUnitorAssocInv Z T) ≪⊗≫
    whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂))
      (tensorLeftComp Z (𝟙 T ⊗ₘ F) (runit T)) ≪⊗≫ Iso.refl _

/-- The dictionary's window conversion, the two pieces together. -/
def hsRGenAbsorbConv : hsRGenAbsorbW0 y₁ y₂ Z T F ≅ hsRGenAbsorbWE y₁ y₂ Z T F :=
  hsRGenAbsorbConv1 y₁ y₂ Z T F ≪≫ hsRGenAbsorbConv2 y₁ y₂ Z T F

/-- The engine's three steps on the window: the hexagon split of the block crossing (`R̂`, with the counit of `a_{Z,T,Y}` and the
unit of `a_{y₁,y₂,T}` as the engine's bookkeeping), the sink slid back over `T` under `Z` (`slideOverTop`), then back over `Z`
(`slideOverT`). -/
def hsRGenAbsorbEng : hsRGenAbsorbWE y₁ y₂ Z T F ≅ hsRGenAbsorbW1 y₁ y₂ Z T F :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (whiskerRightIso (hexRVar₁ (y₁ ⊗ y₂) Z T) (assoc Z T (y₁ ⊗ y₂))))
      (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫
        assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ braid (y₁ ⊗ y₂) T)) (assocCounit Z T (y₁ ⊗ y₂)))
      (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫
        assoc Z (y₁ ⊗ y₂) T)
        (tlComp₁₂ Z ((λ_ (braid (y₁ ⊗ y₂) T)).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) (braid (y₁ ⊗ y₂) T) ≪≫ α_ _ _ _)))
      (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)) ≪⊗≫
    whiskerLeftIso (hsRGenAbsorbC1 y₁ y₂ Z T) (tlComp₁₂ Z (slideOverTop F T)).symm ≪⊗≫
    (slideOverT F Z T).symm

set_option maxHeartbeats 2000000 in
/-- **The sink and the unit slot across the block crossing** (`lem_right_hand_sink_absorb_cross`; rows B1', B2' of the right hand
program against the engine's hexagon split and two slides): `b_{(F,U_{Z⊗T})}⁻¹ ; u_{Z⊗T}` equals the dictionary's sink pieces
followed by the engine's three steps.

Proof (the mirror of the left's (B)(6)). Write `Y = y₁ ⊗ y₂`. (1) `u_{Z⊗T} = braidUnitUSplit Z T` (`braidUnitU_tensor`): the hexagon
`R̂(I,Z,T)`, `ρ_{Z,T}` solved along `a` (`rightTwoUnitorAssocInv`), `U_Z ⊗ u_T`, `μ_{Z,T}⁻¹`, `u_Z ⊗ U_T`, `λ_{Z,T}` solved along `a`.
(2) The modification axiom of `R̂` at `(F, U_Z, U_T)` (`hexRVar₁_isModif`, with the unit constraint `𝟙 Z ⊗ 𝟙 T ≅ 𝟙 (Z ⊗ T)` by
`braidNat_natural`): `b_{(F,U_{Z⊗T})} ; R̂(Y,Z,T) = R̂(I,Z,T) ; (a•)_{(F,U,U)} ; (b_{(F,U_Z)} ⊗ U_T) ; a_{(U_Z,F,U_T)} ; (U_Z ⊗ b_{(F,U_T)}) ;
(a•)_{(U_Z,U_T,F)}`. Substituting (1) and (2) into the hand side, `R̂(I,Z,T)⁻¹ ; R̂(I,Z,T)` cancels and the hand side becomes
`R̂(Y,Z,T)` followed by the single-strand naturalities `b_{(F,U_Z)} ⊗ U_T`, `U_Z ⊗ b_{(F,U_T)}`, the associator naturalities at
`(F,U,U)`, `(U,F,U)`, `(U,U,F)`, `ρ_{Z,T}`, `U_Z ⊗ u_T`, `μ_{Z,T}⁻¹`, `u_Z ⊗ U_T`, `λ_{Z,T}`. (3) The engine side unfolds
(`slideOverTop`, `sinkSlideUp`, `slideOverT`, `sinkSlideUpT`) to `R̂(Y,Z,T)`, the engine's unit/counit bookkeeping of `a`, then under
`Z`: `u_T⁻¹`-form `b_{(F,U_T)}` with the tensorator (`sinkSlideUp F T`), then `tensorIdRight`, `(a•)_{(F,U_Z,U_T)}` solved along the
counit of `a_{I,Z,T}`, `λ_{Z,T}`, `(b_{(F,U_Z)} ; u_Z) ⊗ U_T` (`trComp₂₃ (sinkSlideUp F Z) T`), `μ_{Z,T}`, `a_{(U_Z,F,U_T)}`, the
tensorator. (4) The two sides have the same atoms; they agree after the interchange of the cells on disjoint strands
(`whisker_exchange`), the compatibility of the tensorator with the unit constraints (`tensorIdLeft`/`tensorIdRight` against
`tensorLeftComp`/`tensorRightComp` and `mapId`, the pseudofunctor axioms of `⊗`), and the coherence of the structural cells
(`bicategory`). Every ingredient is a landed cell or axiom; no coherence beyond `braidUnitU_tensor` is used. -/
theorem hsRGen_sinkAbsorbCross :
    hsRGenAbsorbHand y₁ y₂ Z T F = hsRGenAbsorbConv y₁ y₂ Z T F ≪≫ hsRGenAbsorbEng y₁ y₂ Z T F := by
  ext
  -- the hand is the inverse slide of `F` over the bundle under `a•`
  have hH : (hsRGenAbsorbHand y₁ y₂ Z T F).hom = (whiskerLeftIso (assocInv y₁ y₂ (Z ⊗ T)) (sinkSlideUp F (Z ⊗ T))).inv := by
    simp only [hsRGenAbsorbHand, sinkSlideUp, whiskerLeftIso_inv, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
    bicategory
  rw [hH, sinkSlideCore]
  -- the core's right side to atoms; the mate of `a_{(U,U,F)}` by the unit and the counit (`assocNat_hom_eq`)
  simp only [unslideIsoA, unslideIsoB, tlComp₁₂, tlIso_eq_tlWhisk, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  rw [assocNat_hom_eq (𝟙 Z) (𝟙 T) F]
  -- the dictionary and the engine to atoms
  conv_rhs => simp only [hsRGenAbsorbConv, hsRGenAbsorbConv1, hsRGenAbsorbConv2, hsRGenAbsorbEng, hsRGenAbsorbC1,
    rightTwoUnitorAssocInv, varTgtFirst, tlComp₁₂, tlIso_eq_tlWhisk, bicategoricalIsoComp, bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.comp_id, Category.id_comp, Category.assoc, whiskerLeft_comp, comp_whiskerRight, id_whiskerRight, whiskerLeft_id]
  -- two exchanges: the unit `η_{Z,T,Y}` before the unit constraint and `ρ_{Z,T}`; `ρ_{Z,T}` after `a•_{(U,U,F)}⁻¹`
  trans 𝟙 _ ⊗≫ (((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T)) ≫ 𝟙 _) ◁ (𝟙 _ ⊗≫ (((tensorIdLeft Z T F).inv) ▷ runit (Z ⊗ T)) ⊗≫ (((𝟙 Z ⊗ₘ 𝟙 T) ⊗ₘ F) ◁ ((rightTwoUnitor Z T).hom)) ⊗≫ 𝟙 _ : ((𝟙 (Z ⊗ T) ⊗ₘ F) ≫ runit (Z ⊗ T)) ⟶ (((𝟙 Z ⊗ₘ 𝟙 T) ⊗ₘ F) ≫ assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ runit T))) ≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T)) ◁ ((assocUnit Z T (y₁ ⊗ y₂)).hom)) ▷ (((𝟙 Z ⊗ₘ 𝟙 T) ⊗ₘ F) ≫ assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ runit T))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂)) ◁ (((assocInvNat (𝟙 Z) (𝟙 T) F).inv) ▷ (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ (𝟙 T ⊗ₘ F))) ◁ (((assocCounit Z T (unitObj B)).hom) ▷ (𝟙 Z ⊗ₘ runit T))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂)) ◁ ((tensorLeftComp Z (𝟙 T ⊗ₘ F) (runit T)).hom)) ⊗≫ (assocInv y₁ y₂ (Z ⊗ T) ◁ (((hexRVar₁ (y₁ ⊗ y₂) Z T).hom) ▷ (assoc Z T (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T))))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ braid (y₁ ⊗ y₂) T)) ◁ (((assocCounit Z T (y₁ ⊗ y₂)).hom) ▷ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T) ◁ (((tlWhisk Z ((λ_ (braid (y₁ ⊗ y₂) T)).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) (braid (y₁ ⊗ y₂) T) ≪≫ α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) (braid (y₁ ⊗ y₂) T))).hom) ▷ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T) ◁ (((tensorLeftComp Z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ braid (y₁ ⊗ y₂) T)).inv) ▷ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ assoc y₁ y₂ T)) ◁ ((tensorLeftComp Z (assocInv y₁ y₂ T ≫ braid (y₁ ⊗ y₂) T) ((𝟙 T ⊗ₘ F) ≫ runit T)).hom)) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ assoc y₁ y₂ T)) ◁ ((tlWhisk Z (slideOverTop F T)).inv)) ⊗≫ ((slideOverT F Z T).inv) ⊗≫ 𝟙 _
  · bicategory
  conv_lhs => rw [whisker_exchange]
  trans 𝟙 _ ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T)) ◁ (((assocUnit Z T (y₁ ⊗ y₂)).hom) ▷ ((𝟙 (Z ⊗ T) ⊗ₘ F) ≫ runit (Z ⊗ T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂) ≫ assocInv Z T (y₁ ⊗ y₂)) ◁ (((tensorIdLeft Z T F).inv) ▷ runit (Z ⊗ T))) ⊗≫ (((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂)) ≫ (assocInv Z T (y₁ ⊗ y₂) ≫ ((𝟙 Z ⊗ₘ 𝟙 T) ⊗ₘ F))) ◁ ((rightTwoUnitor Z T).hom) ≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂)) ◁ ((assocInvNat (𝟙 Z) (𝟙 T) F).inv)) ▷ (assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ runit T))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ (𝟙 T ⊗ₘ F))) ◁ (((assocCounit Z T (unitObj B)).hom) ▷ (𝟙 Z ⊗ₘ runit T))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ braid (y₁ ⊗ y₂) (Z ⊗ T) ≫ assoc Z T (y₁ ⊗ y₂)) ◁ ((tensorLeftComp Z (𝟙 T ⊗ₘ F) (runit T)).hom)) ⊗≫ (assocInv y₁ y₂ (Z ⊗ T) ◁ (((hexRVar₁ (y₁ ⊗ y₂) Z T).hom) ▷ (assoc Z T (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T))))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ braid (y₁ ⊗ y₂) T)) ◁ (((assocCounit Z T (y₁ ⊗ y₂)).hom) ▷ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T) ◁ (((tlWhisk Z ((λ_ (braid (y₁ ⊗ y₂) T)).symm ≪≫ whiskerRightIso (assocUnit y₁ y₂ T) (braid (y₁ ⊗ y₂) T) ≪≫ α_ (assoc y₁ y₂ T) (assocInv y₁ y₂ T) (braid (y₁ ⊗ y₂) T))).hom) ▷ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T) ◁ (((tensorLeftComp Z (assoc y₁ y₂ T) (assocInv y₁ y₂ T ≫ braid (y₁ ⊗ y₂) T)).inv) ▷ (𝟙 Z ⊗ₘ ((𝟙 T ⊗ₘ F) ≫ runit T)))) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ assoc y₁ y₂ T)) ◁ ((tensorLeftComp Z (assocInv y₁ y₂ T ≫ braid (y₁ ⊗ y₂) T) ((𝟙 T ⊗ₘ F) ≫ runit T)).hom)) ⊗≫ ((assocInv y₁ y₂ (Z ⊗ T) ≫ assocInv (y₁ ⊗ y₂) Z T ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ assoc Z (y₁ ⊗ y₂) T ≫ (𝟙 Z ⊗ₘ assoc y₁ y₂ T)) ◁ ((tlWhisk Z (slideOverTop F T)).inv)) ⊗≫ ((slideOverT F Z T).inv) ⊗≫ 𝟙 _
  · bicategory
  conv_lhs => rw [whisker_exchange]
  bicategory

end

end TwoDualizableData

end Cattrace
