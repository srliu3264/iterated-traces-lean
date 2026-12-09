import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Shapes_stmt
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Defs
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Mate
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Tens
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Pent
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeW_B7_Frame

/-! # `XiCoreL_S1Transport.ShapeW_B7_iface`: the last end of the W brick against the template's letters 6 and 7 (interface)

INTERFACE (G1 worker, W taker, 2026-10-27 10:10Z; one `sorry`, `xcLS1_tw_B7_sq`; prefix `xcLS1_tw_B7_`). Piece A of the W shape
(`Shapes_stmt.xcLS1_t_W_sq`) uses this lemma for G4's last end cell `sinkAcrossB7g F Z₁ Z₂ W T` (BrickSlideNat l.85). The taker replaces
only the `sorry`. The statement is at the idle `e := U_T` (the convention of the assembly: the idle-`e` conversion of 𝕋/𝔼 is done separately,
so every square below is the one of `Shapes_stmt.xcLS1_tW𝕋`/`xcLS1_tW𝔼` at `e := 𝟙 T`, in particular with the idle rest
`e_Y := (𝟙 Z₁ ⊗ₘ 𝟙 Z₂) ⊗ₘ 𝟙 T` and `e_R := 𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ 𝟙 T)`, NOT `𝟙 Y`, `𝟙 R`).

## The pieces
* `T₆ = assocNat F (𝟙 W) e_Y`, `E₆` = 𝔼's sixth square (`Word.assocENat true false false`: `ρ_`, `Word.eraseTensR`, `leftTwoUnitor W Y`,
  `assocNat (𝟙 I) (𝟙 W) e_Y`); `S₆ = squarePaste T₆ E₆` is the transport-and-erase of the letter `a(u,W,(Z₁Z₂)T)`.
* `T₇ = whiskerNatLeft F (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Z₂) (𝟙 T)))`, `E₇` = 𝔼's seventh square (`Word.glueLNat true`: `lunitNat`,
  `whiskerNatLeft (𝟙 I) (…)`); `S₇ = squarePaste T₇ E₇` is the transport-and-erase of the idle letter `u ◁ W ◁ a(Z₁,Z₂,T)`.
  Facts (proved by `rw [assocNat_box (Iso.refl _) (Iso.refl _) (Iso.refl _), whiskerNatLeft_unitSwapIso]`):
  `T₇ = whiskerNatLeft F (unitSwapIso ι₆ ι₇ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))` and `E₇ = α_ ≪≫ wl (lunitNat _).symm ≪≫ α_⁻¹ ≪≫
  wr (whiskerNatLeft (𝟙 I) (unitSwapIso ι₆ ι₇ _)) _ ≪≫ α_` with `ι₆ = xcLS1_tιCons W (xcLS1_tιTens (xcLS1_tιTens (Iso.refl _) (Iso.refl _)) (Iso.refl _))`,
  `ι₇ = xcLS1_tιCons W (xcLS1_tιCons Z₁ (xcLS1_tιCons Z₂ (Iso.refl _)))`, so `sinkBottomPast F (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)` is
  `HoleFree.xcLS1_t_holeFree_sq F (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) ι₆ ι₇` with `S₇` inside, `slotKappaInv y₁ y₂ _` in front and the two sink forms.
* The junction with the middle, `xcLS1_tw_B7_ξ₆ : sinkAtF F W ⊗ₘ e_Y ≅ (a•_{y₁,y₂,W} ⊗ₘ e_Y) ≫ (((F ⊗ₘ 𝟙 W) ⊗ₘ e_Y) ≫ (ℓ ⊗ₘ e_Y))`
  (`ℓ = (U_I ⊗ U_W) ⊙ L_W`): the composition constraints `Obj.homComp` of the block template's target `u ⊗ ((Z₁ ⊗ Z₂) ⊗ T)` at
  `sinkAtF F W = a• ⊙ ((F ⊗ U_W) ⊙ L_W)` (`Word.transport_comp`'s conversions; they unfold to tensorators of `⊗` and `(λ_ (𝟙 _)).symm`
  on the idle strands) and the conversion `ℓ ≅ L_W` on the strands (`Obj.homMapIso`). On the assembly's side these are exactly the
  conversions `Word.transport_comp` leaves at the end of the middle, so they cancel there.
* The bookkeeping `xcLS1_tw_B7_ψ : (a• ⊗ e_Y) ≫ (a((y₁y₂),W,Y) ≫ (𝟙 (y₁ ⊗ y₂) ⊗ (𝟙 W ⊗ a_{Z₁,Z₂,T}))) ≅ Φ' ≫ a•_{y₁,y₂,R}` with
  `Φ' = a(y₁,(y₂W),Y) ≫ (𝟙 y₁ ⊗ (a(y₂,W,Y) ≫ (𝟙 y₂ ⊗ (𝟙 W ⊗ a))))` G4's last letters (`sinkAcrossB7g`'s target word): the idle unit
  `e_Y ≅ 𝟙 Y`, the pentagon `pentVar₁ y₁ y₂ W Y`, `slotKappaInv y₁ y₂ (𝟙 W ⊗ a)` backwards (the `a•`-square at the idle letter), the
  tensorator `tensorLeftComp y₁` merging the idle letter into `Φ`. All word-side bookkeeping (folded into the statement's first `rebr` by the
  assembly; the taker needs it only as stated).
* `σ₁ = xcLS1_tSinkBr F (𝟙 W ⊗ₘ e_R) ι₇ : (F ⊗ (U_W ⊗ e_R)) ⊙ ((U_I ⊗ (U_W ⊗ e_R)) ⊙ L_R) ≅ (F ⊗ U_R) ⊙ L_R`, the statement's sink form
  at the end station (`e := U_T`).

## Expected route
`sinkAcrossB7g` by definition: the unit normalization `map₂Iso (prod (refl g) (tensorIdLeft Z₁ Z₂ (𝟙 T) ≪≫ mapId))` (= the idle unit `e_Y ≅ 𝟙 Y`
inside `ψ`), `(λ_).symm`, `srcNestCounit⁻¹ ▷ _` (the units of `a`: bookkeeping, combines with `pentVar₁` and `pentRev` of `sinkRegroup`),
`srcNest ◁ ((α_).symm ≪≫ wr (sinkRegroup F W Y).symm _ ≪≫ (sinkBottomPast F (𝟙 W ⊗ a)).symm)`, the regroup `(α_ ≪≫ wl _ (tensorLeftComp y₁ _ _)) ▷ _`.
`sinkRegroup F W Y = wl a•_{y₁,y₂,W Y} (core) ≪≫ (α_).symm ≪≫ wr (pentRev y₁ y₂ W Y).symm _ ≪≫ α_ ≪≫ wl _ α_ ≪≫ (α_).symm ≪≫ wl _ (tensorRightComp₃ a• (F ⊗ U_W) L_W Y)`
with `core = wl _ (leftTwoUnitorAssocInv W Y).symm ≪≫ wr (tensorIdRight F W Y).symm _ ≪≫ (α_).symm ≪≫ wr (assocInvNat F (𝟙 W) (𝟙 Y)) _ ≪≫ α_`
(ShapeW1.xcLS1_tw_sinkRegroup_eq, available in lean/.sandbox/G1/s1Letter; proved by `ext; simp only [sinkRegroup, bicategoricalIsoComp, …]`).
Against `S₆`: the mate `assocNat_inv_eq` (FuseCore l.220: `(assocNat f g h).inv` through `assocInvNat f g h`, `assocCounit`, `assocUnit`) turns
`(assocInvNat F (𝟙 W) (𝟙 Y))⁻¹` into `T₆` (at `𝟙 Y` vs `e_Y`: `assocNat_natural` with the idle unit, or keep `e_Y` throughout via
`tensorIdLeft`/`mapId`); `E₆ = ρ_ ≪≫ trIso (ℓ ≅ L_W) Y ≪≫ leftTwoUnitor W Y ≪≫ wl _ ((λ_).symm ≪≫ wr (U_I ⊗ (U_W ⊗ U_Y) ≅ U)⁻¹ _)`
(the twin of ShapeW1's `xcLS1_tw_E₁core_eq`; proof: `assocNat_id_id_id`, `unitSwapIso_hom`, one `whisker_exchange`, the tensorator at the
identity `Pseudofunctor.whiskerRight_mapId_hom` + `map₂_whisker_right`), `leftTwoUnitorAssocInv W Y = wl _ (leftTwoUnitor W Y) ≪≫ (α_).symm ≪≫
wr (assocCounit I W Y) _ ≪≫ λ_` so the `assocCounit`s of the mate and of `leftTwoUnitorAssocInv` cancel; the `assocUnit` of the mate joins
the bookkeeping `ψ`. Against `S₇`: `xcLS1_t_holeFree_sq` verbatim, its `slotKappaInv` is `ψ`'s, its first sink form cancels against
`sinkRegroup`'s `tensorIdRight` and the idle unit, its second is `σ₁`. Finish with `ext; simp only […]` and `bicategory` + the
`xcLS1_t_*_inv_hom(_assoc)` cancellations (HoleFree). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

noncomputable section

section B7
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z₁ Z₂ W T : B)

/-- **The last end of the W brick** is the pasting of the transport-and-erase squares of the template's letters 6 and 7, between the
junction conversions, the bookkeeping `ψ` and the sink form `σ₁`. -/
theorem xcLS1_tw_B7_sq :
    sinkAcrossB7g F Z₁ Z₂ W T =
      whiskerRightIso (xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T) (𝟙 W ⊗ₘ assoc Z₁ Z₂ T) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (assocInv y₁ y₂ W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T)
        (whiskerLeftIso _ (λ_ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)).symm ≪≫
          compNat (squarePaste (xcLS1_tw_B7_T₆ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₆ Z₁ Z₂ W T))
            (squarePaste (xcLS1_tw_B7_T₇ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₇ Z₁ Z₂ W T)) ≪≫
          whiskerLeftIso _ (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T))) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tw_B7_ψ Z₁ Z₂ W T) ((F ⊗ₘ 𝟙 (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T)))) ≫ lunit (W ⊗ (Z₁ ⊗ (Z₂ ⊗ T)))) ≪≫
      α_ _ _ _ := by
  unfold sinkAcrossB7g
  rw [xcLS1_tw_B7_sbp, xcLS1_tw_sinkRegroup_eq, ← xcLS1_tw_core_eq, xcLS1_tw_B7_c_eq, xcLS1_tw_B7_mate]
  exact xcLS1_tw_B7_frame (xcLS1_tw_ins (sinkAtF F W) (xcLS1_tw_B7_c Z₁ Z₂ T)) (srcNestCounit y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T))
    (tensorRightComp₃ (assocInv y₁ y₂ W) (F ⊗ₘ 𝟙 W) (lunit W) ((Z₁ ⊗ Z₂) ⊗ T)) (pentRev y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T))
    (trIso (xcLS1_tw_ℓIso W) ((Z₁ ⊗ Z₂) ⊗ T)) (xcLS1_tw_B7_S₁ F Z₁ Z₂ W T) (xcLS1_tw_sf0 W ((Z₁ ⊗ Z₂) ⊗ T) F)
    (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eY Z₁ Z₂ T) (xcLS1_tw_B7_ι₆ Z₁ Z₂ W T))
    (squarePaste (xcLS1_tw_B7_T₇ F Z₁ Z₂ W T) (xcLS1_tw_B7_E₇ Z₁ Z₂ W T))
    (xcLS1_tSinkBr F (𝟙 W ⊗ₘ xcLS1_tw_B7_eR Z₁ Z₂ T) (xcLS1_tw_B7_ι₇ Z₁ Z₂ W T))
    (slotKappaInv y₁ y₂ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T))
    (tensorLeftComp y₁ (assoc y₂ W ((Z₁ ⊗ Z₂) ⊗ T)) (𝟙 y₂ ⊗ₘ (𝟙 W ⊗ₘ assoc Z₁ Z₂ T)))
    (xcLS1_tw_B7_ξ₆ F Z₁ Z₂ W T) (assocUnit (y₁ ⊗ y₂) W ((Z₁ ⊗ Z₂) ⊗ T)) (xcLS1_tw_B7_cL F Z₁ Z₂ W T)
    (xcLS1_tw_B7_cR F Z₁ Z₂ W T) (xcLS1_tw_ins (assocInv y₁ y₂ W) (xcLS1_tw_B7_c Z₁ Z₂ T)) (pentVar₁ y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T))
    (xcLS1_tw_B7_tens F Z₁ Z₂ W T) (xcLS1_tw_B7_mid F Z₁ Z₂ W T)
    (xcLS1_tw_B7_pent y₁ y₂ W ((Z₁ ⊗ Z₂) ⊗ T) (((F ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T)) ≫ (xcLS1_tw_B7_ℓ W ⊗ₘ 𝟙 ((Z₁ ⊗ Z₂) ⊗ T))))

end B7

end

end TwoDualizableData

end Cattrace
