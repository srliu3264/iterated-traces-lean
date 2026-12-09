import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bS2bR_UnitPsi
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII

/-!
# The Σ-commutation library, part 8: the braid transport of `Σ` and the cubical laws, as conjugacies
(G4 hand, Σ-core pilot 2, `lcj1s17NB7`.) The laws that a SIGMA step needs when its partner swap sits after a crossing created by a
slide (`slideOverTop`/`sinkBottomPast` against `srcTopPast`): the hand's `Σ_{F,Eb}` on the stacking `X ⊗ R` and the engine's
`U_R ⊗ Σ_{F,S}` on `R ⊗ (X ⊗ I)` have the common normal form `Σ_{U_R ⊗ F, S}`, reached by

* the two **cubical laws** of the Gray tensorator as `CastConj` (from `Gray.InterchangerTensor`'s `HEq`s through
  `CastConj.of_heq`): `castConj_blockInterchange_cubical_snd` (`Σ_{f, U_R ⊗ k}⁻¹ ~ Σ_{f ⊗ U_R, k}⁻¹`) and
  `castConj_tlWhisk_blockInterchange_cubical` (`U_R ⊗ Σ_{f,k}⁻¹ ~ Σ_{U_R ⊗ f, k}⁻¹`);
* the **braid transport** of `Σ` in its first argument, `castConj_braid_transport_hom`/`_inv`:
  `Σ_{f ⊗ U_R, S} ▷ (b_{I,R} ⊗ U) ~ (b_{X,R} ⊗ U) ◁ Σ_{U_R ⊗ f, S}` — the 1-cell naturality `braid_natural_id_snd`, GM2a on both
  composites (`blockInterchange_comp_left_castConj`), `Σ_{b,S}` casts (QS.3); `braid_unit_cast_eq` for the cast after it;
* the whisker re-associations `CastConj.whiskerRight_whiskerRight`, `CastConj.whiskerLeft_whiskerRight`, `CastConj.merge_nest`
  (Erase has `whiskerLeft_whiskerLeft`), and the two lifts `CastConj.tlComp₂₂_whiskerLeft_lift` (a crossing enters under the depth
  wrapper `tlComp₂₂ x`: `SinkSlide`'s `CastConj.tlComp₂₂_whiskerLeft` in the hand's orientation) and `CastConj.inner_lift` (the
  engine's splice `(α_).inv ≫ − ▷ rest ≫ (α_).hom` with a crossing in front);
* the cast row `isCast_swallowtail_lunitInvIsoRunitInv_hom` (`Swallowtail.lunitInvIsoRunitInv` of `CoherentDualPair`, the cell inside
  `srcTopPastCore`; not the `fullMate` namesake of `SlotGenericCells`) and the leaf closer `sb_cast` (`kit_closure`, then the kit rows
  for `Σ` at `R•` and at a braid, which `kit_closure` does not reach).

The kit's `sigma_past_cross` (`SigmaPastCross`) is the box-crossing form, both events crossing; the sink slide, where only the sink's
bundle crosses, is the first-argument transport here. `SIGMA_LIB.md`; the pilot's NOTE (`lean/.sandbox/G4/lem_left_composite_closed_core/
W3_handglue/sigma_pilot2/NOTE.md`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-! ## §1 Whisker re-association as conjugacies (strict bicategories) -/

section Whiskers

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

namespace CastConj

/-- `θ ▷ (u ≫ v)` and `(θ ▷ u) ▷ v` are conjugate (`whiskerRight_comp`, the associators casts). -/
theorem whiskerRight_whiskerRight {a b c d : B} {s t : a ⟶ b} (θ : s ⟶ t) (u : b ⟶ c) (v : c ⟶ d) :
    CastConj (θ ▷ (u ≫ v)) ((θ ▷ u) ▷ v) := by
  refine ⟨Bicategory.Strict.assoc s u v, (Bicategory.Strict.assoc t u v).symm, ?_⟩
  rw [whiskerRight_comp]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `u ◁ (θ ▷ v)` and `(u ◁ θ) ▷ v` are conjugate (`whisker_assoc`). -/
theorem whiskerLeft_whiskerRight {a b c d : B} (u : a ⟶ b) {s t : b ⟶ c} (θ : s ⟶ t) (v : c ⟶ d) :
    CastConj (u ◁ (θ ▷ v)) ((u ◁ θ) ▷ v) := by
  refine ⟨Bicategory.Strict.assoc u s v, (Bicategory.Strict.assoc u t v).symm, ?_⟩
  rw [whisker_assoc]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]

/-- Nested whiskers merge: `(u₁ ◁ ((u₂ ◁ θ) ▷ v₂)) ▷ v₁` is conjugate to `((u₁ ≫ u₂) ◁ θ) ▷ (v₂ ≫ v₁)`. -/
theorem merge_nest {a m₁ m₂ n₂ n₁ b : B} (u₁ : a ⟶ m₁) (u₂ : m₁ ⟶ m₂) {s t : m₂ ⟶ n₂} (θ : s ⟶ t) (v₂ : n₂ ⟶ n₁) (v₁ : n₁ ⟶ b) :
    CastConj (((u₁ ≫ u₂) ◁ θ) ▷ (v₂ ≫ v₁)) ((u₁ ◁ ((u₂ ◁ θ) ▷ v₂)) ▷ v₁) := by
  have c₁ : CastConj (((u₁ ◁ (u₂ ◁ θ)) ▷ v₂) ▷ v₁) ((u₁ ◁ ((u₂ ◁ θ) ▷ v₂)) ▷ v₁) :=
    (CastConj.symm (whiskerLeft_whiskerRight u₁ (u₂ ◁ θ) v₂)).whiskerRight v₁
  have c₂ : CastConj ((u₁ ◁ (u₂ ◁ θ)) ▷ (v₂ ≫ v₁)) (((u₁ ◁ (u₂ ◁ θ)) ▷ v₂) ▷ v₁) :=
    whiskerRight_whiskerRight (u₁ ◁ (u₂ ◁ θ)) v₂ v₁
  have c₃ : CastConj (((u₁ ≫ u₂) ◁ θ) ▷ (v₂ ≫ v₁)) ((u₁ ◁ (u₂ ◁ θ)) ▷ (v₂ ≫ v₁)) :=
    (whiskerLeft_whiskerLeft u₁ u₂ θ).whiskerRight (v₂ ≫ v₁)
  exact c₁.trans (c₂.trans c₃)

/-- **The spliced swap with a crossing in front.** If the (wrapped) swap `T` is conjugate to the swap `T'` preceded by the crossing
`c'`, then the engine's splice `(α_).inv ≫ T ▷ rest ≫ (α_).hom` is conjugate to `c' ◁ (the splice of T')`. -/
theorem inner_lift {X Y Z Y₀ m m' n n' : B} {f₁ : X ⟶ m} {f₂ : m ⟶ Y} {g₁ : X ⟶ m'} {g₂ : m' ⟶ Y}
    {T : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {f₁' : Y₀ ⟶ n} {f₂' : n ⟶ Y} {g₁' : Y₀ ⟶ n'} {g₂' : n' ⟶ Y} {T' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'}
    (c' : X ⟶ Y₀) (rest : Y ⟶ Z) (h : CastConj T (c' ◁ T')) :
    CastConj ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom)
      (c' ◁ ((α_ f₁' f₂' rest).inv ≫ T' ▷ rest ≫ (α_ g₁' g₂' rest).hom)) := by
  have h₀ : CastConj (T ▷ rest) ((α_ f₁ f₂ rest).inv ≫ T ▷ rest ≫ (α_ g₁ g₂ rest).hom) :=
    CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))
  have h₁ : CastConj ((c' ◁ T') ▷ rest) (c' ◁ (T' ▷ rest)) :=
    CastConj.symm (whiskerLeft_whiskerRight c' T' rest)
  have h₂ : CastConj (c' ◁ (T' ▷ rest)) (c' ◁ ((α_ f₁' f₂' rest).inv ≫ T' ▷ rest ≫ (α_ g₁' g₂' rest).hom)) :=
    CastConj.whiskerLeft c'
      (CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _)))
  exact CastConj.of_both h₀ (h₂.trans (h₁.trans (h.whiskerRight rest)))

end CastConj

end Whiskers

/-! ## §2 Cast rows, the cubical laws, the braid transport, the depth lift -/

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

open BraidedMonoidalBicategory

/-- `υ^•_I : L•_I ≅ R•_I` of `CoherentDualPair` (`Swallowtail.lunitInvIsoRunitInv`, the cell inside `srcTopPastCore`) is a cast: its
factors are the unitors of `B`, the unit of `R_I`, `υ_I` and the counit of `L_I`. (`PairSwapWordEquationCastsB` states the same fact as
`pswB_isCast_lunitInvIsoRunitInv` in a Paper module; stated here as the `IsCast` of the `hom`, for the library.) -/
theorem isCast_swallowtail_lunitInvIsoRunitInv_hom : IsCast (Swallowtail.lunitInvIsoRunitInv (B := B)).hom := by
  show IsCastIso _
  kit_closure

/-- The leaf closer for the `IsCast` goals that `cast_conj` leaves: `kit_closure`, else the structural rules with the kit rows for `Σ`
at `R•` and at a braid (which `kit_closure` does not reach: it unfolds `blockInterchange`). -/
macro "sb_cast" : tactic => `(tactic| first
  | kit_closure
  | (apply_rules (transparency := .instances) (maxDepth := 60)
      [IsCast.comp, IsCast.whiskerLeft, IsCast.whiskerRight, IsCast.id, IsCastIso.inv, IsCastIso.symm, IsCastIso.associator,
       IsCastIso.leftUnitor, IsCastIso.rightUnitor, isCast_blockInterchange_runitInv_snd, isCast_blockInterchange_braid_fst,
       isCast_tensorLeftComp, IsCast.eqToHom]
     all_goals kit_closure))

/-- **Cubical law, second block**: `Σ_{f ⊗ U_R, k}⁻¹` on `(X ⊗ R) ⊗ Y`, whiskered by the associator casts, is conjugate to
`Σ_{f, U_R ⊗ k}⁻¹` on `X ⊗ (R ⊗ Y)` (`interchanger_tensorHom_id_id_tensorHom_heq` through `CastConj.of_heq`). -/
theorem castConj_blockInterchange_cubical_snd {X X' R Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj ((eqToHom (tensorObj_assoc X R Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 R) k).inv) ▷
        eqToHom (tensorObj_assoc X' R Y'))
      (blockInterchange f (𝟙 R ⊗ₘ k)).inv := by
  refine CastConj.of_heq (tensorObj_assoc X R Y) (tensorObj_assoc X' R Y') ?_ ?_ ?_
  · exact heq_comp_congr (tensorObj_assoc X R Y) (tensorObj_assoc X' R Y) (tensorObj_assoc X' R Y')
      (heq_tensorHom_id_id f R Y) (heq_id_id_tensorHom X' R k)
  · exact heq_comp_congr (tensorObj_assoc X R Y) (tensorObj_assoc X R Y') (tensorObj_assoc X' R Y')
      (heq_id_id_tensorHom X R k) (heq_tensorHom_id_id f R Y')
  · rw [blockInterchange_inv_eq_interchanger_hom, blockInterchange_inv_eq_interchanger_hom]
    exact interchanger_tensorHom_id_id_tensorHom_heq f R k

/-- **Cubical law, first block (`U_R ⊗ Σ`)**: `Σ_{U_R ⊗ f, k}⁻¹` on `(R ⊗ X) ⊗ Y`, whiskered by the associator casts, is conjugate to
`U_R ⊗ Σ_{f,k}⁻¹` (`tlWhisk R`) on `R ⊗ (X ⊗ Y)` (`id_tensorHom_interchanger_heq`). -/
theorem castConj_tlWhisk_blockInterchange_cubical {X X' Y Y' : B} (R : B) (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj ((eqToHom (tensorObj_assoc R X Y).symm ◁ (blockInterchange (𝟙 R ⊗ₘ f) k).inv) ▷
        eqToHom (tensorObj_assoc R X' Y'))
      (tlWhisk R (blockInterchange f k).symm).hom := by
  refine CastConj.of_heq (tensorObj_assoc R X Y) (tensorObj_assoc R X' Y') ?_ ?_ ?_
  · exact (heq_src_id_tensorHom_interchanger R f k).symm
  · exact (heq_tgt_id_tensorHom_interchanger R f k).symm
  · rw [blockInterchange_inv_eq_interchanger_hom, blockInterchange_symm_eq_interchanger]
    simp only [tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    exact (id_tensorHom_interchanger_heq R f k).symm

section BraidTransport
variable {y₁ y₂ R z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- **The braid transport of `Σ` in its first argument.** `Σ_{F ⊗ U_R, S} ▷ (b_{I,R} ⊗ U_Z)` is conjugate to
`(b_{X,R} ⊗ U_I) ◁ Σ_{U_R ⊗ F, S}`: the braiding's 1-cell naturality `(F ⊗ U_R) ⊙ b_{I,R} = b_{X,R} ⊙ (U_R ⊗ F)`
(`braid_natural_id_snd`), GM2a on both composites (`blockInterchange_comp_left_castConj`), `Σ_{b,S}` casts (QS.3). -/
theorem castConj_braid_transport_hom :
    CastConj ((blockInterchange (F ⊗ₘ 𝟙 R) S).hom ▷ (braid (unitObj B) R ⊗ₘ 𝟙 (z₁ ⊗ z₂)))
      ((braid (y₁ ⊗ y₂) R ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (𝟙 R ⊗ₘ F) S).hom) := by
  have d₁ : CastConj ((blockInterchange (F ⊗ₘ 𝟙 R) S).hom ▷ (braid (unitObj B) R ⊗ₘ 𝟙 (z₁ ⊗ z₂)))
      (blockInterchange ((F ⊗ₘ 𝟙 R) ≫ braid (unitObj B) R) S).hom := by
    refine (CastConj.blockInterchange_comp_left_castConj (F ⊗ₘ 𝟙 R) (braid (unitObj B) R) S).trans ?_
    cast_conj
    all_goals sb_cast
  have d₂ : CastConj (blockInterchange ((F ⊗ₘ 𝟙 R) ≫ braid (unitObj B) R) S).hom
      (blockInterchange (braid (y₁ ⊗ y₂) R ≫ (𝟙 R ⊗ₘ F)) S).hom :=
    CastConj.blockInterchange_congr (braid_natural_id_snd F) rfl
  have d₃ : CastConj ((braid (y₁ ⊗ y₂) R ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (𝟙 R ⊗ₘ F) S).hom)
      (blockInterchange (braid (y₁ ⊗ y₂) R ≫ (𝟙 R ⊗ₘ F)) S).hom := by
    refine (CastConj.blockInterchange_comp_left_castConj (braid (y₁ ⊗ y₂) R) (𝟙 R ⊗ₘ F) S).trans ?_
    cast_conj
    all_goals sb_cast
  exact (CastConj.symm d₃).trans (d₂.trans d₁)

/-- The braid transport, inverse form. -/
theorem castConj_braid_transport_inv :
    CastConj ((blockInterchange (F ⊗ₘ 𝟙 R) S).inv ▷ (braid (unitObj B) R ⊗ₘ 𝟙 (z₁ ⊗ z₂)))
      ((braid (y₁ ⊗ y₂) R ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (𝟙 R ⊗ₘ F) S).inv) := by
  have h := CastConj.inv (W := whiskerRightIso (blockInterchange (F ⊗ₘ 𝟙 R) S) (braid (unitObj B) R ⊗ₘ 𝟙 (z₁ ⊗ z₂)))
    (e := whiskerLeftIso (braid (y₁ ⊗ y₂) R ⊗ₘ 𝟙 (unitObj B)) (blockInterchange (𝟙 R ⊗ₘ F) S))
    (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom] using castConj_braid_transport_hom F S)
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv] using h

/-- The unit braid `b_{I,R} ⊗ U_Z` followed by the cast `(R ⊗ I) ⊗ Z = I ⊗ (R ⊗ Z)` is the associator cast. -/
theorem braid_unit_cast_eq :
    (braid (unitObj B) R ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫
        eqToHom (((congrArg (· ⊗ (z₁ ⊗ z₂)) (tensorObj_unit R)).trans (unit_tensorObj (R ⊗ (z₁ ⊗ z₂))).symm) :
          (R ⊗ unitObj B) ⊗ (z₁ ⊗ z₂) = unitObj B ⊗ (R ⊗ (z₁ ⊗ z₂))) =
      eqToHom (tensorObj_assoc (unitObj B) R (z₁ ⊗ z₂)) := by
  rw [braid_unit_fst, eqToHom_tensorHom_id, eqToHom_trans]

end BraidTransport

/-- **A crossing enters under the depth wrapper `tlComp₂₂ x`.** If the swap `σ` (two events) is conjugate to the swap `e` preceded by
the crossing `c₀`, then `tlComp₂₂ x σ` is conjugate to `(U_x ⊗ c₀) ◁ tlComp₂₂ x e`. This is `SinkSlide`'s wrapper lemma
`CastConj.tlComp₂₂_whiskerLeft` read in the other orientation (the hand's swap as `W`), kept for the lifts that iterate it. -/
theorem _root_.Cattrace.CastConj.tlComp₂₂_whiskerLeft_lift (x : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'}
    {b' : Z' ⟶ W} {σ : a ≫ b ≅ a' ≫ b'} {Y₀ Z₂ Z₂' : B} (c₀ : Y ⟶ Y₀) {a₂ : Y₀ ⟶ Z₂} {b₂ : Z₂ ⟶ W} {a₂' : Y₀ ⟶ Z₂'}
    {b₂' : Z₂' ⟶ W} {e : a₂ ≫ b₂ ≅ a₂' ≫ b₂'} (h : CastConj σ.hom (c₀ ◁ e.hom)) :
    CastConj (tlComp₂₂ x σ).hom ((𝟙 x ⊗ₘ c₀) ◁ (tlComp₂₂ x e).hom) :=
  CastConj.symm (CastConj.tlComp₂₂_whiskerLeft x (CastConj.symm h))

end MonoidalBicategory

end Cattrace
