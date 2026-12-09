import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyEvSq

/-! # `XiLAssemblyCoreSegLTools`: the generic naturality shapes of SEG-L (`xlc_segL`)

G2 worker (hand-off from the G3 left holder), 2026-10-30; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools`.
SEG-L (`XiLAssemblyCoreSegL`) is a naturality computation: the fourteen factors of `xlc_carryT w` are twelve event passes on factors disjoint
from the braid block and two passages of a factor through the block; a cell on the block commutes with every pass (`whisker_exchange`) and is
carried through the passages by the landed ladder squares. The shapes are stated here over abstract 1-cells and isos of any bicategory and
instantiated by `apply`/`exact` (default-transparency unification, which sees through `Word.eval`/`Obj.eval`; the lesson of the SEG-T hand).

* `xlc_step`: one rung of the ladder — a square `X ≪≫ F_B = F_A ≪≫ X'` and the rest of the ladder give the ladder with one more factor.
* `xlc_wl_sq`: a square under one more `whiskerLeftIso` (the common prefix of the frames).
* shape Q (`xla_evSq`, landed): a pass AFTER the block, `whiskerRightIso θ g ≪≫ whiskerLeftIso f' D = whiskerLeftIso f D ≪≫ whiskerRightIso θ g'`.
* shape P (`xlc_passBefore`): a pass BEFORE the block, a brick `θ : a ≫ b ≅ a' ≫ b'` between the two re-associations, against a cell `η` on the rest.
* shape T (`xlc_through`, with the through-squares `xlc_srcThroughSq`, `xlc_boxInnerSq`/`xlc_boxOuterSq` from the landed ladders `xla_slotLadder`, `xla_boxLadder`; `xlc_last` closes the ladder, `xlc_end_gen` the identification of the carried cell with `xlc_segLift`): a passage THROUGH the block, `T_w : g_w ≫ e ≅ e' ≫ l_w`, against the block cells `θ : g ≅ g'` and `λ : l ≅ l'`
  related by the through-square `whiskerRightIso θ e ≪≫ T_B = T_A ≪≫ whiskerLeftIso e' λ`. -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace TwoDualizableData

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- One rung of the ladder: from the square of the first factor and the ladder of the rest. -/
theorem xlc_step {a b : C} {f g f₁ g₁ f₂ g₂ : a ⟶ b} {X : f ≅ g} {FB : g ≅ g₁} {FA : f ≅ f₁} {X' : f₁ ≅ g₁} {RA : f₁ ≅ f₂} {RB : g₁ ≅ g₂}
    {S : f₂ ≅ g₂} (h : X ≪≫ FB = FA ≪≫ X') (hR : RA ≪≫ S = X' ≪≫ RB) :
    (FA ≪≫ RA) ≪≫ S = X ≪≫ (FB ≪≫ RB) := by
  rw [Iso.trans_assoc, hR, ← Iso.trans_assoc, ← h, Iso.trans_assoc]

/-- A square under one more left whisker. -/
theorem xlc_wl_sq {a b c : C} (u : a ⟶ b) {f g f' g' : b ⟶ c} {X : f ≅ g} {FB : g ≅ g'} {FA : f ≅ f'} {X' : f' ≅ g'}
    (h : X ≪≫ FB = FA ≪≫ X') :
    whiskerLeftIso u X ≪≫ whiskerLeftIso u FB = whiskerLeftIso u FA ≪≫ whiskerLeftIso u X' := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, ← Bicategory.whiskerLeft_comp]
  rw [← Iso.trans_hom, h, Iso.trans_hom]

/-- Shape P: a pass on the two factors BEFORE the block (`θ` between the two re-associations) commutes with a cell `η` on the rest. -/
theorem xlc_passBefore {o₀ o₁ o₁' o₂ o₃ : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {a' : o₀ ⟶ o₁'} {b' : o₁' ⟶ o₂} {R R' : o₂ ⟶ o₃}
    (θ : a ≫ b ≅ a' ≫ b') (η : R ≅ R') :
    ((α_ a b R).symm ≪≫ whiskerRightIso θ R ≪≫ α_ a' b' R) ≪≫ whiskerLeftIso a' (whiskerLeftIso b' η) =
      whiskerLeftIso a (whiskerLeftIso b η) ≪≫ ((α_ a b R').symm ≪≫ whiskerRightIso θ R' ≪≫ α_ a' b' R') := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- Shape T: a passage THROUGH the block, `T_w : g_w ≫ e ≅ e' ≫ l_w` under the re-associations with the rest `R`, carries the block cell `θ`
to the lifted cell `λ` when the through-square holds. -/
theorem xlc_through {o₀ o₁ o₁' o₂ o₃ : C} {g g' : o₀ ⟶ o₁} {e : o₁ ⟶ o₂} {e' : o₀ ⟶ o₁'} {l l' : o₁' ⟶ o₂} {R : o₂ ⟶ o₃}
    {θ : g ≅ g'} {TA : g ≫ e ≅ e' ≫ l} {TB : g' ≫ e ≅ e' ≫ l'} {lam : l ≅ l'}
    (hsq : whiskerRightIso θ e ≪≫ TB = TA ≪≫ whiskerLeftIso e' lam) :
    whiskerRightIso θ (e ≫ R) ≪≫ ((α_ g' e R).symm ≪≫ whiskerRightIso TB R ≪≫ α_ e' l' R) =
      ((α_ g e R).symm ≪≫ whiskerRightIso TA R ≪≫ α_ e' l R) ≪≫ whiskerLeftIso e' (whiskerRightIso lam R) := by
  have h := congrArg Iso.hom hsq
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, associator_naturality_middle]

/-- The source passage through-square: `T_w : x ≫ s_w ≅ t_w ≫ y` between the conversions `cT : y ≫ rOut ≅ E` and `cS : F ≫ rIn ≅ x`,
against the block cells `θ : t_A ≅ t_B`, `lam : s_A ≅ s_B` related by the ladder `x ◁ lam ≫ T_B = T_A ≫ θ ▷ y` (`IsModif T_A T_B lam.hom θ.hom`,
the landed `xla_slotLadder`). -/
theorem xlc_srcThroughSq {P Q R S U V : C} {x : P ⟶ Q} {sA sB : Q ⟶ R} {tA tB : P ⟶ S} {y : S ⟶ R} {rOut : R ⟶ U} {E : S ⟶ U}
    {F : P ⟶ V} {rIn : V ⟶ Q}
    (cT : y ≫ rOut ≅ E) (cS : F ≫ rIn ≅ x) {TA : x ≫ sA ≅ tA ≫ y} {TB : x ≫ sB ≅ tB ≫ y} {θ : tA ≅ tB} {lam : sA ≅ sB}
    (hmod : x ◁ lam.hom ≫ TB.hom = TA.hom ≫ θ.hom ▷ y) :
    whiskerRightIso θ E ≪≫
        (whiskerLeftIso tB cT.symm ≪≫ (α_ tB y rOut).symm ≪≫ whiskerRightIso TB.symm rOut ≪≫ α_ x sB rOut ≪≫
          whiskerRightIso cS.symm (sB ≫ rOut) ≪≫ α_ F rIn (sB ≫ rOut)) =
      (whiskerLeftIso tA cT.symm ≪≫ (α_ tA y rOut).symm ≪≫ whiskerRightIso TA.symm rOut ≪≫ α_ x sA rOut ≪≫
          whiskerRightIso cS.symm (sA ≫ rOut) ≪≫ α_ F rIn (sA ≫ rOut)) ≪≫
        whiskerLeftIso F (whiskerLeftIso rIn (whiskerRightIso lam rOut)) := by
  have h : θ.hom ▷ y ≫ TB.inv = TA.inv ≫ x ◁ lam.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hmod, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- The box passage, inner part (under `rIn`): `α ≪≫ s_w ◁ bT⁻¹ ≪≫ α⁻¹ ≪≫ Tb_w⁻¹ ▷ rOut' ≪≫ α` against `(lam ▷ rOut) ▷ PT`, from the ladder
`xb ◁ lam' ≫ Tb_B = Tb_A ≫ lam ▷ yb` (the landed `xla_boxLadder`). -/
theorem xlc_boxInnerSq {Q Q' R U V W : C} {sA sB : Q ⟶ R} {rOut : R ⟶ U} {PT : U ⟶ V} {yb : R ⟶ W} {rOut' : W ⟶ V}
    {xb : Q ⟶ Q'} {sA' sB' : Q' ⟶ W}
    (bT : yb ≫ rOut' ≅ rOut ≫ PT) {TA : xb ≫ sA' ≅ sA ≫ yb} {TB : xb ≫ sB' ≅ sB ≫ yb} {lam : sA ≅ sB} {lam' : sA' ≅ sB'}
    (hmod : xb ◁ lam'.hom ≫ TB.hom = TA.hom ≫ lam.hom ▷ yb) :
    whiskerRightIso (whiskerRightIso lam rOut) PT ≪≫
        (α_ sB rOut PT ≪≫ whiskerLeftIso sB bT.symm ≪≫ (α_ sB yb rOut').symm ≪≫ whiskerRightIso TB.symm rOut' ≪≫ α_ xb sB' rOut') =
      (α_ sA rOut PT ≪≫ whiskerLeftIso sA bT.symm ≪≫ (α_ sA yb rOut').symm ≪≫ whiskerRightIso TA.symm rOut' ≪≫ α_ xb sA' rOut') ≪≫
        whiskerLeftIso xb (whiskerRightIso lam' rOut') := by
  have h : lam.hom ▷ yb ≫ TB.inv = TA.inv ≫ xb ◁ lam'.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hmod, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, associator_naturality_middle]

/-- The box passage, outer part: `α ≪≫ rIn ◁ I_w ≪≫ α⁻¹ ≪≫ bS⁻¹ ▷ _ ≪≫ α` against `(rIn ◁ Λ) ▷ PT`, from the inner square. -/
theorem xlc_boxOuterSq {P P' Q Q' U V : C} {rIn : P ⟶ Q} {u u' : Q ⟶ U} {PT : U ⟶ V} {xb : Q ⟶ Q'} {v v' : Q' ⟶ V}
    {PS : P ⟶ P'} {rIn' : P' ⟶ Q'}
    (bS : PS ≫ rIn' ≅ rIn ≫ xb) {Λ : u ≅ u'} {Λ' : v ≅ v'} {IA : u ≫ PT ≅ xb ≫ v} {IB : u' ≫ PT ≅ xb ≫ v'}
    (hin : whiskerRightIso Λ PT ≪≫ IB = IA ≪≫ whiskerLeftIso xb Λ') :
    whiskerRightIso (whiskerLeftIso rIn Λ) PT ≪≫
        (α_ rIn u' PT ≪≫ whiskerLeftIso rIn IB ≪≫ (α_ rIn xb v').symm ≪≫ whiskerRightIso bS.symm v' ≪≫ α_ PS rIn' v') =
      (α_ rIn u PT ≪≫ whiskerLeftIso rIn IA ≪≫ (α_ rIn xb v).symm ≪≫ whiskerRightIso bS.symm v ≪≫ α_ PS rIn' v) ≪≫
        whiskerLeftIso PS (whiskerLeftIso rIn' Λ') := by
  have h := congrArg Iso.hom hin
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right]

/-- The last rung: the square of the last factor and the identification of the carried cell with the segment. -/
theorem xlc_last {a b : C} {f g f' g' : a ⟶ b} {X : f ≅ g} {FB : g ≅ g'} {FA : f ≅ f'} {X' S : f' ≅ g'}
    (h : X ≪≫ FB = FA ≪≫ X') (hS : X' = S) : FA ≪≫ S = X ≪≫ FB := by
  rw [← hS, h]

/-- The end identification, as a congruence under the eight frame whiskers (instantiated by `exact`, which unifies the two spellings of the
block 1-cells and the retyping `xra_retype` by structure eta). -/
theorem xlc_end_gen {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ x y : C} (c₁ : o₀ ⟶ o₁) (c₂ : o₁ ⟶ o₂) (c₃ : o₂ ⟶ o₃) (c₄ : o₃ ⟶ o₄) (c₅ : o₄ ⟶ o₅)
    (c₆ : o₅ ⟶ o₆) (c₇ : o₆ ⟶ o₇) (c₈ : o₇ ⟶ o₈) {f g : o₈ ⟶ x} {η η' : f ≅ g} (R : x ⟶ y) (h : η = η') :
    whiskerLeftIso c₁ (whiskerLeftIso c₂ (whiskerLeftIso c₃ (whiskerLeftIso c₄ (whiskerLeftIso c₅ (whiskerLeftIso c₆ (whiskerLeftIso c₇
      (whiskerLeftIso c₈ (whiskerRightIso η R)))))))) =
    whiskerLeftIso c₁ (whiskerLeftIso c₂ (whiskerLeftIso c₃ (whiskerLeftIso c₄ (whiskerLeftIso c₅ (whiskerLeftIso c₆ (whiskerLeftIso c₇
      (whiskerLeftIso c₈ (whiskerRightIso η' R)))))))) := by
  rw [h]

/-- `(f ◁ (η⁻¹ ▷ g))⁻¹ = f ◁ (η ▷ g)`: the inverse of `xL_reorder`'s left side is the lifted cell. -/
theorem xlc_symm_whisk {a b c e : C} (f : a ⟶ b) {u v : b ⟶ c} (η : u ≅ v) (g : c ⟶ e) :
    (whiskerLeftIso f (whiskerRightIso η.symm g)).symm = whiskerLeftIso f (whiskerRightIso η g) := by
  ext; simp [whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom]

end Generic

end TwoDualizableData

end Cattrace
