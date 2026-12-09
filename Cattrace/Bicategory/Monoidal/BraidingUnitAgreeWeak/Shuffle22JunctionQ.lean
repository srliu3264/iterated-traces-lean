import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22JunctionP
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute

/-!
# The junction class at `wQ` is zero — region B3c, evaluation of (H)'s right side, part 3

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (the lead's split of 2026-11-18 00:50Z). `jQ b₂'ā ε₂ = relClass ε₂ (ρQ b₂'ā) (ρQ' b₂'ā) 𝟙`
compares two references of `wQ = a₂ ⊙ (U⊗a) ⊙ (U⊗b₂') ⊙ a•₂ ⊙ (b₂'⊗U) ⊙ (a⊗U) ⊙ a₂`: the routed one `ρQ b₂'ā = fR15⁻¹ ≪≫ ρR14 b₂'ā`
(insert the face R15 = `π₄` backwards at `a•₂`, then collapse `(U⊗a)(U⊗b₂')(U⊗a)` and `(a⊗U)(b₂'⊗U)(a⊗U)` through `refRSrc b₂'ā`) and the
factored one `ρQ' b₂'ā` (`b₂'ā` on both `b₂'` letters, then the full reversal `π• = pentRev`; `refS₂Tgt b₂'ā`). They are EQUAL — the mirror
of `wP`'s case (`Shuffle22JunctionP`):

* BU's bridge `pentVar₄_eq_var_pentRev_inv` (`FullMateVarCommute`, parent-clean re-land): `π₄` is the (V2)(V4)-variant of `π•⁻¹`, so `π₄⁻¹` is the
  (V1)(V3)-variant `varSrcLast η (varSrcFirst c (pentRev I I I I))` of `π•` along `U⊗a•` (counit `c = (whiskerLeftEquivUnit I (assocUnit I I I))⁻¹`
  of `U⊗a ⊣ U⊗a•`) and `a•⊗U` (unit `η = (whiskerRightEquivCounit (assocCounit I I I) I)⁻¹`);
* the collapses read letterwise (`refRSrcL_eq`, `refRSrcR_eq`: `⊗(𝟙,b₂'ā)` then `εUā`, `⊗(b₂'ā,𝟙)` then `εāU`), so the identity is
  `insertCollapse_eq` at `θ = pentRev I I I I`, with the zigzag on the `U⊗a•` side the **left triangle of `U⊗a• ⊣ U⊗a`** — the landed
  `whiskerLeftEquiv_assocUnit_assocCounit_right I I I I` (`AssocEquivTriangles`, DS) read backwards (`triangle_of_leftZigzag_inv`) — and the
  `a•⊗U` side a unit against its own inverse; the rest structural glue (`bicategory`) around the outer `a₂` letters.

Results: **`ρQ_eq_ρQ' b₂'ā : ρQ b₂'ā = ρQ' b₂'ā`**, **`jQ_eq_refl b₂'ā ε₂ : jQ b₂'ā ε₂ = 𝟙`** (any chain data), and at the pinned data of
`H_W_at`: **`jQ_at β : jQ (b₂'āTriv β) εW₂ = 𝟙`**. With `jR3_at`, `jR12_at` (`Shuffle22JunctionsR`) and `jP_at` (`Shuffle22JunctionP`) all four
junction classes of `H_W_at` are zero.

Conventions as in `Shuffle22AtUnit`; namespace `Cattrace.BraidedMonoidalBicategory.Shuffle22` (the generic lemma in `Cattrace.Bicategory`).
Parent-clean (imports Shuffle22JunctionP, FullMateVarCommute; NL's closure walker).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [Bicategory.{w, v} C]

/-- The converse of `leftZigzag_inv_of_triangle`: from `e ◁ c⁻¹ ≫ α⁻¹ ≫ u' ▷ e = ρ ≫ λ⁻¹` to `u'⁻¹ ▷ e ≫ α ≫ e ◁ c = λ ≫ ρ⁻¹`. -/
theorem triangle_of_leftZigzag_inv {X Y : C} {e : X ⟶ Y} {e' : Y ⟶ X} (u' : e ≫ e' ≅ 𝟙 X) (c : e' ≫ e ≅ 𝟙 Y)
    (h : e ◁ c.inv ≫ (α_ e e' e).inv ≫ u'.hom ▷ e = (ρ_ e).hom ≫ (λ_ e).inv) :
    u'.inv ▷ e ≫ (α_ e e' e).hom ≫ e ◁ c.hom = (λ_ e).hom ≫ (ρ_ e).inv := by
  have h' : whiskerLeftIso e c.symm ≪≫ (α_ e e' e).symm ≪≫ whiskerRightIso u' e = ρ_ e ≪≫ (λ_ e).symm :=
    Iso.ext (by simpa using h)
  have h'' := congrArg Iso.inv h'
  simpa using h''

end Cattrace.Bicategory

namespace Cattrace.BraidedMonoidalBicategory.Shuffle22

open MonoidalBicategory Cattrace.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-! ### The two references of `wQ` agree -/

/-- **`ρQ b₂'ā = ρQ' b₂'ā`**: `fR15⁻¹ ≪≫ ρR14 b₂'ā` (insert `π₄⁻¹`, collapse through `b₂'ā`) is the `refS₂Tgt`-route (`b₂'ā` on both letters,
then `π•`) — BU's `pentVar₄_eq_var_pentRev_inv`, then `insertCollapse_eq` at `pentRev I I I I`, the rest structural glue. -/
theorem ρQ_eq_ρQ' (b₂'ā : Lb₂' B ≅ Lā B) : ρQ b₂'ā = ρQ' b₂'ā := by
  have tri := triangle_of_leftZigzag_inv εUā (whiskerLeftEquivUnit I (assocUnit I I I)).symm
    (whiskerLeftEquiv_assocUnit_assocCounit_right I I I I)
  have h := congrArg Iso.hom (insertCollapse_eq εUā (whiskerLeftEquivUnit I (assocUnit I I I)).symm tri
    (whiskerRightEquivCounit (assocCounit I I I) I).symm εāU rfl (pentRev I I I I)
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) b₂'ā)) ((tensorFun B).map₂Iso (Iso.prod b₂'ā (Iso.refl (𝟙 I)))))
  have hW : ∀ (t t' : (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ Lb₂' B) ≫ Lā₂ B ≫ (Lb₂' B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ⟶
        (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I)), t = t' →
      (𝟙 (wQ B) ⊗≫ La₂ B ◁ (t ▷ La₂ B) ⊗≫ 𝟙 (wW₂ B) : wQ B ⟶ wW₂ B) = 𝟙 (wQ B) ⊗≫ La₂ B ◁ (t' ▷ La₂ B) ⊗≫ 𝟙 (wW₂ B) :=
    fun _ _ e => by rw [e]
  unfold ρQ ρQ' fR15 ρR14 refS₂Tgt σQ
  rw [pentVar₄_eq_var_pentRev_inv, refRSrcL_eq, refRSrcR_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, varSrcFirst, varSrcLast, varTgtFirst,
    varTgtLast] at h ⊢
  refine Eq.trans ?_ (Eq.trans (hW _ _ h) ?_)
  · bicategory
  · bicategory

/-! ### The junction class at `wQ` vanishes -/

/-- **`jQ = 0`** for any chain data `ε₂`. -/
theorem jQ_eq_refl (b₂'ā : Lb₂' B ≅ Lā B) {W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I} (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    jQ b₂'ā ε₂ = Iso.refl _ := by
  unfold jQ
  rw [ρQ_eq_ρQ']
  exact relClass_refl ε₂ (ρQ' b₂'ā)

/-- `jQ = 0` at the pinned data of `H_W_at` (`b₂'āTriv β`, `εW₂`). -/
theorem jQ_at (β : Lb B ≅ 𝟙 (I ⊗ I)) : jQ (b₂'āTriv β) εW₂ = Iso.refl _ := jQ_eq_refl (b₂'āTriv β) εW₂

end Cattrace.BraidedMonoidalBicategory.Shuffle22
