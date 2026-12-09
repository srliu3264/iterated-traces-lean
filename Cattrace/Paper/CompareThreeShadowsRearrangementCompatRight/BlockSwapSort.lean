import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BetaSwap
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSteps
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.BlockSwapSigma
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapBlockGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR5
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarTopSink
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# `CompareThreeShadowsRearrangementCompatRight.BlockSwapSort`: the right block swap is its engine route

`rcR_blockSwap_eq_sort : (rcR_blockSwap d M N P).hom = (rcR_blockSwapOp d M N P).hom` (G3, right residue worker, 2026-10-31): the symmetry
`β_ S Q'` of `B(I, I)` between the coherences (`BetaSwap`) equals the 44 engine swaps of `BlockSwapSteps`. By RESIDUES' generic (A)
(`BlockSwapSortGeneric.bss_castConj_braiding_sortedSwap`): both are cast-conjugates of the framed sorted word `rcR_bssW` — the 44 letters
`Σ_{qⱼ,sᵢ}` of `Q'`'s events `Ey bp Eb Ca N Cc Ed E8 C7 P C2` carried, first first, past `S`'s `C1 M b E6s`, last first — and
`CastConj.square_of_castConj` closes. Mirror of RESIDUES' left `BlockSwapSortProbe`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- `S` (`pentRS`) as the chain of its four events `C1 M b E6s`. -/
def rcR_bssChainS (d : TwoDualizableData A) (M _N _P : A ⟶ A) : Chain (unitObj B) (unitObj B) :=
  .cons d.coev (.cons (M ⊗ₘ 𝟙 d.dual) (.cons (braid A d.dual) (.single d.ev)))

theorem rcR_bssChainS_comp (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcR_bssChainS d M N P).comp = pentRS d M N P := rfl

/-- `Q'` (`rcR_Qopen`) as the chain of its eleven events `Ey bp Eb Ca N Cc Ed E8 C7 P C2`. -/
def rcR_bssChainQ (d : TwoDualizableData A) (_M N P : A ⟶ A) : Chain (unitObj B) (unitObj B) :=
  .cons d.evDual (.cons (braid d.dual A)
    (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
    (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))
    (.cons (N ⊗ₘ 𝟙 d.dual)
    (.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual))
    (.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))
    (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
    (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))
    (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual))))))))))

theorem rcR_bssChainQ_comp (d : TwoDualizableData A) (M N P : A ⟶ A) : (rcR_bssChainQ d M N P).comp = rcR_Qopen d M N P := rfl

/-- **The sorted word of the right block swap**: `Q'`'s eleven events carried past `S`'s four, first first, last first — the 44 letters
`Σ_{qⱼ,sᵢ}` in the order of `rcR_blockSwapOp`, framed by `L^•_I ◁ (− ▷ R_I)`. -/
def rcR_bssW (d : TwoDualizableData A) (M N P : A ⟶ A) :
    lunitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ pentRS d M N P) ≫ ((rcR_bssChainQ d M N P).tr (unitObj B)).comp) ≫ runit (unitObj B) ⟶
      lunitInv (unitObj B) ≫ (((rcR_bssChainQ d M N P).tr (unitObj B)).comp ≫ (𝟙 (unitObj B) ⊗ₘ pentRS d M N P)) ≫ runit (unitObj B) :=
  lunitInv (unitObj B) ◁ ((bssSortedSwap (rcR_bssChainS d M N P) (rcR_bssChainQ d M N P)).hom ▷ runit (unitObj B))

/-- (A) at the right blocks: `rcR_blockSwap` (the coherences around `β_ S Q'`) is a cast-conjugate of the sorted word. -/
theorem rcR_bss_castConj_W_blockSwap (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (rcR_bssW d M N P) (rcR_blockSwap d M N P).hom := by
  simp only [rcR_blockSwap, Iso.trans_hom]
  refine CastConj.comp_left ?_ (CastConj.comp_right (bss_castConj_braiding_sortedSwap (rcR_bssChainS d M N P) (rcR_bssChainQ d M N P)) ?_)
  · kit_closure
  · kit_closure


/-! ### The splice and respelling helpers (private copies of the right residue's DEPTH tools) -/

/-- (D-ii) `𝟙 Z ⊗ Σ⁻¹_{f,k}` between the associator casts is `Σ⁻¹_{𝟙 Z ⊗ f, k}`. -/
private theorem dc_nest_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj (blockInterchange (𝟙 Z ⊗ₘ f) k).inv
      ((eqToHom (tensorObj_assoc Z X Y) ◁ (tlWhisk Z (blockInterchange f k)).inv) ▷ eqToHom (tensorObj_assoc Z X' Y').symm) := by
  simp only [tlWhisk, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]
  rw [blockInterchange_inv_eq_interchanger_hom, blockInterchange_inv_eq_interchanger_hom]
  exact ⟨_, _, id_tensorHom_interchanger_eqToHom_conj Z f k⟩

/-- (D-ii) for the `hom`s. -/
private theorem dc_nest_hom (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj (blockInterchange (𝟙 Z ⊗ₘ f) k).hom
      ((eqToHom (tensorObj_assoc Z X Y) ◁ (tlWhisk Z (blockInterchange f k)).hom) ▷ eqToHom (tensorObj_assoc Z X' Y').symm) :=
  CastConj.inv (W := (blockInterchange (𝟙 Z ⊗ₘ f) k).symm)
    (e := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc Z X Y)) (tlWhisk Z (blockInterchange f k)).symm)
      (eqToHom (tensorObj_assoc Z X' Y').symm)) (dc_nest_inv Z f k)

/-- (D-iii) `Σ_{f ⊗ 𝟙 Z, k}` between the associator casts is `Σ_{f, 𝟙 Z ⊗ k}`. -/
private theorem dc_mid_hom {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    CastConj (blockInterchange f (𝟙 Z ⊗ₘ k)).hom
      ((eqToHom (tensorObj_assoc X Z Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom) ▷ eqToHom (tensorObj_assoc X' Z Y')) :=
  ⟨_, _, blockInterchange_tensorHom_id_id_tensorHom_eqToHom_conj f Z k⟩

/-- A 1-cell equal to another one conjugated by casts is heterogeneously equal to it. -/
private theorem dc_heq_of_conj {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {a : X ⟶ Y} {b : X' ⟶ Y'}
    (h : a = eqToHom hX ≫ b ≫ eqToHom hY.symm) : HEq a b := by
  subst hX hY; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h; exact heq_of_eq h

/-- `Σ_{f,E}` at a respelling `E'` of the second slot (endpoints carried by the casts). -/
private theorem dc_bI_snd_hom {X X' Y Y' Y₀ Y₀' : B} (f : X ⟶ X') {E : Y ⟶ Y'} {E' : Y₀ ⟶ Y₀'} (p : Y₀ = Y) (q : Y₀' = Y')
    (h : HEq E E') :
    CastConj (blockInterchange f E).hom
      ((eqToHom (congrArg (X ⊗ ·) p).symm ◁ (blockInterchange f E').hom) ▷ eqToHom (congrArg (X' ⊗ ·) q)) := by
  subst p q; cases eq_of_heq h
  simp only [eqToHom_refl]
  exact (CastConj.trans (CastConj.id_whiskerLeft_castConj _) (CastConj.whiskerRight_id_castConj _)).symm

/-- `Σ_{E,g}` at a respelling `E'` of the first slot (endpoints carried by the casts). -/
private theorem dc_bI_fst_hom {X X' Y Y' X₀ X₀' : B} (g : Y ⟶ Y') {E : X ⟶ X'} {E' : X₀ ⟶ X₀'} (p : X₀ = X) (q : X₀' = X')
    (h : HEq E E') :
    CastConj (blockInterchange E g).hom
      ((eqToHom (congrArg (· ⊗ Y) p).symm ◁ (blockInterchange E' g).hom) ▷ eqToHom (congrArg (· ⊗ Y') q)) := by
  subst p q; cases eq_of_heq h
  simp only [eqToHom_refl]
  exact (CastConj.trans (CastConj.id_whiskerLeft_castConj _) (CastConj.whiskerRight_id_castConj _)).symm

omit [SymmetricMonoidalBicategory B] in
/-- A conjugacy changed on its right side. -/
private theorem dc_trans_right {X Y : B} {s t s' t' s'' t'' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} {θ' : s'' ⟶ t''}
    (h : CastConj W θ') (hθ : CastConj θ θ') : CastConj W θ :=
  (CastConj.trans h.symm hθ).symm

/-- A brick conjugate to a respelled brick between two cast 1-cells, spliced: the casts move into the whiskers and the rest. -/
private theorem dc_splice_conj {a a' b₁ b₂ c e : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c}
    {b₁' b₂' c'' : B} {f₁' : a' ⟶ b₁'} {f₂' : b₁' ⟶ c''} {g₁' : a' ⟶ b₂'} {g₂' : b₂' ⟶ c''}
    {θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {κ₁ : a ⟶ a'} {θ' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} {κ₂ : c'' ⟶ c}
    (h : CastConj θ ((κ₁ ◁ θ') ▷ κ₂)) (R : c ⟶ e) :
    CastConj ((α_ f₁ f₂ R).inv ≫ θ ▷ R ≫ (α_ g₁ g₂ R).hom)
      (κ₁ ◁ ((α_ f₁' f₂' (κ₂ ≫ R)).inv ≫ θ' ▷ (κ₂ ≫ R) ≫ (α_ g₁' g₂' (κ₂ ≫ R)).hom)) :=
  CastConj.trans (rcR_cj_splice_whiskerLeft κ₁ θ' (κ₂ ≫ R))
    (CastConj.trans (rcR_cj_splice_recast (CastConj.refl ((κ₁ ◁ θ') ▷ κ₂)) rfl).symm (rcR_cj_splice_cj h R))

/-- A brick whiskered on the right by a 1-cell, spliced: the 1-cell moves into the rest. -/
private theorem dc_splice_wr {a b₁ b₂ c c' e : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c}
    (θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) (κ : c ⟶ c') (R : c' ⟶ e) :
    CastConj ((α_ f₁ f₂ (κ ≫ R)).inv ≫ θ ▷ (κ ≫ R) ≫ (α_ g₁ g₂ (κ ≫ R)).hom)
      ((α_ (f₁ ≫ f₂) κ R).inv ≫ (θ ▷ κ) ▷ R ≫ (α_ (g₁ ≫ g₂) κ R).hom) :=
  rcR_cj_splice_recast (CastConj.refl (θ ▷ κ)) rfl

/-- A cell conjugate to another dressed by two casts is conjugate to that other dressed by the inverse casts. -/
private theorem dc_undress {P P' Q Q' : B} (p : P' = P) (q : Q = Q') {s t : P ⟶ Q} (T : s ⟶ t) {s' t' : P' ⟶ Q'} (Φ : s' ⟶ t')
    (h : CastConj Φ ((eqToHom p ◁ T) ▷ eqToHom q)) : CastConj T (eqToHom p.symm ◁ (Φ ▷ eqToHom q.symm)) := by
  subst p q
  simp only [eqToHom_refl] at h ⊢
  have h' : CastConj Φ T := CastConj.trans (CastConj.trans (CastConj.id_whiskerLeft_castConj _) (CastConj.whiskerRight_id_castConj _)) h
  have k : CastConj ((𝟙 P' : P' ⟶ P') ◁ (Φ ▷ (𝟙 Q : Q ⟶ Q))) Φ :=
    CastConj.trans (CastConj.whiskerRight_id_castConj Φ) (CastConj.id_whiskerLeft_castConj _)
  exact CastConj.trans k.symm h'.symm

/-- `dc_splice_conj` for the dressing `κ₁ ◁ (θ' ▷ κ₂)`. -/
private theorem dc_splice_conj' {a a' b₁ b₂ c e : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c}
    {b₁' b₂' c'' : B} {f₁' : a' ⟶ b₁'} {f₂' : b₁' ⟶ c''} {g₁' : a' ⟶ b₂'} {g₂' : b₂' ⟶ c''}
    {θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂} {κ₁ : a ⟶ a'} {θ' : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} {κ₂ : c'' ⟶ c}
    (h : CastConj θ (κ₁ ◁ (θ' ▷ κ₂))) (R : c ⟶ e) :
    CastConj ((α_ f₁ f₂ R).inv ≫ θ ▷ R ≫ (α_ g₁ g₂ R).hom)
      (κ₁ ◁ ((α_ f₁' f₂' (κ₂ ≫ R)).inv ≫ θ' ▷ (κ₂ ≫ R) ≫ (α_ g₁' g₂' (κ₂ ≫ R)).hom)) :=
  CastConj.trans (CastConj.whiskerLeft κ₁ (dc_splice_wr θ' κ₂ R).symm)
    (CastConj.trans (rcR_cj_splice_whiskerLeft κ₁ (θ' ▷ κ₂) R) (rcR_cj_splice_cj h R))

/-- An identity on a tensor pair in the first slot, nested (strict). -/
private theorem dc_idpair (X Y : B) {Z W : B} (f : Z ⟶ W) :
    𝟙 (X ⊗ Y) ⊗ₘ f = eqToHom (tensorObj_assoc X Y Z) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ eqToHom (tensorObj_assoc X Y W).symm := by
  rw [← id_tensorHom_id, tensorHom_assoc]

/-- `f ⊗ 𝟙 Y` respelled along `Y = Y'` (strict). -/
private theorem dc_tensorHom_id_congr {X X' : B} (f : X ⟶ X') {Y Y' : B} (p : Y = Y') :
    f ⊗ₘ 𝟙 Y = eqToHom (congrArg (X ⊗ ·) p) ≫ (f ⊗ₘ 𝟙 Y') ≫ eqToHom (congrArg (X' ⊗ ·) p).symm := by
  subst p; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `𝟙 I ⊗ f` is `f` between the unit casts. -/
private theorem dc_unit_tensorHom {X X' : B} (f : X ⟶ X') :
    𝟙 (unitObj B) ⊗ₘ f = eqToHom (unit_tensorObj X) ≫ f ≫ eqToHom (unit_tensorObj X').symm := by
  have h := id_tensorHom_comp_lunit f
  rw [lunit_eqToHom, lunit_eqToHom, comp_eqToHom_iff] at h
  simpa only [Category.assoc] using h

/-- Five nested whiskers merged. -/
private theorem dc_ww5 {a₀ a₁ a₂ a₃ a₄ a₅ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅)
    {s t : a₅ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ u₅)))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ θ))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (CastConj.trans (CastConj.whiskerLeft u₂ (CastConj.trans (CastConj.whiskerLeft u₃
    (CastConj.whiskerLeft_whiskerLeft u₄ u₅ θ)) (CastConj.whiskerLeft_whiskerLeft u₃ _ θ))) (CastConj.whiskerLeft_whiskerLeft u₂ _ θ)))
    (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- Six nested whiskers merged. -/
private theorem dc_ww6 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅)
    (u₆ : a₅ ⟶ a₆) {s t : a₆ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ u₆))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ θ)))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww5 u₂ u₃ u₄ u₅ u₆ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- Seven nested whiskers merged. -/
private theorem dc_ww7 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅)
    (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) {s t : a₇ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ u₇)))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ θ))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww6 u₂ u₃ u₄ u₅ u₆ u₇ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 8 nested whiskers merged. -/
private theorem dc_ww8 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈)
    {s t : a₈ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈)))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (θ))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww7 u₂ u₃ u₄ u₅ u₆ u₇ u₈ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 9 nested whiskers merged. -/
private theorem dc_ww9 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈) (u₉ : a₈ ⟶ a₉)
    {s t : a₉ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈ ≫ (u₉))))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (u₉ ◁ (θ)))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww8 u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 10 nested whiskers merged. -/
private theorem dc_ww10 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈) (u₉ : a₈ ⟶ a₉) (u₁₀ : a₉ ⟶ a₁₀)
    {s t : a₁₀ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈ ≫ (u₉ ≫ (u₁₀)))))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (u₉ ◁ (u₁₀ ◁ (θ))))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww9 u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 11 nested whiskers merged. -/
private theorem dc_ww11 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈) (u₉ : a₈ ⟶ a₉) (u₁₀ : a₉ ⟶ a₁₀) (u₁₁ : a₁₀ ⟶ a₁₁)
    {s t : a₁₁ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈ ≫ (u₉ ≫ (u₁₀ ≫ (u₁₁))))))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (u₉ ◁ (u₁₀ ◁ (u₁₁ ◁ (θ)))))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww10 u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 12 nested whiskers merged. -/
private theorem dc_ww12 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈) (u₉ : a₈ ⟶ a₉) (u₁₀ : a₉ ⟶ a₁₀) (u₁₁ : a₁₀ ⟶ a₁₁) (u₁₂ : a₁₁ ⟶ a₁₂)
    {s t : a₁₂ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈ ≫ (u₉ ≫ (u₁₀ ≫ (u₁₁ ≫ (u₁₂)))))))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (u₉ ◁ (u₁₀ ◁ (u₁₁ ◁ (u₁₂ ◁ (θ))))))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww11 u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 13 nested whiskers merged. -/
private theorem dc_ww13 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈) (u₉ : a₈ ⟶ a₉) (u₁₀ : a₉ ⟶ a₁₀) (u₁₁ : a₁₀ ⟶ a₁₁) (u₁₂ : a₁₁ ⟶ a₁₂) (u₁₃ : a₁₂ ⟶ a₁₃)
    {s t : a₁₃ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈ ≫ (u₉ ≫ (u₁₀ ≫ (u₁₁ ≫ (u₁₂ ≫ (u₁₃))))))))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (u₉ ◁ (u₁₀ ◁ (u₁₁ ◁ (u₁₂ ◁ (u₁₃ ◁ (θ)))))))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww12 u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ u₁₃ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)

/-- 14 nested whiskers merged. -/
private theorem dc_ww14 {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ a₁₄ b : B} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) (u₇ : a₆ ⟶ a₇) (u₈ : a₇ ⟶ a₈) (u₉ : a₈ ⟶ a₉) (u₁₀ : a₉ ⟶ a₁₀) (u₁₁ : a₁₀ ⟶ a₁₁) (u₁₂ : a₁₁ ⟶ a₁₂) (u₁₃ : a₁₂ ⟶ a₁₃) (u₁₄ : a₁₃ ⟶ a₁₄)
    {s t : a₁₄ ⟶ b} (θ : s ⟶ t) :
    CastConj ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ (u₆ ≫ (u₇ ≫ (u₈ ≫ (u₉ ≫ (u₁₀ ≫ (u₁₁ ≫ (u₁₂ ≫ (u₁₃ ≫ (u₁₄)))))))))))))) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (u₇ ◁ (u₈ ◁ (u₉ ◁ (u₁₀ ◁ (u₁₁ ◁ (u₁₂ ◁ (u₁₃ ◁ (u₁₄ ◁ (θ))))))))))))))) :=
  CastConj.trans (CastConj.whiskerLeft u₁ (dc_ww13 u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ u₁₃ u₁₄ θ)) (CastConj.whiskerLeft_whiskerLeft u₁ _ θ)


/-! ### The eleven blocks: one sorted letter against four engine steps -/

/-- A Σ-pass `κ₁ ◁ Σ_{e,G} ▷ κ₂` lifted under the strand `x` (`tlComp₂₂`) is the Σ-pass of `𝟙 x ⊗ e` with the lifted dressings. -/
private theorem dc_nest_pass_hom (x : B) {X X' R R' Y Y' : B} (κ₁ : Y ⟶ X ⊗ R) (e : X ⟶ X') (G : R ⟶ R') (κ₂ : X' ⊗ R' ⟶ Y') :
    CastConj (tlComp₂₂ x (whiskerLeftIso κ₁ (whiskerRightIso (blockInterchange e G) κ₂))).hom
      (((𝟙 x ⊗ₘ κ₁) ≫ eqToHom (tensorObj_assoc x X R).symm) ◁
        ((blockInterchange (𝟙 x ⊗ₘ e) G).hom ▷ (eqToHom (tensorObj_assoc x X' R') ≫ (𝟙 x ⊗ₘ κ₂)))) := by
  have h1 := (tlComp₂₂_castConj_tlWhisk x (whiskerLeftIso κ₁ (whiskerRightIso (blockInterchange e G) κ₂))).symm
  rw [tlWhisk_whiskerLeftIso, tlWhisk_whiskerRightIso] at h1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h1
  refine CastConj.trans ?_ h1
  refine CastConj.cast_left (isCast_tensorLeftComp _ _ _).inv (CastConj.cast_right ?_ (isCast_tensorLeftComp _ _ _))
  refine dc_trans_right ?_ (CastConj.whiskerLeft_whiskerLeft _ _ _)
  refine CastConj.whiskerLeft _ ?_
  refine CastConj.cast_left (isCast_tensorLeftComp _ _ _).inv (CastConj.cast_right ?_ (isCast_tensorLeftComp _ _ _))
  exact CastConj.trans (CastConj.whiskerLeft _ (CastConj.whiskerRight_whiskerRight _ _ _).symm)
    (CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _).symm ((dc_undress _ _ _ _ (dc_nest_hom x e G)).whiskerRight _))

/-- The source carry under the strand `x` in Σ-form: `Σ_{𝟙 x ⊗ S, E}` with the lifted unit and associator dressings. -/
private theorem dc_under_src (x : B) {z₁ z₂ R R' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    CastConj (tlComp₂₂ x (srcBottomPast S E)).hom
      (((𝟙 x ⊗ₘ lunitInv R) ≫ eqToHom (tensorObj_assoc x (unitObj B) R).symm) ◁
        ((blockInterchange (𝟙 x ⊗ₘ S) E).hom ▷ (eqToHom (tensorObj_assoc x (z₁ ⊗ z₂) R') ≫ (𝟙 x ⊗ₘ assoc z₁ z₂ R')))) :=
  CastConj.trans (dc_nest_pass_hom x (lunitInv R) S E (assoc z₁ z₂ R'))
    (CastConj.tlComp₂₂_congr x (σ := whiskerLeftIso (lunitInv R) (whiskerRightIso (blockInterchange S E) (assoc z₁ z₂ R')))
      (xrs_castConj_srcBottomPast S E)).symm

/-- The sink carry under the strand `x` in Σ-form: `Σ_{𝟙 x ⊗ F, E}` with the lifted associator and unit dressings. -/
private theorem dc_under_sink (x : B) {y₁ y₂ R R' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    CastConj (tlComp₂₂ x (sinkBottomPast F E)).hom
      (((𝟙 x ⊗ₘ assocInv y₁ y₂ R) ≫ eqToHom (tensorObj_assoc x (y₁ ⊗ y₂) R).symm) ◁
        ((blockInterchange (𝟙 x ⊗ₘ F) E).hom ▷ (eqToHom (tensorObj_assoc x (unitObj B) R') ≫ (𝟙 x ⊗ₘ lunit R')))) :=
  CastConj.trans (dc_nest_pass_hom x (assocInv y₁ y₂ R) F E (lunit R'))
    (CastConj.tlComp₂₂_congr x (σ := whiskerLeftIso (assocInv y₁ y₂ R) (whiskerRightIso (blockInterchange F E) (lunit R')))
      (xrs_castConj_sinkBottomPast F E)).symm

/-- The frame of the first block of the sorted word (no prefix) is a splice. -/
private theorem dc_frame_top {b₁ b₂ c : B} {f₁ : unitObj B ⊗ unitObj B ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : unitObj B ⊗ unitObj B ⟶ b₂}
    {g₂ : b₂ ⟶ c} (Φ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) (R : c ⟶ unitObj B ⊗ unitObj B) :
    CastConj (lunitInv (unitObj B) ◁ ((Φ ▷ R) ▷ runit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((α_ f₁ f₂ (R ≫ runit (unitObj B))).inv ≫ Φ ▷ (R ≫ runit (unitObj B)) ≫
        (α_ g₁ g₂ (R ≫ runit (unitObj B))).hom)) :=
  CastConj.whiskerLeft _ (CastConj.trans (bsb_splice_of_whiskerRight Φ _) (CastConj.whiskerRight_whiskerRight Φ R _).symm)

/-- A splice with the empty rest is the brick. -/
private theorem dc_sp_id {a b₁ b₂ c : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c} (θ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) :
    CastConj ((α_ f₁ f₂ (𝟙 c)).inv ≫ θ ▷ 𝟙 c ≫ (α_ g₁ g₂ (𝟙 c)).hom) θ :=
  CastConj.cast_left (IsCastIso.associator _ _ _).inv
    (CastConj.cast_right (CastConj.whiskerRight_id_castConj θ) (IsCastIso.associator _ _ _))

/-- A splice of a cast is a cast. -/
private theorem dc_isCast_sp {a b₁ b₂ c e : B} {f₁ : a ⟶ b₁} {f₂ : b₁ ⟶ c} {g₁ : a ⟶ b₂} {g₂ : b₂ ⟶ c} {Φ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    (hΦ : IsCast Φ) (R : c ⟶ e) : IsCast ((α_ f₁ f₂ R).inv ≫ Φ ▷ R ≫ (α_ g₁ g₂ R).hom) :=
  IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight hΦ _) (IsCastIso.associator _ _ _))

-- BLOCKS-BEGIN (generated by lean/.sandbox/G3/residues/R/tools/gen_bss_blocks.py)

/-- `S` placed under the strands `A ⊗ d` of `Q'` (the sources `Cc`, the cups `Ca`, `C7`, the sink `C2` pass it there). -/
def rcR_bssChainAd (d : TwoDualizableData A) (M _N _P : A ⟶ A) : Chain (A ⊗ d.dual) (A ⊗ d.dual) :=
  .cons (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev))) (.cons (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))
    (.cons (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ braid A d.dual)) (.single (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))))

/-- `S` placed under the strand `d` of `Q'` (the boxes `N`, `P` pass it there; the sources `Eb`, `E8` and the sink `Ed` under `A`). -/
def rcR_bssChainD (d : TwoDualizableData A) (M _N _P : A ⟶ A) : Chain d.dual d.dual :=
  .cons (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.coev)) (.cons (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))
    (.cons (𝟙 d.dual ⊗ₘ braid A d.dual) (.single ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))

/-- `Ey`'s letter of `Q'`. -/
abbrev rcR_bssQl1 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : unitObj B ⟶ d.dual ⊗ A :=
  d.evDual

/-- The tail of `Q'` after `Ey`: `bp Eb Ca N Cc Ed E8 C7 P C2`. -/
def rcR_bssQ2 (d : TwoDualizableData A) (_M N P : A ⟶ A) : Chain (d.dual ⊗ A) (unitObj B) :=
  .cons (braid d.dual A) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (N ⊗ₘ 𝟙 d.dual) (.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual)))))))))

/-- **Block 1**: the sorted letter `Σ_{Ey, S}` framed in the sorted word is the four engine steps 1–4: `Ey` carried past the bare `S`
(the sink-source swap, two carries, the empty pass), each the carry of the uniform family up to unit casts in the rests. -/
theorem rcR_bss_block1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ (((bssSortedPass (rcR_bssQl1 d M N P) (rcR_bssChainS d M N P)).hom ▷
        ((rcR_bssQ2 d M N P).tr (unitObj B)).comp) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep1 d M N P).hom ≫ ((rcRblockSwapOpStep2 d M N P).hom ≫ ((rcRblockSwapOpStep3 d M N P).hom ≫ (rcRblockSwapOpStep4 d M N P).hom))) := by
  -- (θ0) the four steps are the source steps of `Ey` past `S` itself, up to the end bricks (steps 1 and 4) and the rests
  have hsteps : CastConj (srcSteps d.evDual (rcR_bssChainS d M N P)
        (assocInv d.dual A (unitObj B) ≫ ((rcR_bssQ2 d M N P).tr (unitObj B)).comp ≫ runit (unitObj B)))
      ((((rcRblockSwapOpStep1 d M N P).hom ≫ (rcRblockSwapOpStep2 d M N P).hom) ≫ (rcRblockSwapOpStep3 d M N P).hom) ≫ (rcRblockSwapOpStep4 d M N P).hom) := by
    simp only [rcRblockSwapOpStep1, rcRblockSwapOpStep2, rcRblockSwapOpStep3, rcRblockSwapOpStep4, srcSteps, rcR_bssChainS, Chain.compR,
      Chain.tl, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
    refine CastConj.comp (CastConj.whiskerLeft _ (CastConj.comp (CastConj.whiskerLeft _ (CastConj.comp (CastConj.whiskerLeft _ ?_) ?_)) ?_)) ?_
    · -- step 1: the sink-source swap is the carry of `Ey` past `ev` (both are `Σ_{Ey, ev}` between unit casts)
      refine dc_trans_right ?_ (dc_splice_conj' (castConj_sinkSrcSwapAbove d.ev d.evDual).symm _)
      refine CastConj.trans ?_ (dc_splice_conj' (xrs_castConj_srcBottomPast d.evDual d.ev).symm _)
      exact CastConj.whiskerLeft _ (rcR_cj_splice _ (by
        simp only [rcR_bssQ2, Chain.tr, Chain.comp, id_tensorHom_comp, tensorHom_id_unit_eq, runit_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
          assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Category.comp_id, Category.assoc]))
    · exact rcR_cj_splice _ (by
        simp only [rcR_bssQ2, Chain.tr, Chain.comp, id_tensorHom_comp, tensorHom_id_unit_eq, runit_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
          assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Category.comp_id, Category.assoc])
    · exact rcR_cj_splice _ (by
        simp only [rcR_bssQ2, Chain.tr, Chain.comp, id_tensorHom_comp, tensorHom_id_unit_eq, runit_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
          assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Category.comp_id, Category.assoc])
    · -- step 4: the empty pass is the carry of `Ey` past `coev` (the same Σ-form)
      refine dc_trans_right ?_ (dc_splice_conj' (xrs_castConj_srcEmptyPast d.coev d.evDual).symm _)
      refine CastConj.trans ?_ (dc_splice_conj' (xrs_castConj_srcBottomPast d.evDual d.coev).symm _)
      exact CastConj.whiskerLeft _ (rcR_cj_splice _ (by
        simp only [rcR_bssQ2, Chain.tr, Chain.comp, id_tensorHom_comp, tensorHom_id_unit_eq, runit_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
          assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Category.comp_id, Category.assoc]))
  simp only [Category.assoc] at hsteps
  refine dc_trans_right ?_ hsteps.symm
  -- (θ1) one carry past `S`
  refine dc_trans_right ?_ (srcSteps_castConj d.evDual (rcR_bssChainS d M N P) _).symm
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (dc_splice_conj' (xrs_castConj_srcBottomPast d.evDual _).symm _)
  -- (W) the frame of the first block is a splice of `Σ_{Ey, S}`; the rests agree up to casts
  refine CastConj.trans ?_ (dc_frame_top _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  exact CastConj.whiskerLeft _ (rcR_cj_splice _ (by
    simp only [rcR_bssQ2, Chain.tr, Chain.comp, id_tensorHom_comp, tensorHom_id_unit_eq, runit_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
          assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Category.comp_id, Category.assoc]))

/-- `bp`'s letter of `Q'`. -/
abbrev rcR_bssQl2 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : d.dual ⊗ A ⟶ A ⊗ d.dual :=
  braid d.dual A

/-- The tail of `Q'` after `bp`: `Eb Ca N Cc Ed E8 C7 P C2`. -/
def rcR_bssQ3 (d : TwoDualizableData A) (_M N P : A ⟶ A) : Chain (A ⊗ d.dual) (unitObj B) :=
  .cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (N ⊗ₘ 𝟙 d.dual) (.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual))))))))

/-- The letters of `Q'` before `bp` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK2 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (d.dual ⊗ A) ⊗ unitObj B :=
  (d.evDual ⊗ₘ 𝟙 (unitObj B))

/-- **Block 2**: the sorted letter `Σ_{bp, S}` framed in the sorted word is the four engine steps 5–8: both sides are casts (the
interchanger of a braid is a cast, and so are the engine's cross bricks and transports), between the same 1-cells. -/
theorem rcR_bss_block2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK2 d M N P ◁ ((bssSortedPass (rcR_bssQl2 d M N P) (rcR_bssChainS d M N P)).hom ▷
        ((rcR_bssQ3 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep5 d M N P).hom ≫ ((rcRblockSwapOpStep6 d M N P).hom ≫ ((rcRblockSwapOpStep7 d M N P).hom ≫ (rcRblockSwapOpStep8 d M N P).hom))) := by
  rw [← blockInterchange_eq_bssSortedPass]
  refine rcR_cj_of_casts (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerLeft _
    (IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _)) _)) ?_ ?_
  · simp only [rcRblockSwapOpStep5, rcRblockSwapOpStep6, rcRblockSwapOpStep7, rcRblockSwapOpStep8, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom]
    refine IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (dc_isCast_sp (isCast_crossTopSinkPast_braid _) _)))))
      (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (dc_isCast_sp ?_ _)))) (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (dc_isCast_sp ?_ _)))
        (IsCast.whiskerLeft _ (dc_isCast_sp (isCast_crossTopInsert_braid _).inv _))))
    · unfold rcRblockSwapOpAux1; exact Word.transport_isCast _ _
    · unfold rcRblockSwapOpAux2; exact Word.transport_isCast _ _
  · simp only [rcRblockSwapOpWord4, rcR_bssK2, rcR_bssQ3, rcR_bssChainS, Chain.tr, Chain.comp, id_tensorHom_comp, dc_idpair, tensorHom_id_unit_eq,
      lunitInv_eqToHom, lunit_eqToHom, runit_eqToHom, runitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]

/-- `Eb`'s letter of `Q'`. -/
abbrev rcR_bssQl3 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)

/-- The tail of `Q'` after `Eb`: `Ca N Cc Ed E8 C7 P C2`. -/
def rcR_bssQ4 (d : TwoDualizableData A) (_M N P : A ⟶ A) : Chain (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (unitObj B) :=
  .cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (N ⊗ₘ 𝟙 d.dual) (.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual)))))))

/-- The letters of `Q'` before `Eb` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK3 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ d.dual) ⊗ unitObj B :=
  ((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 3**: the sorted letter `Σ_{Eb, S}` framed in the sorted word is the four engine steps 9–12. -/
theorem rcR_bss_block3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK3 d M N P ◁ ((bssSortedPass (rcR_bssQl3 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ4 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep9 d M N P).hom ≫ ((rcRblockSwapOpStep10 d M N P).hom ≫ ((rcRblockSwapOpStep11 d M N P).hom ≫ (rcRblockSwapOpStep12 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's src steps of `Eb` past the placed block under `A`
  have hsteps : (rcRblockSwapOpStep9 d M N P).hom ≫ ((rcRblockSwapOpStep10 d M N P).hom ≫ ((rcRblockSwapOpStep11 d M N P).hom ≫ (rcRblockSwapOpStep12 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ (srcStepsUnder A d.evDual (rcR_bssChainD d M N P) (rcR_bssQ4 d M N P).comp)) := by
    simp only [rcRblockSwapOpStep9, rcRblockSwapOpStep10, rcRblockSwapOpStep11, rcRblockSwapOpStep12, srcStepsUnder, rcR_bssChainD, rcR_bssQ4, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((srcStepsUnder_castConj A d.evDual (rcR_bssChainD d M N P) _).symm)))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (dc_under_src A d.evDual _) _)))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainD d M N P).comp (𝟙 (d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainD, Chain.comp, pentRS, id_tensorHom_comp, runitInv_eqToHom, runit_eqToHom,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom (𝟙 A ⊗ₘ d.evDual) (tensorObj_unit _) (tensorObj_unit _) hc) _))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom (𝟙 A ⊗ₘ d.evDual) (d.dual) (pentRS d M N P)) _)))))
  -- (θ5) the first slot is `Eb`'s letter
  have hq : HEq ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 (d.dual)) (rcR_bssQl3 d M N P) :=
    dc_heq_of_conj (by simp only [tensorObj_unit]) (by simp only [tensorObj_assoc]) (by
      simp only [rcR_bssQl3, id_tensorHom_comp, id_tensorHom_eqToHom, tensorHom_assoc, lunitInv_eqToHom, assoc_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_fst_hom (pentRS d M N P) (by simp only [tensorObj_unit]) (by simp only [tensorObj_assoc]) hq) _))))))
  -- (W) the frame of the block is a splice of `Σ_{Eb, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww6 _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK3, id_tensorHom_eqToHom, tensorHom_id_unit_eq, lunitInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ4, id_tensorHom_eqToHom, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `Ca`'s letter of `Q'`. -/
abbrev rcR_bssQl4 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)

/-- The tail of `Q'` after `Ca`: `N Cc Ed E8 C7 P C2`. -/
def rcR_bssQ5 (d : TwoDualizableData A) (_M N P : A ⟶ A) : Chain (A ⊗ d.dual) (unitObj B) :=
  .cons (N ⊗ₘ 𝟙 d.dual) (.cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual))))))

/-- The letters of `Q'` before `Ca` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK4 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ unitObj B :=
  (((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 4**: the sorted letter `Σ_{Ca, S}` framed in the sorted word is the four engine steps 13–16. -/
theorem rcR_bss_block4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK4 d M N P ◁ ((bssSortedPass (rcR_bssQl4 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ5 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep13 d M N P).hom ≫ ((rcRblockSwapOpStep14 d M N P).hom ≫ ((rcRblockSwapOpStep15 d M N P).hom ≫ (rcRblockSwapOpStep16 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's sink steps of `Ca` past the placed block
  have hsteps : (rcRblockSwapOpStep13 d M N P).hom ≫ ((rcRblockSwapOpStep14 d M N P).hom ≫ ((rcRblockSwapOpStep15 d M N P).hom ≫ (rcRblockSwapOpStep16 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (sinkSteps d.coevDual (rcR_bssChainAd d M N P) (rcR_bssQ5 d M N P).comp))) := by
    simp only [rcRblockSwapOpStep13, rcRblockSwapOpStep14, rcRblockSwapOpStep15, rcRblockSwapOpStep16, sinkSteps, rcR_bssChainAd, rcR_bssQ5, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((sinkSteps_castConj d.coevDual (rcR_bssChainAd d M N P) _).symm))))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (xrs_castConj_sinkBottomPast d.coevDual _).symm _))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainAd d M N P).comp (𝟙 (A ⊗ d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainAd, Chain.comp, pentRS, id_tensorHom_comp, dc_idpair, runitInv_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
        eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom d.coevDual (tensorObj_unit _) (tensorObj_unit _) hc) _)))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom d.coevDual (A ⊗ d.dual) (pentRS d M N P)) _))))))
  -- (θ5) the first slot is `Ca`'s letter
  have hq : HEq (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) (rcR_bssQl4 d M N P) :=
    dc_heq_of_conj (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) (by
      simp only [rcR_bssQl4, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_fst_hom (pentRS d M N P) (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) hq) _)))))))
  -- (W) the frame of the block is a splice of `Σ_{Ca, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww7 _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK4, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ5, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `N`'s letter of `Q'`. -/
abbrev rcR_bssQl5 (d : TwoDualizableData A) (_M N _P : A ⟶ A) : A ⊗ d.dual ⟶ A ⊗ d.dual :=
  N ⊗ₘ 𝟙 d.dual

/-- The tail of `Q'` after `N`: `Cc Ed E8 C7 P C2`. -/
def rcR_bssQ6 (d : TwoDualizableData A) (_M _N P : A ⟶ A) : Chain (A ⊗ d.dual) (unitObj B) :=
  .cons (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) (.cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual)))))

/-- The letters of `Q'` before `N` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK5 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ d.dual) ⊗ unitObj B :=
  ((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 5**: the sorted letter `Σ_{N, S}` framed in the sorted word is the four engine steps 17–20. -/
theorem rcR_bss_block5 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK5 d M N P ◁ ((bssSortedPass (rcR_bssQl5 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ6 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep17 d M N P).hom ≫ ((rcRblockSwapOpStep18 d M N P).hom ≫ ((rcRblockSwapOpStep19 d M N P).hom ≫ (rcRblockSwapOpStep20 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's box steps of `N` past the placed block
  have hsteps : (rcRblockSwapOpStep17 d M N P).hom ≫ ((rcRblockSwapOpStep18 d M N P).hom ≫ ((rcRblockSwapOpStep19 d M N P).hom ≫ (rcRblockSwapOpStep20 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (boxSteps N (rcR_bssChainD d M N P) (rcR_bssQ6 d M N P).comp)))) := by
    simp only [rcRblockSwapOpStep17, rcRblockSwapOpStep18, rcRblockSwapOpStep19, rcRblockSwapOpStep20, boxSteps, rcR_bssChainD, rcR_bssQ6, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((boxSteps_castConj N (rcR_bssChainD d M N P) _).symm)))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainD d M N P).comp (𝟙 (d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainD, Chain.comp, pentRS, id_tensorHom_comp, runitInv_eqToHom, runit_eqToHom,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom N (tensorObj_unit _) (tensorObj_unit _) hc) _)))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom N (d.dual) (pentRS d M N P)) _))))))
  -- (W) the frame of the block is a splice of `Σ_{N, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww6 _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK5, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ6, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `Cc`'s letter of `Q'`. -/
abbrev rcR_bssQl6 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)

/-- The tail of `Q'` after `Cc`: `Ed E8 C7 P C2`. -/
def rcR_bssQ7 (d : TwoDualizableData A) (_M _N P : A ⟶ A) : Chain (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (unitObj B) :=
  .cons (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) (.cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual))))

/-- The letters of `Q'` before `Cc` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK6 (d : TwoDualizableData A) (_M N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ d.dual) ⊗ unitObj B :=
  (((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 6**: the sorted letter `Σ_{Cc, S}` framed in the sorted word is the four engine steps 21–24. -/
theorem rcR_bss_block6 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK6 d M N P ◁ ((bssSortedPass (rcR_bssQl6 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ7 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep21 d M N P).hom ≫ ((rcRblockSwapOpStep22 d M N P).hom ≫ ((rcRblockSwapOpStep23 d M N P).hom ≫ (rcRblockSwapOpStep24 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's src steps of `Cc` past the placed block
  have hsteps : (rcRblockSwapOpStep21 d M N P).hom ≫ ((rcRblockSwapOpStep22 d M N P).hom ≫ ((rcRblockSwapOpStep23 d M N P).hom ≫ (rcRblockSwapOpStep24 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (srcSteps d.coev (rcR_bssChainAd d M N P) (rcR_bssQ7 d M N P).comp))))) := by
    simp only [rcRblockSwapOpStep21, rcRblockSwapOpStep22, rcRblockSwapOpStep23, rcRblockSwapOpStep24, srcSteps, rcR_bssChainAd, rcR_bssQ7, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((srcSteps_castConj d.coev (rcR_bssChainAd d M N P) _).symm))))))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (xrs_castConj_srcBottomPast d.coev _).symm _))))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainAd d M N P).comp (𝟙 (A ⊗ d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainAd, Chain.comp, pentRS, id_tensorHom_comp, dc_idpair, runitInv_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
        eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom d.coev (tensorObj_unit _) (tensorObj_unit _) hc) _)))))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom d.coev (A ⊗ d.dual) (pentRS d M N P)) _))))))))
  -- (θ5) the first slot is `Cc`'s letter
  have hq : HEq (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) (rcR_bssQl6 d M N P) :=
    dc_heq_of_conj (by simp only [unit_tensorObj]) (by simp only [tensorObj_assoc]) (by
      simp only [rcR_bssQl6, lunitInv_eqToHom, assoc_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_fst_hom (pentRS d M N P) (by simp only [unit_tensorObj]) (by simp only [tensorObj_assoc]) hq) _)))))))))
  -- (W) the frame of the block is a splice of `Σ_{Cc, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww9 _ _ _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK6, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ7, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `Ed`'s letter of `Q'`. -/
abbrev rcR_bssQl7 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)

/-- The tail of `Q'` after `Ed`: `E8 C7 P C2`. -/
def rcR_bssQ8 (d : TwoDualizableData A) (_M _N P : A ⟶ A) : Chain (A ⊗ d.dual) (unitObj B) :=
  .cons (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) (.cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual)))

/-- The letters of `Q'` before `Ed` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK7 (d : TwoDualizableData A) (_M N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ unitObj B :=
  ((((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B))) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 7**: the sorted letter `Σ_{Ed, S}` framed in the sorted word is the four engine steps 25–28. -/
theorem rcR_bss_block7 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK7 d M N P ◁ ((bssSortedPass (rcR_bssQl7 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ8 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep25 d M N P).hom ≫ ((rcRblockSwapOpStep26 d M N P).hom ≫ ((rcRblockSwapOpStep27 d M N P).hom ≫ (rcRblockSwapOpStep28 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's sink steps of `Ed` past the placed block under `A`
  have hsteps : (rcRblockSwapOpStep25 d M N P).hom ≫ ((rcRblockSwapOpStep26 d M N P).hom ≫ ((rcRblockSwapOpStep27 d M N P).hom ≫ (rcRblockSwapOpStep28 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ (sinkStepsUnder A d.ev (rcR_bssChainD d M N P) (rcR_bssQ8 d M N P).comp)))))) := by
    simp only [rcRblockSwapOpStep25, rcRblockSwapOpStep26, rcRblockSwapOpStep27, rcRblockSwapOpStep28, sinkStepsUnder, rcR_bssChainD, rcR_bssQ8, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((sinkStepsUnder_castConj A d.ev (rcR_bssChainD d M N P) _).symm)))))))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (dc_under_sink A d.ev _) _)))))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainD d M N P).comp (𝟙 (d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainD, Chain.comp, pentRS, id_tensorHom_comp, runitInv_eqToHom, runit_eqToHom,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom (𝟙 A ⊗ₘ d.ev) (tensorObj_unit _) (tensorObj_unit _) hc) _))))))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom (𝟙 A ⊗ₘ d.ev) (d.dual) (pentRS d M N P)) _)))))))))
  -- (θ5) the first slot is `Ed`'s letter
  have hq : HEq ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 (d.dual)) (rcR_bssQl7 d M N P) :=
    dc_heq_of_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_unit]) (by
      simp only [rcR_bssQl7, id_tensorHom_comp, id_tensorHom_eqToHom, tensorHom_assoc, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_fst_hom (pentRS d M N P) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_unit]) hq) _))))))))))
  -- (W) the frame of the block is a splice of `Σ_{Ed, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww10 _ _ _ _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK7, id_tensorHom_eqToHom, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ8, id_tensorHom_eqToHom, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `E8`'s letter of `Q'`. -/
abbrev rcR_bssQl8 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)

/-- The tail of `Q'` after `E8`: `C7 P C2`. -/
def rcR_bssQ9 (d : TwoDualizableData A) (_M _N P : A ⟶ A) : Chain (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (unitObj B) :=
  .cons (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) (.cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual))

/-- The letters of `Q'` before `E8` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK8 (d : TwoDualizableData A) (_M N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ d.dual) ⊗ unitObj B :=
  (((((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B))) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 8**: the sorted letter `Σ_{E8, S}` framed in the sorted word is the four engine steps 29–32. -/
theorem rcR_bss_block8 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK8 d M N P ◁ ((bssSortedPass (rcR_bssQl8 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ9 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep29 d M N P).hom ≫ ((rcRblockSwapOpStep30 d M N P).hom ≫ ((rcRblockSwapOpStep31 d M N P).hom ≫ (rcRblockSwapOpStep32 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's src steps of `E8` past the placed block under `A`
  have hsteps : (rcRblockSwapOpStep29 d M N P).hom ≫ ((rcRblockSwapOpStep30 d M N P).hom ≫ ((rcRblockSwapOpStep31 d M N P).hom ≫ (rcRblockSwapOpStep32 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ (srcStepsUnder A d.evDual (rcR_bssChainD d M N P) (rcR_bssQ9 d M N P).comp))))))) := by
    simp only [rcRblockSwapOpStep29, rcRblockSwapOpStep30, rcRblockSwapOpStep31, rcRblockSwapOpStep32, srcStepsUnder, rcR_bssChainD, rcR_bssQ9, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((srcStepsUnder_castConj A d.evDual (rcR_bssChainD d M N P) _).symm))))))))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (dc_under_src A d.evDual _) _))))))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainD d M N P).comp (𝟙 (d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainD, Chain.comp, pentRS, id_tensorHom_comp, runitInv_eqToHom, runit_eqToHom,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom (𝟙 A ⊗ₘ d.evDual) (tensorObj_unit _) (tensorObj_unit _) hc) _)))))))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom (𝟙 A ⊗ₘ d.evDual) (d.dual) (pentRS d M N P)) _))))))))))
  -- (θ5) the first slot is `E8`'s letter
  have hq : HEq ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 (d.dual)) (rcR_bssQl8 d M N P) :=
    dc_heq_of_conj (by simp only [tensorObj_unit]) (by simp only [tensorObj_assoc]) (by
      simp only [rcR_bssQl8, id_tensorHom_comp, id_tensorHom_eqToHom, tensorHom_assoc, lunitInv_eqToHom, assoc_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_fst_hom (pentRS d M N P) (by simp only [tensorObj_unit]) (by simp only [tensorObj_assoc]) hq) _)))))))))))
  -- (W) the frame of the block is a splice of `Σ_{E8, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww11 _ _ _ _ _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK8, id_tensorHom_eqToHom, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ9, id_tensorHom_eqToHom, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `C7`'s letter of `Q'`. -/
abbrev rcR_bssQl9 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)

/-- The tail of `Q'` after `C7`: `P C2`. -/
def rcR_bssQ10 (d : TwoDualizableData A) (_M _N P : A ⟶ A) : Chain (A ⊗ d.dual) (unitObj B) :=
  .cons (P ⊗ₘ 𝟙 d.dual) (.single d.coevDual)

/-- The letters of `Q'` before `C7` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK9 (d : TwoDualizableData A) (_M N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ unitObj B :=
  ((((((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B))) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 9**: the sorted letter `Σ_{C7, S}` framed in the sorted word is the four engine steps 33–36. -/
theorem rcR_bss_block9 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK9 d M N P ◁ ((bssSortedPass (rcR_bssQl9 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ10 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep33 d M N P).hom ≫ ((rcRblockSwapOpStep34 d M N P).hom ≫ ((rcRblockSwapOpStep35 d M N P).hom ≫ (rcRblockSwapOpStep36 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's sink steps of `C7` past the placed block
  have hsteps : (rcRblockSwapOpStep33 d M N P).hom ≫ ((rcRblockSwapOpStep34 d M N P).hom ≫ ((rcRblockSwapOpStep35 d M N P).hom ≫ (rcRblockSwapOpStep36 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ (sinkSteps d.coevDual (rcR_bssChainAd d M N P) (rcR_bssQ10 d M N P).comp)))))))) := by
    simp only [rcRblockSwapOpStep33, rcRblockSwapOpStep34, rcRblockSwapOpStep35, rcRblockSwapOpStep36, sinkSteps, rcR_bssChainAd, rcR_bssQ10, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((sinkSteps_castConj d.coevDual (rcR_bssChainAd d M N P) _).symm)))))))))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (xrs_castConj_sinkBottomPast d.coevDual _).symm _)))))))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainAd d M N P).comp (𝟙 (A ⊗ d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainAd, Chain.comp, pentRS, id_tensorHom_comp, dc_idpair, runitInv_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
        eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom d.coevDual (tensorObj_unit _) (tensorObj_unit _) hc) _))))))))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom d.coevDual (A ⊗ d.dual) (pentRS d M N P)) _)))))))))))
  -- (θ5) the first slot is `C7`'s letter
  have hq : HEq (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) (rcR_bssQl9 d M N P) :=
    dc_heq_of_conj (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) (by
      simp only [rcR_bssQl9, assocInv_eqToHom, lunit_eqToHom, eqToHom_trans, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_fst_hom (pentRS d M N P) (by simp only [tensorObj_assoc]) (by simp only [unit_tensorObj]) hq) _))))))))))))
  -- (W) the frame of the block is a splice of `Σ_{C7, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww12 _ _ _ _ _ _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK9, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ10, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, lunit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc])))

/-- `P`'s letter of `Q'`. -/
abbrev rcR_bssQl10 (d : TwoDualizableData A) (_M _N P : A ⟶ A) : A ⊗ d.dual ⟶ A ⊗ d.dual :=
  P ⊗ₘ 𝟙 d.dual

/-- The tail of `Q'` after `P`: `C2`. -/
def rcR_bssQ11 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : Chain (A ⊗ d.dual) (unitObj B) :=
  .single d.coevDual

/-- The letters of `Q'` before `P` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK10 (d : TwoDualizableData A) (_M N _P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ d.dual) ⊗ unitObj B :=
  (((((((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B))) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 10**: the sorted letter `Σ_{P, S}` framed in the sorted word is the four engine steps 37–40. -/
theorem rcR_bss_block10 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK10 d M N P ◁ ((bssSortedPass (rcR_bssQl10 d M N P) (rcR_bssChainS d M N P)).hom ▷ ((rcR_bssQ11 d M N P).tr (unitObj B)).comp)) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep37 d M N P).hom ≫ ((rcRblockSwapOpStep38 d M N P).hom ≫ ((rcRblockSwapOpStep39 d M N P).hom ≫ (rcRblockSwapOpStep40 d M N P).hom))) := by
  -- (θ0) the four steps are the engine's box steps of `P` past the placed block
  have hsteps : (rcRblockSwapOpStep37 d M N P).hom ≫ ((rcRblockSwapOpStep38 d M N P).hom ≫ ((rcRblockSwapOpStep39 d M N P).hom ≫ (rcRblockSwapOpStep40 d M N P).hom)) =
      d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ (boxSteps P (rcR_bssChainD d M N P) (rcR_bssQ11 d M N P).comp))))))))) := by
    simp only [rcRblockSwapOpStep37, rcRblockSwapOpStep38, rcRblockSwapOpStep39, rcRblockSwapOpStep40, boxSteps, rcR_bssChainD, rcR_bssQ11, Chain.compR, Chain.comp, Chain.tl, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hsteps]
  -- (θ1) one carry past the placed block
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((boxSteps_castConj P (rcR_bssChainD d M N P) _).symm))))))))))
  -- (θ3) the placed block is `𝟙 Z ⊗ S`
  have hc : HEq (rcR_bssChainD d M N P).comp (𝟙 (d.dual) ⊗ₘ pentRS d M N P) :=
    dc_heq_of_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (by
      simp only [rcR_bssChainD, Chain.comp, pentRS, id_tensorHom_comp, runitInv_eqToHom, runit_eqToHom,
        Category.assoc])
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_bI_snd_hom P (tensorObj_unit _) (tensorObj_unit _) hc) _))))))))))
  -- (θ4) the strands `Z` into the first slot
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj (dc_mid_hom P (d.dual) (pentRS d M N P)) _)))))))))))
  -- (W) the frame of the block is a splice of `Σ_{P, S}`
  refine CastConj.trans ?_ (bsb_frame_splice _ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  -- the whiskers collected: the prefixes agree (unit casts), the rests agree (unit and associator casts)
  exact CastConj.trans (dc_ww11 _ _ _ _ _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK10, tensorHom_id_unit_eq, lunitInv_eqToHom, assocInv_eqToHom, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by
      simp only [rcR_bssQ11, Chain.tr, Chain.comp, tensorHom_id_unit_eq, runit_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.comp_id, Category.assoc])))

/-- `C2`'s letter of `Q'`. -/
abbrev rcR_bssQl11 (d : TwoDualizableData A) (_M _N _P : A ⟶ A) : A ⊗ d.dual ⟶ unitObj B :=
  d.coevDual

/-- The letters of `Q'` before `C2` on the strand `I`, as the ladder composes them. -/
abbrev rcR_bssK11 (d : TwoDualizableData A) (_M N P : A ⟶ A) : unitObj B ⊗ unitObj B ⟶ (A ⊗ d.dual) ⊗ unitObj B :=
  ((((((((((d.evDual ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid d.dual A) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((N ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B))) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ⊗ₘ 𝟙 (unitObj B))) ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 (unitObj B)))

/-- **Block 11**: the sorted letter `Σ_{C2, S}` framed in the sorted word is the four engine steps 41–44: `C2` carried past `S`, which it
leaves bare (the empty top pass, two carries, the inverse sink-source swap), each the carry of the uniform family behind the cast
`𝟙 A ⊗ R^•_d`. -/
theorem rcR_bss_block11 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (lunitInv (unitObj B) ◁ ((rcR_bssK11 d M N P ◁ (bssSortedPass (rcR_bssQl11 d M N P) (rcR_bssChainS d M N P)).hom) ▷ runit (unitObj B)))
      ((rcRblockSwapOpStep41 d M N P).hom ≫ ((rcRblockSwapOpStep42 d M N P).hom ≫ ((rcRblockSwapOpStep43 d M N P).hom ≫ (rcRblockSwapOpStep44 d M N P).hom))) := by
  -- (θ0) under the ten letters before `C2`, the four steps are the sink steps of `C2` past `S` itself behind the cast `𝟙 A ⊗ R^•_d`
  have hsteps : CastConj (d.evDual ◁ ((braid d.dual A) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((P ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ runitInv d.dual) ◁ sinkSteps d.coevDual (rcR_bssChainS d M N P) (𝟙 (unitObj B)))))))))))))
      ((((rcRblockSwapOpStep41 d M N P).hom ≫ (rcRblockSwapOpStep42 d M N P).hom) ≫ (rcRblockSwapOpStep43 d M N P).hom) ≫ (rcRblockSwapOpStep44 d M N P).hom) := by
    simp only [rcRblockSwapOpStep41, rcRblockSwapOpStep42, rcRblockSwapOpStep43, rcRblockSwapOpStep44, sinkSteps, rcR_bssChainS, Chain.compR,
      Chain.tl, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← Bicategory.whiskerLeft_comp]
    refine CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (?_))))))))))
    rw [Bicategory.whiskerLeft_comp]
    refine CastConj.comp ?_ ?_
    · -- the first letter of the placed `S` absorbs the cast; step 41, the empty top pass, is the carry of `C2` past `ev` with no rest
      refine CastConj.trans ?_ (CastConj.whiskerLeft_whiskerLeft _ _ _).symm
      refine CastConj.whiskerLeft_congr (id_tensorHom_comp _ _ _).symm ?_
      refine CastConj.comp (CastConj.whiskerLeft _ (CastConj.comp (CastConj.whiskerLeft _ ?_) (rcR_cj_splice _ (by simp only [Category.comp_id]))))
        (rcR_cj_splice _ (by simp only [Category.comp_id]))
      exact CastConj.trans (CastConj.trans (xrs_castConj_sinkTopEmptyPast d.coevDual d.ev) (xrs_castConj_sinkBottomPast d.coevDual d.ev).symm)
        (dc_sp_id _)
    · -- step 44: the inverse sink-source swap is the carry of `C2` past `coev` (both are `Σ_{C2, coev}` between unit casts)
      refine dc_trans_right ?_ (dc_splice_conj' (castConj_sinkSrcSwapBelow_inv d.coevDual d.coev).symm _)
      refine CastConj.trans ?_ (CastConj.whiskerLeft _ (dc_splice_conj' (xrs_castConj_sinkBottomPast d.coevDual d.coev).symm _))
      refine CastConj.trans ?_ (CastConj.whiskerLeft_whiskerLeft _ _ _).symm
      exact CastConj.whiskerLeft_congr (by simp only [runitInv_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans]) (rcR_cj_splice _ (by simp only [Category.comp_id]))
  simp only [Category.assoc] at hsteps
  refine dc_trans_right ?_ hsteps.symm
  -- (θ1) one carry past `S`
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ ((sinkSteps_castConj d.coevDual (rcR_bssChainS d M N P) _).symm))))))))))))
  -- (θ2) its Σ-form
  refine dc_trans_right ?_ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (CastConj.whiskerLeft _ (dc_splice_conj' (xrs_castConj_sinkBottomPast d.coevDual _).symm _))))))))))))
  -- (W) the frame of the last block is a splice of `Σ_{C2, S}`; the whiskers collected, the prefixes and the rests agree up to casts
  refine CastConj.trans ?_ (bsb_frame_splice₀ _ _)
  rw [← blockInterchange_eq_bssSortedPass]
  exact CastConj.trans (dc_ww12 _ _ _ _ _ _ _ _ _ _ _ _ _) (CastConj.whiskerLeft_congr (by
      simp only [rcR_bssK11, tensorHom_id_unit_eq, lunitInv_eqToHom, runitInv_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc])
    (rcR_cj_splice _ (by simp only [runit_eqToHom, lunit_eqToHom, Category.comp_id])))

-- BLOCKS-END

/-- (B)+(C) at the right blocks: the engine route `rcR_blockSwapOp` is a cast-conjugate of the sorted word, block by block up the ladder. -/
theorem rcR_bss_castConj_W_blockSwapOp (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (rcR_bssW d M N P) (rcR_blockSwapOp d M N P).hom := by
  -- the 44 steps regrouped into the eleven blocks of four
  have h : (rcR_blockSwapOp d M N P).hom =
      ((rcRblockSwapOpStep1 d M N P).hom ≫ ((rcRblockSwapOpStep2 d M N P).hom ≫ ((rcRblockSwapOpStep3 d M N P).hom ≫ (rcRblockSwapOpStep4 d M N P).hom))) ≫ (((rcRblockSwapOpStep5 d M N P).hom ≫ ((rcRblockSwapOpStep6 d M N P).hom ≫ ((rcRblockSwapOpStep7 d M N P).hom ≫ (rcRblockSwapOpStep8 d M N P).hom))) ≫ (((rcRblockSwapOpStep9 d M N P).hom ≫ ((rcRblockSwapOpStep10 d M N P).hom ≫ ((rcRblockSwapOpStep11 d M N P).hom ≫ (rcRblockSwapOpStep12 d M N P).hom))) ≫ (((rcRblockSwapOpStep13 d M N P).hom ≫ ((rcRblockSwapOpStep14 d M N P).hom ≫ ((rcRblockSwapOpStep15 d M N P).hom ≫ (rcRblockSwapOpStep16 d M N P).hom))) ≫ (((rcRblockSwapOpStep17 d M N P).hom ≫ ((rcRblockSwapOpStep18 d M N P).hom ≫ ((rcRblockSwapOpStep19 d M N P).hom ≫ (rcRblockSwapOpStep20 d M N P).hom))) ≫ (((rcRblockSwapOpStep21 d M N P).hom ≫ ((rcRblockSwapOpStep22 d M N P).hom ≫ ((rcRblockSwapOpStep23 d M N P).hom ≫ (rcRblockSwapOpStep24 d M N P).hom))) ≫ (((rcRblockSwapOpStep25 d M N P).hom ≫ ((rcRblockSwapOpStep26 d M N P).hom ≫ ((rcRblockSwapOpStep27 d M N P).hom ≫ (rcRblockSwapOpStep28 d M N P).hom))) ≫ (((rcRblockSwapOpStep29 d M N P).hom ≫ ((rcRblockSwapOpStep30 d M N P).hom ≫ ((rcRblockSwapOpStep31 d M N P).hom ≫ (rcRblockSwapOpStep32 d M N P).hom))) ≫ (((rcRblockSwapOpStep33 d M N P).hom ≫ ((rcRblockSwapOpStep34 d M N P).hom ≫ ((rcRblockSwapOpStep35 d M N P).hom ≫ (rcRblockSwapOpStep36 d M N P).hom))) ≫ (((rcRblockSwapOpStep37 d M N P).hom ≫ ((rcRblockSwapOpStep38 d M N P).hom ≫ ((rcRblockSwapOpStep39 d M N P).hom ≫ (rcRblockSwapOpStep40 d M N P).hom))) ≫ (((rcRblockSwapOpStep41 d M N P).hom ≫ ((rcRblockSwapOpStep42 d M N P).hom ≫ ((rcRblockSwapOpStep43 d M N P).hom ≫ (rcRblockSwapOpStep44 d M N P).hom))))))))))))) := by
    simp only [rcR_blockSwapOp, Iso.trans_hom, Category.assoc]
  rw [h]; unfold rcR_bssW rcR_bssChainQ
  refine bsb_ladder_top _ _ _ (rcR_bss_block1 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block2 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block3 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block4 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block5 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block6 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block7 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block8 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block9 d M N P) ?_
  refine bsb_ladder_cons _ _ _ _ (rcR_bss_block10 d M N P) ?_
  exact rcR_bss_block11 d M N P

/-- **The right block swap is its engine route**: `β_ S Q'` between the coherences equals the 44 swaps of `rcR_blockSwapOp` (G3's hand
theorem for the right A-side leaf; the emitter's `UNFOLD` cites it). -/
theorem rcR_blockSwap_eq_sort (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcR_blockSwap d M N P).hom = (rcR_blockSwapOp d M N P).hom :=
  Cattrace.CastConj.square_of_castConj (rcR_bss_castConj_W_blockSwap d M N P) (rcR_bss_castConj_W_blockSwapOp d M N P)

end

end TwoDualizableData

end Cattrace
