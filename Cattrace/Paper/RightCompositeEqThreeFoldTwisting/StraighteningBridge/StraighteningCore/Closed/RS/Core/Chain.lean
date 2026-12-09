import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.RS.Core.Braid
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# `rcrRS_squares`, core II: the Σ-chain of the bridge

The five Σ-cells `rcbStep18 … rcbStep22` of `rcrS0_bridge` (the interchangers of `E_b, C_a, N, C_c, E_d` with `E8L`) compose, up
to casts, to the one interchanger `Σ_{T* ⊙ N ⊙ T, E8L}` (`rs_sigmaChain`): the cocycle of `blockInterchange` in its first argument
(`blockInterchange_comp_left_castConj`), with each engine cell read against the flat Σ by the `HEq` rows of its atoms.
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.RSCore
open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.CastConj
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
noncomputable section


/-! ### Generic -/

/-- An engine Σ-step `u ◁ ((α_).inv ≫ σ ▷ rest ≫ (α_).hom)` against a flat `u' ◁ (τ ▷ rest')` over equal objects, by the HEq data of
its pieces. -/
theorem rs_factor {X X' Y Y' M₁ M₂ : B} (hX : X = X') (hY : Y = Y') {u : unitObj B ⟶ X} {u' : unitObj B ⟶ X'} (hu : HEq u u')
    {f₁ : X ⟶ M₁} {f₂ : M₁ ⟶ Y} {g₁ : X ⟶ M₂} {g₂ : M₂ ⟶ Y} (σ : f₁ ≫ f₂ ≅ g₁ ≫ g₂) {rest : Y ⟶ unitObj B}
    {s t : X' ⟶ Y'} (τ : s ⟶ t) {rest' : Y' ⟶ unitObj B} (hs : HEq (f₁ ≫ f₂) s) (ht : HEq (g₁ ≫ g₂) t)
    (hσ : HEq σ.hom τ) (hrest : HEq rest rest') :
    CastConj (u' ◁ (τ ▷ rest')) (u ◁ ((α_ f₁ f₂ rest).inv ≫ σ.hom ▷ rest ≫ (α_ g₁ g₂ rest).hom)) := by
  subst hX hY; cases eq_of_heq hu; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq hσ; cases eq_of_heq hrest
  exact CastConj.whiskerLeft u (CastConj.comp_left (IsCastIso.associator _ _ _).inv
    (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)))

/-- A cast letter in front of the first slot of `Σ` vanishes (up to `HEq`). -/
theorem rs_heq_sigma_castL {X X' X'' Y Y' : B} {κ : X ⟶ X'} (p : X = X') (hκ : κ = eqToHom p) (f : X' ⟶ X'') (G : Y ⟶ Y') :
    HEq (blockInterchange (κ ≫ f) G).hom (blockInterchange f G).hom := by
  subst hκ; subst p
  exact (heq_of_castConj (blockInterchange_congr (by rw [eqToHom_refl, Category.id_comp]) (rfl : G = G))).symm

/-- A cast letter after the first slot of `Σ` vanishes (up to `HEq`). -/
theorem rs_heq_sigma_castR {X X' X'' Y Y' : B} (f : X ⟶ X') {κ : X' ⟶ X''} (q : X' = X'') (hκ : κ = eqToHom q) (G : Y ⟶ Y') :
    HEq (blockInterchange (f ≫ κ) G).hom (blockInterchange f G).hom := by
  subst hκ; subst q
  exact (heq_of_castConj (blockInterchange_congr (by rw [eqToHom_refl, Category.comp_id]) (rfl : G = G))).symm

/-- `tlWhisk x` of `Σ_{f,k}` (hom) is `Σ_{𝟙 x ⊗ f, k}` (hom) up to `HEq`. -/
theorem rs_heq_tlWhisk_sigma (x : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (tlWhisk x (blockInterchange f k)).hom (blockInterchange (𝟙 x ⊗ₘ f) k).hom := by
  rw [blockInterchange_hom_eq_interchanger_inv]
  have e : (tlWhisk x (blockInterchange f k)).hom =
      (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (interchanger f k).inv) := by
    rw [blockInterchange_eq_interchanger_symm]; rfl
  rw [e]
  exact heq_tlWhisk_interchanger_inv x f k

/-- `Σ_{f, 𝟙 Z ⊗ k}` (hom) is `Σ_{f ⊗ 𝟙 Z, k}` (hom) up to `HEq` (the cubical law). -/
theorem rs_heq_sigma_snd (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq (blockInterchange f (𝟙 Z ⊗ₘ k)).hom (blockInterchange (f ⊗ₘ 𝟙 Z) k).hom := by
  rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
  exact (heq_interchanger_inv_tensorHom_id_id_tensorHom f Z k).symm

section Letters
variable (d : TwoDualizableData A)

abbrev rsU1 : A ⟶ A ⊗ (d.dual ⊗ A) := runitInv A ≫ (𝟙 A ⊗ₘ d.evDual)
abbrev rsU2 : A ⊗ (d.dual ⊗ A) ⟶ A := assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A
abbrev rsU4 : A ⟶ A ⊗ (d.dual ⊗ A) := lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A) ≫ assoc A d.dual A
abbrev rsU5 : A ⊗ (d.dual ⊗ A) ⟶ A := (𝟙 A ⊗ₘ d.ev) ≫ runit A

theorem rs_TStar_eq : d.TStar = rsU1 d ≫ rsU2 d := by
  simp only [TStar, triangleOneCellStar, rsU1, rsU2, Category.assoc]
theorem rs_T_eq : d.T = rsU4 d ≫ rsU5 d := by
  simp only [OneDualizableData.T, triangleOneCell, rsU4, rsU5, Category.assoc]

theorem rs_heq_Eb (R : B) :
    HEq (𝟙 A ⊗ₘ (lunitInv R ≫ (d.evDual ⊗ₘ 𝟙 R) ≫ assoc d.dual A R)) (rsU1 d ⊗ₘ 𝟙 R) := by
  refine (heq_of_eq_conj (B := B) (by rs_objeq) (by rs_objeq) ?_).symm
  simp only [rsU1, comp_tensorHom_id, id_tensorHom_comp, tensorHom_assoc, assoc_eqToHom, lunitInv_eqToHom, runitInv_eqToHom,
    eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
theorem rs_heq_Ca (R : B) :
    HEq (assocInv A d.dual (A ⊗ R) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ R)) ≫ lunit (A ⊗ R)) (rsU2 d ⊗ₘ 𝟙 R) := by
  refine (heq_of_eq_conj (B := B) (by rs_objeq) (by rs_objeq) ?_).symm
  simp only [rsU2, comp_tensorHom_id, tensorHom_id_id_assoc, assocInv_eqToHom, lunit_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
theorem rs_heq_Cc (R : B) :
    HEq (lunitInv (A ⊗ R) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ R)) ≫ assoc A d.dual (A ⊗ R)) (rsU4 d ⊗ₘ 𝟙 R) := by
  refine (heq_of_eq_conj (B := B) (by rs_objeq) (by rs_objeq) ?_).symm
  simp only [rsU4, comp_tensorHom_id, tensorHom_id_id_assoc, assoc_eqToHom, lunitInv_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
theorem rs_heq_Ed (R : B) :
    HEq (𝟙 A ⊗ₘ (assocInv d.dual A R ≫ (d.ev ⊗ₘ 𝟙 R) ≫ lunit R)) (rsU5 d ⊗ₘ 𝟙 R) := by
  refine (heq_of_eq_conj (B := B) (by rs_objeq) (by rs_objeq) ?_).symm
  simp only [rsU5, comp_tensorHom_id, id_tensorHom_comp, tensorHom_assoc, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom,
    eqToHom_tensorHom_id, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
theorem rs_heq_E8₃ {Z : B} (G : d.dual ⟶ Z) :
    HEq (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ G))) (𝟙 (A ⊗ (d.dual ⊗ A)) ⊗ₘ G) :=
  ((heq_id_id_tensorHom A (d.dual ⊗ A) G).trans
    (heq_id_tensorHom_congr A (by rs_objeq) (by rs_objeq) (heq_id_id_tensorHom d.dual A G))).symm

/-! ### The σ-rows: the engine's Σ-atoms against the flat `Σ_{block letter, E8L}` -/

theorem rs_row1 : HEq (tlComp₂₂ A (srcBottomPast d.evDual (rsE8L d))).hom (blockInterchange (rsU1 d) (rsE8L d)).hom := by
  refine (heq_tlComp₂₂_tlWhisk A _).trans ?_
  refine HEq.trans ?_ (rs_heq_sigma_castL (tensorObj_unit A).symm (runitInv_eqToHom A) (𝟙 A ⊗ₘ d.evDual) (rsE8L d)).symm
  refine HEq.trans ?_ (rs_heq_tlWhisk_sigma A d.evDual (rsE8L d))
  exact heq_tlWhisk_congr A (unit_tensorObj d.dual).symm (tensorObj_assoc d.dual A _).symm (heq_srcBottom_src _ _).symm
    (heq_srcBottom_tgt _ _).symm (heq_srcBottomPast_hom d.evDual (rsE8L d))

theorem rs_row2 : HEq (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ rsE8L d)).hom (blockInterchange (rsU2 d) (rsE8L d)).hom := by
  refine HEq.trans ?_ (rs_heq_sigma_castL (tensorObj_assoc A d.dual A).symm (assocInv_eqToHom A d.dual A) _ (rsE8L d)).symm
  refine HEq.trans ?_ (rs_heq_sigma_castR (d.coevDual ⊗ₘ 𝟙 A) (unit_tensorObj A) (lunit_eqToHom A) (rsE8L d)).symm
  refine HEq.trans ?_ (rs_heq_sigma_snd A d.coevDual (rsE8L d))
  exact heq_sinkBottomPast_hom d.coevDual (𝟙 A ⊗ₘ rsE8L d)

theorem rs_row4 : HEq (srcBottomPast d.coev (𝟙 A ⊗ₘ rsE8L d)).hom (blockInterchange (rsU4 d) (rsE8L d)).hom := by
  refine HEq.trans ?_ (rs_heq_sigma_castL (unit_tensorObj A).symm (lunitInv_eqToHom A) _ (rsE8L d)).symm
  refine HEq.trans ?_ (rs_heq_sigma_castR (d.coev ⊗ₘ 𝟙 A) (tensorObj_assoc A d.dual A) (assoc_eqToHom A d.dual A) (rsE8L d)).symm
  refine HEq.trans ?_ (rs_heq_sigma_snd A d.coev (rsE8L d))
  exact heq_srcBottomPast_hom d.coev (𝟙 A ⊗ₘ rsE8L d)

theorem rs_row5 : HEq (tlComp₂₂ A (sinkBottomPast d.ev (rsE8L d))).hom (blockInterchange (rsU5 d) (rsE8L d)).hom := by
  refine (heq_tlComp₂₂_tlWhisk A _).trans ?_
  refine HEq.trans ?_ (rs_heq_sigma_castR (𝟙 A ⊗ₘ d.ev) (tensorObj_unit A) (runit_eqToHom A) (rsE8L d)).symm
  refine HEq.trans ?_ (rs_heq_tlWhisk_sigma A d.ev (rsE8L d))
  exact heq_tlWhisk_congr A (tensorObj_assoc d.dual A _).symm (unit_tensorObj _).symm (heq_sink_tgt _ _).symm
    (heq_sink_src _ _).symm (heq_sinkBottomPast_hom d.ev (rsE8L d))


/-! ### The chain -/

section Chain
variable (M N P : A ⟶ A)

local notation "R'" => d.dual ⊗ (A ⊗ d.dual)
local notation "G" => rsE8L d

/-- `Σ_{T*, G}` as the chain of its two block letters (`rs_TStar_eq`, the first-slot cocycle). -/
theorem rs_chainTStar :
    CastConj ((blockInterchange (rsU1 d) G).hom ▷ (rsU2 d ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom ≫
        (rsU1 d ⊗ₘ 𝟙 d.dual) ◁ (blockInterchange (rsU2 d) G).hom)
      (blockInterchange d.TStar G).hom :=
  CastConj.trans (blockInterchange_congr (rs_TStar_eq d) (rfl : G = G)).symm
    (blockInterchange_comp_left_castConj (rsU1 d) (rsU2 d) G)

/-- `Σ_{T, G}` as the chain of its two block letters. -/
theorem rs_chainT :
    CastConj ((blockInterchange (rsU4 d) G).hom ▷ (rsU5 d ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom ≫
        (rsU4 d ⊗ₘ 𝟙 d.dual) ◁ (blockInterchange (rsU5 d) G).hom)
      (blockInterchange d.T G).hom :=
  CastConj.trans (blockInterchange_congr (rs_T_eq d) (rfl : G = G)).symm
    (blockInterchange_comp_left_castConj (rsU4 d) (rsU5 d) G)

theorem rs_h₁ : ((rsU1 d ⊗ₘ 𝟙 d.dual) ≫ ((rsU2 d ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ G))) ≫ ((N ≫ d.T) ⊗ₘ 𝟙 R') =
    ((d.TStar ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ G)) ≫ ((N ≫ d.T) ⊗ₘ 𝟙 R') := by
  rw [rs_TStar_eq, comp_tensorHom_id (rsU1 d) (rsU2 d)]; simp only [Category.assoc]

theorem rs_h₂ : (𝟙 A ⊗ₘ G) ≫ (d.T ⊗ₘ 𝟙 R') = ((𝟙 A ⊗ₘ G) ≫ (rsU4 d ⊗ₘ 𝟙 R')) ≫ (rsU5 d ⊗ₘ 𝟙 R') := by
  rw [rs_T_eq, comp_tensorHom_id (rsU4 d) (rsU5 d), Category.assoc]

theorem rs_h₃ : (𝟙 A ⊗ₘ G) ≫ ((N ≫ d.T) ⊗ₘ 𝟙 R') = ((𝟙 A ⊗ₘ G) ≫ (N ⊗ₘ 𝟙 R')) ≫ (d.T ⊗ₘ 𝟙 R') := by
  rw [comp_tensorHom_id N d.T, Category.assoc]

/-- The chain of `Σ_{T*}` (two block letters). -/
abbrev rsChainTStar :=
  (blockInterchange (rsU1 d) G).hom ▷ (rsU2 d ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom ≫ (rsU1 d ⊗ₘ 𝟙 d.dual) ◁ (blockInterchange (rsU2 d) G).hom
/-- The chain of `Σ_{T}` (two block letters). -/
abbrev rsChainT :=
  (blockInterchange (rsU4 d) G).hom ▷ (rsU5 d ⊗ₘ 𝟙 R') ≫ (α_ _ _ _).hom ≫ (rsU4 d ⊗ₘ 𝟙 d.dual) ◁ (blockInterchange (rsU5 d) G).hom
/-- The chain of `Σ_{N ⊙ T}`. -/
abbrev rsChainNT :=
  eqToHom (rs_h₃ d N) ≫ (blockInterchange N G).hom ▷ (d.T ⊗ₘ 𝟙 R') ≫ (α_ (N ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ G) (d.T ⊗ₘ 𝟙 R')).hom ≫
    (N ⊗ₘ 𝟙 d.dual) ◁ (eqToHom (rs_h₂ d) ≫ rsChainT d)
/-- The full flat chain of `Σ_{T* ⊙ N ⊙ T, G}`: the five block Σ's with the cocycle's associators and bookkeeping casts. -/
abbrev rsWfull :=
  rsChainTStar d ▷ ((N ≫ d.T) ⊗ₘ 𝟙 R') ≫ eqToHom (rs_h₁ d N) ≫
    (α_ (d.TStar ⊗ₘ 𝟙 d.dual) (𝟙 A ⊗ₘ G) ((N ≫ d.T) ⊗ₘ 𝟙 R')).hom ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ◁ rsChainNT d N

/-- The flat chain is `Σ_{T* ⊙ N ⊙ T, G}` up to casts (two cocycle steps and the two triangles' chains). -/
theorem rs_Wfull : CastConj (rsWfull d N) (blockInterchange (d.TStar ≫ N ≫ d.T) G).hom := by
  have c₁ := blockInterchange_comp_left_castConj d.TStar (N ≫ d.T) G
  have c₂ := blockInterchange_comp_left_castConj N d.T G
  have inner : CastConj (rsChainNT d N) (blockInterchange (N ≫ d.T) G).hom := by
    refine CastConj.trans c₂ ?_
    refine CastConj.cast_left (IsCast.eqToHom _) ?_
    refine CastConj.comp (CastConj.refl _) (CastConj.comp (CastConj.refl _) ?_)
    exact CastConj.whiskerLeft _ (CastConj.cast_left (IsCast.eqToHom _) (rs_chainT d))
  refine CastConj.trans c₁ ?_
  refine CastConj.comp ((rs_chainTStar d).whiskerRight _) ?_
  exact CastConj.cast_left (IsCast.eqToHom _) (CastConj.comp (CastConj.refl _) (CastConj.whiskerLeft _ inner))

/-! ### Whisker bookkeeping (strict) -/

theorem rs_merge2 {a b c X Y : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) {s t : c ⟶ Y} (θ : s ⟶ t) (_ : X = X) :
    CastConj ((u₁ ≫ u₂) ◁ θ) (u₁ ◁ (u₂ ◁ θ)) := CastConj.whiskerLeft_whiskerLeft u₁ u₂ θ
theorem rs_merge3 {a b c e Y : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) (u₃ : c ⟶ e) {s t : e ⟶ Y} (θ : s ⟶ t) :
    CastConj (((u₁ ≫ u₂) ≫ u₃) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ θ))) :=
  (CastConj.whiskerLeft_whiskerLeft u₁ u₂ (u₃ ◁ θ)).trans (CastConj.whiskerLeft_whiskerLeft (u₁ ≫ u₂) u₃ θ)
theorem rs_merge4 {a b c e f Y : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) (u₃ : c ⟶ e) (u₄ : e ⟶ f) {s t : f ⟶ Y} (θ : s ⟶ t) :
    CastConj ((((u₁ ≫ u₂) ≫ u₃) ≫ u₄) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ θ)))) :=
  (rs_merge3 u₁ u₂ u₃ (u₄ ◁ θ)).trans (CastConj.whiskerLeft_whiskerLeft ((u₁ ≫ u₂) ≫ u₃) u₄ θ)
theorem rs_merge5 {a b c e f g Y : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) (u₃ : c ⟶ e) (u₄ : e ⟶ f) (u₅ : f ⟶ g) {s t : g ⟶ Y} (θ : s ⟶ t) :
    CastConj (((((u₁ ≫ u₂) ≫ u₃) ≫ u₄) ≫ u₅) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ θ))))) :=
  (rs_merge4 u₁ u₂ u₃ u₄ (u₅ ◁ θ)).trans (CastConj.whiskerLeft_whiskerLeft (((u₁ ≫ u₂) ≫ u₃) ≫ u₄) u₅ θ)
theorem rs_merge6 {a b c e f g h Y : B} (u₁ : a ⟶ b) (u₂ : b ⟶ c) (u₃ : c ⟶ e) (u₄ : e ⟶ f) (u₅ : f ⟶ g) (u₆ : g ⟶ h) {s t : h ⟶ Y}
    (θ : s ⟶ t) :
    CastConj ((((((u₁ ≫ u₂) ≫ u₃) ≫ u₄) ≫ u₅) ≫ u₆) ◁ θ) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ θ)))))) :=
  (rs_merge5 u₁ u₂ u₃ u₄ u₅ (u₆ ◁ θ)).trans (CastConj.whiskerLeft_whiskerLeft ((((u₁ ≫ u₂) ≫ u₃) ≫ u₄) ≫ u₅) u₆ θ)

/-- `θ ▷ (a ≫ b ≫ c)` against `((θ ▷ a) ▷ b) ▷ c`. -/
theorem rs_wrw3 {X Y a b c : B} {s t : X ⟶ Y} (θ : s ⟶ t) (u : Y ⟶ a) (v : a ⟶ b) (w : b ⟶ c) :
    CastConj (θ ▷ (u ≫ v ≫ w)) (((θ ▷ u) ▷ v) ▷ w) :=
  (CastConj.whiskerRight_whiskerRight (θ ▷ u) v w).trans (CastConj.whiskerRight_whiskerRight θ u (v ≫ w))

/-! ### The engine's five steps against the flat factors -/

/-- The object equalities of the chain. -/
theorem rs_oY : A ⊗ (d.dual ⊗ (A ⊗ R')) = (A ⊗ (d.dual ⊗ A)) ⊗ R' := by rs_objeq
theorem rs_oX : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) = (A ⊗ (d.dual ⊗ A)) ⊗ d.dual := by rs_objeq

theorem rs_eqNT : ((N ≫ d.T) ⊗ₘ 𝟙 R') ≫ rsRest d M P =
    (N ⊗ₘ 𝟙 R') ≫ (lunitInv (A ⊗ R') ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ R')) ≫ assoc A d.dual (A ⊗ R')) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A R' ≫ (d.ev ⊗ₘ 𝟙 R') ≫ lunit R')) ≫ rsRest d M P := by
  rw [comp_tensorHom_id, lowerTriangleOpen_src_eq_tgt]; simp only [Category.assoc]
theorem rs_eqT : (d.T ⊗ₘ 𝟙 R') ≫ rsRest d M P =
    (lunitInv (A ⊗ R') ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ R')) ≫ assoc A d.dual (A ⊗ R')) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A R' ≫ (d.ev ⊗ₘ 𝟙 R') ≫ lunit R')) ≫ rsRest d M P := by
  rw [lowerTriangleOpen_src_eq_tgt]; simp only [Category.assoc]
theorem rs_eqTStar : (rsPre d ≫ (𝟙 A ⊗ₘ G)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) =
    rsPre d ≫ (d.TStar ⊗ₘ 𝟙 d.dual) := by
  rw [(isCast_upperTriangleOpen d d.dual).choose]; simp only [Category.assoc]

abbrev rsτ₁ := (blockInterchange (rsU1 d) (rsE8L d)).hom
abbrev rsτ₂ := (blockInterchange (rsU2 d) (rsE8L d)).hom
abbrev rsτ₃ := (blockInterchange N (rsE8L d)).hom
abbrev rsτ₄ := (blockInterchange (rsU4 d) (rsE8L d)).hom
abbrev rsτ₅ := (blockInterchange (rsU5 d) (rsE8L d)).hom
local notation "τ₁" => rsτ₁ d
local notation "τ₂" => rsτ₂ d
local notation "τ₃" => rsτ₃ d N
local notation "τ₄" => rsτ₄ d
local notation "τ₅" => rsτ₅ d
local notation "a₂" => rsU2 d ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))
local notation "bNT" => (N ≫ d.T) ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))
local notation "bT" => d.T ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))
local notation "b₅" => rsU5 d ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ d.dual))
local notation "P₁" => rsU1 d ⊗ₘ 𝟙 d.dual
local notation "PT" => d.TStar ⊗ₘ 𝟙 d.dual
local notation "PN" => N ⊗ₘ 𝟙 d.dual
local notation "P₄" => rsU4 d ⊗ₘ 𝟙 d.dual
local notation "Ey" => d.evDual
local notation "bp" => braid d.dual A
local notation "EbD" => 𝟙 A ⊗ₘ rsE8L d
local notation "CaD" => assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)
local notation "CcD" => lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)

set_option maxHeartbeats 800000 in
/-- **The Σ-chain**: the bridge's five `Σ`'s of `E*_8` past `E*_b, C*_a, N, C_c, E_d` are the one `Σ_{T* ⊙ N ⊙ T, E8L}`
on the junction words (the first-slot cocycle, the rows `rs_row1..5`, the letters `rs_heq_*`). -/
theorem rs_sigmaChain :
    CastConj (rsPre d ◁ ((blockInterchange (d.TStar ≫ N ≫ d.T) G).hom ▷ rsRest d M P))
      ((rcbStep18 d M N P).hom ≫ (rcbStep19 d M N P).hom ≫ (rcbStep20 d M N P).hom ≫ (rcbStep21 d M N P).hom ≫
        (rcbStep22 d M N P).hom) := by
  have hw : CastConj (rsPre d ◁ (rsWfull d N ▷ rsRest d M P))
      (rsPre d ◁ ((blockInterchange (d.TStar ≫ N ≫ d.T) G).hom ▷ rsRest d M P)) :=
    ((rs_Wfull d N).whiskerRight _).whiskerLeft _
  refine CastConj.of_both hw ?_
  simp only [rsWfull, rsChainTStar, rsChainNT, rsChainT, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  simp only [rcbStep18, rcbStep19, rcbStep20, rcbStep21, rcbStep22, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine CastConj.comp ?f₁ (CastConj.cast_left (by kit_closure) (CastConj.comp ?f₂ (CastConj.cast_left (by kit_closure)
    (CastConj.cast_left (by kit_closure) (CastConj.cast_left (by kit_closure) (CastConj.comp ?f₃
    (CastConj.cast_left (by kit_closure) (CastConj.cast_left (by kit_closure) (CastConj.comp ?f₄
    (CastConj.cast_left (by kit_closure) ?f₅))))))))))
  -- factor 1: `E*_8` past `E*_b`
  case f₁ =>
    refine CastConj.of_both (CastConj.whiskerLeft (rsPre d) (rs_wrw3 τ₁ a₂ bNT (rsRest d M P))) ?_
    refine CastConj.trans (CastConj.whiskerLeft_whiskerLeft Ey bp _) ?_
    refine rs_factor rfl (rs_oY d) HEq.rfl (tlComp₂₂ A (srcBottomPast d.evDual G)) τ₁ ?_ ?_ (rs_row1 d) ?_
    · exact heq_comp_congr rfl rfl (rs_oY d) HEq.rfl (rs_heq_Eb d R')
    · exact heq_comp_congr rfl (rs_oX d) (rs_oY d) (rs_heq_Eb d d.dual) (rs_heq_E8₃ d G)
    · exact heq_comp_congr (rs_oY d) rfl rfl (rs_heq_Ca d R') (heq_of_eq (rs_eqNT d M N P).symm)
  -- factor 2: `E*_8` past `C*_a`
  case f₂ =>
    refine CastConj.of_both (CastConj.whiskerLeft (rsPre d) ((CastConj.whiskerRight_whiskerRight (P₁ ◁ τ₂) bNT (rsRest d M P)).trans
      (CastConj.whiskerLeft_whiskerRight P₁ τ₂ (bNT ≫ rsRest d M P)))) ?_
    refine CastConj.of_both (CastConj.whiskerLeft_whiskerLeft (rsPre d) P₁ (τ₂ ▷ (bNT ≫ rsRest d M P))) ?_
    refine CastConj.trans (rs_merge3 Ey bp EbD _) ?_
    refine rs_factor (rs_oX d) rfl ?_ (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ G)) τ₂ ?_ ?_ (rs_row2 d) ?_
    · exact heq_comp_congr rfl rfl (rs_oX d) HEq.rfl (rs_heq_Eb d d.dual)
    · exact heq_comp_congr (rs_oX d) (rs_oY d) rfl (rs_heq_E8₃ d G) (rs_heq_Ca d R')
    · exact heq_comp_congr (rs_oX d) rfl rfl (rs_heq_Ca d d.dual) HEq.rfl
    · exact heq_of_eq (rs_eqNT d M N P).symm
  -- factor 3: `E*_8` past `N`
  case f₃ =>
    refine CastConj.of_both (CastConj.whiskerLeft (rsPre d) ((CastConj.whiskerLeft_whiskerRight PT (τ₃ ▷ bT) (rsRest d M P)).trans
      (CastConj.whiskerLeft PT (CastConj.whiskerRight_whiskerRight τ₃ bT (rsRest d M P))))) ?_
    refine CastConj.of_both (CastConj.whiskerLeft_whiskerLeft (rsPre d) PT (τ₃ ▷ (bT ≫ rsRest d M P))) ?_
    refine CastConj.trans (rs_merge4 Ey bp EbD CaD _) ?_
    refine rs_factor rfl rfl ?_ (blockInterchange N G) τ₃ HEq.rfl HEq.rfl HEq.rfl ?_
    · exact heq_of_eq (rs_eqTStar d)
    · exact heq_of_eq (rs_eqT d M P).symm
  -- factor 4: `E*_8` past `C_c`
  case f₄ =>
    refine CastConj.of_both (CastConj.whiskerLeft (rsPre d) ((CastConj.whiskerLeft_whiskerRight PT (PN ◁ (τ₄ ▷ b₅)) (rsRest d M P)).trans
      (CastConj.whiskerLeft PT ((CastConj.whiskerLeft_whiskerRight PN (τ₄ ▷ b₅) (rsRest d M P)).trans
        (CastConj.whiskerLeft PN (CastConj.whiskerRight_whiskerRight τ₄ b₅ (rsRest d M P))))))) ?_
    refine CastConj.of_both (rs_merge3 (rsPre d) PT PN (τ₄ ▷ (b₅ ≫ rsRest d M P))) ?_
    refine CastConj.trans (rs_merge5 Ey bp EbD CaD PN _) ?_
    refine rs_factor rfl (rs_oY d) ?_ (srcBottomPast d.coev (𝟙 A ⊗ₘ G)) τ₄ ?_ ?_ (rs_row4 d) ?_
    · exact heq_of_eq (by rw [rs_eqTStar d])
    · exact heq_comp_congr rfl rfl (rs_oY d) HEq.rfl (rs_heq_Cc d R')
    · exact heq_comp_congr rfl (rs_oX d) (rs_oY d) (rs_heq_Cc d d.dual) (rs_heq_E8₃ d G)
    · exact heq_comp_congr (rs_oY d) rfl rfl (rs_heq_Ed d R') HEq.rfl
  -- factor 5: `E*_8` past `E_d`
  case f₅ =>
    refine CastConj.of_both (CastConj.whiskerLeft (rsPre d) ((CastConj.whiskerLeft_whiskerRight PT (PN ◁ (P₄ ◁ τ₅)) (rsRest d M P)).trans
      (CastConj.whiskerLeft PT ((CastConj.whiskerLeft_whiskerRight PN (P₄ ◁ τ₅) (rsRest d M P)).trans
        (CastConj.whiskerLeft PN (CastConj.whiskerLeft_whiskerRight P₄ τ₅ (rsRest d M P))))))) ?_
    refine CastConj.of_both (rs_merge4 (rsPre d) PT PN P₄ (τ₅ ▷ rsRest d M P)) ?_
    refine CastConj.trans (rs_merge6 Ey bp EbD CaD PN CcD _) ?_
    refine rs_factor (rs_oX d) rfl ?_ (tlComp₂₂ A (sinkBottomPast d.ev G)) τ₅ ?_ ?_ (rs_row5 d) HEq.rfl
    · exact heq_comp_congr rfl rfl (rs_oX d) (heq_of_eq (by rw [rs_eqTStar d])) (rs_heq_Cc d d.dual)
    · exact heq_comp_congr (rs_oX d) (rs_oY d) rfl (rs_heq_E8₃ d G) (rs_heq_Ed d R')
    · exact heq_comp_congr (rs_oX d) rfl rfl (rs_heq_Ed d d.dual) HEq.rfl

end Chain

end Letters
end
end Cattrace.RSCore
