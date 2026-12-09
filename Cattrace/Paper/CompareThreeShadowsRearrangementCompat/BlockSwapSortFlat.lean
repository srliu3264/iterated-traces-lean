import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortRows
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortL1
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic

/-!
# BlockSwapSortFlat: the sorted swap of two chains as the chain of its letters in flat contexts (G3 RESIDUES, part (C) of `rcL_blockSwap_eq_sort`)

`bssSortedSwap S Q` (BlockSwapSortGeneric) nests its letters `Σ_{qⱼ,sᵢ}` inside `compNat` / `squarePaste` / the tensorators. The per-step facts of
part (B) (`bss_step<k>`, BlockSwapSortL1 … L4) speak of each letter in a FLAT context `QL ◁ (Σ ▷ QR)` with `QL`, `QR` the composites of the events
before and after it. Here: the flat chain `bssFlatPass` / `bssFlatSwap` (the letters in the engine's order with `eqToHom` seams for the
re-associations) and the theorem that it is a cast-conjugate of the framed sorted swap, `bss_castConj_flatSwap`; its instance at the left blocks
and the framing `lunitInv I ◁ (− ▷ runit I)` is the bridge from `bssW` to the engine route. (The whisker lemma `bss_wl_wr_wr` is L1's, cited.)
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

set_option linter.unusedVariables false

noncomputable section

/-! ### CastConj helpers -/

theorem bss_castConj_eqToHom_left {X Y : B} {s₀ s t s' t' : X ⟶ Y} (p : s₀ = s) {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) :
    CastConj (eqToHom p ≫ W) θ := by
  obtain ⟨p', q', rfl⟩ := h
  exact ⟨p'.trans p.symm, q', by simp only [eqToHom_trans_assoc, Category.assoc]⟩

theorem bss_castConj_eqToHom_right {X Y : B} {s t t₀ s' t' : X ⟶ Y} (q : t = t₀) {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) :
    CastConj (W ≫ eqToHom q) θ := by
  obtain ⟨p', q', rfl⟩ := h
  exact ⟨p', q.symm.trans q', by simp only [eqToHom_trans, Category.assoc]⟩

/-- `QL ◁ ((u ◁ θ) ▷ QR)` against `(QL ≫ u) ◁ (θ ▷ QR)` (strict). -/
theorem bss_castConj_ctx_merge {W₀ X Y Z W₁ : B} (QL : W₀ ⟶ X) (u : X ⟶ Y) {s t : Y ⟶ Z} (θ : s ⟶ t) (QR : Z ⟶ W₁) :
    CastConj ((QL ≫ u) ◁ (θ ▷ QR)) (QL ◁ ((u ◁ θ) ▷ QR)) :=
  CastConj.trans (CastConj.whiskerLeft QL (TwoDualizableData.rcL_castConj_whisker_assoc u θ QR)) (CastConj.whiskerLeft_whiskerLeft QL u (θ ▷ QR))

/-! ### The flat letter chain of one pass -/

/-- The letters `Σ_{q,sᵢ}` of one pass of `q` over the chain `c`, last factor first, each in the flat context `QL ◁ (− ▷ QR)` extended by the events
around it, with `eqToHom` seams for the re-associations. -/
def bssFlatPass {X X' : B} (q : X ⟶ X') {W₀ W₁ : B} : {Y Z : B} → (c : Chain Y Z) → (QL : W₀ ⟶ X ⊗ Y) → (QR : X' ⊗ Z ⟶ W₁) →
    (QL ≫ ((c.tl X).comp ≫ (q ⊗ₘ 𝟙 Z)) ≫ QR ⟶ QL ≫ ((q ⊗ₘ 𝟙 Y) ≫ (c.tl X').comp) ≫ QR)
  | _, _, .single s, QL, QR => QL ◁ ((blockInterchange q s).hom ▷ QR)
  | _, _, .cons s c, QL, QR =>
      eqToHom (by first | rfl | simp only [Chain.tl, Chain.comp, Category.assoc]) ≫
        (bssFlatPass q c (QL ≫ (𝟙 X ⊗ₘ s)) QR ≫
          (eqToHom (by first | rfl | simp only [Chain.tl, Chain.comp, Category.assoc]) ≫
            ((QL ◁ ((blockInterchange q s).hom ▷ ((c.tl X').comp ≫ QR))) ≫
              eqToHom (by first | rfl | simp only [Chain.tl, Chain.comp, Category.assoc]))))

/-- **One pass, flattened**: the flat letter chain is a cast-conjugate of `QL ◁ ((sigmaChain q c).hom ▷ QR)`. -/
theorem bss_castConj_flatPass {X X' : B} (q : X ⟶ X') {W₀ W₁ : B} : {Y Z : B} → (c : Chain Y Z) → (QL : W₀ ⟶ X ⊗ Y) → (QR : X' ⊗ Z ⟶ W₁) →
    CastConj (bssFlatPass q c QL QR) (QL ◁ ((sigmaChain q c).hom ▷ QR))
  | _, _, .single s, QL, QR => CastConj.refl _
  | _, _, .cons s c, QL, QR => by
      have ih := bss_castConj_flatPass q c (QL ≫ (𝟙 X ⊗ₘ s)) QR
      show CastConj _ (QL ◁ ((squarePaste (blockInterchange q s) (sigmaChain q c)).hom ▷ QR))
      rw [squarePaste_hom]
      simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
      unfold bssFlatPass
      refine bss_castConj_eqToHom_left _ ?_
      refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _) _)) ?_
      refine CastConj.comp (CastConj.trans (bss_castConj_ctx_merge QL (𝟙 X ⊗ₘ s) _ QR) ih) ?_
      refine bss_castConj_eqToHom_left _ ?_
      refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _)) ?_
      refine bss_castConj_eqToHom_right _ ?_
      refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _) _))
      exact TwoDualizableData.bss_wl_wr_wr QL _ _ QR

/-- A cast at the head of the `Σ`-word is absorbed. -/
theorem bss_castConj_cast_left {X Y : B} {s₀ s t s' t' : X ⟶ Y} {F : s₀ ⟶ s} (hF : IsCast F) {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) :
    CastConj (F ≫ W) θ := by
  obtain ⟨p, rfl⟩ := hF; exact bss_castConj_eqToHom_left p h

/-- A cast at the tail of the `Σ`-word is absorbed. -/
theorem bss_castConj_cast_right {X Y : B} {s t t₀ s' t' : X ⟶ Y} {F : t ⟶ t₀} (hF : IsCast F) {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) :
    CastConj (W ≫ F) θ := by
  obtain ⟨q, rfl⟩ := hF; exact bss_castConj_eqToHom_right q h

/-- The whiskered chain is the whiskered composite (`tensorLeftComp` casts: equal 1-cells). -/
theorem bss_chain_tl_comp (W : B) : {X Y : B} → (c : Chain X Y) → (c.tl W).comp = 𝟙 W ⊗ₘ c.comp
  | _, _, .single _ => rfl
  | _, _, .cons g c => by
      show (𝟙 W ⊗ₘ g) ≫ (c.tl W).comp = 𝟙 W ⊗ₘ (g ≫ c.comp)
      rw [bss_chain_tl_comp W c, bss_tensorLeftComp_eq]

/-! ### One pass in its frame, and the whole sorted swap -/

/-- One pass with its tensorators: the flat letter chain is a cast-conjugate of `QL ◁ ((bssSortedPass q c).hom ▷ QR)`. -/
theorem bss_castConj_flatPass' {X X' : B} (q : X ⟶ X') {W₀ W₁ : B} {Y Z : B} (c : Chain Y Z) (QL : W₀ ⟶ X ⊗ Y) (QR : X' ⊗ Z ⟶ W₁) :
    CastConj (bssFlatPass q c QL QR) (QL ◁ ((bssSortedPass q c).hom ▷ QR)) := by
  simp only [bssSortedPass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight]
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerRight (bss_isCast_tlIso X c).inv _) _)) ?_
  refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerLeft _ (bss_isCast_tlIso X' c)) _))
  exact bss_castConj_flatPass q c QL QR

/-- The letters of the sorted swap of `Q` past `S`, pass by pass (first first), each pass in the flat context of the passes before and after,
with `eqToHom` seams. -/
def bssFlatSwap {Y Y' : B} (S : Chain Y Y') {W₀ W₁ : B} : {X X'' : B} → (Q : Chain X X'') → (QL : W₀ ⟶ X ⊗ Y) → (QR : X'' ⊗ Y' ⟶ W₁) →
    (QL ≫ ((𝟙 X ⊗ₘ S.comp) ≫ (Q.tr Y').comp) ≫ QR ⟶ QL ≫ ((Q.tr Y).comp ≫ (𝟙 X'' ⊗ₘ S.comp)) ≫ QR)
  | _, _, .single q, QL, QR =>
      eqToHom (by first | rfl | simp only [bss_chain_tl_comp, Chain.tr, Chain.comp, Category.assoc]) ≫
        (bssFlatPass q S QL QR ≫ eqToHom (by first | rfl | simp only [bss_chain_tl_comp, Chain.tr, Chain.comp, Category.assoc]))
  | _, _, .cons q Q, QL, QR =>
      eqToHom (by first | rfl | simp only [bss_chain_tl_comp, Chain.tr, Chain.comp, Category.assoc]) ≫
        (bssFlatPass q S QL ((Q.tr Y').comp ≫ QR) ≫
          (eqToHom (by first | rfl | simp only [bss_chain_tl_comp, Chain.tr, Chain.comp, Category.assoc]) ≫
            (bssFlatSwap S Q (QL ≫ (q ⊗ₘ 𝟙 Y)) QR ≫
              eqToHom (by first | rfl | simp only [bss_chain_tl_comp, Chain.tr, Chain.comp, Category.assoc]))))

/-- **The sorted swap, flattened**: the flat letter chain is a cast-conjugate of `QL ◁ ((bssSortedSwap S Q).hom ▷ QR)`. -/
theorem bss_castConj_flatSwap {Y Y' : B} (S : Chain Y Y') {W₀ W₁ : B} : {X X'' : B} → (Q : Chain X X'') → (QL : W₀ ⟶ X ⊗ Y) → (QR : X'' ⊗ Y' ⟶ W₁) →
    CastConj (bssFlatSwap S Q QL QR) (QL ◁ ((bssSortedSwap S Q).hom ▷ QR))
  | _, _, .single q, QL, QR => by
      show CastConj _ (QL ◁ ((bssSortedPass q S).hom ▷ QR))
      unfold bssFlatSwap
      exact bss_castConj_eqToHom_left _ (bss_castConj_eqToHom_right _ (bss_castConj_flatPass' q S QL QR))
  | _, _, .cons q Q, QL, QR => by
      have ih := bss_castConj_flatSwap S Q (QL ≫ (q ⊗ₘ 𝟙 Y)) QR
      show CastConj _ (QL ◁ ((compNat (bssSortedPass q S) (bssSortedSwap S Q)).hom ▷ QR))
      simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
        Bicategory.comp_whiskerRight]
      unfold bssFlatSwap
      refine bss_castConj_eqToHom_left _ ?_
      refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _)) ?_
      refine CastConj.comp (CastConj.trans (TwoDualizableData.bss_wl_wr_wr QL _ _ QR) (bss_castConj_flatPass' q S QL _)) ?_
      refine bss_castConj_eqToHom_left _ ?_
      refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _) _)) ?_
      refine bss_castConj_eqToHom_right _ ?_
      refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _))
      exact CastConj.trans (bss_castConj_ctx_merge QL _ _ QR) ih

/-- The framed form used by the block-swap leaves: at `QL = L•_I`, `QR = R_I` the right-hand side is the sorted word `bssW` of the instance. -/
theorem bss_castConj_flatSwap_framed (S Q : Chain (unitObj B) (unitObj B)) :
    CastConj (bssFlatSwap S Q (lunitInv (unitObj B)) (runit (unitObj B)))
      (lunitInv (unitObj B) ◁ ((bssSortedSwap S Q).hom ▷ runit (unitObj B))) :=
  bss_castConj_flatSwap S Q _ _

end

end MonoidalBicategory

end Cattrace
