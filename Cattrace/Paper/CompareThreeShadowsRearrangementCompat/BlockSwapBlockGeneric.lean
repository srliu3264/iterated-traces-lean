import Cattrace.Bicategory.Monoidal.NecklaceSigma.Comp
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSlotOpenCells
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TlCompPaste
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.ConjShapesR
import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.BlockSwapSortGeneric

/-!
# `CompareThreeShadowsRearrangementCompat.BlockSwapBlockGeneric`: an event carried past a chain, as the engine's steps

The generic layer of the block-swap leaves `rcL_blockSwap_eq_sort` / `rcR_blockSwap_eq_sort` (G3, right residue worker, 2026-10-31): in the
engine routes `rcL_blockSwapOp` / `rcR_blockSwapOp` a moving event (a source, a sink, a box) passes the letters of a block one by one — one
`srcBottomPast` / `sinkBottomPast` / `blockInterchange` step per letter, each spliced into the word at its place. Here:

* `Chain.compR c T` — the chain's letters composed in front of a rest, right-nested like the engine's words;
* `bsb_splice_paste_eq` — the splice of a `squarePaste` of two squares is the composite of the two splices (the engine's two steps),
  between associators (pure coherence); `bsb_splice_paste_castConj`, `bsb_splice_trans_left/right` — the same as cast conjugacies;
* `srcSteps S c T`, `sinkSteps F c T`, `boxSteps f c T` — the engine's steps carrying `S` / `F` / `f` past the letters of `c`, and
  `srcSteps_castConj`, `sinkSteps_castConj`, `boxSteps_castConj`: they are cast-conjugate to ONE carry past the composite `c.comp`
  (`srcBottomPast_comp`, `sinkBottomPast_comp`, `blockInterchange_comp_right` iterated along the chain).

With these, the four engine steps of a mover become one splice of `srcBottomPast q c.comp` (etc.), whose Σ-form is `blockInterchange q c.comp`
— the letter `bssSortedPass q S` of RESIDUES' sorted word (`BlockSwapSortGeneric`), after the respelling of the two slots.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Coherence

variable {C : Type u} [Bicategory.{w, v} C]

/-- **A splice of a paste is the composite of the two splices**: the engine's step at `τ` whiskered by `a`, then its step at `σ` with the
rest `b' ≫ R`, equals the splice of `squarePaste σ τ` between the associators of the two bracketings. -/
theorem bsb_splice_paste_eq {X X' X'' Y Y' Y'' V : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (R : Y'' ⟶ V) :
    a ◁ ((α_ b w'' R).inv ≫ τ.hom ▷ R ≫ (α_ w' b' R).hom) ≫
        ((α_ a w' (b' ≫ R)).inv ≫ σ.hom ▷ (b' ≫ R) ≫ (α_ w a' (b' ≫ R)).hom) =
      (α_ a b (w'' ≫ R)).inv ≫ ((α_ (a ≫ b) w'' R).inv ≫ (squarePaste σ τ).hom ▷ R ≫ (α_ w (a' ≫ b') R).hom) ≫
        w ◁ (α_ a' b' R).hom := by
  simp only [squarePaste_hom]
  bicategory

end Coherence

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ### Splice bookkeeping -/

/-- `bsb_splice_paste_eq` as a cast conjugacy: the splice of the paste against the engine's two steps. -/
theorem bsb_splice_paste_castConj {X X' X'' Y Y' Y'' V : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') (R : Y'' ⟶ V) :
    CastConj ((α_ (a ≫ b) w'' R).inv ≫ (squarePaste σ τ).hom ▷ R ≫ (α_ w (a' ≫ b') R).hom)
      (a ◁ ((α_ b w'' R).inv ≫ τ.hom ▷ R ≫ (α_ w' b' R).hom) ≫
        ((α_ a w' (b' ≫ R)).inv ≫ σ.hom ▷ (b' ≫ R) ≫ (α_ w a' (b' ≫ R)).hom)) := by
  rw [bsb_splice_paste_eq]
  exact CastConj.comp_left (IsCastIso.associator _ _ _).inv
    (CastConj.comp_right (CastConj.refl _) (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)))

/-- The splice of `P ≪≫ κ`, `κ` a cast, is cast-conjugate to the splice of `P`. -/
theorem bsb_splice_trans_right {a b b' b'' c e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c} {h₁ : a ⟶ b''} {h₂ : b'' ⟶ c}
    (P : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (κ : g₁ ≫ g₂ ≅ h₁ ≫ h₂) (hκ : IsCastIso κ) (R : c ⟶ e) :
    CastConj ((α_ f₁ f₂ R).inv ≫ P.hom ▷ R ≫ (α_ g₁ g₂ R).hom) ((α_ f₁ f₂ R).inv ≫ (P ≪≫ κ).hom ▷ R ≫ (α_ h₁ h₂ R).hom) := by
  simp only [Iso.trans_hom, comp_whiskerRight, Category.assoc]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
  exact CastConj.cast_right (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCast.whiskerRight hκ _) (IsCastIso.associator _ _ _)))
    (IsCastIso.associator _ _ _)

/-- The splice of `κ ≪≫ P`, `κ` a cast, is cast-conjugate to the splice of `P`. -/
theorem bsb_splice_trans_left {a b b' b'' c e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c} {h₁ : a ⟶ b''} {h₂ : b'' ⟶ c}
    (κ : h₁ ≫ h₂ ≅ f₁ ≫ f₂) (P : f₁ ≫ f₂ ≅ g₁ ≫ g₂) (hκ : IsCastIso κ) (R : c ⟶ e) :
    CastConj ((α_ f₁ f₂ R).inv ≫ P.hom ▷ R ≫ (α_ g₁ g₂ R).hom) ((α_ h₁ h₂ R).inv ≫ (κ ≪≫ P).hom ▷ R ≫ (α_ g₁ g₂ R).hom) := by
  simp only [Iso.trans_hom, comp_whiskerRight, Category.assoc]
  refine CastConj.cast_left (IsCastIso.associator _ _ _).inv (CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_)
  exact CastConj.comp_left (IsCast.whiskerRight hκ _) (CastConj.refl _)

/-! ### Chains with a rest -/

/-- The letters of a chain composed in front of a rest, right-nested like the engine's words: `g₁ ≫ (g₂ ≫ (… ≫ (gₙ ≫ T)))`. -/
def Chain.compR : {X Y : B} → Chain X Y → {V : B} → (Y ⟶ V) → (X ⟶ V)
  | _, _, .single g, _, T => g ≫ T
  | _, _, .cons g c, _, T => g ≫ c.compR T

theorem Chain.comp_compR : {X Y : B} → (c : Chain X Y) → {V : B} → (T : Y ⟶ V) → c.comp ≫ T = c.compR T
  | _, _, .single _, _, _ => rfl
  | _, _, .cons g c, _, T => by simp only [Chain.comp, Chain.compR, Category.assoc, Chain.comp_compR c T]

/-- The chain under a strand, with a rest: `(𝟙 W ⊗ g₁) ≫ (… ≫ (𝟙 W ⊗ gₙ) ≫ T)` is `(𝟙 W ⊗ (g₁ ≫ … ≫ gₙ)) ≫ T` (`id_tensorHom_comp`). -/
theorem Chain.tl_compR (W : B) : {X Y : B} → (c : Chain X Y) → {V : B} → (T : W ⊗ Y ⟶ V) → (c.tl W).compR T = (𝟙 W ⊗ₘ c.comp) ≫ T
  | _, _, .single _, _, _ => rfl
  | _, _, .cons g c, _, T => by simp only [Chain.tl, Chain.comp, Chain.compR, Chain.tl_compR W c T, id_tensorHom_comp, Category.assoc]

/-- The chain under two strands, with a rest. -/
theorem Chain.tl_tl_compR (z₁ z₂ : B) : {X Y : B} → (c : Chain X Y) → {V : B} → (T : z₁ ⊗ (z₂ ⊗ Y) ⟶ V) →
    ((c.tl z₂).tl z₁).compR T = (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ c.comp)) ≫ T
  | _, _, .single _, _, _ => rfl
  | _, _, .cons g c, _, T => by
      simp only [Chain.tl, Chain.comp, Chain.compR, Chain.tl_tl_compR z₁ z₂ c T, id_tensorHom_comp, Category.assoc]

/-! ### The source family: a source carried past the letters of a chain -/

/-- The engine's steps carrying the source `S` (at the bottom of the stacking) leftwards past the letters of `c`, last letter first:
each step the splice of `srcBottomPast S gᵢ` into the word, whiskered by the letters before `gᵢ`; the passed letters re-nested under the
pair. -/
def srcSteps {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} → (T : z₁ ⊗ (z₂ ⊗ R₁) ⟶ V) →
    (c.compR (srcEv S R₁ ≫ T) ⟶ srcEv S R₀ ≫ ((c.tl z₂).tl z₁).compR T)
  | _, _, .single g, _, T =>
      (α_ g (srcEv S _) T).inv ≫ (srcBottomPast S g).hom ▷ T ≫ (α_ (srcEv S _) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g)) T).hom
  | _, _, .cons g c, _, T => (g ◁ srcSteps S c T) ≫
      ((α_ g (srcEv S _) _).inv ≫ (srcBottomPast S g).hom ▷ ((c.tl z₂).tl z₁).compR T ≫
        (α_ (srcEv S _) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g)) _).hom)

/-- **The engine's steps past a chain are one carry past its composite** (`srcBottomPast_comp` along the chain). -/
theorem srcSteps_castConj {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} →
    (T : z₁ ⊗ (z₂ ⊗ R₁) ⟶ V) →
    CastConj ((α_ c.comp (srcEv S R₁) T).inv ≫ (srcBottomPast S c.comp).hom ▷ T ≫
        (α_ (srcEv S R₀) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ c.comp)) T).hom) (srcSteps S c T)
  | _, _, .single g, _, T => CastConj.refl _
  | _, _, .cons g c, _, T => by
      have ih := srcSteps_castConj S c T
      show CastConj ((α_ (g ≫ c.comp) (srcEv S _) T).inv ≫ (srcBottomPast S (g ≫ c.comp)).hom ▷ T ≫ (α_ _ _ _).hom) _
      rw [srcBottomPast_comp]
      refine CastConj.trans ?_ (bsb_splice_trans_right _ _
        (IsCastIso.whiskerLeftIso _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))) _).symm
      refine CastConj.trans ?_ (bsb_splice_paste_castConj _ _ _)
      exact CastConj.comp (CastConj.whiskerLeft g ih) (rcR_cj_splice _ (Chain.tl_tl_compR z₁ z₂ c T).symm)

/-! ### The sink family: a sink carried past the letters of a chain -/

/-- The engine's steps carrying the sink `F` (its pair at the top of the stacking) leftwards past the letters of `c`, last letter first:
before the pass the letters sit under the pair, after it they are bare. -/
def sinkSteps {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} → (T : R₁ ⟶ V) →
    (((c.tl y₂).tl y₁).compR (sinkEv F R₁ ≫ T) ⟶ sinkEv F R₀ ≫ c.compR T)
  | _, _, .single g, _, T =>
      (α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (sinkEv F _) T).inv ≫ (sinkBottomPast F g).hom ▷ T ≫ (α_ (sinkEv F _) g T).hom
  | _, _, .cons g c, _, T => ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) ◁ sinkSteps F c T) ≫
      ((α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) (sinkEv F _) _).inv ≫ (sinkBottomPast F g).hom ▷ c.compR T ≫ (α_ (sinkEv F _) g _).hom)

/-- **The engine's sink steps past a chain are one carry past its composite** (`sinkBottomPast_comp` along the chain). -/
theorem sinkSteps_castConj {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} → (T : R₁ ⟶ V) →
    CastConj ((α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c.comp)) (sinkEv F R₁) T).inv ≫ (sinkBottomPast F c.comp).hom ▷ T ≫
        (α_ (sinkEv F R₀) c.comp T).hom) (sinkSteps F c T)
  | _, _, .single g, _, T => CastConj.refl _
  | _, _, .cons g c, _, T => by
      have ih := sinkSteps_castConj F c T
      show CastConj ((α_ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (g ≫ c.comp))) (sinkEv F _) T).inv ≫ (sinkBottomPast F (g ≫ c.comp)).hom ▷ T ≫
        (α_ _ _ _).hom) _
      rw [sinkBottomPast_comp]
      refine CastConj.trans ?_ (bsb_splice_trans_left _ _
        (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))) _) _).symm
      refine CastConj.trans ?_ (bsb_splice_paste_castConj _ _ _)
      exact CastConj.comp (CastConj.whiskerLeft _ ih) (rcR_cj_splice _ (Chain.comp_compR c T))

/-! ### The box family: a box carried past the letters of a chain -/

/-- The engine's steps carrying the box `f` (on the strand above the letters) leftwards past the letters of `c`, last letter first. -/
def boxSteps {X X' : B} (f : X ⟶ X') : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} → (T : X' ⊗ R₁ ⟶ V) →
    ((c.tl X).compR ((f ⊗ₘ 𝟙 R₁) ≫ T) ⟶ (f ⊗ₘ 𝟙 R₀) ≫ (c.tl X').compR T)
  | _, _, .single g, _, T =>
      (α_ (𝟙 X ⊗ₘ g) (f ⊗ₘ 𝟙 _) T).inv ≫ (blockInterchange f g).hom ▷ T ≫ (α_ (f ⊗ₘ 𝟙 _) (𝟙 X' ⊗ₘ g) T).hom
  | _, _, .cons g c, _, T => ((𝟙 X ⊗ₘ g) ◁ boxSteps f c T) ≫
      ((α_ (𝟙 X ⊗ₘ g) (f ⊗ₘ 𝟙 _) _).inv ≫ (blockInterchange f g).hom ▷ (c.tl X').compR T ≫ (α_ (f ⊗ₘ 𝟙 _) (𝟙 X' ⊗ₘ g) _).hom)

/-- **The engine's box steps past a chain are one interchange with its composite** (`blockInterchange_comp_right` along the chain). -/
theorem boxSteps_castConj {X X' : B} (f : X ⟶ X') : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} → (T : X' ⊗ R₁ ⟶ V) →
    CastConj ((α_ (𝟙 X ⊗ₘ c.comp) (f ⊗ₘ 𝟙 R₁) T).inv ≫ (blockInterchange f c.comp).hom ▷ T ≫
        (α_ (f ⊗ₘ 𝟙 R₀) (𝟙 X' ⊗ₘ c.comp) T).hom) (boxSteps f c T)
  | _, _, .single g, _, T => CastConj.refl _
  | _, _, .cons g c, _, T => by
      have ih := boxSteps_castConj f c T
      show CastConj ((α_ (𝟙 X ⊗ₘ (g ≫ c.comp)) (f ⊗ₘ 𝟙 _) T).inv ≫ (blockInterchange f (g ≫ c.comp)).hom ▷ T ≫ (α_ _ _ _).hom) _
      rw [blockInterchange_comp_right]
      refine CastConj.trans ?_ (bsb_splice_trans_left _ _
        (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tensorLeftComp _ _ _)) _) _).symm
      refine CastConj.trans ?_ (bsb_splice_trans_right _ _ (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp _ _ _)) _).symm
      refine CastConj.trans ?_ (bsb_splice_paste_castConj _ _ _)
      exact CastConj.comp (CastConj.whiskerLeft _ ih) (rcR_cj_splice _ (Chain.tl_compR X' c T).symm)

/-! ### The families under a strand: the mover's cells lifted by `tlComp₂₂ W` -/

/-- The chain under three strands, with a rest. -/
theorem Chain.tl_tl_tl_compR (W z₁ z₂ : B) : {X Y : B} → (c : Chain X Y) → {V : B} → (T : W ⊗ (z₁ ⊗ (z₂ ⊗ Y)) ⟶ V) →
    (((c.tl z₂).tl z₁).tl W).compR T = (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ c.comp))) ≫ T
  | _, _, .single _, _, _ => rfl
  | _, _, .cons g c, _, T => by
      simp only [Chain.tl, Chain.comp, Chain.compR, Chain.tl_tl_tl_compR W z₁ z₂ c T, id_tensorHom_comp, Category.assoc]

/-- The engine's steps carrying the source `S` UNDER the strand `W` past the letters of `c` (`tlComp₂₂ W (srcBottomPast S gᵢ)`),
last letter first. -/
def srcStepsUnder (W : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} →
    (T : W ⊗ (z₁ ⊗ (z₂ ⊗ R₁)) ⟶ V) →
    ((c.tl W).compR ((𝟙 W ⊗ₘ srcEv S R₁) ≫ T) ⟶ (𝟙 W ⊗ₘ srcEv S R₀) ≫ (((c.tl z₂).tl z₁).tl W).compR T)
  | _, _, .single g, _, T =>
      (α_ (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ srcEv S _) T).inv ≫ (tlComp₂₂ W (srcBottomPast S g)).hom ▷ T ≫
        (α_ (𝟙 W ⊗ₘ srcEv S _) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g))) T).hom
  | _, _, .cons g c, _, T => ((𝟙 W ⊗ₘ g) ◁ srcStepsUnder W S c T) ≫
      ((α_ (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ srcEv S _) _).inv ≫ (tlComp₂₂ W (srcBottomPast S g)).hom ▷ (((c.tl z₂).tl z₁).tl W).compR T ≫
        (α_ (𝟙 W ⊗ₘ srcEv S _) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ g))) _).hom)

/-- **The engine's source steps under `W` past a chain are one lifted carry past its composite.** -/
theorem srcStepsUnder_castConj (W : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} →
    (T : W ⊗ (z₁ ⊗ (z₂ ⊗ R₁)) ⟶ V) →
    CastConj ((α_ (𝟙 W ⊗ₘ c.comp) (𝟙 W ⊗ₘ srcEv S R₁) T).inv ≫ (tlComp₂₂ W (srcBottomPast S c.comp)).hom ▷ T ≫
        (α_ (𝟙 W ⊗ₘ srcEv S R₀) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ c.comp))) T).hom) (srcStepsUnder W S c T)
  | _, _, .single g, _, T => CastConj.refl _
  | _, _, .cons g c, _, T => by
      have ih := srcStepsUnder_castConj W S c T
      show CastConj ((α_ (𝟙 W ⊗ₘ (g ≫ c.comp)) (𝟙 W ⊗ₘ srcEv S _) T).inv ≫ (tlComp₂₂ W (srcBottomPast S (g ≫ c.comp))).hom ▷ T ≫
        (α_ _ _ _).hom) _
      rw [srcBottomPast_comp, tlComp₂₂_trans, tlComp₂₂_squarePaste]
      simp only [Iso.trans_assoc]
      refine CastConj.trans ?_ (bsb_splice_trans_left _ _ (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tensorLeftComp _ _ _)) _) _).symm
      refine CastConj.trans ?_ (bsb_splice_trans_right _ _ (IsCastIso.trans (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp _ _ _))
        (isCast_tlComp₂₂_of _ _ (IsCastIso.whiskerLeftIso _ (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))))) _).symm
      refine CastConj.trans ?_ (bsb_splice_paste_castConj _ _ _)
      exact CastConj.comp (CastConj.whiskerLeft _ ih) (rcR_cj_splice _ (Chain.tl_tl_tl_compR W z₁ z₂ c T).symm)

/-- The engine's steps carrying the sink `F` UNDER the strand `W` past the letters of `c` (`tlComp₂₂ W (sinkBottomPast F gᵢ)`). -/
def sinkStepsUnder (W : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} → (T : W ⊗ R₁ ⟶ V) →
    ((((c.tl y₂).tl y₁).tl W).compR ((𝟙 W ⊗ₘ sinkEv F R₁) ≫ T) ⟶ (𝟙 W ⊗ₘ sinkEv F R₀) ≫ (c.tl W).compR T)
  | _, _, .single g, _, T =>
      (α_ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) (𝟙 W ⊗ₘ sinkEv F _) T).inv ≫ (tlComp₂₂ W (sinkBottomPast F g)).hom ▷ T ≫
        (α_ (𝟙 W ⊗ₘ sinkEv F _) (𝟙 W ⊗ₘ g) T).hom
  | _, _, .cons g c, _, T => ((𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) ◁ sinkStepsUnder W F c T) ≫
      ((α_ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g))) (𝟙 W ⊗ₘ sinkEv F _) _).inv ≫ (tlComp₂₂ W (sinkBottomPast F g)).hom ▷ (c.tl W).compR T ≫
        (α_ (𝟙 W ⊗ₘ sinkEv F _) (𝟙 W ⊗ₘ g) _).hom)

/-- **The engine's sink steps under `W` past a chain are one lifted carry past its composite.** -/
theorem sinkStepsUnder_castConj (W : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : {R₀ R₁ : B} → (c : Chain R₀ R₁) → {V : B} →
    (T : W ⊗ R₁ ⟶ V) →
    CastConj ((α_ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ c.comp))) (𝟙 W ⊗ₘ sinkEv F R₁) T).inv ≫ (tlComp₂₂ W (sinkBottomPast F c.comp)).hom ▷ T ≫
        (α_ (𝟙 W ⊗ₘ sinkEv F R₀) (𝟙 W ⊗ₘ c.comp) T).hom) (sinkStepsUnder W F c T)
  | _, _, .single g, _, T => CastConj.refl _
  | _, _, .cons g c, _, T => by
      have ih := sinkStepsUnder_castConj W F c T
      show CastConj ((α_ (𝟙 W ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (g ≫ c.comp)))) (𝟙 W ⊗ₘ sinkEv F _) T).inv ≫
        (tlComp₂₂ W (sinkBottomPast F (g ≫ c.comp))).hom ▷ T ≫ (α_ _ _ _).hom) _
      rw [sinkBottomPast_comp, tlComp₂₂_trans, tlComp₂₂_squarePaste]
      refine CastConj.trans ?_ (bsb_splice_trans_left _ _
        (isCast_tlComp₂₂_of _ _ (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _))) _)) _).symm
      refine CastConj.trans ?_ (bsb_splice_trans_left _ _ (IsCastIso.whiskerRightIso (IsCastIso.symm (isCast_tensorLeftComp _ _ _)) _) _).symm
      refine CastConj.trans ?_ (bsb_splice_trans_right _ _ (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftComp _ _ _)) _).symm
      refine CastConj.trans ?_ (bsb_splice_paste_castConj _ _ _)
      exact CastConj.comp (CastConj.whiskerLeft _ ih) (rcR_cj_splice _ (Chain.tl_compR W c T).symm)


/-! ### The frame of the sorted word, block by block -/

/-- A whiskered brick is its splice up to the associator casts. -/
theorem bsb_splice_of_whiskerRight {a b b' c e : B} {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c}
    (Φ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) (R : c ⟶ e) :
    CastConj (Φ ▷ R) ((α_ f₁ f₂ R).inv ≫ Φ ▷ R ≫ (α_ g₁ g₂ R).hom) :=
  CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _))

/-- **The frame of one block of the sorted word is a splice**: `L^•_I ◁ ((K ◁ (Φ ▷ R)) ▷ R_I)` is `(L^•_I ≫ K) ◁ Sp(Φ, R ≫ R_I)`
up to casts. -/
theorem bsb_frame_splice {a b b' c : B} (K : unitObj B ⊗ unitObj B ⟶ a) {f₁ : a ⟶ b} {f₂ : b ⟶ c} {g₁ : a ⟶ b'} {g₂ : b' ⟶ c}
    (Φ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) (R : c ⟶ unitObj B ⊗ unitObj B) :
    CastConj (lunitInv (unitObj B) ◁ ((K ◁ (Φ ▷ R)) ▷ runit (unitObj B)))
      ((lunitInv (unitObj B) ≫ K) ◁ ((α_ f₁ f₂ (R ≫ runit (unitObj B))).inv ≫ Φ ▷ (R ≫ runit (unitObj B)) ≫
        (α_ g₁ g₂ (R ≫ runit (unitObj B))).hom)) :=
  CastConj.trans (CastConj.whiskerLeft _ (bsb_splice_of_whiskerRight Φ _))
    (CastConj.trans (CastConj.whiskerLeft_whiskerLeft (lunitInv (unitObj B)) K _).symm
      (CastConj.whiskerLeft _ (CastConj.trans (CastConj.whiskerLeft K (CastConj.whiskerRight_whiskerRight Φ R _).symm)
        (CastConj.whiskerLeft_whiskerRight K (Φ ▷ R) _).symm)))

/-- The frame of the last block (no rest after it). -/
theorem bsb_frame_splice₀ {a b b' : B} (K : unitObj B ⊗ unitObj B ⟶ a) {f₁ : a ⟶ b} {f₂ : b ⟶ unitObj B ⊗ unitObj B} {g₁ : a ⟶ b'}
    {g₂ : b' ⟶ unitObj B ⊗ unitObj B} (Φ : f₁ ≫ f₂ ⟶ g₁ ≫ g₂) :
    CastConj (lunitInv (unitObj B) ◁ ((K ◁ Φ) ▷ runit (unitObj B)))
      ((lunitInv (unitObj B) ≫ K) ◁ ((α_ f₁ f₂ (runit (unitObj B))).inv ≫ Φ ▷ runit (unitObj B) ≫ (α_ g₁ g₂ (runit (unitObj B))).hom)) :=
  CastConj.trans (CastConj.whiskerLeft _ (bsb_splice_of_whiskerRight Φ _))
    (CastConj.trans (CastConj.whiskerLeft_whiskerLeft (lunitInv (unitObj B)) K _).symm
      (CastConj.whiskerLeft _ (CastConj.whiskerLeft_whiskerRight K Φ _).symm))

/-- **The ladder, one rung**: the framed sorted swap of `cons q Q` is the framed block of `q` followed by the framed sorted swap of `Q`
under the letter `q ⊗ 𝟙` (`compNat` unfolded; the associators are casts). -/
theorem bsb_ladder_cons {X X' : B} (K : unitObj B ⊗ unitObj B ⟶ X ⊗ unitObj B) (S : Chain (unitObj B) (unitObj B)) (q : X ⟶ X')
    (Q : Chain X' (unitObj B)) {s₁ s₂ : unitObj B ⟶ unitObj B} {θ₁ : s₁ ⟶ s₂} {s₃ : unitObj B ⟶ unitObj B} {θ₂ : s₂ ⟶ s₃}
    (h₁ : CastConj (lunitInv (unitObj B) ◁ ((K ◁ ((bssSortedPass q S).hom ▷ (Q.tr (unitObj B)).comp)) ▷ runit (unitObj B))) θ₁)
    (h₂ : CastConj (lunitInv (unitObj B) ◁ (((K ≫ (q ⊗ₘ 𝟙 (unitObj B))) ◁ (bssSortedSwap S Q).hom) ▷ runit (unitObj B))) θ₂) :
    CastConj (lunitInv (unitObj B) ◁ ((K ◁ (bssSortedSwap S (.cons q Q)).hom) ▷ runit (unitObj B))) (θ₁ ≫ θ₂) := by
  show CastConj (lunitInv (unitObj B) ◁ ((K ◁ (compNat (bssSortedPass q S) (bssSortedSwap S Q)).hom) ▷ runit (unitObj B))) (θ₁ ≫ θ₂)
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) _)) ?_
  refine CastConj.comp h₁ ?_
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _)) _)) ?_
  refine CastConj.cast_right ?_ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) _))
  exact CastConj.trans h₂ (CastConj.whiskerLeft _ (CastConj.whiskerRight (CastConj.whiskerLeft_whiskerLeft K _ _).symm _))

/-- The ladder's top rung: the framed sorted swap of the whole chain `cons q Q` (no letter before `q`). -/
theorem bsb_ladder_top {X' : B} (S : Chain (unitObj B) (unitObj B)) (q : unitObj B ⟶ X') (Q : Chain X' (unitObj B))
    {s₁ s₂ : unitObj B ⟶ unitObj B} {θ₁ : s₁ ⟶ s₂} {s₃ : unitObj B ⟶ unitObj B} {θ₂ : s₂ ⟶ s₃}
    (h₁ : CastConj (lunitInv (unitObj B) ◁ (((bssSortedPass q S).hom ▷ (Q.tr (unitObj B)).comp) ▷ runit (unitObj B))) θ₁)
    (h₂ : CastConj (lunitInv (unitObj B) ◁ (((q ⊗ₘ 𝟙 (unitObj B)) ◁ (bssSortedSwap S Q).hom) ▷ runit (unitObj B))) θ₂) :
    CastConj (lunitInv (unitObj B) ◁ ((bssSortedSwap S (.cons q Q)).hom ▷ runit (unitObj B))) (θ₁ ≫ θ₂) := by
  show CastConj (lunitInv (unitObj B) ◁ ((compNat (bssSortedPass q S) (bssSortedSwap S Q)).hom ▷ runit (unitObj B))) (θ₁ ≫ θ₂)
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight]
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _)) ?_
  refine CastConj.comp h₁ ?_
  refine CastConj.cast_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _) _)) ?_
  exact CastConj.cast_right h₂ (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCastIso.associator _ _ _).inv _))


end

end Cattrace.MonoidalBicategory
