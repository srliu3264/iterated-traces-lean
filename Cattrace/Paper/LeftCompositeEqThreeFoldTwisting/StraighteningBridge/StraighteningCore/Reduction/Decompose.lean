import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Bicategory.Monoidal.SlotGenericCells
import Cattrace.Bicategory.Monoidal.BraidingUnitNaturality
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.HeadTail
import Cattrace.Bicategory.Monoidal.ShadowRearrangementKappaNatural

/-!
# `lem_left_composite_core_reduction`, part (R2): the decomposition at the composite slot

The hand tail `Ψ⁰` (`lcrTail`, `Reduction.SlotCells`) as a slot-generic composite on the closed frames of
`SlotGenericCells` (`lcrPsiChain`, `lcrPsi0`): the conversion cells between the library's contexts (`lcrPostAssoc`,
`lcrPrefixComp`, `lcrPrefixAssoc`, `lcrLeftUnitCtx`, `lcrUnitBlockMergeSlotCell'`, `lcrIdCtx`, `lcrLunitInvNatCell`), the chain,
`lcrTail_eq_psi0_app`; the re-whiskering of `kappaTail₈`, `sigmaLower`, `kappaTail₁⁻¹` without the prefix `L•_I ⊙ (C ⊗ C)`
(`lcr_kappaTail₈_hom`, `lcr_sigmaLower_hom`, `lcr_kappaTail₁_inv`); the original reading `lcr_tailOrig` (`θ2`'s tail at `C_5`
is `Ψ⁰` at `C_5` preceded by `υ_I`, G1's `lunitInvIsoRunitInv_comp_braidUnitInv`); and `lcr_decompose`, the node's (R2):
`pre⁰ ; Ψ⁰_{W₊, C*_2 ⊙ C_5} = (Q₊ ◁ kappaHead) ; (glue) ; slotOriginalReading` by `slotGenericCells_decompose`. The
modification axiom of the prefix cell `R• ≅ L• ⊙ b_{I,−}` is G1's `runitInv_iso_lunitInv_braidUnit_natural`
(`lem_braiding_unit_runit_inv_natural`). PLAN.md §2.1, §3.1, §7.14, §7.18.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Generic
variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
variable {obj : B → C} {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')}
  {obj' : B → C} {map' : ∀ {X X' : B}, (X ⟶ X') → (obj' X ⟶ obj' X')}
  {obj'' : B → C} {map'' : ∀ {X X' : B}, (X ⟶ X') → (obj'' X ⟶ obj'' X')}
  {Y : B} {Q Q' Q'' : C}

/-- (c0) Two fixed suffixes re-associated: `(ctx Z ≫ g) ≫ h` to `ctx Z ≫ (g ≫ h)`, the associator of `⊙` (kind (δ)). -/
@[simps]
def lcrPostAssoc (F : SlotContext obj map Y Q) (g : Q ⟶ Q') (h : Q' ⟶ Q'') :
    SlotCell ((F.postcompose g).postcompose h) (F.postcompose (g ≫ h)) where
  app Z := (α_ (F.ctx Z) g h).hom
  compat Z₁ Z₂ := by
    simp only [SlotContext.postcompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
    bicategory

/-- The composite of two pseudonatural prefixes: components `η.app X ≫ η'.app X`, pseudonaturality by `compNat`. -/
@[simps]
def lcrPrefixComp (η : SlotPrefix obj'' map'' obj' map') (η' : SlotPrefix obj' map' obj map) :
    SlotPrefix obj'' map'' obj map where
  app X := η.app X ≫ η'.app X
  nat f := compNat (η.nat f) (η'.nat f)

/-- (c1) A composite prefix against the nested `precompose`s: `(η.app X ≫ η'.app X) ≫ ctx Z` to `η.app X ≫ (η'.app X ≫ ctx Z)`. -/
@[simps]
def lcrPrefixAssoc (η : SlotPrefix obj'' map'' obj' map') (η' : SlotPrefix obj' map' obj map)
    (F : SlotContext obj map Y Q) :
    SlotCell (F.precompose (lcrPrefixComp η η')) ((F.precompose η').precompose η) where
  app Z := (α_ (η.app _) (η'.app _) (F.ctx Z)).hom
  compat Z₁ Z₂ := by
    simp only [SlotContext.precompose, lcrPrefixComp, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc]
    bicategory

end Generic

section Unit
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- (c3) The context `Z ↦ (I ⊗ −).map Z` of the pseudofunctor `leftUnitSource` against `tensorLeftCtx (𝟙 I)`: the same words,
assemblies differing by `tensorLeft_mapComp`'s `ρ_ (𝟙 I)` against `λ_ (𝟙 I)` (`unitors_equal`). -/
@[simps]
def lcrLeftUnitCtx (Y : B) :
    SlotCell (SlotContext.mapCtx (leftUnitSource B (tensorFun B) (unitObj B)) Y)
      (SlotContext.tensorLeftCtx (𝟙 (unitObj B)) Y) where
  app Z := 𝟙 _
  compat Z₁ Z₂ := by
    simp only [SlotContext.mapCtx, SlotContext.tensorLeftCtx, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom, Category.comp_id, whiskerLeft_id, Category.id_comp]
    erw [tensorLeft_mapComp_inv]
    rw [unitors_equal]
    erw [Category.comp_id, whiskerLeft_id, Category.id_comp]

/-- The slot paired with a fixed 1-cell `K : W ⟶ W'` in `B × B`, in the SECOND component: `Z ↦ K ×ₘ Z`, source action
`X ↦ (W, X)`, assembly `(𝟙 W ×ₘ Z₁) ≫ (K ×ₘ Z₂) = (𝟙 W ≫ K) ×ₘ (Z₁ ≫ Z₂) ≅ K ×ₘ (Z₁ ≫ Z₂)` by `l°_K`; its image under `⊗` is
`tensorLeftCtx K Y` definitionally (the mirror of `prodCtx`). -/
abbrev lcrProdCtx' {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotContext (fun X : B => ((W, X) : B × B)) (fun f => 𝟙 W ×ₘ f) Y (W', Y) where
  ctx Z := K ×ₘ Z
  assembly Z₁ Z₂ := Iso.prod (λ_ K) (Iso.refl (Z₁ ≫ Z₂))

/-- `(l°_K, r°_Z) : (𝟙 W ×ₘ Z) ≫ (K ×ₘ 𝟙 Y) ⟶ K ×ₘ Z` in `B × B`, slot-generic (the mirror of `prodRightUnitorCell`); its image
under `⊗` is the second cell of `unitBlockMerge K Z`. -/
@[simps]
def lcrProdUnitorCell' {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotCell ((lcrProdCtx' (𝟙 W) Y).postcompose (K ×ₘ 𝟙 Y)) (lcrProdCtx' K Y) where
  app Z := (λ_ K).hom ×ₘ (ρ_ Z).hom
  compat Z₁ Z₂ := by
    apply Prod.ext <;> simp [SlotContext.postcompose, lcrProdCtx']

/-- (c2) The tensorator with the slot in the SECOND factor: `unitBlockMerge K Z : (𝟙 W ⊗ₘ Z) ≫ (K ⊗ₘ 𝟙 Y) ⟶ K ⊗ₘ Z` as a slot-generic
cell, from `(tensorLeftCtx (𝟙 W) Y).postcompose (K ⊗ₘ 𝟙 Y)` to `tensorLeftCtx K Y` (the left-slot twin of `unitBlockMergeSlotCell`:
the inverse tensorator `SlotCell.mapComp` through `⊗` and the unitors `lcrProdUnitorCell'`). -/
def lcrUnitBlockMergeSlotCell' {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.tensorLeftCtx (𝟙 W) Y).postcompose (K ⊗ₘ 𝟙 Y)) (SlotContext.tensorLeftCtx K Y) :=
  ((SlotCell.mapComp (lcrProdCtx' (𝟙 W) Y) (tensorFun B) (K ×ₘ 𝟙 Y)).invOfIso
      (fun Z => (tensorFun B).mapComp (𝟙 W ×ₘ Z) (K ×ₘ 𝟙 Y)) (fun _ => rfl)).comp
    ((lcrProdUnitorCell' K Y).mapThrough (tensorFun B))

/-- The component of (c2) at `Z` is `unitBlockMerge K Z`. -/
theorem lcrUnitBlockMergeSlotCell'_app {W W' : B} (K : W ⟶ W') {Y X : B} (Z : X ⟶ Y) :
    (lcrUnitBlockMergeSlotCell' K Y).app Z = (unitBlockMerge K Z).hom := rfl

/-- The context `Z ↦ (𝟭 B).map Z` of the identity pseudofunctor against the bare slot `hole`: the same words, the assemblies
`(Iso.refl _).symm` and `Iso.refl _`. -/
@[simps]
def lcrIdCtx (Y : B) {Q : B} (g : Y ⟶ Q) :
    SlotCell ((SlotContext.mapCtx (Pseudofunctor.id B) Y).postcompose g) ((SlotContext.hole Y).postcompose g) where
  app Z := 𝟙 _
  compat Z₁ Z₂ := by
    simp only [SlotContext.mapCtx, SlotContext.hole, SlotContext.postcompose, Iso.trans_hom, Pseudofunctor.id_mapComp,
      whiskerRightIso_hom]
    erw [Iso.refl_symm, Iso.refl_hom, id_whiskerRight, Category.comp_id, Category.comp_id, whiskerLeft_id,
      Category.id_comp]
    erw [whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
    rfl

/-- `L•_{(Z)}⁻¹ : L•_{X'} ⊙ (U_I ⊗ Z) ⟶ Z ⊙ L•_X` as a slot-generic cell between the explicit contexts
`(tensorLeftCtx (𝟙 I) Y).precompose lunitInvPrefix` and `(hole Y).postcompose (lunitInv Y)`: the library's
`SlotCell.ofStrongTrans (lunitEquiv B).inv` inverted, with the context conversions `lcrLeftUnitCtx`, `lcrIdCtx`. -/
def lcrLunitInvNatCell (Y : B) :
    SlotCell ((SlotContext.tensorLeftCtx (𝟙 (unitObj B)) Y).precompose lunitInvPrefix)
      ((SlotContext.hole Y).postcompose (lunitInv Y)) :=
  (((lcrLeftUnitCtx Y).invOfIso (fun Z => Iso.refl (𝟙 (unitObj B) ⊗ₘ Z)) (fun _ => rfl)).precompose lunitInvPrefix).comp <|
  (((SlotCell.ofStrongTrans (lunitEquiv B).inv Y).invOfIso (fun Z => (lunitEquiv B).inv.naturality Z) (fun _ => rfl))).comp <|
  lcrIdCtx Y (lunitInv Y)

/-- The component of `lcrLunitInvNatCell` at `Z` is `(lunitInvNatIso Z).inv`. -/
theorem lcrLunitInvNatCell_app (Y : B) {X : B} (Z : X ⟶ Y) :
    (lcrLunitInvNatCell Y).app Z = (lunitInvNatIso Z).inv := by
  dsimp only [lcrLunitInvNatCell, SlotCell.comp, SlotCell.precompose, SlotCell.invOfIso, lcrIdCtx, lunitInvNatIso]
  simp only [Iso.refl_inv]
  erw [whiskerLeft_id, Category.id_comp, Category.comp_id]

end Unit

end Cattrace.MonoidalBicategory

namespace Cattrace
namespace TwoDualizableData
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N : A ⟶ A)

/-- The prefix `X ↦ L•_X ⊙ b_{I,X}` (the target of the braiding–unit law on `R•`). -/
abbrev lcrLBPrefix :
    SlotPrefix (fun X : B => X) (fun f => f) (fun X => X ⊗ unitObj B) (fun f => f ⊗ₘ 𝟙 (unitObj B)) :=
  lcrPrefixComp lunitInvPrefix (braidLeftPrefix (unitObj B))

/-- The suffix after `(k6)⁻¹` (the target of `lcrTailC1`), the fixed part after `U_I ⊗ Z` before `(k5)⁻¹`. -/
abbrev lcrRestC : unitObj B ⊗ (A ⊗ (lowerDatum d).dual) ⟶ unitObj B :=
  assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ N) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (M ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev

/-- The hand tail as a `SlotCell` chain, phase by phase (the contexts are the library's). -/
noncomputable def lcrPsiChain :
    SlotCell (slotFrameW (lowerDatum d).coev (lcrW0 d M N)) (SlotContext.hole (A ⊗ (lowerDatum d).dual) |>.postcompose (lcrPi d M N)) :=
  -- A
  (lcrPsiA d M N).comp <|
  -- B1a: R• ≅ L• ⊙ b_{I,X'} on the prefix
  (SlotCell.ofModification runitInvPrefix (lcrLBPrefix (B := B))
    (fun X' => (runitInv_iso_lunitInv_braidUnit X').hom) (fun f => runitInv_iso_lunitInv_braidUnit_natural f)
    ((SlotContext.tensorRightCtx (lowerDatum d).coev (A ⊗ (lowerDatum d).dual)).postcompose (lcrNeck d M N))).comp <|
  -- c1: the composite prefix split
  (lcrPrefixAssoc lunitInvPrefix (braidLeftPrefix (unitObj B))
    ((SlotContext.tensorRightCtx (lowerDatum d).coev (A ⊗ (lowerDatum d).dual)).postcompose (lcrNeck d M N))).comp <|
  -- (assoc)⁻¹: b_{I,X'} ≫ ((Z ⊗ C_1) ≫ neck) to (b_{I,X'} ≫ (Z ⊗ C_1)) ≫ neck, under L•
  (((SlotCell.assoc (braidLeftPrefix (unitObj B)) (SlotContext.tensorRightCtx (lowerDatum d).coev (A ⊗ (lowerDatum d).dual))
      (lcrNeck d M N)).invOfIso (fun Z => α_ _ _ _) (fun _ => rfl)).precompose lunitInvPrefix).comp <|
  -- B1b: b_{(Z,C_1)}⁻¹
  ((((braidSlotCell (lowerDatum d).coev (A ⊗ (lowerDatum d).dual)).invOfIso (fun Z => braidNat (lowerDatum d).coev Z) (fun _ => rfl)).postcompose
      (lcrNeck d M N)).precompose lunitInvPrefix).comp <|
  -- c0: ((C_1 ⊗ Z) ≫ b_{X,X}) ≫ neck to (C_1 ⊗ Z) ≫ (b_{X,X} ≫ neck)
  ((lcrPostAssoc (SlotContext.tensorLeftCtx (lowerDatum d).coev (A ⊗ (lowerDatum d).dual)) (braid (A ⊗ (lowerDatum d).dual) (A ⊗ (lowerDatum d).dual)) (lcrNeck d M N)).precompose
      lunitInvPrefix).comp <|
  -- B2-B4, C1-C13 on the suffix
  ((SlotCell.const (SlotContext.tensorLeftCtx (lowerDatum d).coev (A ⊗ (lowerDatum d).dual))
      (lcrSigmaTail d M N ≪≫ (lcrKappaTail d N M).symm).hom).precompose lunitInvPrefix).comp <|
  -- C14: (k7)⁻¹, the tensorator with the slot in the second factor, inverted
  ((((lcrUnitBlockMergeSlotCell' (lowerDatum d).coev (A ⊗ (lowerDatum d).dual)).invOfIso (fun Z => unitBlockMerge (lowerDatum d).coev Z)
      (fun _ => rfl)).postcompose (lcrW0 d N M)).precompose lunitInvPrefix).comp <|
  -- c0: ((𝟙 I ⊗ Z) ≫ (C_1 ⊗ 𝟙 X)) ≫ W⁰(N,M) to (𝟙 I ⊗ Z) ≫ ((C_1 ⊗ 𝟙 X) ≫ W⁰(N,M))
  ((lcrPostAssoc (SlotContext.tensorLeftCtx (𝟙 (unitObj B)) (A ⊗ (lowerDatum d).dual)) ((lowerDatum d).coev ⊗ₘ 𝟙 (A ⊗ (lowerDatum d).dual)) (lcrW0 d N M)).precompose
      lunitInvPrefix).comp <|
  -- C15: (k6)⁻¹ on the suffix
  ((SlotCell.const (SlotContext.tensorLeftCtx (𝟙 (unitObj B)) (A ⊗ (lowerDatum d).dual)) (lcrTailC1 d M N).hom).precompose lunitInvPrefix).comp <|
  -- (assoc)⁻¹: L• ≫ ((𝟙 I ⊗ Z) ≫ rest) to (L• ≫ (𝟙 I ⊗ Z)) ≫ rest
  ((SlotCell.assoc lunitInvPrefix (SlotContext.tensorLeftCtx (𝟙 (unitObj B)) (A ⊗ (lowerDatum d).dual))
      (lcrRestC d M N)).invOfIso (fun Z => α_ _ _ _) (fun _ => rfl)).comp <|
  -- C16: L•_{(Z)}⁻¹ with the suffix
  ((lcrLunitInvNatCell (A ⊗ (lowerDatum d).dual)).postcompose (lcrRestC d M N)).comp <|
  -- c0: (Z ≫ L•_X) ≫ rest to Z ≫ (L•_X ≫ rest)
  (lcrPostAssoc (SlotContext.hole (A ⊗ (lowerDatum d).dual)) (lunitInv (A ⊗ (lowerDatum d).dual)) (lcrRestC d M N)).comp <|
  -- C17-C20: (k4)⁻¹ … (k1)⁻¹ on the suffix after the bare slot
  SlotCell.const (SlotContext.hole (A ⊗ (lowerDatum d).dual)) (lcrTailC2 d M N).hom

/-- `Ψ⁰` as a slot-generic composite on the node's closed frames (`slotGenericCells_decompose`'s input). -/
noncomputable def lcrPsi0 : slotGenericComposite (lowerDatum d).coev (lcrW0 d M N) (lcrPi d M N) :=
  ClosedSlotCell.ofSlotCell (lcrPsiChain d M N)

/-- The component of `Ψ⁰` at `(Λ, Z)` is the explicit tail `lcrTail Λ Z` (the chain's associator cells against the `⊗≫` glue). -/
theorem lcrTail_eq_psi0_app {X' : B} (Λ : unitObj B ⟶ X') (Z : X' ⟶ A ⊗ (lowerDatum d).dual) :
    lcrTail d M N Λ Z = (lcrPsi0 d M N).app Λ Z := by
  simp only [lcrPsi0, lcrPsiChain, ClosedSlotCell.ofSlotCell_app, SlotCell.comp_app, SlotCell.postcompose_app,
    lcrLunitInvNatCell_app]
  dsimp only [lcrTail, lcrPsiA, SlotCell.comp, SlotCell.const, SlotCell.precompose, SlotCell.postcompose,
    SlotCell.invOfIso, SlotCell.ofModification, SlotCell.assoc, SlotCell.mapThrough, SlotCell.mapComp, lcrPostAssoc,
    lcrPrefixAssoc, lcrUnitBlockMergeSlotCell', lcrProdUnitorCell', SlotContext.precompose, SlotContext.postcompose,
    SlotContext.tensorRightCtx, SlotContext.tensorLeftCtx, SlotContext.hole, lcrProdCtx', bicategoricalComp]
  simp only [whiskerLeft_comp, Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
    whiskerLeft_id, Category.id_comp, Category.comp_id]
  bicategory

/-- `(e₁ ≪⊗≫ e₂).hom = e₁.hom ⊗≫ e₂.hom` (by definition; keeps the glue in the `⊗≫` form the `bicategory` tactic reads). -/
theorem lcr_isoComp_hom {a b : B} {f g h i : a ⟶ b} [BicategoricalCoherence g h] (e₁ : f ≅ g) (e₂ : h ≅ i) :
    (e₁ ≪⊗≫ e₂).hom = e₁.hom ⊗≫ e₂.hom := rfl

/-- `(k8) … (k20)` of `kappaLower` are phase A's suffix cell whiskered under `L•_I ⊙ (C ⊗ C)`, up to the bracketing glue. -/
theorem lcr_kappaTail₈_hom :
    (ShadowDatum.kappaTail₈ (lowerDatum d) (lowerDatum d) M N).hom =
      𝟙 _ ⊗≫
        lunitInv (unitObj B) ◁ (((lowerDatum d).coev ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom) := by
  simp only [ShadowDatum.kappaTail₈, ShadowDatum.kappaTail₉, ShadowDatum.kappaTail₁₀, ShadowDatum.kappaTail₁₁,
    ShadowDatum.kappaTail₁₂, ShadowDatum.kappaTail₁₃, ShadowDatum.kappaTail₁₄, ShadowDatum.kappaTail₁₅,
    ShadowDatum.kappaTail₁₆, ShadowDatum.kappaTail₁₇, ShadowDatum.kappaTail₁₈, ShadowDatum.kappaTail₁₉,
    ShadowDatum.kappaTail₂₀, lcrKappaTail, lcr_isoComp_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `sigmaLower` is `s1` on the pairs followed by the suffix cell `lcrSigmaTail` (`s2`, `cyclicShiftBraid`, `s4`) under `L•_I ⊙ (C ⊗ C)`. -/
theorem lcr_sigmaLower_hom :
    (ShadowDatum.sigmaLower (lowerDatum d) (lowerDatum d) M N).hom =
      𝟙 _ ⊗≫ (ShadowDatum.s1 (lowerDatum d) (lowerDatum d)).hom ▷ lcrNeck d M N ⊗≫
        lunitInv (unitObj B) ◁ (((lowerDatum d).coev ⊗ₘ (lowerDatum d).coev) ◁ (lcrSigmaTail d M N).hom) ⊗≫ 𝟙 _ := by
  simp only [ShadowDatum.sigmaLower, lcrSigmaTail, lcr_isoComp_hom, Iso.refl_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- `(kappaTail₁ (N, M))⁻¹ = (k20)⁻¹ … (k1)⁻¹` is phase C: the suffix cell `(lcrKappaTail (N, M))⁻¹` under `L•_I ⊙ (C ⊗ C)`, the
tensorator `(k7)⁻¹`, `(k6)⁻¹` on the suffix (`lcrTailC1`), `(k5)⁻¹`, and `(k4)⁻¹ … (k1)⁻¹` on the suffix (`lcrTailC2`). -/
theorem lcr_kappaTail₁_inv :
    (ShadowDatum.kappaTail₁ (lowerDatum d) (lowerDatum d) N M).inv =
      𝟙 _ ⊗≫ lunitInv (unitObj B) ◁ (((lowerDatum d).coev ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d N M).inv) ⊗≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge (lowerDatum d).coev (lowerDatum d).coev).inv ▷ lcrW0 d N M) ⊗≫
        lunitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ (lowerDatum d).coev) ◁ (lcrTailC1 d M N).hom) ⊗≫
        (ShadowDatum.k5 (lowerDatum d)).inv ▷ lcrRestC d M N ⊗≫
        (lowerDatum d).coev ◁ (lcrTailC2 d M N).hom ⊗≫ 𝟙 _ := by
  simp only [ShadowDatum.kappaTail₁, ShadowDatum.kappaTail₂, ShadowDatum.kappaTail₃, ShadowDatum.kappaTail₄,
    ShadowDatum.kappaTail₅, ShadowDatum.kappaTail₆, ShadowDatum.kappaTail₇, ShadowDatum.kappaTail₈,
    ShadowDatum.kappaTail₉, ShadowDatum.kappaTail₁₀, ShadowDatum.kappaTail₁₁, ShadowDatum.kappaTail₁₂,
    ShadowDatum.kappaTail₁₃, ShadowDatum.kappaTail₁₄, ShadowDatum.kappaTail₁₅, ShadowDatum.kappaTail₁₆,
    ShadowDatum.kappaTail₁₇, ShadowDatum.kappaTail₁₈, ShadowDatum.kappaTail₁₉, ShadowDatum.kappaTail₂₀,
    lcrKappaTail, lcrTailC1, lcrTailC2, lcr_isoComp_hom, bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom,
    Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- The interchange law in its right-associated form. -/
theorem lcr_exchange_assoc {a b c : B} {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) {j : a ⟶ c} (k : g ≫ i ⟶ j) :
    η ▷ h ≫ g ◁ θ ≫ k = f ◁ θ ≫ η ▷ i ≫ k := by
  rw [← Category.assoc, ← whisker_exchange, Category.assoc]

/-- (iii) **The original reading**: `θ2`'s tail read at `C_5` with `L•_I` is `Ψ⁰` at `Z = C_5` with `R•_I` preceded by `υ_I`
(`lunitInvIsoRunitInv`); the suffix cells coincide (the re-whiskering lemmas), `υ_I` passes phase A (the interchange law) and
with the unit part of `s1` at `I` is `braidUnitLunitInvIso⁻¹` (G1's `lunitInvIsoRunitInv_comp_braidUnitInv`). -/
theorem lcr_tailOrig :
    (𝟙 (lcrHeadTgt d M N) ⊗≫ ((ShadowDatum.kappaTail₈ (lowerDatum d) (lowerDatum d) M N).hom ≫
        (ShadowDatum.sigmaLower (lowerDatum d) (lowerDatum d) M N).hom ≫
        (ShadowDatum.kappaLower (lowerDatum d) (lowerDatum d) N M).inv)) =
      (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv.hom ▷ (((lowerDatum d).coev ⊗ₘ (lowerDatum d).coev) ≫ lcrW0 d M N)) ≫
        (lcrPsiChain d M N).app (lowerDatum d).coev := by
  have hκ : (ShadowDatum.kappaLower (lowerDatum d) (lowerDatum d) N M).inv =
      (ShadowDatum.kappaTail₁ (lowerDatum d) (lowerDatum d) N M).inv :=
    congrArg Iso.inv (Iso.ext (ShadowDatum.kappaLower_hom (lowerDatum d) (lowerDatum d) N M))
  rw [lcr_kappaTail₈_hom, lcr_sigmaLower_hom, hκ, lcr_kappaTail₁_inv]
  simp only [lcrPsiChain, SlotCell.comp_app, SlotCell.postcompose_app, lcrLunitInvNatCell_app]
  dsimp only [lcrPsiA, SlotCell.comp, SlotCell.const, SlotCell.precompose, SlotCell.postcompose,
    SlotCell.invOfIso, SlotCell.ofModification, SlotCell.assoc, SlotCell.mapThrough, SlotCell.mapComp, lcrPostAssoc,
    lcrPrefixAssoc, lcrUnitBlockMergeSlotCell', lcrProdUnitorCell', SlotContext.precompose, SlotContext.postcompose,
    SlotContext.tensorRightCtx, SlotContext.tensorLeftCtx, SlotContext.hole, lcrProdCtx', bicategoricalComp,
    ShadowDatum.s1, ShadowDatum.k5, lunitInvNatIso]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.refl_inv, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  rw [lcr_exchange_assoc (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv).hom
    (((lowerDatum d).coev ⊗ₘ (lowerDatum d).coev) ◁ (lcrKappaTail d M N).hom)]
  erw [← comp_whiskerRight_assoc (Cattrace.MonoidalBicategory.lunitInvIsoRunitInv).hom
    (runitInv_iso_lunitInv_braidUnit (unitObj B)).hom]
  erw [lunitInvIsoRunitInv_comp_braidUnitInv]
  bicategory

variable (P : A ⟶ A)

/-- (R2) **the decomposition at the composite slot**: `pre⁰ ; Ψ⁰_{W₊, Z₀} = (Q₊ ◁ kappaHead) ; (frame glue) ; slotOriginalReading`
(`slotGenericCells_decompose` at `Λ = W₊`, `Z₁ = C*_2`, `Z₂ = C_5`, through `lcrTail_eq_psi0_app`); the glue is `pre0`'s own. -/
theorem lcr_decompose :
    pre0 d M N P ≫ lcrTail d M N (pentLWplus d M N P) (d.coevDual ≫ d.coev) =
      (pentLQplus d M N P ◁ (kappaHead d M N).hom) ≫
        (eqToHom (d.dsh_obj P) ▷ (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N))) ≫
        (⊗𝟙 : (d.evDual ≫ (braid d.dual A ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫
            (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N)) ≅
          pentLWplus d M N P ≫ (d.coevDual ≫ (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N)))).hom ≫
        slotOriginalReading (lcrPsi0 d M N) (pentLWplus d M N P) d.coevDual d.coev := by
  rw [lcrTail_eq_psi0_app]
  simp only [pre0, bicategoricalComp]
  erw [Category.assoc, Category.assoc, Category.assoc, slotGenericCells_decompose]
  rfl

end TwoDualizableData
end Cattrace
