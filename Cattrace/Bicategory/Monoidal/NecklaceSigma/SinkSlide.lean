import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Swaps
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.Symmetric

/-!
# The Σ-commutation library, part 8: the sink slides (NecklaceSigma.SinkSlide)

(G2 cast-calculus hand, for G4's Σ-bricks `lcj1s24NB1/7/15/25`.) The Σ-cores of the bricks whose two Σ-words differ by a
**braid slide of the sink**: the normalizer slides the sink pair `E6` over a strand (`slideOverT`, `slideOverTop`) or carries it past
a crossing (`X1`), and the two `N past E6` swaps then sit on the two sides of the braid block, with the sink at different depths. The
two Σ-cells are not conjugate by casts alone (the slide crosses `tensorObj_assoc`/`tensorObj_unit`); the relation is the cocycle
GM2 (`blockInterchange_comp_left_castConj`) on the slide's 1-cell equation with the braid's interchanger a cast (QS.3), bridged by
the Gray strand laws (`interchanger_tensorHom_id_id_tensorHom_heq`, `id_tensorHom_interchanger_heq`) and transported by
`CastConj.of_heq` (NecklaceSigma.HEqTransport).

* §1 HEq tools: casts vanish under `HEq` (`heq_cast_comp`, `heq_comp_cast`, `heq_casts`, `heq_of_castConj`, `CastConj.of_heq_same`),
  whiskering by a cast 1-cell vanishes (`heq_eqToHom_whiskerLeft`, `heq_whiskerRight_eqToHom`), `Iso.heq_inv_of_heq_hom`.
* §2 The depth wrapper `tlWhisk x` under `HEq`: `heq_tlWhisk_congr`, `heq_tlWhisk_casts`, `heq_tlWhisk_whiskerLeft`
  (`𝟙 x ⊗ (u ◁ θ)` against `(𝟙 x ⊗ u) ◁ (𝟙 x ⊗ θ)`), `heq_tlComp₂₂_tlWhisk`, and the **wrapper lemma**
  `CastConj.tlComp₂₂_whiskerLeft`: a prefix letter outside `tlComp₂₂ x` is pushed inside (iterated once per depth layer).
* §3 GM2 as `HEq`s with the cast factor erased: `gm2a_hom_heq_left/right`, `gm2a_inv_heq_left/right`, `gm2b_hom_heq_left`.
* §4 The sink mover is the interchanger: `heq_sinkBottomPast_hom`, `heq_sinkBottomPast_inv`, the sink letter `heq_sinkLetter`.
* §5 The cores: `slideOverT_core` (bricks `lcj1s24NB1`, `lcj1s24NB7`: the sink slides over a strand `Z` below the box's
  strand `T`, class "partner change by `slideOverT`"), stated for arbitrary `F : y₁ ⊗ y₂ ⟶ 𝟙`, `Z T T'`, `E : T ⟶ T'`.
  The cores of `lcj1s24NB15` (the sink slides over the box's own strand, `slideOverTop`) and `lcj1s24NB25` (box and sink carried
  past a crossing of the box's strand) follow in `NecklaceSigma.SinkSlideTop`.

Every lemma is cast-free in SIGMA_LIB.md's sense except through the quasistrict facts it cites by name (`isCast_blockInterchange_eval`
(QS.3), `braid_natural_id_snd`/`braid_unit_fst` (QS.2, CSS.2), `isCast_tensorLeftComp`, the associator/unitor casts).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

/-! ## §1 HEq tools -/

section HEqTools

variable {B : Type u} [Bicategory.{w, v} B]

theorem heq_cast_comp {X Y : B} {f g h : X ⟶ Y} {κ : f ⟶ g} (hκ : IsCast κ) (θ : g ⟶ h) : HEq (κ ≫ θ) θ := by
  obtain ⟨p, rfl⟩ := hκ; exact eqToHom_comp_heq θ p

theorem heq_comp_cast {X Y : B} {f g h : X ⟶ Y} (θ : f ⟶ g) {κ : g ⟶ h} (hκ : IsCast κ) : HEq (θ ≫ κ) θ := by
  obtain ⟨p, rfl⟩ := hκ; exact comp_eqToHom_heq θ p

theorem heq_casts {X Y : B} {f g h k : X ⟶ Y} {κ₁ : f ⟶ g} (h₁ : IsCast κ₁) (θ : g ⟶ h) {κ₂ : h ⟶ k} (h₂ : IsCast κ₂) :
    HEq (κ₁ ≫ θ ≫ κ₂) θ :=
  (heq_cast_comp h₁ _).trans (heq_comp_cast θ h₂)

/-- A conjugate is heterogeneously equal to its `Σ`-word. -/
theorem heq_of_castConj {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (h : CastConj W θ) : HEq θ W := by
  obtain ⟨p, q, rfl⟩ := h; exact heq_casts (IsCast.eqToHom p) W (IsCast.eqToHom q)

/-- In one hom-category, a heterogeneous equality with equal endpoints is a conjugacy. -/
theorem CastConj.of_heq_same {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'} (hs : s' = s) (ht : t = t')
    (h : HEq θ W) : CastConj W θ := by
  subst hs ht; cases eq_of_heq h; exact CastConj.refl _

theorem heq_eqToHom_whiskerLeft [Bicategory.Strict B] {X X' Y : B} (p : X' = X) {f g : X ⟶ Y} (θ : f ⟶ g) :
    HEq (eqToHom p ◁ θ) θ := by
  subst p
  rw [eqToHom_refl, Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.leftUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

theorem heq_whiskerRight_eqToHom [Bicategory.Strict B] {X Y Y' : B} {f g : X ⟶ Y} (θ : f ⟶ g) (q : Y = Y') :
    HEq (θ ▷ eqToHom q) θ := by
  subst q
  rw [eqToHom_refl, Bicategory.whiskerRight_id, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso]
  simp only [eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

theorem heq_eqToHom_whiskerLeft_whiskerRight [Bicategory.Strict B] {X X' Y Y' : B} (p : X' = X) {f g : X ⟶ Y} (θ : f ⟶ g)
    (q : Y = Y') : HEq ((eqToHom p ◁ θ) ▷ eqToHom q) θ :=
  (heq_whiskerRight_eqToHom _ q).trans (heq_eqToHom_whiskerLeft p θ)

/-- Heterogeneously equal `hom`s of isos (over equal 0-cells and 1-cells) have heterogeneously equal `inv`s. -/
theorem Iso.heq_inv_of_heq_hom {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {s t : X ⟶ Y} {s' t' : X' ⟶ Y'} (hs : HEq s s')
    (ht : HEq t t') {e : s ≅ t} {e' : s' ≅ t'} (h : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  subst hX hY; cases eq_of_heq hs; cases eq_of_heq ht
  have : e = e' := CategoryTheory.Iso.ext (eq_of_heq h)
  subst this; rfl

end HEqTools

namespace MonoidalBicategory

/-! ## §2 The depth wrapper under `HEq` -/

section Wrapper

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `HEq` congruence for `𝟙 x ⊗ −` on 2-cells (as `map₂ (𝟙 ×ₘ −)`). -/
theorem heq_tlWhisk_congr (x : B) {Y Y' Y₀ Y₀' : B} (hY : Y = Y₀) (hY' : Y' = Y₀') {s t : Y ⟶ Y'} {s₀ t₀ : Y₀ ⟶ Y₀'}
    (hs : HEq s s₀) (ht : HEq t t₀) {θ : s ⟶ t} {θ₀ : s₀ ⟶ t₀} (h : HEq θ θ₀) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ s ⟶ 𝟙 x ⊗ₘ t)
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ₀) : 𝟙 x ⊗ₘ s₀ ⟶ 𝟙 x ⊗ₘ t₀) := by
  subst hY hY'; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq h; rfl

/-- `HEq` congruence for `− ⊗ ψ` in the first slot. -/
theorem heq_tensorHom_congr_left {X X' X₀ X₀' : B} (hX : X = X₀) (hX' : X' = X₀') {φ : X ⟶ X'} {φ₀ : X₀ ⟶ X₀'}
    (h : HEq φ φ₀) {Y Y' : B} (ψ : Y ⟶ Y') : HEq (φ ⊗ₘ ψ) (φ₀ ⊗ₘ ψ) := by
  subst hX hX'; cases eq_of_heq h; rfl

/-- The casts around a 2-cell vanish under `𝟙 x ⊗ −`. -/
theorem heq_tlWhisk_casts (x : B) {Y Y' : B} {s s' t t' : Y ⟶ Y'} (p : s' = s) (θ : s ⟶ t) (q : t = t') :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (eqToHom p ≫ θ ≫ eqToHom q)) : 𝟙 x ⊗ₘ s' ⟶ 𝟙 x ⊗ₘ t')
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ s ⟶ 𝟙 x ⊗ₘ t) := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact HEq.rfl

/-- The tensorator of `𝟙 x ⊗ −` at a composite is a cast (`tensorLeftComp` is). -/
theorem isCast_tensor_mapComp_id_left (x : B) {Y Z W : B} (u : Y ⟶ Z) (a : Z ⟶ W) :
    IsCastIso ((tensorFun B).mapComp (𝟙 x ×ₘ u) (𝟙 x ×ₘ a)) := by
  have h : ((tensorFun B).mapComp (𝟙 x ×ₘ u) (𝟙 x ×ₘ a)).symm =
      tensorLeftComp x u a ≪≫ ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 x)) (Iso.refl (u ≫ a)))).symm := by
    ext
    simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h' : IsCastIso ((tensorFun B).mapComp (𝟙 x ×ₘ u) (𝟙 x ×ₘ a)).symm := by
    rw [h]
    exact (isCast_tensorLeftComp x u a).trans
      (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor (𝟙 x)) (IsCastIso.refl (u ≫ a))).symm
  exact h'.symm

/-- **`𝟙 x ⊗ −` is strict on whiskers**: `(𝟙 x ⊗ u) ◁ (𝟙 x ⊗ θ)` is `𝟙 x ⊗ (u ◁ θ)` up to the casts of the tensorators and
the unitor of `𝟙 x` (`map₂_whisker_left` of the tensor pseudofunctor). -/
theorem heq_tlWhisk_whiskerLeft (x : B) {P Q R : B} (u : P ⟶ Q) {a a' : Q ⟶ R} (θ : a ⟶ a') :
    HEq ((𝟙 x ⊗ₘ u) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a'))
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (u ◁ θ)) : 𝟙 x ⊗ₘ (u ≫ a) ⟶ 𝟙 x ⊗ₘ (u ≫ a')) := by
  have e₁ : (tensorFun B).map₂ ((𝟙 x ×ₘ u) ◁ (𝟙 (𝟙 x) ×ₘ θ : (𝟙 x ×ₘ a) ⟶ (𝟙 x ×ₘ a'))) =
      (tensorFun B).map₂ ((λ_ (𝟙 x)).hom ×ₘ 𝟙 (u ≫ a) : ((𝟙 x ≫ 𝟙 x) ×ₘ (u ≫ a)) ⟶ (𝟙 x ×ₘ (u ≫ a))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (u ◁ θ) : (𝟙 x ×ₘ (u ≫ a)) ⟶ (𝟙 x ×ₘ (u ≫ a'))) ≫
        (tensorFun B).map₂ ((λ_ (𝟙 x)).inv ×ₘ 𝟙 (u ≫ a') : (𝟙 x ×ₘ (u ≫ a')) ⟶ ((𝟙 x ≫ 𝟙 x) ×ₘ (u ≫ a'))) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have e₂ := (tensorFun B).map₂_whisker_left (𝟙 x ×ₘ u) (𝟙 (𝟙 x) ×ₘ θ : (𝟙 x ×ₘ a) ⟶ (𝟙 x ×ₘ a'))
  rw [e₁] at e₂
  have hW : HEq (((tensorFun B).mapComp (𝟙 x ×ₘ u) (𝟙 x ×ₘ a)).hom ≫
      (𝟙 x ⊗ₘ u) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a') ≫
      ((tensorFun B).mapComp (𝟙 x ×ₘ u) (𝟙 x ×ₘ a')).inv)
      ((𝟙 x ⊗ₘ u) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a')) :=
    heq_casts (isCast_tensor_mapComp_id_left x u a) _ (isCast_tensor_mapComp_id_left x u a').inv
  have hT : HEq ((tensorFun B).map₂ ((λ_ (𝟙 x)).hom ×ₘ 𝟙 (u ≫ a) : ((𝟙 x ≫ 𝟙 x) ×ₘ (u ≫ a)) ⟶ (𝟙 x ×ₘ (u ≫ a))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (u ◁ θ) : (𝟙 x ×ₘ (u ≫ a)) ⟶ (𝟙 x ×ₘ (u ≫ a'))) ≫
      (tensorFun B).map₂ ((λ_ (𝟙 x)).inv ×ₘ 𝟙 (u ≫ a') : (𝟙 x ×ₘ (u ≫ a')) ⟶ ((𝟙 x ≫ 𝟙 x) ×ₘ (u ≫ a'))))
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (u ◁ θ)) : 𝟙 x ⊗ₘ (u ≫ a) ⟶ 𝟙 x ⊗ₘ (u ≫ a')) :=
    heq_casts (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor (𝟙 x)) (IsCastIso.refl (u ≫ a))) _
      (IsCastIso.tensor_map₂_prod (IsCastIso.leftUnitor (𝟙 x)) (IsCastIso.refl (u ≫ a'))).inv
  exact (hW.symm.trans (heq_of_eq e₂.symm)).trans hT

theorem heq_tlComp₂₂_tlWhisk (x : B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (σ : a ≫ b ≅ a' ≫ b') : HEq (tlComp₂₂ x σ).hom (tlWhisk x σ).hom :=
  heq_of_castConj (tlComp₂₂_castConj_tlWhisk x σ)

/-- **The wrapper lemma.** A prefix letter `bb` whiskering a depth-`x` swap from outside the wrapper `tlComp₂₂ x` is conjugate to
the letter inside: from `CastConj (bb ◁ τ.hom) σ.hom` (at the swap's depth) to
`CastConj ((𝟙 x ⊗ bb) ◁ (tlComp₂₂ x τ).hom) (tlComp₂₂ x σ).hom`. Iterated once per depth layer of a brick. -/
theorem _root_.Cattrace.CastConj.tlComp₂₂_whiskerLeft (x : B) {Y Y₁ Z Z' Z₁ Z₁' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'}
    {b' : Z' ⟶ W} {σ : a ≫ b ≅ a' ≫ b'} {bb : Y ⟶ Y₁} {c : Y₁ ⟶ Z₁} {d : Z₁ ⟶ W} {c' : Y₁ ⟶ Z₁'} {d' : Z₁' ⟶ W}
    {τ : c ≫ d ≅ c' ≫ d'} (h : CastConj (bb ◁ τ.hom) σ.hom) :
    CastConj ((𝟙 x ⊗ₘ bb) ◁ (tlComp₂₂ x τ).hom) (tlComp₂₂ x σ).hom := by
  obtain ⟨p, q, e⟩ := h
  refine CastConj.of_heq_same ?_ ?_ ?_
  · simp only [← id_tensorHom_comp, p]
  · simp only [← id_tensorHom_comp, q]
  · refine (heq_tlComp₂₂_tlWhisk x σ).trans ?_
    have e' : (tlWhisk x σ).hom =
        ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (eqToHom p ≫ bb ◁ τ.hom ≫ eqToHom q)) : 𝟙 x ⊗ₘ (a ≫ b) ⟶ 𝟙 x ⊗ₘ (a' ≫ b')) := by
      rw [← e]; rfl
    rw [e']
    refine (heq_tlWhisk_casts x p (bb ◁ τ.hom) q).trans ?_
    refine (heq_tlWhisk_whiskerLeft x bb τ.hom).symm.trans ?_
    exact heq_whiskerLeft_congr rfl rfl rfl HEq.rfl (heq_of_eq (id_tensorHom_comp x c d))
      (heq_of_eq (id_tensorHom_comp x c' d')) (heq_tlComp₂₂_tlWhisk x τ).symm

/-! ## §3 GM2 with the cast factor erased -/

theorem gm2a_hom_heq_left {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hu : IsCastIso (blockInterchange u G)) :
    HEq (blockInterchange (u ≫ v) G).hom ((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).hom) := by
  refine (heq_of_castConj (CastConj.blockInterchange_comp_left_castConj u v G)).trans ?_
  exact (heq_cast_comp (IsCast.whiskerRight hu _) _).trans (heq_cast_comp (IsCastIso.associator _ _ _) _)

theorem gm2a_hom_heq_right {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hv : IsCastIso (blockInterchange v G)) :
    HEq (blockInterchange (u ≫ v) G).hom ((blockInterchange u G).hom ▷ (v ⊗ₘ 𝟙 Y')) := by
  refine (heq_of_castConj (CastConj.blockInterchange_comp_left_castConj u v G)).trans ?_
  exact heq_comp_cast _ (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ hv))

/-- GM2 (first block) for the inverses. -/
theorem gm2a_inv_castConj {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    CastConj (((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv ≫ (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).inv) ≫
        (blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y'))
      (blockInterchange (u ≫ v) G).inv :=
  CastConj.inv (W := whiskerRightIso (blockInterchange u G) (v ⊗ₘ 𝟙 Y') ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v G))
    (e := blockInterchange (u ≫ v) G) (CastConj.blockInterchange_comp_left_castConj u v G)

theorem gm2a_inv_heq_left {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hu : IsCastIso (blockInterchange u G)) :
    HEq (blockInterchange (u ≫ v) G).inv ((u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv) := by
  refine (heq_of_castConj (gm2a_inv_castConj u v G)).trans ?_
  exact (heq_comp_cast _ (IsCast.whiskerRight hu.inv _)).trans (heq_comp_cast _ (IsCastIso.associator _ _ _).inv)

theorem gm2a_inv_heq_right {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y')
    (hv : IsCastIso (blockInterchange v G)) :
    HEq (blockInterchange (u ≫ v) G).inv ((blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y')) := by
  refine (heq_of_castConj (gm2a_inv_castConj u v G)).trans ?_
  exact heq_cast_comp (IsCast.comp (IsCast.whiskerLeft _ hv.inv) (IsCastIso.associator _ _ _).inv) _

theorem gm2b_hom_heq_left {X X' Y Y' Y'' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'')
    (h₂ : IsCastIso (blockInterchange f g₂)) :
    HEq (blockInterchange f (g₁ ≫ g₂)).hom ((blockInterchange f g₁).hom ▷ (𝟙 X' ⊗ₘ g₂)) := by
  refine (heq_of_castConj (CastConj.blockInterchange_comp_right_castConj f g₁ g₂)).trans ?_
  exact (heq_cast_comp (IsCast.whiskerLeft _ h₂) _).trans (heq_cast_comp (IsCastIso.associator _ _ _).inv _)

/-! ## §4 The sink mover is the interchanger -/

/-- The sink letter `a^• ⊙ (F ⊗ U_R) ⊙ L` is `F ⊗ U_R` up to the casts. -/
theorem heq_sinkLetter {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (R : B) :
    HEq (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) (F ⊗ₘ 𝟙 R) := by
  rw [assocInv_eqToHom, lunit_eqToHom]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

theorem heq_sinkBottomPast_hom {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    HEq (sinkBottomPast F E).hom (blockInterchange F E).hom := by
  rw [sinkBottomPast_hom_eq_sigma]
  refine (heq_cast_comp (IsCastIso.associator _ _ _).inv _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerRight (isCast_assocInvNat _ _ _) _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerRight (IsCast.whiskerLeft _ (isCast_tensorIdLeft _ _ _)) _) _).trans ?_
  refine (heq_cast_comp (IsCastIso.associator _ _ _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) _).trans ?_
  refine (heq_comp_cast _ (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
    (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitNat _)))
      (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) (IsCastIso.associator _ _ _).inv)))).trans ?_
  rw [assocInv_eqToHom, lunit_eqToHom]
  exact (heq_eqToHom_whiskerLeft _ _).trans (heq_whiskerRight_eqToHom _ _)

/-- The source of the sink mover against the source of the interchanger. -/
theorem heq_sink_src {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    HEq ((F ⊗ₘ 𝟙 R) ≫ (𝟙 (unitObj B) ⊗ₘ E)) ((assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) ≫ E) :=
  heq_comp_congr (tensorObj_assoc y₁ y₂ R) (unit_tensorObj R) (unit_tensorObj R') (heq_sinkLetter F R).symm
    (heq_of_eq_conj (unit_tensorObj R).symm (unit_tensorObj R').symm (id_tensorHom E) : HEq E (𝟙 (unitObj B) ⊗ₘ E)).symm

end Wrapper

/-! ## §5 The cores -/

section Cores

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The target of the sink mover against the target of the interchanger. -/
theorem heq_sink_tgt {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    HEq ((𝟙 (y₁ ⊗ y₂) ⊗ₘ E) ≫ (F ⊗ₘ 𝟙 R')) ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ (assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R')) :=
  heq_comp_congr (tensorObj_assoc y₁ y₂ R) (tensorObj_assoc y₁ y₂ R') (unit_tensorObj R') (heq_id_id_tensorHom y₁ y₂ E)
    (heq_sinkLetter F R').symm

/-- **The sink mover's inverse is the interchanger** `Σ_{F,E}` (`sinkBottomPast = Σ⁻¹` between unit and associator casts). -/
theorem heq_sinkBottomPast_inv {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') :
    HEq (sinkBottomPast F E).inv (interchanger F E).hom := by
  rw [← blockInterchange_inv_eq_interchanger_hom]
  exact Iso.heq_inv_of_heq_hom (tensorObj_assoc y₁ y₂ R).symm (unit_tensorObj R').symm (heq_sink_tgt F E).symm
    (heq_sink_src F E).symm (heq_sinkBottomPast_hom F E)

/-- The braid block of the slide `slideOverT F Z T` of the sink pair `y₁ ⊗ y₂` over the strand `Z` (the rest `T` carried),
spelled as the normalizer's letter `nrmlE6_k`. -/
abbrev slideBlock (y₁ y₂ Z T : B) : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) ⟶ Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) :=
  (((assocInv y₁ y₂ (Z ⊗ T)) ≫ (assocInv (y₁ ⊗ y₂) Z T)) ≫ ((braid (y₁ ⊗ y₂) Z) ⊗ₘ 𝟙 T)) ≫
    ((assoc Z (y₁ ⊗ y₂) T) ≫ (𝟙 Z ⊗ₘ (assoc y₁ y₂ T)))

/-- The slide of a sink over the top strand `Z` as a 1-cell equation (QS.2: the braiding is natural at identities, and the unit
braiding is a cast). -/
theorem tensorHom_id_comp_lunit_eq_braid {y₁ y₂ Z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (F ⊗ₘ 𝟙 Z) ≫ lunit Z = braid (y₁ ⊗ y₂) Z ≫ (𝟙 Z ⊗ₘ F) ≫ runit Z := by
  rw [← Category.assoc, ← braid_natural_id_snd F, Category.assoc, braid_unit_fst, lunit_eqToHom, runit_eqToHom,
    eqToHom_trans]

/-- The core slide equation on the three strands `y₁ y₂ Z`: the sink letter at `R = Z` is the braid followed by the sink under `Z`. -/
theorem sinkLetter_eq_slide {y₁ y₂ Z : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    assocInv y₁ y₂ Z ≫ (F ⊗ₘ 𝟙 Z) ≫ lunit Z =
      (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z) ≫ ((𝟙 Z ⊗ₘ F) ≫ runit Z) := by
  rw [tensorHom_id_comp_lunit_eq_braid]; simp only [Category.assoc]

/-- `Σ_{a^• ⊙ b, E}` is a cast (a coherence word). -/
theorem isCast_blockInterchange_assocInv_braid {y₁ y₂ Z Y Y' : B} (E : Y ⟶ Y') :
    IsCastIso (blockInterchange (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z) E) :=
  isCast_blockInterchange_eval (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom Z))
    (Word.braid (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom Z))) E

/-- The slide block is `(a^• ⊙ b) ⊗ U_T` up to the casts of reassociation. -/
theorem slideBlock_eq {y₁ y₂ Z T : B} :
    slideBlock y₁ y₂ Z T =
      eqToHom (by simp only [tensorObj_assoc] : y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) = (y₁ ⊗ (y₂ ⊗ Z)) ⊗ T) ≫
        ((assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z) ⊗ₘ 𝟙 T) ≫
        eqToHom (by simp only [tensorObj_assoc] : (Z ⊗ (y₁ ⊗ y₂)) ⊗ T = Z ⊗ (y₁ ⊗ (y₂ ⊗ T))) := by
  simp only [slideBlock, comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The Σ-core of a `slideOverT` brick** (`lcj1s24NB1`: `Z = T = d.dual`… `(Z, T, E) = (d.dual, d.dual ⊗ A, 𝟙 d.dual ⊗ₘ N)`;
`lcj1s24NB7`: `(d.dual, A, N)` one depth lower). The swap of `E` (on `T`) with the sink at `R = Z ⊗ T` is conjugate to the slide
block followed by the swap of `E` with the sink under `Z` (depth wrapper `tlComp₂₂ Z`). Route: both sides are transported to the
flat interchangers on `(y₁ ⊗ (y₂ ⊗ Z)) ⊗ T`; there GM2 on `sinkLetter_eq_slide` with `Σ_{a^• ⊙ b, E}` and `Σ_{R_Z, E}` casts gives
the core, and the strand laws (D-iii) `interchanger_tensorHom_id_id_tensorHom_heq` (left) and (D-ii) `id_tensorHom_interchanger_heq`
(right) bridge back. -/
theorem slideOverT_core {y₁ y₂ T T' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) (E : T ⟶ T') :
    CastConj (slideBlock y₁ y₂ Z T ◁ (tlComp₂₂ Z (sinkBottomPast F E).symm).hom)
      (sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm.hom := by
  -- the flat 1-cells
  set u : y₁ ⊗ (y₂ ⊗ Z) ⟶ Z ⊗ (y₁ ⊗ y₂) := assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z with hu_def
  set v : Z ⊗ (y₁ ⊗ y₂) ⟶ Z := (𝟙 Z ⊗ₘ F) ≫ runit Z with hv_def
  have hX : (y₁ ⊗ (y₂ ⊗ Z)) ⊗ T = y₁ ⊗ (y₂ ⊗ (Z ⊗ T)) := by simp only [tensorObj_assoc]
  have hX' : (y₁ ⊗ (y₂ ⊗ Z)) ⊗ T' = y₁ ⊗ (y₂ ⊗ (Z ⊗ T')) := by simp only [tensorObj_assoc]
  have hM : (Z ⊗ (y₁ ⊗ y₂)) ⊗ T = Z ⊗ (y₁ ⊗ (y₂ ⊗ T)) := by simp only [tensorObj_assoc]
  have hM' : (Z ⊗ (y₁ ⊗ y₂)) ⊗ T' = Z ⊗ (y₁ ⊗ (y₂ ⊗ T')) := by simp only [tensorObj_assoc]
  have hZ : (Z ⊗ unitObj B) ⊗ T = Z ⊗ T := by simp only [tensorObj_assoc, tensorObj_unit]
  have hZ' : (Z ⊗ unitObj B) ⊗ T' = Z ⊗ T' := by simp only [tensorObj_assoc, tensorObj_unit]
  have hu : IsCastIso (blockInterchange u E) := isCast_blockInterchange_assocInv_braid E
  have hr : IsCastIso (blockInterchange (runit Z) E) := by
    rw [runit_eqToHom]; exact isCast_blockInterchange_eqToHom_fst _ E
  -- the flat core: GM2 twice
  have flat : CastConj ((u ⊗ₘ 𝟙 T) ◁ ((blockInterchange (𝟙 Z ⊗ₘ F) E).inv ▷ (runit Z ⊗ₘ 𝟙 T')))
      (blockInterchange (u ≫ v) E).inv := by
    have g1 : CastConj ((u ⊗ₘ 𝟙 T) ◁ (blockInterchange v E).inv) (blockInterchange (u ≫ v) E).inv :=
      (gm2a_inv_castConj u v E).trans (CastConj.comp_right (CastConj.comp_right (CastConj.refl _)
        (IsCastIso.associator _ _ _).inv) (IsCast.whiskerRight hu.inv _))
    have g2 : CastConj ((blockInterchange (𝟙 Z ⊗ₘ F) E).inv ▷ (runit Z ⊗ₘ 𝟙 T')) (blockInterchange v E).inv :=
      (gm2a_inv_castConj (𝟙 Z ⊗ₘ F) (runit Z) E).trans (CastConj.comp_left (IsCast.comp (IsCast.whiskerLeft _ hr.inv)
        (IsCastIso.associator _ _ _).inv) (CastConj.refl _))
    exact g1.trans (g2.whiskerLeft _)
  -- the slide, flat
  have huv : HEq (u ≫ v) (F ⊗ₘ 𝟙 Z) :=
    (heq_of_eq (sinkLetter_eq_slide F).symm).trans (heq_sinkLetter F Z)
  have hsink : ∀ S : B, HEq ((u ≫ v) ⊗ₘ 𝟙 S) (assocInv y₁ y₂ (Z ⊗ S) ≫ (F ⊗ₘ 𝟙 (Z ⊗ S)) ≫ lunit (Z ⊗ S)) := fun S =>
    ((heq_tensorHom_id_congr (tensorObj_assoc y₁ y₂ Z).symm (unit_tensorObj Z).symm huv S).trans
      (heq_tensorHom_id_id F Z S)).trans (heq_sinkLetter F (Z ⊗ S)).symm
  -- the left bridge
  have hθL : HEq (blockInterchange (u ≫ v) E).inv (sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm.hom := by
    rw [blockInterchange_inv_eq_interchanger_hom]
    refine HEq.trans ?_ (heq_sinkBottomPast_inv F (𝟙 Z ⊗ₘ E)).symm
    refine HEq.trans ?_ (interchanger_tensorHom_id_id_tensorHom_heq F Z E)
    exact interchanger_hom_congr_heq (tensorObj_assoc y₁ y₂ Z).symm (unit_tensorObj Z).symm rfl rfl huv HEq.rfl
  have hE3 : HEq (𝟙 (y₁ ⊗ (y₂ ⊗ Z)) ⊗ₘ E) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ E))) :=
    (heq_id_id_tensorHom y₁ (y₂ ⊗ Z) E).trans
      (heq_id_tensorHom_congr y₁ (tensorObj_assoc y₂ Z T) (tensorObj_assoc y₂ Z T') (heq_id_id_tensorHom y₂ Z E))
  have bridgeL : CastConj ((eqToHom hX.symm ◁ (blockInterchange (u ≫ v) E).inv) ▷ eqToHom (rfl : Z ⊗ T' = Z ⊗ T'))
      (sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm.hom :=
    CastConj.of_heq hX rfl (heq_comp_congr hX rfl rfl (hsink T) HEq.rfl) (heq_comp_congr hX hX' rfl hE3 (hsink T')) hθL
  -- the right bridge
  have hbb : HEq (u ⊗ₘ 𝟙 T) (slideBlock y₁ y₂ Z T) := heq_of_eq_conj hX hM slideBlock_eq
  have hA : ∀ S : B, HEq ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 S) (𝟙 Z ⊗ₘ (assocInv y₁ y₂ S ≫ (F ⊗ₘ 𝟙 S) ≫ lunit S)) := fun S =>
    (heq_tensorHom_assoc (𝟙 Z) F (𝟙 S)).trans
      (heq_id_tensorHom_congr Z (tensorObj_assoc y₁ y₂ S) (unit_tensorObj S) (heq_sinkLetter F S).symm)
  have hB : HEq (𝟙 (Z ⊗ unitObj B) ⊗ₘ E) (𝟙 Z ⊗ₘ E) := by
    have := tensorObj_unit Z
    exact heq_tensorHom_congr_left this this (heq_id this) E
  have hC : HEq (𝟙 (Z ⊗ (y₁ ⊗ y₂)) ⊗ₘ E) (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))) :=
    (heq_id_id_tensorHom Z (y₁ ⊗ y₂) E).trans
      (heq_id_tensorHom_congr Z (tensorObj_assoc y₁ y₂ T) (tensorObj_assoc y₁ y₂ T') (heq_id_id_tensorHom y₁ y₂ E))
  have hf : HEq ((((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T) ≫ (𝟙 (Z ⊗ unitObj B) ⊗ₘ E)) ≫ (runit Z ⊗ₘ 𝟙 T'))
      ((𝟙 Z ⊗ₘ (assocInv y₁ y₂ T ≫ (F ⊗ₘ 𝟙 T) ≫ lunit T)) ≫ (𝟙 Z ⊗ₘ E)) := by
    refine HEq.trans ?_ (heq_comp_congr hM hZ hZ' (hA T) hB)
    rw [runit_eqToHom, eqToHom_tensorHom_id]
    exact comp_eqToHom_heq _ _
  have hg : HEq (((𝟙 (Z ⊗ (y₁ ⊗ y₂)) ⊗ₘ E) ≫ ((𝟙 Z ⊗ₘ F) ⊗ₘ 𝟙 T')) ≫ (runit Z ⊗ₘ 𝟙 T'))
      ((𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E))) ≫ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ T' ≫ (F ⊗ₘ 𝟙 T') ≫ lunit T'))) := by
    refine HEq.trans ?_ (heq_comp_congr hM hM' hZ' hC (hA T'))
    rw [runit_eqToHom, eqToHom_tensorHom_id]
    exact comp_eqToHom_heq _ _
  have hθ' : HEq ((blockInterchange (𝟙 Z ⊗ₘ F) E).inv ▷ (runit Z ⊗ₘ 𝟙 T'))
      (tlComp₂₂ Z (sinkBottomPast F E).symm).hom := by
    refine HEq.trans ?_ (heq_tlComp₂₂_tlWhisk Z (sinkBottomPast F E).symm).symm
    refine HEq.trans ?_ ((id_tensorHom_interchanger_heq Z F E).symm.trans
      (heq_tlWhisk_congr Z (tensorObj_assoc y₁ y₂ T) (unit_tensorObj T') (heq_sink_src F E) (heq_sink_tgt F E)
        (heq_sinkBottomPast_inv F E).symm))
    rw [← blockInterchange_inv_eq_interchanger_hom, runit_eqToHom, eqToHom_tensorHom_id]
    exact heq_whiskerRight_eqToHom _ _
  have bridgeR : CastConj
      ((eqToHom hX.symm ◁ ((u ⊗ₘ 𝟙 T) ◁ ((blockInterchange (𝟙 Z ⊗ₘ F) E).inv ▷ (runit Z ⊗ₘ 𝟙 T')))) ▷
        eqToHom (rfl : Z ⊗ T' = Z ⊗ T'))
      (slideBlock y₁ y₂ Z T ◁ (tlComp₂₂ Z (sinkBottomPast F E).symm).hom) :=
    CastConj.of_heq hX rfl (heq_comp_congr hX hM rfl hbb hf) (heq_comp_congr hX hM rfl hbb hg)
      (heq_whiskerLeft_congr hX hM rfl hbb hf hg hθ')
  -- assembly
  have TFC := (flat.whiskerLeft (eqToHom hX.symm)).whiskerRight (eqToHom (rfl : Z ⊗ T' = Z ⊗ T'))
  exact bridgeR.of_both (bridgeL.trans TFC)

end Cores

end MonoidalBicategory

end Cattrace
