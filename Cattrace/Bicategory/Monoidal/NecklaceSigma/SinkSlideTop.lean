import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws

/-!
# The Σ-commutation library, part 9: the sink slides over the box's strand and past a crossing (NecklaceSigma.SinkSlideTop)

(G2 cast-calculus hand, for G4's Σ-bricks `lcj1s24NB15`, `lcj1s24NB25`.) The two remaining shapes of the S24 Σ-cores:

* `slideOverTop_core` (brick `lcj1s24NB15`): the sink pair slides over the box's OWN strand (`slideOverTop`); the two swaps are
  `Σ_{F,E}` (box after the sink, `sinkBottomPast`) and `Σ_{E,F}⁻¹` (box before the sink, the engine's `runitNat`/`blockInterchange`
  cell) on the two sides of the braid `b_{y₁ ⊗ y₂, Z}`: the braid slide of the interchanger, Schommer-Pries 2.29 (F')
  (`interchanger_whiskerRight_braid`), with the unit braiding a cast (CSS.2 `braid_unit_fst`).
* `carryPastCross_core` (brick `lcj1s24NB25`): the box `E` and the sink are carried past a crossing `x1 = b_{a, b ⊗ Z} ⊙ a` of the
  box's strand: GM2 (`blockInterchange_comp_left_castConj`) on the two factorizations `m₁ ⊙ x1' = x1 ⊙ m₂` of the braid slide of `E`
  (QS.2, `Word.transport_isCast`), `Σ_{x1, F}` a cast (QS.3, `isCast_blockInterchange_eval`), bridged by the strand laws (D-ii),
  (D-iii) on the inverses (`sigma_layer_inv_heq`, `heq_interchanger_inv_tensorHom_id_id_tensorHom`) and the depth wrapper
  (`CastConj.tlComp₂₂_whisker`, a letter on each side).

Both are stated for arbitrary strands and events and deliver the `CastConj` of the two engine cells at the sink's depth; the bricks'
ES1 modules push them through the outer `tlComp₂₂` wrappers with `CastConj.tlComp₂₂_whiskerLeft` / `CastConj.tlComp₂₂_whisker`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace MonoidalBicategory

section Wrapper

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `𝟙 x ⊗ (θ ▷ v)` against `(𝟙 x ⊗ θ) ▷ (𝟙 x ⊗ v)` (`map₂_whisker_right` of the tensor pseudofunctor, the tensorators casts). -/
theorem heq_tlWhisk_whiskerRight (x : B) {P Q R : B} {a a' : P ⟶ Q} (θ : a ⟶ a') (v : Q ⟶ R) :
    HEq (((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a') ▷ (𝟙 x ⊗ₘ v))
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (θ ▷ v)) : 𝟙 x ⊗ₘ (a ≫ v) ⟶ 𝟙 x ⊗ₘ (a' ≫ v)) := by
  have e₁ : (tensorFun B).map₂ ((𝟙 (𝟙 x) ×ₘ θ : (𝟙 x ×ₘ a) ⟶ (𝟙 x ×ₘ a')) ▷ (𝟙 x ×ₘ v)) =
      (tensorFun B).map₂ ((ρ_ (𝟙 x)).hom ×ₘ 𝟙 (a ≫ v) : ((𝟙 x ≫ 𝟙 x) ×ₘ (a ≫ v)) ⟶ (𝟙 x ×ₘ (a ≫ v))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (θ ▷ v) : (𝟙 x ×ₘ (a ≫ v)) ⟶ (𝟙 x ×ₘ (a' ≫ v))) ≫
        (tensorFun B).map₂ ((ρ_ (𝟙 x)).inv ×ₘ 𝟙 (a' ≫ v) : (𝟙 x ×ₘ (a' ≫ v)) ⟶ ((𝟙 x ≫ 𝟙 x) ×ₘ (a' ≫ v))) := by
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have e₂ := (tensorFun B).map₂_whisker_right (𝟙 (𝟙 x) ×ₘ θ : (𝟙 x ×ₘ a) ⟶ (𝟙 x ×ₘ a')) (𝟙 x ×ₘ v)
  rw [e₁] at e₂
  have hW : HEq (((tensorFun B).mapComp (𝟙 x ×ₘ a) (𝟙 x ×ₘ v)).hom ≫
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a') ▷ (𝟙 x ⊗ₘ v) ≫
      ((tensorFun B).mapComp (𝟙 x ×ₘ a') (𝟙 x ×ₘ v)).inv)
      (((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a') ▷ (𝟙 x ⊗ₘ v)) :=
    heq_casts (isCast_tensor_mapComp_id_left x a v) _ (isCast_tensor_mapComp_id_left x a' v).inv
  have hT : HEq ((tensorFun B).map₂ ((ρ_ (𝟙 x)).hom ×ₘ 𝟙 (a ≫ v) : ((𝟙 x ≫ 𝟙 x) ×ₘ (a ≫ v)) ⟶ (𝟙 x ×ₘ (a ≫ v))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (θ ▷ v) : (𝟙 x ×ₘ (a ≫ v)) ⟶ (𝟙 x ×ₘ (a' ≫ v))) ≫
      (tensorFun B).map₂ ((ρ_ (𝟙 x)).inv ×ₘ 𝟙 (a' ≫ v) : (𝟙 x ×ₘ (a' ≫ v)) ⟶ ((𝟙 x ≫ 𝟙 x) ×ₘ (a' ≫ v))))
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (θ ▷ v)) : 𝟙 x ⊗ₘ (a ≫ v) ⟶ 𝟙 x ⊗ₘ (a' ≫ v)) :=
    heq_casts (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor (𝟙 x)) (IsCastIso.refl (a ≫ v))) _
      (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor (𝟙 x)) (IsCastIso.refl (a' ≫ v))).inv
  exact (hW.symm.trans (heq_of_eq e₂.symm)).trans hT

/-- **The wrapper lemma with a letter on each side**: from `CastConj (bb ◁ τ.hom) (σ.hom ▷ cc)` at the swaps' depth to the
same under `tlComp₂₂ x`. -/
theorem _root_.Cattrace.CastConj.tlComp₂₂_whisker (x : B) {Y Y₁ Z Z' Z₁ Z₁' W W₁ : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'}
    {b' : Z' ⟶ W} {σ : a ≫ b ≅ a' ≫ b'} {cc : W ⟶ W₁} {bb : Y ⟶ Y₁} {c : Y₁ ⟶ Z₁} {d : Z₁ ⟶ W₁} {c' : Y₁ ⟶ Z₁'} {d' : Z₁' ⟶ W₁}
    {τ : c ≫ d ≅ c' ≫ d'} (h : CastConj (bb ◁ τ.hom) (σ.hom ▷ cc)) :
    CastConj ((𝟙 x ⊗ₘ bb) ◁ (tlComp₂₂ x τ).hom) ((tlComp₂₂ x σ).hom ▷ (𝟙 x ⊗ₘ cc)) := by
  obtain ⟨p, q, e⟩ := h
  refine CastConj.of_heq_same ?_ ?_ ?_
  · simp only [← id_tensorHom_comp, Category.assoc] at p ⊢; rw [p]
  · simp only [← id_tensorHom_comp, Category.assoc] at q ⊢; rw [q]
  · refine HEq.trans ?_ ((heq_tlWhisk_whiskerLeft x bb τ.hom).symm.trans
      (heq_whiskerLeft_congr rfl rfl rfl HEq.rfl (heq_of_eq (id_tensorHom_comp x c d))
        (heq_of_eq (id_tensorHom_comp x c' d')) (heq_tlComp₂₂_tlWhisk x τ).symm))
    refine HEq.trans (heq_whiskerRight_congr rfl rfl rfl (heq_of_eq (id_tensorHom_comp x a b).symm)
      (heq_of_eq (id_tensorHom_comp x a' b').symm) (heq_tlComp₂₂_tlWhisk x σ) HEq.rfl) ?_
    refine (heq_tlWhisk_whiskerRight x σ.hom cc).trans ?_
    have e' : ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (σ.hom ▷ cc)) : 𝟙 x ⊗ₘ ((a ≫ b) ≫ cc) ⟶ 𝟙 x ⊗ₘ ((a' ≫ b') ≫ cc)) =
        ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ (eqToHom p ≫ bb ◁ τ.hom ≫ eqToHom q)) :
          𝟙 x ⊗ₘ ((a ≫ b) ≫ cc) ⟶ 𝟙 x ⊗ₘ ((a' ≫ b') ≫ cc)) := by
      rw [← e]
    rw [e']
    exact heq_tlWhisk_casts x p (bb ◁ τ.hom) q

end Wrapper

section Cores

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## The strand laws on the inverses -/

/-- (D-ii) for `Σ⁻¹`: `𝟙 Z ⊗ Σ_{f,k}⁻¹` is heterogeneously `Σ_{𝟙 Z ⊗ f, k}⁻¹`. -/
theorem heq_tlWhisk_interchanger_inv (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ (interchanger f k).inv) :
        𝟙 Z ⊗ₘ ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ⟶ 𝟙 Z ⊗ₘ ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)))
      (interchanger (𝟙 Z ⊗ₘ f) k).inv :=
  Iso.heq_inv_of_heq_hom (e := (tensorFun B).map₂Iso (a := (Z, X ⊗ Y)) (b := (Z, X' ⊗ Y'))
      (Iso.prod (Iso.refl (𝟙 Z)) (interchanger f k)))
    (e' := interchanger (𝟙 Z ⊗ₘ f) k) (tensorObj_assoc Z X Y).symm (tensorObj_assoc Z X' Y').symm
    (heq_src_id_tensorHom_interchanger Z f k) (heq_tgt_id_tensorHom_interchanger Z f k)
    (id_tensorHom_interchanger_heq Z f k)

/-- One strand-law layer for the inverses (the mirror of `sigma_layer_heq`), endpoints carried along. -/
theorem sigma_layer_inv_heq (Z : B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') {P Q : B} (hP : P = X ⊗ Y) (hQ : Q = X' ⊗ Y')
    {s t : P ⟶ Q} {θ : s ⟶ t} (hs : HEq s ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y'))) (ht : HEq t ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)))
    (h : HEq θ (interchanger f k).inv) :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ θ) : 𝟙 Z ⊗ₘ s ⟶ 𝟙 Z ⊗ₘ t) (interchanger (𝟙 Z ⊗ₘ f) k).inv ∧
      HEq (𝟙 Z ⊗ₘ s) ((𝟙 (Z ⊗ X) ⊗ₘ k) ≫ ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y')) ∧
      HEq (𝟙 Z ⊗ₘ t) (((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ (𝟙 (Z ⊗ X') ⊗ₘ k)) := by
  subst hP hQ; cases eq_of_heq hs; cases eq_of_heq ht; cases eq_of_heq h
  exact ⟨heq_tlWhisk_interchanger_inv Z f k, heq_tgt_id_tensorHom_interchanger Z f k,
    heq_src_id_tensorHom_interchanger Z f k⟩

/-- (D-iii) for `Σ⁻¹`: `Σ_{f ⊗ 𝟙 Z, k}⁻¹` is heterogeneously `Σ_{f, 𝟙 Z ⊗ k}⁻¹`. -/
theorem heq_interchanger_inv_tensorHom_id_id_tensorHom {X X' Y Y' : B} (f : X ⟶ X') (Z : B) (k : Y ⟶ Y') :
    HEq (interchanger (f ⊗ₘ 𝟙 Z) k).inv (interchanger f (𝟙 Z ⊗ₘ k)).inv :=
  Iso.heq_inv_of_heq_hom (tensorObj_assoc X Z Y) (tensorObj_assoc X' Z Y')
    (heq_src_tensorHom_id_interchanger f Z k).symm (heq_tgt_tensorHom_id_interchanger f Z k).symm
    (interchanger_tensorHom_id_id_tensorHom_heq f Z k)

/-! ## The sink over the box's strand (`slideOverTop`) -/

/-- The braid block of `slideOverTop F Z` (the normalizer's letter `nrmlE6_3`). -/
abbrev topBlock (y₁ y₂ Z : B) : y₁ ⊗ (y₂ ⊗ Z) ⟶ Z ⊗ (y₁ ⊗ y₂) := assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z

/-- The engine's cell for a box `E` on the top strand past the top sink pair (`runitNat`, `blockInterchange`). -/
abbrev topBoxPastSink {y₁ y₂ Z Z' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    ((𝟙 Z ⊗ₘ F) ≫ runit Z) ≫ E ≅ (E ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ ((𝟙 Z' ⊗ₘ F) ≫ runit Z') :=
  α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 Z ⊗ₘ F) (runitNat E).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (blockInterchange E F) (runit Z') ≪≫ α_ _ _ _

/-- The engine's cell is `Σ_{E,F}⁻¹` up to casts. -/
theorem heq_topBoxPastSink {y₁ y₂ Z Z' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    HEq (topBoxPastSink F E).hom (interchanger E F).inv := by
  rw [← blockInterchange_hom_eq_interchanger_inv]
  simp only [topBoxPastSink, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine (heq_cast_comp (IsCastIso.associator _ _ _) _).trans ?_
  refine (heq_cast_comp (IsCast.whiskerLeft _ (isCast_runitNat E).inv) _).trans ?_
  refine (heq_cast_comp (IsCastIso.associator _ _ _).inv _).trans ?_
  refine (heq_comp_cast _ (IsCastIso.associator _ _ _)).trans ?_
  rw [runit_eqToHom]
  exact heq_whiskerRight_eqToHom _ _

theorem heq_topBoxPastSink_src {y₁ y₂ Z Z' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    HEq ((𝟙 Z ⊗ₘ F) ≫ (E ⊗ₘ 𝟙 (unitObj B))) (((𝟙 Z ⊗ₘ F) ≫ runit Z) ≫ E) :=
  heq_comp_congr rfl (tensorObj_unit Z) (tensorObj_unit Z')
    (by rw [runit_eqToHom]; exact (comp_eqToHom_heq _ _).symm) (heq_tensorHom_id_unit E)

theorem heq_topBoxPastSink_tgt {y₁ y₂ Z Z' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    HEq ((E ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ (𝟙 Z' ⊗ₘ F)) ((E ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ ((𝟙 Z' ⊗ₘ F) ≫ runit Z')) :=
  heq_comp_congr rfl rfl (tensorObj_unit Z') HEq.rfl (by rw [runit_eqToHom]; exact (comp_eqToHom_heq _ _).symm)

/-- **The Σ-core of a `slideOverTop` brick** (`lcj1s24NB15`: `Z = A`, `E = N`). The swap of the box `E` (on the top strand `Z`) with
the sink pair below it (`sinkBottomPast F E`, `Σ_{F,E}`) is conjugate to the braid block `a^• ⊙ b_{y₁ ⊗ y₂, Z}` followed by the swap of
the box with the pair now above it (`topBoxPastSink F E`, `Σ_{E,F}⁻¹`): Schommer-Pries 2.29 (F'), `interchanger_whiskerRight_braid`,
the unit braiding `b_{I,Z'}` a cast (CSS.2). -/
theorem slideOverTop_core {y₁ y₂ Z Z' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    CastConj (topBlock y₁ y₂ Z ◁ (topBoxPastSink F E).hom) (sinkBottomPast F E).symm.hom := by
  have hX : (y₁ ⊗ y₂) ⊗ Z = y₁ ⊗ (y₂ ⊗ Z) := tensorObj_assoc y₁ y₂ Z
  have hbr : HEq (braid (y₁ ⊗ y₂) Z) (topBlock y₁ y₂ Z) :=
    heq_of_eq_conj hX rfl (by simp only [topBlock, assocInv_eqToHom, eqToHom_refl, Category.comp_id])
  have hθ : HEq (interchanger E F).inv (topBoxPastSink F E).hom := (heq_topBoxPastSink F E).symm
  have h : HEq (sinkBottomPast F E).symm.hom (topBlock y₁ y₂ Z ◁ (topBoxPastSink F E).hom) := by
    refine (heq_sinkBottomPast_inv F E).trans ?_
    refine HEq.trans ?_ (heq_whiskerLeft_congr hX rfl (tensorObj_unit Z') hbr (heq_topBoxPastSink_src F E)
      (heq_topBoxPastSink_tgt F E) hθ)
    have h1 : HEq ((interchanger F E).hom ▷ braid (unitObj B) Z') (interchanger F E).hom := by
      rw [braid_unit_fst]; exact heq_whiskerRight_eqToHom _ _
    have h2 : HEq ((interchanger F E).hom ▷ braid (unitObj B) Z') (braid (y₁ ⊗ y₂) Z ◁ (interchanger E F).inv) := by
      rw [interchanger_whiskerRight_braid F E]; exact heq_casts (IsCast.eqToHom _) _ (IsCast.eqToHom _)
    exact h1.symm.trans h2
  refine CastConj.of_heq_same ?_ ?_ h
  · rw [sinkLetter_eq_slide]; simp only [topBlock, Category.assoc]
  · have e := (isCast_assocInvNat (𝟙 y₁) (𝟙 y₂) E).choose
    simp only [id_tensorHom_id] at e
    rw [sinkLetter_eq_slide]
    simp only [topBlock, Category.assoc]
    rw [← Category.assoc (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)), e, Category.assoc, ← Category.assoc (𝟙 (y₁ ⊗ y₂) ⊗ₘ E),
      braid_natural_id_fst E, Category.assoc]

/-! ## The box and the sink carried past a crossing of the box's strand -/

/-- The crossing `x1 = b_{a, b ⊗ Z} ⊙ a_{b,Z,a}` (the word letter `X1` at its depth). -/
abbrev crossBraid (a b Z : B) : a ⊗ (b ⊗ Z) ⟶ b ⊗ (Z ⊗ a) := braid a (b ⊗ Z) ≫ assoc b Z a

/-- The crossing carried past the sink pair `X` (the rest `X` kept, rebracketed): the word letter `X1'` of the new run. -/
abbrev crossCarried (a b Z X : B) : a ⊗ (b ⊗ (Z ⊗ X)) ⟶ b ⊗ (Z ⊗ (a ⊗ X)) :=
  (((𝟙 a ⊗ₘ assocInv b Z X) ≫ assocInv a (b ⊗ Z) X) ≫ (braid a (b ⊗ Z) ⊗ₘ 𝟙 X)) ≫
    (assoc (b ⊗ Z) a X ≫ assoc b Z (a ⊗ X))

/-- The top sink pair under one strand `a` (the letter `E6` after the carry). -/
abbrev sinkUnder (a : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : a ⊗ (y₁ ⊗ y₂) ⟶ a := (𝟙 a ⊗ₘ F) ≫ runit a

theorem crossCarried_eq {a b Z X : B} :
    crossCarried a b Z X =
      eqToHom (by simp only [tensorObj_assoc] : a ⊗ (b ⊗ (Z ⊗ X)) = (a ⊗ (b ⊗ Z)) ⊗ X) ≫
        (crossBraid a b Z ⊗ₘ 𝟙 X) ≫ eqToHom (by simp only [tensorObj_assoc] : (b ⊗ (Z ⊗ a)) ⊗ X = b ⊗ (Z ⊗ (a ⊗ X))) := by
  simp only [crossCarried, crossBraid, comp_tensorHom_id, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- `Σ_{x1, F}` is a cast (a coherence word). -/
theorem isCast_blockInterchange_crossBraid (a b Z : B) {Y Y' : B} (G : Y ⟶ Y') :
    IsCastIso (blockInterchange (crossBraid a b Z) G) :=
  isCast_blockInterchange_eval (Word.comp (Word.braid (Obj.atom a) (Obj.tensor (Obj.atom b) (Obj.atom Z)))
    (Word.assoc (Obj.atom b) (Obj.atom Z) (Obj.atom a))) G

/-- The braid slide of the box `E` across the crossing (QS.2, `Word.transport_isCast`): `m₁ ⊙ x1' = x1 ⊙ m₂`. -/
theorem crossBraid_slide (a b : B) {Z Z' : B} (E : Z ⟶ Z') :
    (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ E)) ≫ crossBraid a b Z' = crossBraid a b Z ≫ (𝟙 b ⊗ₘ (E ⊗ₘ 𝟙 a)) :=
  (Word.transport_isCast E (Word.comp (Word.braid (Obj.atom (some a)) (Obj.tensor (Obj.atom (some b)) (Obj.atom (none : Option B))))
    (Word.assoc (Obj.atom (some b)) (Obj.atom (none : Option B)) (Obj.atom (some a))))).choose

/-- The sink under `a` is `𝟙 a ⊗ F` up to the unit cast. -/
theorem heq_sinkUnder (a : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) : HEq (sinkUnder a F) (𝟙 a ⊗ₘ F) := by
  simp only [sinkUnder, runit_eqToHom]; exact comp_eqToHom_heq _ _

/-- **The Σ-core of a carry-past-crossing brick** (`lcj1s24NB25`: `a = b = d.dual`, `Z = Z' = A`, `E = N`, `F = d.ev`). The old run
swaps the box `E` (strand `Z`, depth 2 under `a, b`) with the top sink pair and then crosses `x1`; the new run carries the pair past the
crossing first (`crossCarried`) and swaps there, the sink now under the strand `a` (`sinkUnder`, depth 1 under `b`). Both are the
interchanger of the box with the sink on the two sides of the braid slide `m₁ ⊙ x1' = x1 ⊙ m₂` of `E` (QS.2): GM2 twice
(`blockInterchange_comp_left_castConj`) with `Σ_{x1,F}` a cast (QS.3), the strand laws (D-ii) twice on the left, (D-iii) and (D-ii) on the
right, and GM2 (second block) for the unit tail of `sinkUnder`. -/
theorem carryPastCross_core {a b Z Z' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    CastConj (crossCarried a b Z (y₁ ⊗ y₂) ◁ (tlComp₂₂ b (blockInterchange E (sinkUnder a F))).hom)
      ((tlComp₂₂ a (tlComp₂₂ b (topBoxPastSink F E))).hom ▷ crossBraid a b Z') := by
  have hX : (a ⊗ (b ⊗ Z)) ⊗ (y₁ ⊗ y₂) = a ⊗ (b ⊗ (Z ⊗ (y₁ ⊗ y₂))) := by simp only [tensorObj_assoc]
  have hY : (b ⊗ (Z' ⊗ a)) ⊗ unitObj B = b ⊗ (Z' ⊗ a) := tensorObj_unit _
  have hM : (a ⊗ (b ⊗ Z')) ⊗ unitObj B = a ⊗ (b ⊗ Z') := tensorObj_unit _
  have hM₂ : (b ⊗ (Z ⊗ a)) ⊗ (y₁ ⊗ y₂) = b ⊗ (Z ⊗ (a ⊗ (y₁ ⊗ y₂))) := by simp only [tensorObj_assoc]
  have hx1 : IsCastIso (blockInterchange (crossBraid a b Z) F) := isCast_blockInterchange_crossBraid a b Z F
  have hx1' : IsCastIso (blockInterchange (crossBraid a b Z') F) := isCast_blockInterchange_crossBraid a b Z' F
  -- the flat core (GM2 twice, on the two factorizations of the slide)
  have flat : CastConj ((crossBraid a b Z ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ (blockInterchange (𝟙 b ⊗ₘ (E ⊗ₘ 𝟙 a)) F).hom)
      ((blockInterchange (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ E)) F).hom ▷ (crossBraid a b Z' ⊗ₘ 𝟙 (unitObj B))) := by
    have g1 : CastConj ((blockInterchange (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ E)) F).hom ▷ (crossBraid a b Z' ⊗ₘ 𝟙 (unitObj B)))
        (blockInterchange ((𝟙 a ⊗ₘ (𝟙 b ⊗ₘ E)) ≫ crossBraid a b Z') F).hom :=
      (CastConj.blockInterchange_comp_left_castConj _ _ F).trans
        (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ hx1')))
    have g2 : CastConj ((crossBraid a b Z ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ (blockInterchange (𝟙 b ⊗ₘ (E ⊗ₘ 𝟙 a)) F).hom)
        (blockInterchange (crossBraid a b Z ≫ (𝟙 b ⊗ₘ (E ⊗ₘ 𝟙 a))) F).hom :=
      (CastConj.blockInterchange_comp_left_castConj _ _ F).trans
        (CastConj.comp_left (IsCast.whiskerRight hx1 _) (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.refl _)))
    have g3 := CastConj.blockInterchange_congr (crossBraid_slide a b E) (rfl : F = F)
    exact g2.symm.of_both (g3.trans g1).symm
  -- the left bridge: the old run's cell, two strand layers down
  have h0 : HEq (topBoxPastSink F E).hom (interchanger E F).inv := heq_topBoxPastSink F E
  obtain ⟨h1, hs1, ht1⟩ := sigma_layer_inv_heq b E F rfl (tensorObj_unit Z').symm (heq_topBoxPastSink_src F E).symm
    (heq_topBoxPastSink_tgt F E).symm h0
  have h1' : HEq (tlComp₂₂ b (topBoxPastSink F E)).hom (interchanger (𝟙 b ⊗ₘ E) F).inv :=
    (heq_tlComp₂₂_tlWhisk b _).trans h1
  have hs1' := (heq_of_eq (id_tensorHom_comp b ((𝟙 Z ⊗ₘ F) ≫ runit Z) E).symm).trans hs1
  have ht1' := (heq_of_eq (id_tensorHom_comp b (E ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ((𝟙 Z' ⊗ₘ F) ≫ runit Z')).symm).trans ht1
  obtain ⟨h2, hs2, ht2⟩ := sigma_layer_inv_heq a (𝟙 b ⊗ₘ E) F (tensorObj_assoc b Z (y₁ ⊗ y₂)).symm
    (tensorObj_unit (b ⊗ Z')).symm hs1' ht1' h1'
  have h2' : HEq (tlComp₂₂ a (tlComp₂₂ b (topBoxPastSink F E))).hom (interchanger (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ E)) F).inv :=
    (heq_tlComp₂₂_tlWhisk a _).trans h2
  have hs2' := (heq_of_eq (id_tensorHom_comp a _ _).symm).trans hs2
  have ht2' := (heq_of_eq (id_tensorHom_comp a _ _).symm).trans ht2
  have hθL : HEq ((blockInterchange (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ E)) F).hom ▷ (crossBraid a b Z' ⊗ₘ 𝟙 (unitObj B)))
      ((tlComp₂₂ a (tlComp₂₂ b (topBoxPastSink F E))).hom ▷ crossBraid a b Z') := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact heq_whiskerRight_congr hX hM hY hs2'.symm ht2'.symm h2'.symm (heq_tensorHom_id_unit _)
  have bridgeL := CastConj.of_heq hX hY (heq_comp_congr hX hM hY hs2'.symm (heq_tensorHom_id_unit _))
    (heq_comp_congr hX hM hY ht2'.symm (heq_tensorHom_id_unit _)) hθL
  -- the right bridge: the new run's cell, one strand layer down, the unit tail of the sink erased
  have hr : IsCastIso (blockInterchange E (runit a)) := by
    rw [runit_eqToHom]; exact isCast_blockInterchange_eqToHom_snd E _
  have hρ : HEq (blockInterchange E (sinkUnder a F)).hom (interchanger (E ⊗ₘ 𝟙 a) F).inv := by
    refine (gm2b_hom_heq_left E (𝟙 a ⊗ₘ F) (runit a) hr).trans ?_
    refine HEq.trans ?_ (heq_interchanger_inv_tensorHom_id_id_tensorHom E a F).symm
    rw [blockInterchange_hom_eq_interchanger_inv, runit_eqToHom, id_tensorHom_eqToHom]
    exact heq_whiskerRight_eqToHom _ _
  have hsU : ∀ W : B, HEq (𝟙 W ⊗ₘ sinkUnder a F) (𝟙 (W ⊗ a) ⊗ₘ F) := fun W =>
    (heq_id_tensorHom_congr W rfl (tensorObj_unit a).symm (heq_sinkUnder a F)).trans (heq_id_id_tensorHom W a F).symm
  have hsρ : HEq ((𝟙 Z ⊗ₘ sinkUnder a F) ≫ (E ⊗ₘ 𝟙 a)) ((𝟙 (Z ⊗ a) ⊗ₘ F) ≫ ((E ⊗ₘ 𝟙 a) ⊗ₘ 𝟙 (unitObj B))) :=
    heq_comp_congr (tensorObj_assoc Z a (y₁ ⊗ y₂)).symm (tensorObj_unit (Z ⊗ a)).symm (tensorObj_unit (Z' ⊗ a)).symm (hsU Z)
      (heq_tensorHom_id_unit _).symm
  have htρ : HEq ((E ⊗ₘ 𝟙 (a ⊗ (y₁ ⊗ y₂))) ≫ (𝟙 Z' ⊗ₘ sinkUnder a F))
      (((E ⊗ₘ 𝟙 a) ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ≫ (𝟙 (Z' ⊗ a) ⊗ₘ F)) :=
    heq_comp_congr (tensorObj_assoc Z a (y₁ ⊗ y₂)).symm (tensorObj_assoc Z' a (y₁ ⊗ y₂)).symm
      (tensorObj_unit (Z' ⊗ a)).symm (heq_tensorHom_id_id E a (y₁ ⊗ y₂)).symm (hsU Z')
  obtain ⟨h3, hs3, ht3⟩ := sigma_layer_inv_heq b (E ⊗ₘ 𝟙 a) F (tensorObj_assoc Z a (y₁ ⊗ y₂)).symm
    (tensorObj_unit (Z' ⊗ a)).symm hsρ htρ hρ
  have h3' : HEq (tlComp₂₂ b (blockInterchange E (sinkUnder a F))).hom (interchanger (𝟙 b ⊗ₘ (E ⊗ₘ 𝟙 a)) F).inv :=
    (heq_tlComp₂₂_tlWhisk b _).trans h3
  have hs3' := (heq_of_eq (id_tensorHom_comp b _ _).symm).trans hs3
  have ht3' := (heq_of_eq (id_tensorHom_comp b _ _).symm).trans ht3
  have hcc : HEq (crossBraid a b Z ⊗ₘ 𝟙 (y₁ ⊗ y₂)) (crossCarried a b Z (y₁ ⊗ y₂)) := heq_of_eq_conj hX hM₂ crossCarried_eq
  have hθR : HEq ((crossBraid a b Z ⊗ₘ 𝟙 (y₁ ⊗ y₂)) ◁ (blockInterchange (𝟙 b ⊗ₘ (E ⊗ₘ 𝟙 a)) F).hom)
      (crossCarried a b Z (y₁ ⊗ y₂) ◁ (tlComp₂₂ b (blockInterchange E (sinkUnder a F))).hom) := by
    rw [blockInterchange_hom_eq_interchanger_inv]
    exact heq_whiskerLeft_congr hX hM₂ hY hcc hs3'.symm ht3'.symm h3'.symm
  have bridgeR := CastConj.of_heq hX hY (heq_comp_congr hX hM₂ hY hcc hs3'.symm) (heq_comp_congr hX hM₂ hY hcc ht3'.symm) hθR
  -- assembly
  have TFC := (flat.whiskerLeft (eqToHom hX.symm)).whiskerRight (eqToHom hY)
  exact bridgeR.of_both (bridgeL.trans TFC)

end Cores

end MonoidalBicategory

end Cattrace
