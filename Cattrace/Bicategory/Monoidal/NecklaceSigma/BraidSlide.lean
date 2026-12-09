import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceWord
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide

/-!
# The Σ-commutation library, part 8: the braid slide of a Σ-core at depth, once (`star_top`)
(G4 hand, 2026-10-31; BraidSlide.md beside the pilot.) Two SIGMA steps that swap the same box `M : X ⟶ X` with the same unit-born
insertion `runitInv D ≫ (𝟙 D ⊗ ε)` at the TOP strand on the two sides of a crossing `c` are not conjugate by casts alone: the crossing
changes the depth of the box (GM4, a strand-law move across `tensorObj_assoc`/`tensorObj_unit`, outside `CastConj`). `star_top` is that
κ-square for every depth at once: the box's strands below (`pre₁`, `pre₂`) and the strands between the box and the top (`mid₁`, `mid₂`) are
lists, the Σ-atoms are the engine's depth wrappers `nestComp₂₂ pre (blockInterchange M (nestHom mid e)).symm`, and the brick enters only
through three facts of its crossing: the braid slide of the box (QS.2), `Σ_{c,ε}` a cast (a coherence word), and `c' = c ⊗ 𝟙 E` up to casts.
Route: the flat core by GM2 on the two factorizations of the braid slide (`braidSlide_flat_core`); each side's core transported to the
flat objects `W ⊗ 𝟙 ⟶ W ⊗ E` by the strand laws — `interchanger_tensorHom_id_id_tensorHom_heq` at the core, then
`id_tensorHom_interchanger_heq` once per strand below the box, proved ONCE by induction (`sigma_nest_heq`) — and the insertion's spelling by
induction on the strands between (`heq_nest_insertion`); `CastConj.of_heq` brings the `HEq`s back into one hom-category; the engine's
`tlComp₂₂` wrappers are peeled to `tlWhisk` layers at depth (`nestComp₂₂_castConj_nestMap₂`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 Nesting: objects, 2-cells and the engine's depth wrappers -/

/-- `nestObj pre Y ⊗ E = nestObj pre (Y ⊗ E)`: the strands below slide past a tensor on the right (`tensorObj_assoc` strand by strand). -/
theorem nestObj_tensor (pre : List B) (Y E : B) : nestObj pre Y ⊗ E = nestObj pre (Y ⊗ E) := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    show (x ⊗ nestObj xs Y) ⊗ E = x ⊗ nestObj xs (Y ⊗ E)
    rw [tensorObj_assoc, ih]

/-- The word object after a unit-born insertion `D ⟶ D ⊗ E` at the top strand `D`, as the word object tensored with `E`. -/
theorem nestObjE_eq (pre mid : List B) (X D E : B) :
    nestObj pre (X ⊗ nestObj mid (D ⊗ E)) = nestObj pre (X ⊗ nestObj mid D) ⊗ E := by
  rw [nestObj_tensor pre, tensorObj_assoc, nestObj_tensor mid]

/-- A 2-cell nested under the strands below it: `(tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ −)` strand by strand (the hom of the engine's `tlWhisk` layers). -/
def nestMap₂ : (pre : List B) → {X Y : B} → {f g : X ⟶ Y} → (f ⟶ g) → (nestHom pre f ⟶ nestHom pre g)
  | [], _, _, _, _, θ => θ
  | x :: xs, _, _, _, _, θ => (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ nestMap₂ xs θ)

/-- A two-event rewriting nested under the strands below it: `tlComp₂₂` strand by strand (the engine's depth wrapper of a Σ-atom). -/
noncomputable def nestComp₂₂ : (pre : List B) → {Y Z Z' W : B} → {a : Y ⟶ Z} → {b : Z ⟶ W} → {a' : Y ⟶ Z'} → {b' : Z' ⟶ W} →
    (a ≫ b ≅ a' ≫ b') → (nestHom pre a ≫ nestHom pre b ≅ nestHom pre a' ≫ nestHom pre b')
  | [], _, _, _, _, _, _, _, _, σ => σ
  | x :: xs, _, _, _, _, _, _, _, _, σ => tlComp₂₂ x (nestComp₂₂ xs σ)

/-- `𝟙 x ⊗ −` on a conjugacy of 2-cells (the hom-level `tlWhisk_congr`): `(tensorFun B).map₂ (𝟙 ×ₘ −)` preserves `CastConj`. -/
theorem map₂_id_prod_castConj (x : B) {Y Z : B} {a a' c c' : Y ⟶ Z} {W : a ⟶ a'} {θ : c ⟶ c'} (h : CastConj W θ) :
    CastConj ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ W) : 𝟙 x ⊗ₘ a ⟶ 𝟙 x ⊗ₘ a')
      ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ c ⟶ 𝟙 x ⊗ₘ c') := by
  obtain ⟨p, q, hh⟩ := h
  have e₁ : ((tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ θ) : 𝟙 x ⊗ₘ c ⟶ 𝟙 x ⊗ₘ c') =
      (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ eqToHom p : (𝟙 x ×ₘ c) ⟶ (𝟙 x ×ₘ a)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ W) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 x) ×ₘ eqToHom q : (𝟙 x ×ₘ a') ⟶ (𝟙 x ×ₘ c')) := by
    rw [← (tensorFun B).map₂_comp, ← (tensorFun B).map₂_comp, hh]
    congr 1
    exact Prod.ext (by simp) rfl
  exact (CastConj.comp_left (IsCast.map₂ _ (isCast_prod_id_eqToHom x p))
    ((CastConj.refl _).comp_right (IsCast.map₂ _ (isCast_prod_id_eqToHom x q)))).of_eq e₁

/-- **The peel at depth**: the engine's `nestComp₂₂ pre σ` is conjugate to the bare `tlWhisk` layers `nestMap₂ pre σ.hom` (the tensorators
`tensorLeftComp` of every layer are casts). -/
theorem nestComp₂₂_castConj_nestMap₂ (pre : List B) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (σ : a ≫ b ≅ a' ≫ b') : CastConj (nestMap₂ pre σ.hom) (nestComp₂₂ pre σ).hom := by
  induction pre with
  | nil => exact CastConj.refl _
  | cons x xs ih => exact (tlComp₂₂_castConj_tlWhisk x _).trans (map₂_id_prod_castConj x ih)

/-! ## §2 The strand law at depth, and the insertion's spelling -/

/-- **The strand law at depth** (GM4 `id_tensorHom_interchanger_heq`, once per strand below): a 2-cell heterogeneously equal to an
interchanger, nested under `pre`, is heterogeneously equal to the interchanger of the nested box; the endpoint equalities are carried along.
Induction on `pre`; the step is `sigma_layer_heq`. -/
theorem sigma_nest_heq (pre : List B) {X X' Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') {P Q : B} (hP : P = X ⊗ Y) (hQ : Q = X' ⊗ Y')
    {s t : P ⟶ Q} {θ : s ⟶ t} (hs : HEq s ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k))) (ht : HEq t ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')))
    (h : HEq θ (interchanger f k).hom) :
    HEq (nestMap₂ pre θ) (interchanger (nestHom pre f) k).hom ∧
      HEq (nestHom pre s) ((nestHom pre f ⊗ₘ 𝟙 Y) ≫ (𝟙 (nestObj pre X') ⊗ₘ k)) ∧
      HEq (nestHom pre t) ((𝟙 (nestObj pre X) ⊗ₘ k) ≫ (nestHom pre f ⊗ₘ 𝟙 Y')) := by
  induction pre with
  | nil => exact ⟨h, hs, ht⟩
  | cons x xs ih =>
    obtain ⟨h₁, hs₁, ht₁⟩ := ih
    exact sigma_layer_heq x (nestHom xs f) k (by rw [hP]; exact (nestObj_tensor xs X Y).symm)
      (by rw [hQ]; exact (nestObj_tensor xs X' Y').symm) hs₁ ht₁ h₁

/-- **The insertion's spelling**: the unit-born insertion `runitInv D ≫ (𝟙 D ⊗ ε)` at the top strand, nested under the strands `mid`, is
heterogeneously equal to `𝟙 (nestObj mid D) ⊗ ε` (induction on `mid`: `heq_id_id_tensorHom`; the base `runitInv_eqToHom`). -/
theorem heq_nest_insertion (mid : List B) (D : B) {E : B} (ε : unitObj B ⟶ E) :
    HEq (𝟙 (nestObj mid D) ⊗ₘ ε) (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) := by
  induction mid with
  | nil => exact heq_of_eq_conj (tensorObj_unit D) rfl (by simp only [runitInv_eqToHom, eqToHom_refl, Category.comp_id])
  | cons x xs ih =>
    exact (heq_id_id_tensorHom x (nestObj xs D) ε).trans
      (heq_id_tensorHom_congr x (tensorObj_unit _) (nestObj_tensor xs D E) ih)

/-! ## §3 One side's core, flat -/

/-- **One side's core**: the Σ-atom of a SIGMA step with the box at depth `pre` and the insertion `mid` strands above it, peeled to its
`tlWhisk` layers, is heterogeneously equal to the flat interchanger `Σ_{nestHom pre (M ⊗ 𝟙 (nestObj mid D)), ε}` on `W ⊗ 𝟙 ⟶ W ⊗ E`, with
its endpoints (`interchanger_tensorHom_id_id_tensorHom_heq` and `heq_nest_insertion` at the core, then `sigma_nest_heq`). -/
theorem braidSlide_side_heq (pre mid : List B) {X : B} (M : X ⟶ X) (D : B) {E : B} (ε : unitObj B ⟶ E) :
    HEq (nestMap₂ pre (blockInterchange M (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv)
        (interchanger (nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D))) ε).hom ∧
      HEq (nestHom pre ((M ⊗ₘ 𝟙 (nestObj mid D)) ≫ (𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))))
        ((nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (nestObj pre (X ⊗ nestObj mid D)) ⊗ₘ ε)) ∧
      HEq (nestHom pre ((𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) ≫ (M ⊗ₘ 𝟙 (nestObj mid (D ⊗ E)))))
        ((𝟙 (nestObj pre (X ⊗ nestObj mid D)) ⊗ₘ ε) ≫ (nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D)) ⊗ₘ 𝟙 E)) := by
  have hI : HEq (𝟙 (nestObj mid D) ⊗ₘ ε) (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) := heq_nest_insertion mid D ε
  have hRu : nestObj mid D = nestObj mid D ⊗ unitObj B := (tensorObj_unit _).symm
  have hRE : nestObj mid (D ⊗ E) = nestObj mid D ⊗ E := (nestObj_tensor mid D E).symm
  have hXu : X ⊗ nestObj mid D = X ⊗ (nestObj mid D ⊗ unitObj B) := by rw [← hRu]
  have hXE : X ⊗ nestObj mid (D ⊗ E) = X ⊗ (nestObj mid D ⊗ E) := by rw [hRE]
  have ha : HEq (M ⊗ₘ 𝟙 (nestObj mid D)) (M ⊗ₘ 𝟙 (nestObj mid D ⊗ unitObj B)) := heq_tensorHom_congr M hRu hRu (heq_id hRu)
  have hb : HEq (𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) (𝟙 X ⊗ₘ (𝟙 (nestObj mid D) ⊗ₘ ε)) :=
    heq_id_tensorHom_congr X hRu hRE hI.symm
  have hc : HEq (M ⊗ₘ 𝟙 (nestObj mid (D ⊗ E))) (M ⊗ₘ 𝟙 (nestObj mid D ⊗ E)) := heq_tensorHom_congr M hRE hRE (heq_id hRE)
  have hs₀ : HEq ((M ⊗ₘ 𝟙 (nestObj mid D)) ≫ (𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))))
      (((M ⊗ₘ 𝟙 (nestObj mid D)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (X ⊗ nestObj mid D) ⊗ₘ ε)) :=
    (heq_comp_congr hXu hXu hXE ha hb).trans (heq_src_tensorHom_id_interchanger M (nestObj mid D) ε)
  have ht₀ : HEq ((𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) ≫ (M ⊗ₘ 𝟙 (nestObj mid (D ⊗ E))))
      ((𝟙 (X ⊗ nestObj mid D) ⊗ₘ ε) ≫ ((M ⊗ₘ 𝟙 (nestObj mid D)) ⊗ₘ 𝟙 E)) :=
    (heq_comp_congr hXu hXE hXE hb hc).trans (heq_tgt_tensorHom_id_interchanger M (nestObj mid D) ε)
  have h₀ : HEq (blockInterchange M (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv (interchanger (M ⊗ₘ 𝟙 (nestObj mid D)) ε).hom := by
    rw [blockInterchange_inv_eq_interchanger_hom]
    exact (interchanger_hom_congr_heq rfl rfl hRu hRE (HEq.refl M) hI.symm).trans
      (interchanger_tensorHom_id_id_tensorHom_heq M (nestObj mid D) ε).symm
  exact sigma_nest_heq pre (M ⊗ₘ 𝟙 (nestObj mid D)) ε (tensorObj_unit _).symm
    (by rw [← nestObj_tensor mid D E, tensorObj_assoc]) hs₀ ht₀ h₀

/-! ## §4 The flat core and the two bridges -/

/-- **The flat core**: GM2 on the two factorizations `box₁ ≫ c = c ≫ box₂` of the braid slide, `Σ_{c,ε}` a cast:
`Σ_{box₁,ε}⁻¹ ▷ (c ⊗ 𝟙 E)` is conjugate to `(c ⊗ 𝟙 𝟙) ◁ Σ_{box₂,ε}⁻¹`. -/
theorem braidSlide_flat_core {W₁ W₂ : B} (c : W₁ ⟶ W₂) (box₁ : W₁ ⟶ W₁) (box₂ : W₂ ⟶ W₂) {E : B} (ε : unitObj B ⟶ E)
    (hslide : box₁ ≫ c = c ≫ box₂) (hc : IsCastIso (blockInterchange c ε)) :
    CastConj ((blockInterchange box₁ ε).inv ▷ (c ⊗ₘ 𝟙 E)) ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).inv) := by
  have g1 := blockInterchange_comp_left_castConj c box₂ ε
  have g2 := blockInterchange_comp_left_castConj box₁ c ε
  have g3 := blockInterchange_congr hslide (rfl : ε = ε)
  have a1 : CastConj ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).hom)
      ((blockInterchange c ε).hom ▷ (box₂ ⊗ₘ 𝟙 E) ≫ (α_ _ _ _).hom ≫ (c ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).hom) :=
    CastConj.comp_left (IsCast.whiskerRight hc _) (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.refl _))
  have a2 : CastConj ((blockInterchange box₁ ε).hom ▷ (c ⊗ₘ 𝟙 E))
      ((blockInterchange box₁ ε).hom ▷ (c ⊗ₘ 𝟙 E) ≫ (α_ _ _ _).hom ≫ (box₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange c ε).hom) :=
    CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ hc))
  have h1 := (g1.trans a1).symm
  have h2 := (g3.trans (g2.trans a2)).symm
  exact CastConj.inv (W := whiskerRightIso (blockInterchange box₁ ε) (c ⊗ₘ 𝟙 E))
    (e := whiskerLeftIso (c ⊗ₘ 𝟙 (unitObj B)) (blockInterchange box₂ ε)) (h2.of_both h1)

/-- **The bridge of the side BEFORE the crossing**: the flat `Σ_{box,ε}⁻¹ ▷ (c ⊗ 𝟙 E)`, transported to the word's objects, is conjugate to
the peeled Σ-atom whiskered by the crossing after the insertion. -/
theorem braidSlide_bridge_before (pre mid : List B) {X : B} (M : X ⟶ X) (D : B) {E : B} (ε : unitObj B ⟶ E) {W₂ W₂E : B}
    (c : nestObj pre (X ⊗ nestObj mid D) ⟶ W₂) (c' : nestObj pre (X ⊗ nestObj mid (D ⊗ E)) ⟶ W₂E) (hW₂ : W₂ ⊗ E = W₂E)
    (hc' : c' = eqToHom (nestObjE_eq pre mid X D E) ≫ (c ⊗ₘ 𝟙 E) ≫ eqToHom hW₂) :
    CastConj ((eqToHom (tensorObj_unit (nestObj pre (X ⊗ nestObj mid D))).symm ◁
        ((blockInterchange (nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D))) ε).inv ▷ (c ⊗ₘ 𝟙 E))) ▷ eqToHom hW₂)
      (nestMap₂ pre (blockInterchange M (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv ▷ c') := by
  obtain ⟨hθ, hs, ht⟩ := braidSlide_side_heq pre mid M D ε
  have hW₀ := tensorObj_unit (nestObj pre (X ⊗ nestObj mid D))
  have hWE : nestObj pre (X ⊗ nestObj mid D) ⊗ E = nestObj pre (X ⊗ nestObj mid (D ⊗ E)) := (nestObjE_eq pre mid X D E).symm
  have hv : HEq (c ⊗ₘ 𝟙 E) c' := heq_of_eq_conj hWE hW₂ hc'
  have hθ' : HEq (blockInterchange (nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D))) ε).inv
      (nestMap₂ pre (blockInterchange M (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact hθ.symm
  exact CastConj.of_heq hW₀ hW₂ (heq_comp_congr hW₀ hWE hW₂ hs.symm hv) (heq_comp_congr hW₀ hWE hW₂ ht.symm hv)
    (heq_whiskerRight_congr hW₀ hWE hW₂ hs.symm ht.symm hθ' hv)

/-- **The bridge of the side AFTER the crossing**: the flat `(c ⊗ 𝟙 𝟙) ◁ Σ_{box,ε}⁻¹`, transported, is conjugate to the crossing whiskering
the peeled Σ-atom. -/
theorem braidSlide_bridge_after (pre mid : List B) {X : B} (M : X ⟶ X) (D : B) {E : B} (ε : unitObj B ⟶ E) {W₁ : B}
    (c : W₁ ⟶ nestObj pre (X ⊗ nestObj mid D)) :
    CastConj ((eqToHom (tensorObj_unit W₁).symm ◁
        ((c ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D))) ε).inv)) ▷
          eqToHom (nestObjE_eq pre mid X D E).symm)
      (c ◁ nestMap₂ pre (blockInterchange M (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv) := by
  obtain ⟨hθ, hs, ht⟩ := braidSlide_side_heq pre mid M D ε
  have hW₁ := tensorObj_unit W₁
  have hW₀ := tensorObj_unit (nestObj pre (X ⊗ nestObj mid D))
  have hWE : nestObj pre (X ⊗ nestObj mid D) ⊗ E = nestObj pre (X ⊗ nestObj mid (D ⊗ E)) := (nestObjE_eq pre mid X D E).symm
  have hu : HEq (c ⊗ₘ 𝟙 (unitObj B)) c := heq_of_eq_conj hW₁ hW₀ (by
    rw [tensorHom_id]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id])
  have hθ' : HEq (blockInterchange (nestHom pre (M ⊗ₘ 𝟙 (nestObj mid D))) ε).inv
      (nestMap₂ pre (blockInterchange M (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact hθ.symm
  exact CastConj.of_heq hW₁ hWE (heq_comp_congr hW₁ hW₀ hWE hu hs.symm) (heq_comp_congr hW₁ hW₀ hWE hu ht.symm)
    (heq_whiskerLeft_congr hW₁ hW₀ hWE hu hs.symm ht.symm hθ')

/-! ## §5 The theorem -/

/-- **The braid slide of a Σ-core, TOP type, at every depth** (BraidSlide.md): the Σ-atom of the step before the crossing, whiskered by the
crossing after the insertion, is conjugate to the crossing whiskering the Σ-atom of the step after it. The brick enters through
`hslide` (the braid slide of the box, QS.2), `hc` (`Σ_{c,ε}` a cast: the crossing is a coherence word) and `hc'` (the crossing after the
insertion is `c ⊗ 𝟙 E` up to the casts of reassociation). -/
theorem star_top (pre₁ mid₁ pre₂ mid₂ : List B) {X : B} (M : X ⟶ X) (D₁ D₂ : B) {E : B} (ε : unitObj B ⟶ E)
    (c : nestObj pre₁ (X ⊗ nestObj mid₁ D₁) ⟶ nestObj pre₂ (X ⊗ nestObj mid₂ D₂))
    (c' : nestObj pre₁ (X ⊗ nestObj mid₁ (D₁ ⊗ E)) ⟶ nestObj pre₂ (X ⊗ nestObj mid₂ (D₂ ⊗ E)))
    (hslide : nestHom pre₁ (M ⊗ₘ 𝟙 (nestObj mid₁ D₁)) ≫ c = c ≫ nestHom pre₂ (M ⊗ₘ 𝟙 (nestObj mid₂ D₂)))
    (hc : IsCastIso (blockInterchange c ε))
    (hc' : c' = eqToHom (nestObjE_eq pre₁ mid₁ X D₁ E) ≫ (c ⊗ₘ 𝟙 E) ≫ eqToHom (nestObjE_eq pre₂ mid₂ X D₂ E).symm) :
    CastConj ((nestComp₂₂ pre₁ (blockInterchange M (nestHom mid₁ (runitInv D₁ ≫ (𝟙 D₁ ⊗ₘ ε)))).symm).hom ▷ c')
      (c ◁ (nestComp₂₂ pre₂ (blockInterchange M (nestHom mid₂ (runitInv D₂ ≫ (𝟙 D₂ ⊗ₘ ε)))).symm).hom) := by
  have TFC := ((braidSlide_flat_core c (nestHom pre₁ (M ⊗ₘ 𝟙 (nestObj mid₁ D₁))) (nestHom pre₂ (M ⊗ₘ 𝟙 (nestObj mid₂ D₂))) ε
    hslide hc).whiskerLeft (eqToHom (tensorObj_unit (nestObj pre₁ (X ⊗ nestObj mid₁ D₁))).symm)).whiskerRight
      (eqToHom (nestObjE_eq pre₂ mid₂ X D₂ E).symm)
  have BR := braidSlide_bridge_before pre₁ mid₁ M D₁ ε c c' (nestObjE_eq pre₂ mid₂ X D₂ E).symm hc'
  have BL := braidSlide_bridge_after pre₂ mid₂ M D₂ ε c
  have P₁ := (nestComp₂₂_castConj_nestMap₂ pre₁ (blockInterchange M (nestHom mid₁ (runitInv D₁ ≫ (𝟙 D₁ ⊗ₘ ε)))).symm).whiskerRight c'
  have P₂ := (nestComp₂₂_castConj_nestMap₂ pre₂ (blockInterchange M (nestHom mid₂ (runitInv D₂ ≫ (𝟙 D₂ ⊗ₘ ε)))).symm).whiskerLeft c
  exact (P₁.trans BR).of_both (P₂.trans (BL.trans TFC))


/-! ## §6 `star_core`: the braid slide of a Σ-core for any moved event (box, sink, source), at any depth, under any common nesting

The brick enters through its geometry (the strand lists `P`, `preᵢ`, the objects `Rᵢ` of the strands between the moved event and the top),
the moved event's local 1-cell `f : X ⟶ X'`, the top insertion `ε`, the two crossings (before and after the event's slot; they differ when
the event's strands appear or disappear) with the slide equation and their `Σ` casts, and the engine's atoms with their C1 normalization rows
(`HEq` to the flat interchanger `Σ_{f ⊗ 𝟙 Rᵢ, ε}` with its endpoints) and the engine's crossing letters (`HEq` to the flat crossings tensored
with `𝟙`). `star_top` is the instance with a box, one crossing and the rows of §3. -/

/-- GM2 on the two factorizations of the slide `box₁ ≫ c₂ = c₁ ≫ box₂` of an event whose crossing before (`c₁`) and after (`c₂`) differ
(a sink's or source's strands appear or disappear at the event): `Σ_{box₁,ε}⁻¹ ▷ (c₂ ⊗ 𝟙 E)` is conjugate to `(c₁ ⊗ 𝟙 𝟙) ◁ Σ_{box₂,ε}⁻¹`. -/
theorem braidSlide_flat_core₂ {W₁ W₂ W₁' W₂' : B} (c₁ : W₁ ⟶ W₂) (c₂ : W₁' ⟶ W₂') (box₁ : W₁ ⟶ W₁') (box₂ : W₂ ⟶ W₂')
    {E : B} (ε : unitObj B ⟶ E) (hslide : box₁ ≫ c₂ = c₁ ≫ box₂)
    (hc₁ : IsCastIso (blockInterchange c₁ ε)) (hc₂ : IsCastIso (blockInterchange c₂ ε)) :
    CastConj ((blockInterchange box₁ ε).inv ▷ (c₂ ⊗ₘ 𝟙 E)) ((c₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).inv) := by
  have g1 := blockInterchange_comp_left_castConj c₁ box₂ ε
  have g2 := blockInterchange_comp_left_castConj box₁ c₂ ε
  have g3 := blockInterchange_congr hslide (rfl : ε = ε)
  have a1 : CastConj ((c₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).hom)
      ((blockInterchange c₁ ε).hom ▷ (box₂ ⊗ₘ 𝟙 E) ≫ (α_ _ _ _).hom ≫ (c₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).hom) :=
    CastConj.comp_left (IsCast.whiskerRight hc₁ _) (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.refl _))
  have a2 : CastConj ((blockInterchange box₁ ε).hom ▷ (c₂ ⊗ₘ 𝟙 E))
      ((blockInterchange box₁ ε).hom ▷ (c₂ ⊗ₘ 𝟙 E) ≫ (α_ _ _ _).hom ≫ (box₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange c₂ ε).hom) :=
    CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ hc₂))
  have h1 := (g1.trans a1).symm
  have h2 := (g3.trans (g2.trans a2)).symm
  exact CastConj.inv (W := whiskerRightIso (blockInterchange box₁ ε) (c₂ ⊗ₘ 𝟙 E))
    (e := whiskerLeftIso (c₁ ⊗ₘ 𝟙 (unitObj B)) (blockInterchange box₂ ε)) (h2.of_both h1)

/-- One strand under a two-sided whisker: `CastConj (τ₁.hom ▷ v) (u ◁ τ₂.hom)` lifts to `𝟙 x ⊗ −` (the engine's `tlComp₂₂ x` on the atoms,
`𝟙 x ⊗ₘ −` on the crossings): the tensorators of `tlWhisk_whiskerRightIso` / `tlWhisk_whiskerLeftIso` are casts. -/
theorem tlComp₂₂_whisker_lift (x : B) {Y Z Z' W Y₀ Z₂ Z₂' V : B}
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (τ₁ : a ≫ b ≅ a' ≫ b') (v : W ⟶ V)
    (u : Y ⟶ Y₀) {a₂ : Y₀ ⟶ Z₂} {b₂ : Z₂ ⟶ V} {a₂' : Y₀ ⟶ Z₂'} {b₂' : Z₂' ⟶ V} (τ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (h : CastConj (τ₁.hom ▷ v) (u ◁ τ₂.hom)) :
    CastConj ((tlComp₂₂ x τ₁).hom ▷ (𝟙 x ⊗ₘ v)) ((𝟙 x ⊗ₘ u) ◁ (tlComp₂₂ x τ₂).hom) := by
  have w1 : CastConj ((tlWhisk x τ₁).hom ▷ (𝟙 x ⊗ₘ v)) ((tlComp₂₂ x τ₁).hom ▷ (𝟙 x ⊗ₘ v)) :=
    (tlComp₂₂_castConj_tlWhisk x τ₁).whiskerRight _
  have w2 : CastConj (tlWhisk x (whiskerRightIso τ₁ v)).hom ((tlWhisk x τ₁).hom ▷ (𝟙 x ⊗ₘ v)) := by
    rw [tlWhisk_whiskerRightIso]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    exact (CastConj.comp_left (isCast_tensorLeftComp x _ _).inv
      (CastConj.comp_right (CastConj.refl _) (isCast_tensorLeftComp x _ _))).symm
  have w3 : CastConj (tlWhisk x (whiskerRightIso τ₁ v)).hom (tlWhisk x (whiskerLeftIso u τ₂)).hom := map₂_id_prod_castConj x h
  have t2 : CastConj (tlWhisk x (whiskerLeftIso u τ₂)).hom ((𝟙 x ⊗ₘ u) ◁ (tlWhisk x τ₂).hom) := by
    rw [tlWhisk_whiskerLeftIso]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    exact (CastConj.comp_left (isCast_tensorLeftComp x _ _).inv
      (CastConj.comp_right (CastConj.refl _) (isCast_tensorLeftComp x _ _))).symm
  have t3 : CastConj ((𝟙 x ⊗ₘ u) ◁ (tlWhisk x τ₂).hom) ((𝟙 x ⊗ₘ u) ◁ (tlComp₂₂ x τ₂).hom) :=
    (tlComp₂₂_castConj_tlWhisk x τ₂).whiskerLeft _
  exact (w1.trans w2).of_both (t3.trans (t2.trans w3))

/-- The two-sided whisker lifted under a list of strands (the common nesting `P` of the crossing and the atoms). -/
theorem braidSlide_nest_lift (P : List B) {Y Z Z' W Y₀ Z₂ Z₂' V : B}
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (τ₁ : a ≫ b ≅ a' ≫ b') (v : W ⟶ V)
    (u : Y ⟶ Y₀) {a₂ : Y₀ ⟶ Z₂} {b₂ : Z₂ ⟶ V} {a₂' : Y₀ ⟶ Z₂'} {b₂' : Z₂' ⟶ V} (τ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (h : CastConj (τ₁.hom ▷ v) (u ◁ τ₂.hom)) :
    CastConj ((nestComp₂₂ P τ₁).hom ▷ nestHom P v) (nestHom P u ◁ (nestComp₂₂ P τ₂).hom) := by
  induction P with
  | nil => exact h
  | cons x xs ih => exact tlComp₂₂_whisker_lift x _ _ _ _ ih

/-- **The rows of a box-shaped atom with the top insertion**, for any `f : X ⟶ X'`: `(blockInterchange f (nestHom mid e)).inv` with its
endpoints against the flat `Σ_{f ⊗ 𝟙 (nestObj mid D), ε}` (`interchanger_tensorHom_id_id_tensorHom_heq`, `heq_nest_insertion`). -/
theorem braidSlide_rows_insertion (mid : List B) {X X' : B} (f : X ⟶ X') (D : B) {E : B} (ε : unitObj B ⟶ E) :
    HEq (blockInterchange f (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε)))).inv (interchanger (f ⊗ₘ 𝟙 (nestObj mid D)) ε).hom ∧
      HEq ((f ⊗ₘ 𝟙 (nestObj mid D)) ≫ (𝟙 X' ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))))
        (((f ⊗ₘ 𝟙 (nestObj mid D)) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (X' ⊗ nestObj mid D) ⊗ₘ ε)) ∧
      HEq ((𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) ≫ (f ⊗ₘ 𝟙 (nestObj mid (D ⊗ E))))
        ((𝟙 (X ⊗ nestObj mid D) ⊗ₘ ε) ≫ ((f ⊗ₘ 𝟙 (nestObj mid D)) ⊗ₘ 𝟙 E)) := by
  have hI : HEq (𝟙 (nestObj mid D) ⊗ₘ ε) (nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) := heq_nest_insertion mid D ε
  have hRu : nestObj mid D = nestObj mid D ⊗ unitObj B := (tensorObj_unit _).symm
  have hRE : nestObj mid (D ⊗ E) = nestObj mid D ⊗ E := (nestObj_tensor mid D E).symm
  have hXu : X ⊗ nestObj mid D = X ⊗ (nestObj mid D ⊗ unitObj B) := by rw [← hRu]
  have hX'u : X' ⊗ nestObj mid D = X' ⊗ (nestObj mid D ⊗ unitObj B) := by rw [← hRu]
  have hX'E : X' ⊗ nestObj mid (D ⊗ E) = X' ⊗ (nestObj mid D ⊗ E) := by rw [hRE]
  have ha : HEq (f ⊗ₘ 𝟙 (nestObj mid D)) (f ⊗ₘ 𝟙 (nestObj mid D ⊗ unitObj B)) := heq_tensorHom_congr f hRu hRu (heq_id hRu)
  have hb : HEq (𝟙 X' ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) (𝟙 X' ⊗ₘ (𝟙 (nestObj mid D) ⊗ₘ ε)) :=
    heq_id_tensorHom_congr X' hRu hRE hI.symm
  have hb' : HEq (𝟙 X ⊗ₘ nestHom mid (runitInv D ≫ (𝟙 D ⊗ₘ ε))) (𝟙 X ⊗ₘ (𝟙 (nestObj mid D) ⊗ₘ ε)) :=
    heq_id_tensorHom_congr X hRu hRE hI.symm
  have hc : HEq (f ⊗ₘ 𝟙 (nestObj mid (D ⊗ E))) (f ⊗ₘ 𝟙 (nestObj mid D ⊗ E)) := heq_tensorHom_congr f hRE hRE (heq_id hRE)
  refine ⟨?_, (heq_comp_congr hXu hX'u hX'E ha hb).trans (heq_src_tensorHom_id_interchanger f (nestObj mid D) ε),
    (heq_comp_congr hXu (by rw [hRE]) hX'E hb' hc).trans (heq_tgt_tensorHom_id_interchanger f (nestObj mid D) ε)⟩
  rw [blockInterchange_inv_eq_interchanger_hom]
  exact (interchanger_hom_congr_heq rfl rfl hRu hRE (HEq.refl f) hI.symm).trans
    (interchanger_tensorHom_id_id_tensorHom_heq f (nestObj mid D) ε).symm

/-- **`star_core`** (BraidSlide.md): the κ-square of a braid-separated Σ-step pair for any moved event, at any depth, under any common
nesting. Geometry: `P` (strands below the crossing), `preᵢ` (strands between the crossing's bottom and the moved event), `Rᵢ` (the strands
between the moved event and the top, as one object); the moved event `f : X ⟶ X'`; the top insertion `ε : 𝟙 ⟶ E`; the flat crossings `c₁`
(before the event's slot) and `c₂` (after it) with the slide `hslide` (QS.2), their `Σ` casts `hc₁`, `hc₂`; the engine's atoms `σᵢ` with the
five C1 rows each (`hYᵢ`, `hVᵢ`, `hsᵢ`, `htᵢ`, `hσᵢ`: the atom and its endpoints against the flat `Σ_{f ⊗ 𝟙 Rᵢ, ε}`), and the engine's crossing
letters `c₁e` (before the insertion, on side 2) and `c₂e` (after the insertion, on side 1) with their rows. -/
theorem star_core (P pre₁ pre₂ : List B) {X X' : B} (f : X ⟶ X') (R₁ R₂ : B) {E : B} (ε : unitObj B ⟶ E)
    (c₁ : nestObj pre₁ (X ⊗ R₁) ⟶ nestObj pre₂ (X ⊗ R₂)) (c₂ : nestObj pre₁ (X' ⊗ R₁) ⟶ nestObj pre₂ (X' ⊗ R₂))
    (hslide : nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ≫ c₂ = c₁ ≫ nestHom pre₂ (f ⊗ₘ 𝟙 R₂))
    (hc₁ : IsCastIso (blockInterchange c₁ ε)) (hc₂ : IsCastIso (blockInterchange c₂ ε))
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ₁ : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = (X ⊗ R₁) ⊗ unitObj B) (hV₁ : V₁ = (X' ⊗ R₁) ⊗ E)
    (hs₁ : HEq (a₁ ≫ b₁) (((f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (X' ⊗ R₁) ⊗ₘ ε)))
    (ht₁ : HEq (a₁' ≫ b₁') ((𝟙 (X ⊗ R₁) ⊗ₘ ε) ≫ ((f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 E)))
    (hσ₁ : HEq σ₁.hom (interchanger (f ⊗ₘ 𝟙 R₁) ε).hom)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = (X ⊗ R₂) ⊗ unitObj B) (hV₂ : V₂ = (X' ⊗ R₂) ⊗ E)
    (hs₂ : HEq (a₂ ≫ b₂) (((f ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (X' ⊗ R₂) ⊗ₘ ε)))
    (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 (X ⊗ R₂) ⊗ₘ ε) ≫ ((f ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 E)))
    (hσ₂ : HEq σ₂.hom (interchanger (f ⊗ₘ 𝟙 R₂) ε).hom)
    (c₁e : nestObj pre₁ Y₁ ⟶ nestObj pre₂ Y₂) (hc₁e : HEq c₁e (c₁ ⊗ₘ 𝟙 (unitObj B)))
    (c₂e : nestObj pre₁ V₁ ⟶ nestObj pre₂ V₂) (hc₂e : HEq c₂e (c₂ ⊗ₘ 𝟙 E)) :
    CastConj ((nestComp₂₂ P (nestComp₂₂ pre₁ σ₁)).hom ▷ nestHom P c₂e)
      (nestHom P c₁e ◁ (nestComp₂₂ P (nestComp₂₂ pre₂ σ₂)).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq pre₁ (f ⊗ₘ 𝟙 R₁) ε hY₁ hV₁ hs₁ ht₁ hσ₁
  obtain ⟨H₂, Hs₂, Ht₂⟩ := sigma_nest_heq pre₂ (f ⊗ₘ 𝟙 R₂) ε hY₂ hV₂ hs₂ ht₂ hσ₂
  have hW₁ : nestObj pre₁ (X ⊗ R₁) ⊗ unitObj B = nestObj pre₁ Y₁ :=
    (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hY₁.symm)
  have hW₂ : nestObj pre₂ (X ⊗ R₂) ⊗ unitObj B = nestObj pre₂ Y₂ :=
    (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hY₂.symm)
  have hW₁E : nestObj pre₁ (X' ⊗ R₁) ⊗ E = nestObj pre₁ V₁ :=
    (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hV₁.symm)
  have hW₂E : nestObj pre₂ (X' ⊗ R₂) ⊗ E = nestObj pre₂ V₂ :=
    (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hV₂.symm)
  have hθ₁ : HEq (blockInterchange (nestHom pre₁ (f ⊗ₘ 𝟙 R₁)) ε).inv (nestMap₂ pre₁ σ₁.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₁.symm
  have hθ₂ : HEq (blockInterchange (nestHom pre₂ (f ⊗ₘ 𝟙 R₂)) ε).inv (nestMap₂ pre₂ σ₂.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₂.symm
  have TFC := ((braidSlide_flat_core₂ c₁ c₂ (nestHom pre₁ (f ⊗ₘ 𝟙 R₁)) (nestHom pre₂ (f ⊗ₘ 𝟙 R₂)) ε hslide hc₁ hc₂).whiskerLeft
    (eqToHom hW₁.symm)).whiskerRight (eqToHom hW₂E)
  have BR := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₁E hW₂E Hs₁.symm hc₂e.symm)
    (heq_comp_congr hW₁ hW₁E hW₂E Ht₁.symm hc₂e.symm) (heq_whiskerRight_congr hW₁ hW₁E hW₂E Hs₁.symm Ht₁.symm hθ₁ hc₂e.symm)
  have BL := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm)
    (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Ht₂.symm) (heq_whiskerLeft_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm Ht₂.symm hθ₂)
  have P₁ := (nestComp₂₂_castConj_nestMap₂ pre₁ σ₁).whiskerRight c₂e
  have P₂ := (nestComp₂₂_castConj_nestMap₂ pre₂ σ₂).whiskerLeft c₁e
  exact (P₁.trans BR).of_both (P₂.trans (BL.trans TFC))

/-! ## §7 The source-kind rows: the source movers are interchangers (`CELL_NORMALIZE` for the source kind)

`srcBottomPast S E` (a source at the bottom past a letter), `srcEmptyPast S S'` (two top sources) and `srcTopPastCore F S` (a sink past a
top source) are `blockInterchange S E`, `blockInterchange S' S`, `blockInterchange F S` up to casts (Swaps' `_hom_eq_sigma`, their bookkeeping
factors closed by `kit_closure`, the counit of `L` by `isCast_lunitEquiv_counit`), with their endpoints; the `_inv` forms are the engine's
orientation `(interchanger f g).hom` (the rows `hσ` of `star_core` after `braidSlide_rows_insertion`-type flattening of the second slot). -/

/-- The source letter `L• ⊙ (S ⊗ U_R) ⊙ a` is `S ⊗ U_R` up to the casts. -/
theorem heq_srcLetter {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (R : B) :
    HEq (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (S ⊗ₘ 𝟙 R) := by
  rw [lunitInv_eqToHom, assoc_eqToHom]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- **The bottom source mover is the interchanger** (`srcBottomPast_hom_eq_sigma`, its nine bookkeeping factors casts). -/
theorem heq_srcBottomPast_hom {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    HEq (srcBottomPast S E).hom (blockInterchange S E).hom := by
  rw [srcBottomPast_hom_eq_sigma]
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_comp_cast _ (by kit_closure)).trans ?_
  rw [lunitInv_eqToHom, assoc_eqToHom]
  exact (heq_eqToHom_whiskerLeft _ _).trans (heq_whiskerRight_eqToHom _ _)

/-- The source of the bottom source mover against the source of the interchanger. -/
theorem heq_srcBottom_src {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    HEq ((𝟙 (unitObj B) ⊗ₘ E) ≫ (S ⊗ₘ 𝟙 R')) (E ≫ (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')) :=
  heq_comp_congr (unit_tensorObj R) (unit_tensorObj R') (tensorObj_assoc z₁ z₂ R')
    (heq_of_eq_conj (unit_tensorObj R).symm (unit_tensorObj R').symm (id_tensorHom E) : HEq E (𝟙 (unitObj B) ⊗ₘ E)).symm
    (heq_srcLetter S R').symm

/-- The target of the bottom source mover against the target of the interchanger. -/
theorem heq_srcBottom_tgt {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    HEq ((S ⊗ₘ 𝟙 R) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ E)) ((lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))) :=
  heq_comp_congr (unit_tensorObj R) (tensorObj_assoc z₁ z₂ R) (tensorObj_assoc z₁ z₂ R') (heq_srcLetter S R).symm
    (heq_id_id_tensorHom z₁ z₂ E)

/-- The bottom source mover's inverse is `(interchanger S E).hom` (the engine's orientation of the Σ-atom). -/
theorem heq_srcBottomPast_inv {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    HEq (srcBottomPast S E).inv (interchanger S E).hom := by
  rw [← blockInterchange_inv_eq_interchanger_hom]
  exact Iso.heq_inv_of_heq_hom (unit_tensorObj R).symm (tensorObj_assoc z₁ z₂ R').symm (heq_srcBottom_src S E).symm
    (heq_srcBottom_tgt S E).symm (heq_srcBottomPast_hom S E)

/-- **Two top sources swap by the interchanger** (`srcEmptyPast_hom_eq_sigma`; `Σ_{S', S}`: the later source `S'` is the box). -/
theorem heq_srcEmptyPast_hom {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq (srcEmptyPast S S').hom (blockInterchange S' S).hom := by
  rw [srcEmptyPast_hom_eq_sigma]
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_comp_cast _ (by kit_closure)).trans ?_
  rw [lunitInv_eqToHom, assoc_eqToHom]
  exact (heq_eqToHom_whiskerLeft _ _).trans (heq_whiskerRight_eqToHom _ _)

theorem heq_srcEmpty_src {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq ((𝟙 (unitObj B) ⊗ₘ S) ≫ (S' ⊗ₘ 𝟙 Z)) (S ≫ (lunitInv Z ≫ (S' ⊗ₘ 𝟙 Z) ≫ assoc z₁ z₂ Z)) :=
  heq_comp_congr (unit_tensorObj _) (unit_tensorObj Z) (tensorObj_assoc z₁ z₂ Z)
    (heq_of_eq_conj (unit_tensorObj _).symm (unit_tensorObj Z).symm (id_tensorHom S) : HEq S (𝟙 (unitObj B) ⊗ₘ S)).symm
    (heq_srcLetter S' Z).symm

theorem heq_srcEmpty_tgt {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq ((S' ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ S)) (S' ≫ (𝟙 z₁ ⊗ₘ (runitInv z₂ ≫ (𝟙 z₂ ⊗ₘ S)))) :=
  heq_comp_congr (tensorObj_unit _) (tensorObj_unit _) (tensorObj_assoc z₁ z₂ Z)
    (heq_of_eq_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (tensorHom_id S')).symm
    (heq_nest_insertion [z₁] z₂ S)

theorem heq_srcEmptyPast_inv {Z z₁ z₂ : B} (S : unitObj B ⟶ Z) (S' : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq (srcEmptyPast S S').inv (interchanger S' S).hom := by
  rw [← blockInterchange_inv_eq_interchanger_hom]
  exact Iso.heq_inv_of_heq_hom (unit_tensorObj _).symm (tensorObj_assoc z₁ z₂ Z).symm (heq_srcEmpty_src S S').symm
    (heq_srcEmpty_tgt S S').symm (heq_srcEmptyPast_hom S S')

/-- **The sink past a top source is the interchanger** (`srcTopPastCore_hom_eq_sigma`, its twenty bookkeeping factors casts). -/
theorem heq_srcTopPastCore_hom {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq (srcTopPastCore F S).hom (blockInterchange F S).hom := by
  rw [srcTopPastCore_hom_eq_sigma]
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  refine (heq_cast_comp (by kit_closure) _).trans ?_
  -- the tail: nine kit casts and the counit of `L` at `Z` (`isCast_lunitEquiv_counit`, written as an anonymous `show`-iso in Swaps)
  refine (heq_comp_cast _ (IsCast.comp (by kit_closure) (IsCast.comp (by kit_closure) (IsCast.comp (by kit_closure)
    (IsCast.comp (by kit_closure) (IsCast.comp (by kit_closure) (IsCast.comp (by kit_closure) (IsCast.comp (by kit_closure)
      (IsCast.comp (by kit_closure) (IsCast.comp (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (isCast_lunitEquiv_counit _)))
        (by kit_closure))))))))))).trans ?_
  rw [runitInv_eqToHom, lunit_eqToHom]
  exact (heq_eqToHom_whiskerLeft _ _).trans (heq_whiskerRight_eqToHom _ _)

theorem heq_srcTop_src {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq ((𝟙 (y₁ ⊗ y₂) ⊗ₘ S) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)))
      ((𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) ≫ (assocInv y₁ y₂ (z₁ ⊗ z₂) ≫ (F ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ lunit (z₁ ⊗ z₂))) :=
  heq_comp_congr (tensorObj_unit _) (tensorObj_assoc y₁ y₂ _) (unit_tensorObj _) (heq_nest_insertion [y₁] y₂ S)
    (heq_sinkLetter F _).symm

theorem heq_srcTop_tgt {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq ((F ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ S)) (F ≫ S) :=
  heq_comp_congr (tensorObj_unit _) (tensorObj_unit _) (unit_tensorObj _)
    (heq_of_eq_conj (tensorObj_unit _).symm (tensorObj_unit _).symm (tensorHom_id F)).symm
    (heq_of_eq_conj (unit_tensorObj _).symm (unit_tensorObj _).symm (id_tensorHom S) : HEq S (𝟙 (unitObj B) ⊗ₘ S)).symm

theorem heq_srcTopPastCore_inv {y₁ y₂ z₁ z₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (S : unitObj B ⟶ z₁ ⊗ z₂) :
    HEq (srcTopPastCore F S).inv (interchanger F S).hom := by
  rw [← blockInterchange_inv_eq_interchanger_hom]
  exact Iso.heq_inv_of_heq_hom (tensorObj_unit _).symm (unit_tensorObj _).symm (heq_srcTop_src F S).symm
    (heq_srcTop_tgt F S).symm (heq_srcTopPastCore_hom F S)


/-! ## §8 `star_core_k`: the second slot a letter `k : N ⟶ N'` (a box partner on a strand of the word), not only a unit-born insertion

`braidSlide_flat_core₂` and `sigma_nest_heq` never used that `ε` starts at the unit; `star_core_k` is `star_core` with `k : N ⟶ N'` in place
of `ε : 𝟙 ⟶ E` (the whiskers `c₁ ⊗ 𝟙 N`, `c₂ ⊗ 𝟙 N'`), `star_core` its instance `N = 𝟙`. The rows of a box partner nested under the strands
`mid` between the moved event and the partner (`braidSlide_rows_letter`): `nestHom mid k ≈ 𝟙 (nestObj mid 𝟙) ⊗ k` (`heq_nest_letter`) and the
strand law `interchanger_tensorHom_id_id_tensorHom_heq`, through the generic `braidSlide_rows_of_partner`. -/

/-- GM2 on the two factorizations of the slide, the second slot any letter `k : N ⟶ N'`. -/
theorem braidSlide_flat_core_k {W₁ W₂ W₁' W₂' : B} (c₁ : W₁ ⟶ W₂) (c₂ : W₁' ⟶ W₂') (box₁ : W₁ ⟶ W₁') (box₂ : W₂ ⟶ W₂')
    {N N' : B} (k : N ⟶ N') (hslide : box₁ ≫ c₂ = c₁ ≫ box₂)
    (hc₁ : IsCastIso (blockInterchange c₁ k)) (hc₂ : IsCastIso (blockInterchange c₂ k)) :
    CastConj ((blockInterchange box₁ k).inv ▷ (c₂ ⊗ₘ 𝟙 N')) ((c₁ ⊗ₘ 𝟙 N) ◁ (blockInterchange box₂ k).inv) := by
  have g1 := blockInterchange_comp_left_castConj c₁ box₂ k
  have g2 := blockInterchange_comp_left_castConj box₁ c₂ k
  have g3 := blockInterchange_congr hslide (rfl : k = k)
  have a1 : CastConj ((c₁ ⊗ₘ 𝟙 N) ◁ (blockInterchange box₂ k).hom)
      ((blockInterchange c₁ k).hom ▷ (box₂ ⊗ₘ 𝟙 N') ≫ (α_ _ _ _).hom ≫ (c₁ ⊗ₘ 𝟙 N) ◁ (blockInterchange box₂ k).hom) :=
    CastConj.comp_left (IsCast.whiskerRight hc₁ _) (CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.refl _))
  have a2 : CastConj ((blockInterchange box₁ k).hom ▷ (c₂ ⊗ₘ 𝟙 N'))
      ((blockInterchange box₁ k).hom ▷ (c₂ ⊗ₘ 𝟙 N') ≫ (α_ _ _ _).hom ≫ (box₁ ⊗ₘ 𝟙 N) ◁ (blockInterchange c₂ k).hom) :=
    CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ hc₂))
  have h1 := (g1.trans a1).symm
  have h2 := (g3.trans (g2.trans a2)).symm
  exact CastConj.inv (W := whiskerRightIso (blockInterchange box₁ k) (c₂ ⊗ₘ 𝟙 N'))
    (e := whiskerLeftIso (c₁ ⊗ₘ 𝟙 N) (blockInterchange box₂ k)) (h2.of_both h1)

/-- **The rows of a box-shaped atom against any partner**: for a partner letter `k' : R ⟶ R'` heterogeneously equal to `𝟙 M ⊗ k`
(`k : N ⟶ N'` on the strands above the strands `M`), `(blockInterchange f k').inv` with its endpoints against the flat
`Σ_{f ⊗ 𝟙 M, k}` (`interchanger_tensorHom_id_id_tensorHom_heq`). -/
theorem braidSlide_rows_of_partner {X X' : B} (f : X ⟶ X') {N N' : B} (k : N ⟶ N') {M R R' : B} (hR : R = M ⊗ N) (hR' : R' = M ⊗ N')
    (k' : R ⟶ R') (hk : HEq k' (𝟙 M ⊗ₘ k)) :
    HEq (blockInterchange f k').inv (interchanger (f ⊗ₘ 𝟙 M) k).hom ∧
      HEq ((f ⊗ₘ 𝟙 R) ≫ (𝟙 X' ⊗ₘ k')) (((f ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 N) ≫ (𝟙 (X' ⊗ M) ⊗ₘ k)) ∧
      HEq ((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 R')) ((𝟙 (X ⊗ M) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 M) ⊗ₘ 𝟙 N')) := by
  subst hR hR'
  have ha : HEq (f ⊗ₘ 𝟙 (M ⊗ N)) (f ⊗ₘ 𝟙 (M ⊗ N)) := HEq.refl _
  have hb : HEq (𝟙 X' ⊗ₘ k') (𝟙 X' ⊗ₘ (𝟙 M ⊗ₘ k)) := heq_id_tensorHom_congr X' rfl rfl hk
  have hb' : HEq (𝟙 X ⊗ₘ k') (𝟙 X ⊗ₘ (𝟙 M ⊗ₘ k)) := heq_id_tensorHom_congr X rfl rfl hk
  refine ⟨?_, (heq_comp_congr rfl rfl rfl ha hb).trans (heq_src_tensorHom_id_interchanger f M k),
    (heq_comp_congr rfl rfl rfl hb' (HEq.refl _)).trans (heq_tgt_tensorHom_id_interchanger f M k)⟩
  rw [blockInterchange_inv_eq_interchanger_hom]
  exact (interchanger_hom_congr_heq rfl rfl rfl rfl (HEq.refl f) hk).trans
    (interchanger_tensorHom_id_id_tensorHom_heq f M k).symm


/-- `nestObj mid N = nestObj mid (𝟙 ⊗ N)` (`unit_tensorObj` under the strands). -/
theorem unit_tensorObj_nest (mid : List B) (N : B) : nestObj mid (unitObj B ⊗ N) = nestObj mid N := by
  rw [unit_tensorObj]

/-- A letter nested under strands is the letter tensored with the identity of the strands: `nestHom mid k ≈ 𝟙 (nestObj mid 𝟙) ⊗ k`
(`heq_id_id_tensorHom` strand by strand; the base `id_tensorHom`). -/
theorem heq_nest_letter (mid : List B) {N N' : B} (k : N ⟶ N') :
    HEq (nestHom mid k) (𝟙 (nestObj mid (unitObj B)) ⊗ₘ k) := by
  induction mid with
  | nil => exact heq_of_eq_conj (unit_tensorObj N).symm (unit_tensorObj N').symm (id_tensorHom k)
  | cons x xs ih =>
    exact (heq_id_tensorHom_congr x (nestObj_tensor xs (unitObj B) N ▸ (unit_tensorObj_nest xs N).symm)
      (nestObj_tensor xs (unitObj B) N' ▸ (unit_tensorObj_nest xs N').symm) ih).trans
      (heq_id_id_tensorHom x (nestObj xs (unitObj B)) k).symm

/-- **The rows of a box partner at depth**: the engine's atom `(blockInterchange f (nestHom mid k)).inv` with its endpoints against the flat
`Σ_{f ⊗ 𝟙 (nestObj mid 𝟙), k}`. -/
theorem braidSlide_rows_letter (mid : List B) {X X' : B} (f : X ⟶ X') {N N' : B} (k : N ⟶ N') :
    HEq (blockInterchange f (nestHom mid k)).inv (interchanger (f ⊗ₘ 𝟙 (nestObj mid (unitObj B))) k).hom ∧
      HEq ((f ⊗ₘ 𝟙 (nestObj mid N)) ≫ (𝟙 X' ⊗ₘ nestHom mid k))
        (((f ⊗ₘ 𝟙 (nestObj mid (unitObj B))) ⊗ₘ 𝟙 N) ≫ (𝟙 (X' ⊗ nestObj mid (unitObj B)) ⊗ₘ k)) ∧
      HEq ((𝟙 X ⊗ₘ nestHom mid k) ≫ (f ⊗ₘ 𝟙 (nestObj mid N')))
        ((𝟙 (X ⊗ nestObj mid (unitObj B)) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 (nestObj mid (unitObj B))) ⊗ₘ 𝟙 N')) :=
  braidSlide_rows_of_partner f k ((unit_tensorObj_nest mid N).symm.trans (nestObj_tensor mid (unitObj B) N).symm)
    ((unit_tensorObj_nest mid N').symm.trans (nestObj_tensor mid (unitObj B) N').symm) (nestHom mid k) (heq_nest_letter mid k)

/-- **`star_core_k`**: `star_core` with the second slot any letter `k : N ⟶ N'` (BraidSlide.md): the κ-square of a braid-separated Σ-step
pair whose partner is a box on a strand of the word. `star_core` is the instance `N = 𝟙` (scratch-checked). -/
theorem star_core_k (P pre₁ pre₂ : List B) {X X' : B} (f : X ⟶ X') (R₁ R₂ : B) {N N' : B} (k : N ⟶ N')
    (c₁ : nestObj pre₁ (X ⊗ R₁) ⟶ nestObj pre₂ (X ⊗ R₂)) (c₂ : nestObj pre₁ (X' ⊗ R₁) ⟶ nestObj pre₂ (X' ⊗ R₂))
    (hslide : nestHom pre₁ (f ⊗ₘ 𝟙 R₁) ≫ c₂ = c₁ ≫ nestHom pre₂ (f ⊗ₘ 𝟙 R₂))
    (hc₁ : IsCastIso (blockInterchange c₁ k)) (hc₂ : IsCastIso (blockInterchange c₂ k))
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ₁ : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = (X ⊗ R₁) ⊗ N) (hV₁ : V₁ = (X' ⊗ R₁) ⊗ N')
    (hs₁ : HEq (a₁ ≫ b₁) (((f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 N) ≫ (𝟙 (X' ⊗ R₁) ⊗ₘ k)))
    (ht₁ : HEq (a₁' ≫ b₁') ((𝟙 (X ⊗ R₁) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 R₁) ⊗ₘ 𝟙 N')))
    (hσ₁ : HEq σ₁.hom (interchanger (f ⊗ₘ 𝟙 R₁) k).hom)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = (X ⊗ R₂) ⊗ N) (hV₂ : V₂ = (X' ⊗ R₂) ⊗ N')
    (hs₂ : HEq (a₂ ≫ b₂) (((f ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 N) ≫ (𝟙 (X' ⊗ R₂) ⊗ₘ k)))
    (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 (X ⊗ R₂) ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 R₂) ⊗ₘ 𝟙 N')))
    (hσ₂ : HEq σ₂.hom (interchanger (f ⊗ₘ 𝟙 R₂) k).hom)
    (c₁e : nestObj pre₁ Y₁ ⟶ nestObj pre₂ Y₂) (hc₁e : HEq c₁e (c₁ ⊗ₘ 𝟙 N))
    (c₂e : nestObj pre₁ V₁ ⟶ nestObj pre₂ V₂) (hc₂e : HEq c₂e (c₂ ⊗ₘ 𝟙 N')) :
    CastConj ((nestComp₂₂ P (nestComp₂₂ pre₁ σ₁)).hom ▷ nestHom P c₂e)
      (nestHom P c₁e ◁ (nestComp₂₂ P (nestComp₂₂ pre₂ σ₂)).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq pre₁ (f ⊗ₘ 𝟙 R₁) k hY₁ hV₁ hs₁ ht₁ hσ₁
  obtain ⟨H₂, Hs₂, Ht₂⟩ := sigma_nest_heq pre₂ (f ⊗ₘ 𝟙 R₂) k hY₂ hV₂ hs₂ ht₂ hσ₂
  have hW₁ : nestObj pre₁ (X ⊗ R₁) ⊗ N = nestObj pre₁ Y₁ :=
    (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hY₁.symm)
  have hW₂ : nestObj pre₂ (X ⊗ R₂) ⊗ N = nestObj pre₂ Y₂ :=
    (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hY₂.symm)
  have hW₁E : nestObj pre₁ (X' ⊗ R₁) ⊗ N' = nestObj pre₁ V₁ :=
    (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hV₁.symm)
  have hW₂E : nestObj pre₂ (X' ⊗ R₂) ⊗ N' = nestObj pre₂ V₂ :=
    (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hV₂.symm)
  have hθ₁ : HEq (blockInterchange (nestHom pre₁ (f ⊗ₘ 𝟙 R₁)) k).inv (nestMap₂ pre₁ σ₁.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₁.symm
  have hθ₂ : HEq (blockInterchange (nestHom pre₂ (f ⊗ₘ 𝟙 R₂)) k).inv (nestMap₂ pre₂ σ₂.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₂.symm
  have TFC := ((braidSlide_flat_core_k c₁ c₂ (nestHom pre₁ (f ⊗ₘ 𝟙 R₁)) (nestHom pre₂ (f ⊗ₘ 𝟙 R₂)) k hslide hc₁ hc₂).whiskerLeft
    (eqToHom hW₁.symm)).whiskerRight (eqToHom hW₂E)
  have BR := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₁E hW₂E Hs₁.symm hc₂e.symm)
    (heq_comp_congr hW₁ hW₁E hW₂E Ht₁.symm hc₂e.symm) (heq_whiskerRight_congr hW₁ hW₁E hW₂E Hs₁.symm Ht₁.symm hθ₁ hc₂e.symm)
  have BL := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm)
    (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Ht₂.symm) (heq_whiskerLeft_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm Ht₂.symm hθ₂)
  have P₁ := (nestComp₂₂_castConj_nestMap₂ pre₁ σ₁).whiskerRight c₂e
  have P₂ := (nestComp₂₂_castConj_nestMap₂ pre₂ σ₂).whiskerLeft c₁e
  exact (P₁.trans BR).of_both (P₂.trans (BL.trans TFC))


/-- **`star_core_g`**: `star_core_k` with the flat first-slot letters given directly — `g₁ : X₁ ⟶ X₁'`, `g₂ : X₂ ⟶ X₂'` in place of
`f ⊗ₘ 𝟙 Rᵢ` — so that an event with no strands between it and its partner needs no unit tail (`gᵢ = f`), and the rows may be the
engine's own normalization (§7's `_inv/_src/_tgt` rows for a source, `braidSlide_rows_of_partner` for a box). `star_core_k` is the
instance `gᵢ := f ⊗ₘ 𝟙 Rᵢ`. -/
theorem star_core_g (P pre₁ pre₂ : List B) {X₁ X₁' X₂ X₂' : B} (g₁ : X₁ ⟶ X₁') (g₂ : X₂ ⟶ X₂') {N N' : B} (k : N ⟶ N')
    (c₁ : nestObj pre₁ X₁ ⟶ nestObj pre₂ X₂) (c₂ : nestObj pre₁ X₁' ⟶ nestObj pre₂ X₂')
    (hslide : nestHom pre₁ g₁ ≫ c₂ = c₁ ≫ nestHom pre₂ g₂)
    (hc₁ : IsCastIso (blockInterchange c₁ k)) (hc₂ : IsCastIso (blockInterchange c₂ k))
    {Y₁ Z₁ Z₁' V₁ : B} {a₁ : Y₁ ⟶ Z₁} {b₁ : Z₁ ⟶ V₁} {a₁' : Y₁ ⟶ Z₁'} {b₁' : Z₁' ⟶ V₁} (σ₁ : a₁ ≫ b₁ ≅ a₁' ≫ b₁')
    (hY₁ : Y₁ = X₁ ⊗ N) (hV₁ : V₁ = X₁' ⊗ N')
    (hs₁ : HEq (a₁ ≫ b₁) ((g₁ ⊗ₘ 𝟙 N) ≫ (𝟙 X₁' ⊗ₘ k)))
    (ht₁ : HEq (a₁' ≫ b₁') ((𝟙 X₁ ⊗ₘ k) ≫ (g₁ ⊗ₘ 𝟙 N')))
    (hσ₁ : HEq σ₁.hom (interchanger g₁ k).hom)
    {Y₂ Z₂ Z₂' V₂ : B} {a₂ : Y₂ ⟶ Z₂} {b₂ : Z₂ ⟶ V₂} {a₂' : Y₂ ⟶ Z₂'} {b₂' : Z₂' ⟶ V₂} (σ₂ : a₂ ≫ b₂ ≅ a₂' ≫ b₂')
    (hY₂ : Y₂ = X₂ ⊗ N) (hV₂ : V₂ = X₂' ⊗ N')
    (hs₂ : HEq (a₂ ≫ b₂) ((g₂ ⊗ₘ 𝟙 N) ≫ (𝟙 X₂' ⊗ₘ k)))
    (ht₂ : HEq (a₂' ≫ b₂') ((𝟙 X₂ ⊗ₘ k) ≫ (g₂ ⊗ₘ 𝟙 N')))
    (hσ₂ : HEq σ₂.hom (interchanger g₂ k).hom)
    (c₁e : nestObj pre₁ Y₁ ⟶ nestObj pre₂ Y₂) (hc₁e : HEq c₁e (c₁ ⊗ₘ 𝟙 N))
    (c₂e : nestObj pre₁ V₁ ⟶ nestObj pre₂ V₂) (hc₂e : HEq c₂e (c₂ ⊗ₘ 𝟙 N')) :
    CastConj ((nestComp₂₂ P (nestComp₂₂ pre₁ σ₁)).hom ▷ nestHom P c₂e)
      (nestHom P c₁e ◁ (nestComp₂₂ P (nestComp₂₂ pre₂ σ₂)).hom) := by
  refine braidSlide_nest_lift P _ _ _ _ ?_
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_nest_heq pre₁ g₁ k hY₁ hV₁ hs₁ ht₁ hσ₁
  obtain ⟨H₂, Hs₂, Ht₂⟩ := sigma_nest_heq pre₂ g₂ k hY₂ hV₂ hs₂ ht₂ hσ₂
  have hW₁ : nestObj pre₁ X₁ ⊗ N = nestObj pre₁ Y₁ := (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hY₁.symm)
  have hW₂ : nestObj pre₂ X₂ ⊗ N = nestObj pre₂ Y₂ := (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hY₂.symm)
  have hW₁E : nestObj pre₁ X₁' ⊗ N' = nestObj pre₁ V₁ := (nestObj_tensor pre₁ _ _).trans (congrArg (nestObj pre₁) hV₁.symm)
  have hW₂E : nestObj pre₂ X₂' ⊗ N' = nestObj pre₂ V₂ := (nestObj_tensor pre₂ _ _).trans (congrArg (nestObj pre₂) hV₂.symm)
  have hθ₁ : HEq (blockInterchange (nestHom pre₁ g₁) k).inv (nestMap₂ pre₁ σ₁.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₁.symm
  have hθ₂ : HEq (blockInterchange (nestHom pre₂ g₂) k).inv (nestMap₂ pre₂ σ₂.hom) := by
    rw [blockInterchange_inv_eq_interchanger_hom]; exact H₂.symm
  have TFC := ((braidSlide_flat_core_k c₁ c₂ (nestHom pre₁ g₁) (nestHom pre₂ g₂) k hslide hc₁ hc₂).whiskerLeft
    (eqToHom hW₁.symm)).whiskerRight (eqToHom hW₂E)
  have BR := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₁E hW₂E Hs₁.symm hc₂e.symm)
    (heq_comp_congr hW₁ hW₁E hW₂E Ht₁.symm hc₂e.symm) (heq_whiskerRight_congr hW₁ hW₁E hW₂E Hs₁.symm Ht₁.symm hθ₁ hc₂e.symm)
  have BL := CastConj.of_heq hW₁ hW₂E (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm)
    (heq_comp_congr hW₁ hW₂ hW₂E hc₁e.symm Ht₂.symm) (heq_whiskerLeft_congr hW₁ hW₂ hW₂E hc₁e.symm Hs₂.symm Ht₂.symm hθ₂)
  have P₁ := (nestComp₂₂_castConj_nestMap₂ pre₁ σ₁).whiskerRight c₂e
  have P₂ := (nestComp₂₂_castConj_nestMap₂ pre₂ σ₂).whiskerLeft c₁e
  exact (P₁.trans BR).of_both (P₂.trans (BL.trans TFC))

end Cattrace.MonoidalBicategory
