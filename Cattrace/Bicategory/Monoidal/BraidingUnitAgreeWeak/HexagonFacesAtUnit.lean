import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The six hexagon faces of Stay's axiom (5) at `(I, I, I, I)` — region B1 of `lem_braiding_unit_2cells_agree_weak`

DAG node `lem_braiding_unit_agree_weak_hexagon_faces_at_unit` (G3; region B1 of the direct route of
`lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §3 for `lem_braiding_unit_2cells_agree_weak`, planned 2026-11-17 after the
human closed the coherence route). Let `B` be a braided monoidal bicategory in the fully weak sense of Stay (`ccb.tex` lines
1106-1941; `Cattrace.BraidedMonoidalBicategoryWeak`) and `I` its unit. Only the data of
`Cattrace.BraidedMonoidalBicategoryHexStructWeak` — the braiding, the hexagon modifications `R`, `S` and their modification
axioms — is used, so the module binds that class; the parent's class extends it.

Stay's axiom (5), the `(2,2)` shuffle `shuffle_2_2 X Y Z W` (`Cattrace.Bicategory.Monoidal.Weak.Braided`), at
`(X, Y, Z, W) = (I, I, I, I)` has six hexagon faces: L1 `R⁻¹_{I⊗I,I,I}`, L4 `S_{I,I,I⊗I}`, R2 `S_{I,I,I} ⊗ U_I`, R3 `U_I ⊗ S_{I,I,I}`,
R13 `U_I ⊗ R⁻¹_{I,I,I}`, R14 `R⁻¹_{I,I,I} ⊗ U_I` (Stay `ccb.tex` lines 1508-1792). Each is identified here with the basic
hexagon cell at `(I, I, I)` conjugated by monoidal unit cells and by pseudonaturality cells of `b`, `a`, `L`, `R` at
unit-word 1-cells:

* (i) `hexR_lunit_slot_I`: `R_{I⊗I,I,I}` is the conjugate of `R_{I,I,I}` by the modification-axiom cells of `R` at the
  triple of 1-cells `(L_I, U_I, U_I) : (I⊗I, I, I) → (I, I, I)` (`hexRSrcNat`, `hexRTgtNat`, built from `a_{(f,g,h)}` and
  `b_{(f,g)}` at these 1-cells; Stay lines 1142-1160, the modification axiom of `R`), with the right whiskering by
  `U_I ⊗ (U_I ⊗ L_I)` cancelled along that adjoint equivalence (`hexR_lunit_slot_I_whiskerRight` is the form before the
  cancellation).
* (ii) `hexS_lunit_slot_I`: `S_{I,I,I⊗I}` is the conjugate of `S_{I,I,I}` by those of `S` at `(U_I, U_I, L_I)` (Stay lines
  1162-1180), with the right whiskering by `(L_I ⊗ U_I) ⊗ U_I` cancelled (`hexS_lunit_slot_I_whiskerRight` before).
* (iii) `hexS_tensorRight_I` and (iv) `hexR_inv_tensorRight_I`: `S_{I,I,I} ⊗ U_I` and `R⁻¹_{I,I,I} ⊗ U_I`, as the library writes
  them in the axiom (`tensorRightIso₃₃ (hexS I I I) I`, `(tensorRightIso₃₃ (hexR I I I) I).inv`: the 2-cell `⊗ U_I` conjugated
  by the tensorators `tensorRightComp₃`), equal `R_{src} ; (R_X ◁ S_{I,I,I}) ; R_{tgt}⁻¹` (resp. with `R⁻¹`) with `▷ R_Y`
  cancelled along the adjoint equivalence `R_Y`, where `R_{src}`, `R_{tgt}` are the pseudonaturality 2-cells of `R` at the
  boundary words of the hexagon, expanded by `naturality_comp` into the cells at the letters `R_{a^•}`, `R_b`, `R_{a^•}`
  (resp. `R_{U⊗b}`, `R_{a^•}`, `R_{b⊗U}`, …), which stay for regions C1, C2 (`…_whiskerRight_runit` are the forms before the
  cancellation; `runitNatWord₃` names the expanded cell).
* (v) `hexS_tensorLeft_I` and (vi) `hexR_inv_tensorLeft_I`: `U_I ⊗ S_{I,I,I}` and `U_I ⊗ R⁻¹_{I,I,I}` likewise with `L`.

(iii)-(vi) are instances of ONE generic fact each, Mathlib's `StrongTrans.naturality_naturality` of the pseudonatural `R`
(resp. `L`) at the 2-cell: for every 2-cell `α : f ⇒ g` between 1-cells `X → Y`,
`(α ⊗ U_I) ▷ R_Y = R_f ; (R_X ◁ α) ; R_g⁻¹` (Mathlib's direction `R_f : (f ⊗ U_I) ⊙ R_Y ≅ R_X ⊙ f`; the node writes it with Stay's
direction of `R_f`). That generic fact is LANDED: `Cattrace.MonoidalBicategory.runitNat_natural`
(`Cattrace.Bicategory.Monoidal.TensoratorCellsNatural`), `lunitNat_natural` (`Cattrace.Bicategory.Monoidal.DualPairHomEquiv`),
`runitNat_natural₂`, `lunitNat_natural₂` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`); it is cited, not restated, and
the proofs below take it from Mathlib's axiom directly. What is new is its form at the library's `tensorRightIso₃₃`/
`tensorLeftIso₃₃` cells (`tensorRightIso₃₃_hom_whiskerRight_runit`, …) and the expansion of `R`, `L` at a three-letter word
into the letters (`runitNat_comp₃`, `lunitNat_comp₃`: the landed two-letter expansions `runitNat_comp_hom`, `lunitNat_comp_hom`
of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp` — Mathlib's `naturality_comp` with the composition
constraints of `− ⊗ I`, `I ⊗ −` read as the tensorators `tensorRightComp`, `tensorLeftComp` — applied twice).

The open point of the node (PLAN.md §7.3) is settled: no reversal cell (`lem_variation_of_modification`) is needed for (i)/(ii);
the modification axioms as stated, at the triples above, give the identifications.

## Conventions

As in `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`: composition diagrammatic (`f ≫ g` = `f` then `g`), `I = unitObj B`,
`U_X = 𝟙 X`, `a = assoc`, `a^• = assocInv`, `b = braid`, `L = lunit`, `R = runit`, `L^• = lunitInv`, `R^• = runitInv`,
`R_f = runitNat f`, `L_f = lunitNat f`, `b_{(f,g)} = braidNat f g`, `a_{(f,g,h)} = assocNat f g h`; `rightCancel η θ` the right
cancellation `θ / e` of `Cattrace.Bicategory.EquivalenceCancel` along the adjoint equivalence `e` with unit `η`
(`lem_whisker_cancel_equivalence`), whose section identity `rightCancel η (θ ▷ e) = θ` is
`Bicategory.rightCancel_whiskerRight` (`lem_whisker_cancel_equivalence_section` (c)). The units of the adjoint equivalences
`L_I`, `R_X` are `η^L_I = AdjEquiv.unitApp (lunitEquiv B) I`, `η^R_X = AdjEquiv.unitApp (runitEquiv B) X`, written with their
types through `⊗` (`show … from`) so that the cancellations elaborate at the 0-cells `I ⊗ (I ⊗ (I ⊗ I))`, `X ⊗ I` and not at the
pseudofunctors' `obj`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section UnitorSources

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- **The pseudonaturality 2-cell of `R` along a three-letter word, written in the letters:**
`((s₁ ⊗ U_I) ⊙ (s₂ ⊗ U_I) ⊙ (s₃ ⊗ U_I)) ⊙ R_W ≅ R_X ⊙ (s₁ ⊙ s₂ ⊙ s₃)`, the horizontal pasting of `R_{s₃}`, `R_{s₂}`, `R_{s₁}`
(last letter first) with the associators of `B`: the node's "`R_{src}` expanded by `naturality_comp` into `R_a`, `R_b`,
`R_{a^•}`". It is `R_{s₁ ⊙ s₂ ⊙ s₃}` with the inverse tensorator `tensorRightComp₃` taken off its source
(`runitNat_comp₃`). -/
def runitNatWord₃ {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) :
    ((s₁ ⊗ₘ 𝟙 (unitObj B)) ≫ (s₂ ⊗ₘ 𝟙 (unitObj B)) ≫ (s₃ ⊗ₘ 𝟙 (unitObj B))) ≫ runit W ≅
      runit X ≫ (s₁ ≫ s₂ ≫ s₃) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (s₁ ⊗ₘ 𝟙 (unitObj B))
      (α_ _ _ _ ≪≫ whiskerLeftIso (s₂ ⊗ₘ 𝟙 (unitObj B)) (runitNat s₃) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (runitNat s₂) s₃ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (runitNat s₁) (s₂ ≫ s₃) ≪≫ α_ _ _ _

/-- **The pseudonaturality 2-cell of `L` along a three-letter word, written in the letters:** the mirror of
`runitNatWord₃`, `((U_I ⊗ s₁) ⊙ (U_I ⊗ s₂) ⊙ (U_I ⊗ s₃)) ⊙ L_W ≅ L_X ⊙ (s₁ ⊙ s₂ ⊙ s₃)`, the pasting of `L_{s₃}`, `L_{s₂}`,
`L_{s₁}` (`lunitNat_comp₃`). -/
def lunitNatWord₃ {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) :
    ((𝟙 (unitObj B) ⊗ₘ s₁) ≫ (𝟙 (unitObj B) ⊗ₘ s₂) ≫ (𝟙 (unitObj B) ⊗ₘ s₃)) ≫ lunit W ≅
      lunit X ≫ (s₁ ≫ s₂ ≫ s₃) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ s₁)
      (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ s₂) (lunitNat s₃) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (lunitNat s₂) s₃ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitNat s₁) (s₂ ≫ s₃) ≪≫ α_ _ _ _

/-- **`R` at a three-letter word, expanded into the letters** (Mathlib's `StrongTrans.naturality_comp` of the pseudonatural
`R`, twice): `R_{s₁ ⊙ s₂ ⊙ s₃} = (χ₃⁻¹ ▷ R_W) ≪≫ runitNatWord₃ s₁ s₂ s₃`, with `χ₃ = tensorRightComp₃ s₁ s₂ s₃ I` the tensorator
of the three letters.

**Proof.** The landed two-letter expansion `runitNat_comp_hom` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.UnitNatComp`;
Mathlib's `naturality_comp` of `R` with the composition constraint of `− ⊗ I` read as `(tensorRightComp _ _ I).inv`) at
`s₁, s₂ ⊙ s₃` and at `s₂, s₃`; `tensorRightComp₃ s₁ s₂ s₃ I = ((s₁ ⊗ U) ◁ tensorRightComp s₂ s₃ I) ≪≫ tensorRightComp s₁ (s₂ ⊙ s₃) I`;
the rest is the coherence of `B` (`bicategory`). -/
theorem runitNat_comp₃ {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) :
    runitNat (s₁ ≫ s₂ ≫ s₃) =
      whiskerRightIso (tensorRightComp₃ s₁ s₂ s₃ (unitObj B)).symm (runit W) ≪≫ runitNatWord₃ s₁ s₂ s₃ := by
  ext
  rw [runitNat_comp_hom, runitNat_comp_hom]
  simp only [runitNatWord₃, tensorRightComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  bicategory

/-- **`L` at a three-letter word, expanded into the letters**: the mirror of `runitNat_comp₃` for the pseudonatural `L`,
`L_{s₁ ⊙ s₂ ⊙ s₃} = (χ₃⁻¹ ▷ L_W) ≪≫ lunitNatWord₃ s₁ s₂ s₃` with `χ₃ = tensorLeftComp₃ I s₁ s₂ s₃`, by the landed two-letter
expansion `lunitNat_comp_hom` (`UnitNatComp`; the composition constraint of `I ⊗ −` carries `λ_ (𝟙 I) = ρ_ (𝟙 I)`) twice.
Proof as for `runitNat_comp₃`. -/
theorem lunitNat_comp₃ {X Y Z W : B} (s₁ : X ⟶ Y) (s₂ : Y ⟶ Z) (s₃ : Z ⟶ W) :
    lunitNat (s₁ ≫ s₂ ≫ s₃) =
      whiskerRightIso (tensorLeftComp₃ (unitObj B) s₁ s₂ s₃).symm (lunit W) ≪≫ lunitNatWord₃ s₁ s₂ s₃ := by
  ext
  rw [lunitNat_comp_hom, lunitNat_comp_hom]
  simp only [lunitNatWord₃, tensorLeftComp₃, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  bicategory

/-- **The image of a 2-cell under `− ⊗ I` is its `R`-conjugate, at the library's three-letter cell:** for
`e : s₁ ⊙ s₂ ⊙ s₃ ≅ t₁ ⊙ t₂ ⊙ t₃`, the cell `tensorRightIso₃₃ e I` ("`e ⊗ U_I`" conjugated by the tensorators
`tensorRightComp₃`), whiskered by `R_W`, is `(χ₃ ▷ R_W) ; R_{s} ; (R_X ◁ e) ; R_{t}⁻¹ ; (χ₃⁻¹ ▷ R_W)` with `R_s`, `R_t` the
pseudonaturality 2-cells of `R` at the two words. The generic lemma of the node for the faces (iii), (iv); its content is
Mathlib's `StrongTrans.naturality_naturality` of `R` at `e.hom` (= `runitNat_natural e.hom`, landed), the rest is the
definition of `tensorRightIso₃₃`. -/
theorem tensorRightIso₃₃_hom_whiskerRight_runit {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorRightIso₃₃ e (unitObj B)).hom ▷ runit W =
      (tensorRightComp₃ s₁ s₂ s₃ (unitObj B)).hom ▷ runit W ≫ (runitNat (s₁ ≫ s₂ ≫ s₃)).hom ≫
        runit X ◁ e.hom ≫ (runitNat (t₁ ≫ t₂ ≫ t₃)).inv ≫
        (tensorRightComp₃ t₁ t₂ t₃ (unitObj B)).inv ▷ runit W := by
  have h := (runitEquiv B).hom.naturality_naturality (a := X) (b := W) (f := s₁ ≫ s₂ ≫ s₃)
    (g := t₁ ≫ t₂ ≫ t₃) e.hom
  change (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit W ≫ (runitNat (t₁ ≫ t₂ ≫ t₃)).hom =
    (runitNat (s₁ ≫ s₂ ≫ s₃)).hom ≫ runit X ◁ e.hom at h
  have h' : (tensorFun B).map₂ (e.hom ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit W =
      ((runitNat (s₁ ≫ s₂ ≫ s₃)).hom ≫ runit X ◁ e.hom) ≫ (runitNat (t₁ ≫ t₂ ≫ t₃)).inv :=
    (Iso.eq_comp_inv _).mpr h
  simp only [tensorRightIso₃₃, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, comp_whiskerRight]
  rw [h']
  simp only [Category.assoc]

/-- The inverse form of `tensorRightIso₃₃_hom_whiskerRight_runit`: `(tensorRightIso₃₃ e I).inv`, whiskered by `R_W`, is
`(χ₃ ▷ R_W) ; R_{t} ; (R_X ◁ e⁻¹) ; R_{s}⁻¹ ; (χ₃⁻¹ ▷ R_W)` (`naturality_naturality` of `R` at `e.inv`). The generic lemma for
the faces with `R⁻¹_{I,I,I}`. -/
theorem tensorRightIso₃₃_inv_whiskerRight_runit {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorRightIso₃₃ e (unitObj B)).inv ▷ runit W =
      (tensorRightComp₃ t₁ t₂ t₃ (unitObj B)).hom ▷ runit W ≫ (runitNat (t₁ ≫ t₂ ≫ t₃)).hom ≫
        runit X ◁ e.inv ≫ (runitNat (s₁ ≫ s₂ ≫ s₃)).inv ≫
        (tensorRightComp₃ s₁ s₂ s₃ (unitObj B)).inv ▷ runit W := by
  have h := (runitEquiv B).hom.naturality_naturality (a := X) (b := W) (f := t₁ ≫ t₂ ≫ t₃)
    (g := s₁ ≫ s₂ ≫ s₃) e.inv
  change (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit W ≫ (runitNat (s₁ ≫ s₂ ≫ s₃)).hom =
    (runitNat (t₁ ≫ t₂ ≫ t₃)).hom ≫ runit X ◁ e.inv at h
  have h' : (tensorFun B).map₂ (e.inv ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit W =
      ((runitNat (t₁ ≫ t₂ ≫ t₃)).hom ≫ runit X ◁ e.inv) ≫ (runitNat (s₁ ≫ s₂ ≫ s₃)).inv :=
    (Iso.eq_comp_inv _).mpr h
  simp only [tensorRightIso₃₃, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, comp_whiskerRight, Category.assoc]
  rw [h']
  simp only [Category.assoc]

/-- **The image of a 2-cell under `I ⊗ −` is its `L`-conjugate, at the library's three-letter cell:** the mirror of
`tensorRightIso₃₃_hom_whiskerRight_runit` for `tensorLeftIso₃₃ I e` and the pseudonatural `L` (`naturality_naturality` of
`L` at `e.hom`, = `lunitNat_natural e.hom`, landed). The generic lemma of the node for the faces (v), (vi). -/
theorem tensorLeftIso₃₃_hom_whiskerRight_lunit {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorLeftIso₃₃ (unitObj B) e).hom ▷ lunit W =
      (tensorLeftComp₃ (unitObj B) s₁ s₂ s₃).hom ▷ lunit W ≫ (lunitNat (s₁ ≫ s₂ ≫ s₃)).hom ≫
        lunit X ◁ e.hom ≫ (lunitNat (t₁ ≫ t₂ ≫ t₃)).inv ≫
        (tensorLeftComp₃ (unitObj B) t₁ t₂ t₃).inv ▷ lunit W := by
  have h := (lunitEquiv B).hom.naturality_naturality (a := X) (b := W) (f := s₁ ≫ s₂ ≫ s₃)
    (g := t₁ ≫ t₂ ≫ t₃) e.hom
  change (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ e.hom) ▷ lunit W ≫ (lunitNat (t₁ ≫ t₂ ≫ t₃)).hom =
    (lunitNat (s₁ ≫ s₂ ≫ s₃)).hom ≫ lunit X ◁ e.hom at h
  have h' : (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ e.hom) ▷ lunit W =
      ((lunitNat (s₁ ≫ s₂ ≫ s₃)).hom ≫ lunit X ◁ e.hom) ≫ (lunitNat (t₁ ≫ t₂ ≫ t₃)).inv :=
    (Iso.eq_comp_inv _).mpr h
  simp only [tensorLeftIso₃₃, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, comp_whiskerRight]
  rw [h']
  simp only [Category.assoc]

/-- The inverse form of `tensorLeftIso₃₃_hom_whiskerRight_lunit` (`naturality_naturality` of `L` at `e.inv`). -/
theorem tensorLeftIso₃₃_inv_whiskerRight_lunit {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorLeftIso₃₃ (unitObj B) e).inv ▷ lunit W =
      (tensorLeftComp₃ (unitObj B) t₁ t₂ t₃).hom ▷ lunit W ≫ (lunitNat (t₁ ≫ t₂ ≫ t₃)).hom ≫
        lunit X ◁ e.inv ≫ (lunitNat (s₁ ≫ s₂ ≫ s₃)).inv ≫
        (tensorLeftComp₃ (unitObj B) s₁ s₂ s₃).inv ▷ lunit W := by
  have h := (lunitEquiv B).hom.naturality_naturality (a := X) (b := W) (f := t₁ ≫ t₂ ≫ t₃)
    (g := s₁ ≫ s₂ ≫ s₃) e.inv
  change (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ e.inv) ▷ lunit W ≫ (lunitNat (s₁ ≫ s₂ ≫ s₃)).hom =
    (lunitNat (t₁ ≫ t₂ ≫ t₃)).hom ≫ lunit X ◁ e.inv at h
  have h' : (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ e.inv) ▷ lunit W =
      ((lunitNat (t₁ ≫ t₂ ≫ t₃)).hom ≫ lunit X ◁ e.inv) ≫ (lunitNat (s₁ ≫ s₂ ≫ s₃)).inv :=
    (Iso.eq_comp_inv _).mpr h
  simp only [tensorLeftIso₃₃, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, comp_whiskerRight, Category.assoc]
  rw [h']
  simp only [Category.assoc]

/-- `tensorRightIso₃₃_hom_whiskerRight_runit` with the two words expanded into their letters (`runitNat_comp₃`):
`(tensorRightIso₃₃ e I).hom ▷ R_W = runitNatWord₃ s ; (R_X ◁ e) ; (runitNatWord₃ t)⁻¹`, the tensorators cancelled. -/
theorem tensorRightIso₃₃_hom_whiskerRight_runit_word {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorRightIso₃₃ e (unitObj B)).hom ▷ runit W =
      (runitNatWord₃ s₁ s₂ s₃).hom ≫ runit X ◁ e.hom ≫ (runitNatWord₃ t₁ t₂ t₃).inv := by
  rw [tensorRightIso₃₃_hom_whiskerRight_runit, runitNat_comp₃, runitNat_comp₃]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `tensorRightIso₃₃_inv_whiskerRight_runit` with the words expanded into their letters. -/
theorem tensorRightIso₃₃_inv_whiskerRight_runit_word {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorRightIso₃₃ e (unitObj B)).inv ▷ runit W =
      (runitNatWord₃ t₁ t₂ t₃).hom ≫ runit X ◁ e.inv ≫ (runitNatWord₃ s₁ s₂ s₃).inv := by
  rw [tensorRightIso₃₃_inv_whiskerRight_runit, runitNat_comp₃, runitNat_comp₃]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `tensorLeftIso₃₃_hom_whiskerRight_lunit` with the words expanded into their letters (`lunitNat_comp₃`). -/
theorem tensorLeftIso₃₃_hom_whiskerRight_lunit_word {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorLeftIso₃₃ (unitObj B) e).hom ▷ lunit W =
      (lunitNatWord₃ s₁ s₂ s₃).hom ≫ lunit X ◁ e.hom ≫ (lunitNatWord₃ t₁ t₂ t₃).inv := by
  rw [tensorLeftIso₃₃_hom_whiskerRight_lunit, lunitNat_comp₃, lunitNat_comp₃]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

/-- `tensorLeftIso₃₃_inv_whiskerRight_lunit` with the words expanded into their letters. -/
theorem tensorLeftIso₃₃_inv_whiskerRight_lunit_word {X Y Z W Y' Z' : B} {s₁ : X ⟶ Y} {s₂ : Y ⟶ Z} {s₃ : Z ⟶ W}
    {t₁ : X ⟶ Y'} {t₂ : Y' ⟶ Z'} {t₃ : Z' ⟶ W} (e : s₁ ≫ s₂ ≫ s₃ ≅ t₁ ≫ t₂ ≫ t₃) :
    (tensorLeftIso₃₃ (unitObj B) e).inv ▷ lunit W =
      (lunitNatWord₃ t₁ t₂ t₃).hom ≫ lunit X ◁ e.inv ≫ (lunitNatWord₃ s₁ s₂ s₃).inv := by
  rw [tensorLeftIso₃₃_inv_whiskerRight_lunit, lunitNat_comp₃, lunitNat_comp₃]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Category.comp_id]

end UnitorSources

section Faces

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-! ### (i) `R_{I⊗I,I,I}` from `R_{I,I,I}` (face L1 of axiom (5) at `I⁴`) -/

/-- **(i), before the cancellation.** The modification axiom of `R` (`hexagonR_naturality`, Stay lines 1142-1160) at the
triple of 1-cells `(L_I, U_I, U_I) : (I⊗I, I, I) → (I, I, I)`, solved for the face `R_{I⊗I,I,I}`:
`R_{I⊗I,I,I} ▷ (U_I ⊗ (U_I ⊗ L_I)) = hexRSrcNat(L_I,U_I,U_I)⁻¹ ; (((L_I ⊗ U_I) ⊗ U_I) ◁ R_{I,I,I}) ; hexRTgtNat(L_I,U_I,U_I)`, where
`hexRSrcNat = compNat (assocNat L_I U U) (compNat (braidNat L_I (U ⊗ U)) (assocNat U U L_I))` and
`hexRTgtNat = compNat (whiskerNatRight (braidNat L_I U) U) (compNat (assocNat U L_I U) (whiskerNatLeft U (braidNat L_I U)))`
are the naturality cells of the two hexagon transformations (`Cattrace.Bicategory.Monoidal.Weak.Braided`): cells of `a` and
`b` at the unit 1-cells `L_I`, `U_I`. Proof: the axiom reads
`(((L_I ⊗ U) ⊗ U) ◁ R_{I,I,I}) ; hexRTgtNat = hexRSrcNat ; (R_{I⊗I,I,I} ▷ (U ⊗ (U ⊗ L_I)))`; compose with `hexRSrcNat⁻¹`. -/
theorem hexR_lunit_slot_I_whiskerRight :
    (hexR (unitObj B ⊗ unitObj B) (unitObj B) (unitObj B)).hom ▷
        (𝟙 (unitObj B) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) =
      (hexRSrcNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ≫
        ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁
          (hexR (unitObj B) (unitObj B) (unitObj B)).hom ≫
        (hexRTgtNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 (unitObj B))).hom := by
  rw [Iso.eq_inv_comp]
  exact (BraidedMonoidalBicategoryHexStructWeak.hexagonR_naturality (lunit (unitObj B)) (𝟙 (unitObj B))
    (𝟙 (unitObj B))).symm

/-- **(i) `R_{I⊗I,I,I}` is the conjugate of `R_{I,I,I}` by the modification-axiom cells of `R` at `(L_I, U_I, U_I)`:**
`R_{I⊗I,I,I} = [hexRSrcNat(L_I,U,U)⁻¹ ; (((L_I ⊗ U) ⊗ U) ◁ R_{I,I,I}) ; hexRTgtNat(L_I,U,U)] / (U ⊗ (U ⊗ L_I))`, the right
cancellation along the adjoint equivalence `U_I ⊗ (U_I ⊗ L_I)` (unit `whiskerLeftEquivUnit` twice of the unit `η^L_I` of
`L_I`). From `hexR_lunit_slot_I_whiskerRight` by the section identity `rightCancel η (θ ▷ e) = θ`
(`Bicategory.rightCancel_whiskerRight`). -/
theorem hexR_lunit_slot_I :
    (hexR (unitObj B ⊗ unitObj B) (unitObj B) (unitObj B)).hom =
      Bicategory.rightCancel
        (show 𝟙 (unitObj B ⊗ (unitObj B ⊗ (unitObj B ⊗ unitObj B))) ≅
            (𝟙 (unitObj B) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ≫
              (𝟙 (unitObj B) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) from
          whiskerLeftEquivUnit (unitObj B) (whiskerLeftEquivUnit (unitObj B)
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B))))
        ((hexRSrcNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 (unitObj B))).inv ≫
          ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ◁
            (hexR (unitObj B) (unitObj B) (unitObj B)).hom ≫
          (hexRTgtNat (lunit (unitObj B)) (𝟙 (unitObj B)) (𝟙 (unitObj B))).hom) :=
  (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (congrArg (Bicategory.rightCancel _) hexR_lunit_slot_I_whiskerRight)

/-! ### (ii) `S_{I,I,I⊗I}` from `S_{I,I,I}` (face L4 of axiom (5) at `I⁴`) -/

/-- **(ii), before the cancellation.** The modification axiom of `S` (`hexagonS_naturality`, Stay lines 1162-1180) at
`(U_I, U_I, L_I) : (I, I, I⊗I) → (I, I, I)`, solved for the face `S_{I,I,I⊗I}`:
`S_{I,I,I⊗I} ▷ ((L_I ⊗ U_I) ⊗ U_I) = hexSSrcNat(U,U,L_I)⁻¹ ; ((U_I ⊗ (U_I ⊗ L_I)) ◁ S_{I,I,I}) ; hexSTgtNat(U,U,L_I)`, with
`hexSSrcNat = compNat (assocInvNat U U L_I) (compNat (braidNat (U ⊗ U) L_I) (assocInvNat L_I U U))` and
`hexSTgtNat = compNat (whiskerNatLeft U (braidNat U L_I)) (compNat (assocInvNat U L_I U) (whiskerNatRight (braidNat U L_I) U))`.
Proof: the axiom reads `((U ⊗ (U ⊗ L_I)) ◁ S_{I,I,I}) ; hexSTgtNat = hexSSrcNat ; (S_{I,I,I⊗I} ▷ ((L_I ⊗ U) ⊗ U))`. -/
theorem hexS_lunit_slot_I_whiskerRight :
    (hexS (unitObj B) (unitObj B) (unitObj B ⊗ unitObj B)).hom ▷
        ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) =
      (hexSSrcNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) (lunit (unitObj B))).inv ≫
        (𝟙 (unitObj B) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ◁
          (hexS (unitObj B) (unitObj B) (unitObj B)).hom ≫
        (hexSTgtNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) (lunit (unitObj B))).hom := by
  rw [Iso.eq_inv_comp]
  exact (BraidedMonoidalBicategoryHexStructWeak.hexagonS_naturality (𝟙 (unitObj B)) (𝟙 (unitObj B))
    (lunit (unitObj B))).symm

/-- **(ii) `S_{I,I,I⊗I}` is the conjugate of `S_{I,I,I}` by the modification-axiom cells of `S` at `(U_I, U_I, L_I)`:**
`S_{I,I,I⊗I} = [hexSSrcNat(U,U,L_I)⁻¹ ; ((U ⊗ (U ⊗ L_I)) ◁ S_{I,I,I}) ; hexSTgtNat(U,U,L_I)] / ((L_I ⊗ U) ⊗ U)`, the right
cancellation along the adjoint equivalence `(L_I ⊗ U_I) ⊗ U_I` (unit `whiskerRightEquivUnit` twice of `η^L_I`). From
`hexS_lunit_slot_I_whiskerRight` by `Bicategory.rightCancel_whiskerRight`. -/
theorem hexS_lunit_slot_I :
    (hexS (unitObj B) (unitObj B) (unitObj B ⊗ unitObj B)).hom =
      Bicategory.rightCancel
        (show 𝟙 (((unitObj B ⊗ unitObj B) ⊗ unitObj B) ⊗ unitObj B) ≅
            ((lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫
              ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) from
          whiskerRightEquivUnit (whiskerRightEquivUnit
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)) (unitObj B)) (unitObj B))
        ((hexSSrcNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) (lunit (unitObj B))).inv ≫
          (𝟙 (unitObj B) ⊗ₘ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ◁
            (hexS (unitObj B) (unitObj B) (unitObj B)).hom ≫
          (hexSTgtNat (𝟙 (unitObj B)) (𝟙 (unitObj B)) (lunit (unitObj B))).hom) :=
  (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (congrArg (Bicategory.rightCancel _) hexS_lunit_slot_I_whiskerRight)

/-! ### (iii) `S_{I,I,I} ⊗ U_I` (face R2) -/

/-- **(iii), before the cancellation:** `(S_{I,I,I} ⊗ U_I) ▷ R_{(I⊗I)⊗I}` (the face `tensorRightIso₃₃ (hexS I I I) I` of
axiom (5)) equals `R_{src} ; (R_{I⊗(I⊗I)} ◁ S_{I,I,I}) ; R_{tgt}⁻¹` with `R_{src}`, `R_{tgt}` the pseudonaturality 2-cells of `R`
at the boundary words `a^• ⊙ b_{I⊗I,I} ⊙ a^•` and `(U ⊗ b) ⊙ a^• ⊙ (b ⊗ U)` of the hexagon, each expanded by
`naturality_comp` into the cells at its letters (`R_{a^•}`, `R_b`, `R_{a^•}`; `R_{U⊗b}`, `R_{a^•}`, `R_{b⊗U}`:
`runitNatWord₃`), the tensorators absorbed. The instance of `tensorRightIso₃₃_hom_whiskerRight_runit_word` at
`S_{I,I,I}`. -/
theorem hexS_tensorRight_I_whiskerRight_runit :
    (tensorRightIso₃₃ (hexS (unitObj B) (unitObj B) (unitObj B)) (unitObj B)).hom ▷
        runit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) =
      (runitNatWord₃ (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B ⊗ unitObj B) (unitObj B))
          (assocInv (unitObj B) (unitObj B) (unitObj B))).hom ≫
        runit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ◁ (hexS (unitObj B) (unitObj B) (unitObj B)).hom ≫
        (runitNatWord₃ (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
          (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))).inv :=
  tensorRightIso₃₃_hom_whiskerRight_runit_word (hexS (unitObj B) (unitObj B) (unitObj B))

/-- **(iii) `S_{I,I,I} ⊗ U_I` is the `R`-conjugate of `S_{I,I,I}`:** the face `tensorRightIso₃₃ (hexS I I I) I` of axiom (5)
is the right cancellation along the adjoint equivalence `R_{(I⊗I)⊗I}` (unit `η^R`) of
`R_{src} ; (R_{I⊗(I⊗I)} ◁ S_{I,I,I}) ; R_{tgt}⁻¹`, the words expanded into their letters. From
`hexS_tensorRight_I_whiskerRight_runit` by `Bicategory.rightCancel_whiskerRight`. -/
theorem hexS_tensorRight_I :
    (tensorRightIso₃₃ (hexS (unitObj B) (unitObj B) (unitObj B)) (unitObj B)).hom =
      Bicategory.rightCancel
        (show 𝟙 (((unitObj B ⊗ unitObj B) ⊗ unitObj B) ⊗ unitObj B) ≅
            runit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≫ runitInv ((unitObj B ⊗ unitObj B) ⊗ unitObj B) from
          Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) ((unitObj B ⊗ unitObj B) ⊗ unitObj B))
        ((runitNatWord₃ (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B ⊗ unitObj B) (unitObj B))
            (assocInv (unitObj B) (unitObj B) (unitObj B))).hom ≫
          runit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ◁ (hexS (unitObj B) (unitObj B) (unitObj B)).hom ≫
          (runitNatWord₃ (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
            (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))).inv) :=
  (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (congrArg (Bicategory.rightCancel _) hexS_tensorRight_I_whiskerRight_runit)

/-! ### (iv) `R⁻¹_{I,I,I} ⊗ U_I` (face R14) -/

/-- **(iv), before the cancellation:** `(R⁻¹_{I,I,I} ⊗ U_I) ▷ R_{I⊗(I⊗I)}` (the face `(tensorRightIso₃₃ (hexR I I I) I).inv` of
axiom (5)) equals `R_{tgt} ; (R_{(I⊗I)⊗I} ◁ R⁻¹_{I,I,I}) ; R_{src}⁻¹`, the pseudonaturality cells of `R` at the hexagon's boundary
words `(b ⊗ U) ⊙ a ⊙ (U ⊗ b)` and `a ⊙ b_{I,I⊗I} ⊙ a` expanded into the letters (`R_{b⊗U}`, `R_a`, `R_{U⊗b}`; `R_a`, `R_b`,
`R_a`). The instance of `tensorRightIso₃₃_inv_whiskerRight_runit_word` at `R_{I,I,I}`. -/
theorem hexR_inv_tensorRight_I_whiskerRight_runit :
    (tensorRightIso₃₃ (hexR (unitObj B) (unitObj B) (unitObj B)) (unitObj B)).inv ▷
        runit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) =
      (runitNatWord₃ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
          (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))).hom ≫
        runit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ◁ (hexR (unitObj B) (unitObj B) (unitObj B)).inv ≫
        (runitNatWord₃ (assoc (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B ⊗ unitObj B))
          (assoc (unitObj B) (unitObj B) (unitObj B))).inv :=
  tensorRightIso₃₃_inv_whiskerRight_runit_word (hexR (unitObj B) (unitObj B) (unitObj B))

/-- **(iv) `R⁻¹_{I,I,I} ⊗ U_I` is the `R`-conjugate of `R⁻¹_{I,I,I}`:** the face `(tensorRightIso₃₃ (hexR I I I) I).inv` of
axiom (5) is the right cancellation along `R_{I⊗(I⊗I)}` of `R_{tgt} ; (R ◁ R⁻¹_{I,I,I}) ; R_{src}⁻¹`, the words expanded into
their letters. From `hexR_inv_tensorRight_I_whiskerRight_runit` by `Bicategory.rightCancel_whiskerRight`. -/
theorem hexR_inv_tensorRight_I :
    (tensorRightIso₃₃ (hexR (unitObj B) (unitObj B) (unitObj B)) (unitObj B)).inv =
      Bicategory.rightCancel
        (show 𝟙 ((unitObj B ⊗ (unitObj B ⊗ unitObj B)) ⊗ unitObj B) ≅
            runit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≫ runitInv (unitObj B ⊗ (unitObj B ⊗ unitObj B)) from
          Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B ⊗ (unitObj B ⊗ unitObj B)))
        ((runitNatWord₃ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
            (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))).hom ≫
          runit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ◁ (hexR (unitObj B) (unitObj B) (unitObj B)).inv ≫
          (runitNatWord₃ (assoc (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B ⊗ unitObj B))
            (assoc (unitObj B) (unitObj B) (unitObj B))).inv) :=
  (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (congrArg (Bicategory.rightCancel _) hexR_inv_tensorRight_I_whiskerRight_runit)

/-! ### (v) `U_I ⊗ S_{I,I,I}` (face R3) -/

/-- **(v), before the cancellation:** `(U_I ⊗ S_{I,I,I}) ▷ L_{(I⊗I)⊗I}` (the face `tensorLeftIso₃₃ I (hexS I I I)` of axiom
(5)) equals `L_{src} ; (L_{I⊗(I⊗I)} ◁ S_{I,I,I}) ; L_{tgt}⁻¹`, the pseudonaturality cells of `L` at the hexagon's boundary words
expanded into the letters (`L_{a^•}`, `L_b`, `L_{a^•}`; `L_{U⊗b}`, `L_{a^•}`, `L_{b⊗U}`: `lunitNatWord₃`). The instance of
`tensorLeftIso₃₃_hom_whiskerRight_lunit_word` at `S_{I,I,I}`. -/
theorem hexS_tensorLeft_I_whiskerRight_lunit :
    (tensorLeftIso₃₃ (unitObj B) (hexS (unitObj B) (unitObj B) (unitObj B))).hom ▷
        lunit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) =
      (lunitNatWord₃ (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B ⊗ unitObj B) (unitObj B))
          (assocInv (unitObj B) (unitObj B) (unitObj B))).hom ≫
        lunit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ◁ (hexS (unitObj B) (unitObj B) (unitObj B)).hom ≫
        (lunitNatWord₃ (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
          (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))).inv :=
  tensorLeftIso₃₃_hom_whiskerRight_lunit_word (hexS (unitObj B) (unitObj B) (unitObj B))

/-- **(v) `U_I ⊗ S_{I,I,I}` is the `L`-conjugate of `S_{I,I,I}`:** the face `tensorLeftIso₃₃ I (hexS I I I)` of axiom (5) is the
right cancellation along the adjoint equivalence `L_{(I⊗I)⊗I}` (unit `η^L`) of `L_{src} ; (L ◁ S_{I,I,I}) ; L_{tgt}⁻¹`, the words
expanded into their letters. From `hexS_tensorLeft_I_whiskerRight_lunit` by `Bicategory.rightCancel_whiskerRight`. -/
theorem hexS_tensorLeft_I :
    (tensorLeftIso₃₃ (unitObj B) (hexS (unitObj B) (unitObj B) (unitObj B))).hom =
      Bicategory.rightCancel
        (show 𝟙 (unitObj B ⊗ ((unitObj B ⊗ unitObj B) ⊗ unitObj B)) ≅
            lunit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≫ lunitInv ((unitObj B ⊗ unitObj B) ⊗ unitObj B) from
          Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) ((unitObj B ⊗ unitObj B) ⊗ unitObj B))
        ((lunitNatWord₃ (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B ⊗ unitObj B) (unitObj B))
            (assocInv (unitObj B) (unitObj B) (unitObj B))).hom ≫
          lunit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ◁ (hexS (unitObj B) (unitObj B) (unitObj B)).hom ≫
          (lunitNatWord₃ (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
            (assocInv (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))).inv) :=
  (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (congrArg (Bicategory.rightCancel _) hexS_tensorLeft_I_whiskerRight_lunit)

/-! ### (vi) `U_I ⊗ R⁻¹_{I,I,I}` (face R13) -/

/-- **(vi), before the cancellation:** `(U_I ⊗ R⁻¹_{I,I,I}) ▷ L_{I⊗(I⊗I)}` (the face `(tensorLeftIso₃₃ I (hexR I I I)).inv` of
axiom (5)) equals `L_{tgt} ; (L_{(I⊗I)⊗I} ◁ R⁻¹_{I,I,I}) ; L_{src}⁻¹`, the pseudonaturality cells of `L` at the hexagon's boundary
words expanded into the letters (`L_{b⊗U}`, `L_a`, `L_{U⊗b}`; `L_a`, `L_b`, `L_a`). The instance of
`tensorLeftIso₃₃_inv_whiskerRight_lunit_word` at `R_{I,I,I}`. -/
theorem hexR_inv_tensorLeft_I_whiskerRight_lunit :
    (tensorLeftIso₃₃ (unitObj B) (hexR (unitObj B) (unitObj B) (unitObj B))).inv ▷
        lunit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) =
      (lunitNatWord₃ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
          (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))).hom ≫
        lunit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ◁ (hexR (unitObj B) (unitObj B) (unitObj B)).inv ≫
        (lunitNatWord₃ (assoc (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B ⊗ unitObj B))
          (assoc (unitObj B) (unitObj B) (unitObj B))).inv :=
  tensorLeftIso₃₃_inv_whiskerRight_lunit_word (hexR (unitObj B) (unitObj B) (unitObj B))

/-- **(vi) `U_I ⊗ R⁻¹_{I,I,I}` is the `L`-conjugate of `R⁻¹_{I,I,I}`:** the face `(tensorLeftIso₃₃ I (hexR I I I)).inv` of axiom
(5) is the right cancellation along `L_{I⊗(I⊗I)}` of `L_{tgt} ; (L ◁ R⁻¹_{I,I,I}) ; L_{src}⁻¹`, the words expanded into their
letters. From `hexR_inv_tensorLeft_I_whiskerRight_lunit` by `Bicategory.rightCancel_whiskerRight`. -/
theorem hexR_inv_tensorLeft_I :
    (tensorLeftIso₃₃ (unitObj B) (hexR (unitObj B) (unitObj B) (unitObj B))).inv =
      Bicategory.rightCancel
        (show 𝟙 (unitObj B ⊗ (unitObj B ⊗ (unitObj B ⊗ unitObj B))) ≅
            lunit (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≫ lunitInv (unitObj B ⊗ (unitObj B ⊗ unitObj B)) from
          Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ (unitObj B ⊗ unitObj B)))
        ((lunitNatWord₃ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (assoc (unitObj B) (unitObj B) (unitObj B))
            (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))).hom ≫
          lunit ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ◁ (hexR (unitObj B) (unitObj B) (unitObj B)).inv ≫
          (lunitNatWord₃ (assoc (unitObj B) (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B ⊗ unitObj B))
            (assoc (unitObj B) (unitObj B) (unitObj B))).inv) :=
  (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (congrArg (Bicategory.rightCancel _) hexR_inv_tensorLeft_I_whiskerRight_lunit)

end Faces

end Cattrace.BraidedMonoidalBicategory
