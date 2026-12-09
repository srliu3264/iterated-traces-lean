import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.HexagonFacesAtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidInterchangerAtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassConjInvariant

/-!
# Stay's axiom (5) at `(I, I, I, I)`, face by face — region B3 of `lem_braiding_unit_2cells_agree_weak`

DAG node `lem_braiding_unit_agree_weak_shuffle22_at_unit` (G3; region B3 of the direct route of
`lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §3, §10, §11 for `lem_braiding_unit_2cells_agree_weak`). Let `B` be a braided
monoidal bicategory in the fully weak sense of Stay (`Cattrace.BraidedMonoidalBicategoryWeak`), `I` its unit.

Stay's axiom (5), the `(2,2)` shuffle `shuffle_2_2 X Y Z W` (`Cattrace.Bicategory.Monoidal.Weak.Braided`; Stay `ccb.tex` lines
1508-1792), at `(X, Y, Z, W) = (I, I, I, I)` is an equation between two pasting composites of 2-cells from the word
`P'' = (a^•⊗U) ⊙ (b_{I⊗I,I}⊗U) ⊙ a_{I,I⊗I,I} ⊙ (U⊗b_{I⊗I,I}) ⊙ (U⊗a^•)` to the word
`Q'' = a_{I,I⊗I,I} ⊙ (U⊗a) ⊙ (U⊗b_{I,I⊗I}) ⊙ a^•_{I,I⊗I,I} ⊙ (b_{I,I⊗I}⊗U) ⊙ (a⊗U) ⊙ a_{I,I⊗I,I}`, four faces on the left and
fifteen on the right (PLAN.md §10.1). This module writes the axiom at `I⁴` **letter by letter** (B3a's bookkeeping, the
types fixed by BU's read-only probes `probes/BraidUnitProbe2.lean`, `BraidUnitProbe3.lean`), in the namespace
`Cattrace.BraidedMonoidalBicategory.Shuffle22`:

* the twelve **letters** `La Lā La₁ La₂ La₃ Lā₁ Lā₂ Lā₃ Lb Lb₂ Lb₂' Lb₂₂` (the associators `a_{I,I,I}`, `a^•`, the doubled
  `a₁ = a_{I⊗I,I,I}`, `a₂ = a_{I,I⊗I,I}`, `a₃ = a_{I,I,I⊗I}` and their inverses, the braidings `b = b_{I,I}`, `b₂ = b_{I⊗I,I}`,
  `b₂' = b_{I,I⊗I}`, `b₂₂ = b_{I⊗I,I⊗I}`), and the **words** `wP`, `wQ`, `wL1 wL2 wL3`, `wR1 … wR14` the faces run through;
* the **19 faces** `fL1 … fL4`, `fR1 … fR15`, each an isomorphism between consecutive words whose body is the axiom's own
  2-cell (named in its docstring) with the `⊗≫` glue of the axiom absorbed (`Iso.refl _ ≪⊗≫ cell ≪⊗≫ Iso.refl _`);
* `shuffle22_I_faces`: the axiom itself, `fL1 ≪≫ fL2 ≪≫ fL3 ≪≫ fL4 = fR1 ≪≫ … ≪≫ fR15`;
* **B3a**: the braiding letters trivialized along any invertible `β : b_{I,I} ≅ U_{I⊗I}` — `trivUb trivbU trivU₂b trivbU₂ trivUbU
  trivUUb β` (`β` under the pseudofunctor `⊗` followed by its unit constraint `ι`: `(tensorFun B).map₂Iso (Iso.prod … β …) ≪≫
  (tensorFun B).mapId _`), the trivialized words `wW₁ = (a^•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a^•)`, `wW₂ = a₂ ⊙ (U⊗a) ⊙ a^•₃ ⊙ a^•₁ ⊙ (a⊗U) ⊙ a₂`, the
  four trivializations `tL₁ bb : wL1 ≅ wW₁`, `tL₂ bb : wL3 ≅ wW₂` (the letter `b₂₂` of the left faces, trivialized by ANY
  `bb : b_{I⊗I,I⊗I} ≅ U` — the brick `lem_braiding_unit_agree_weak_braid_unit_word_trivialization` (c) supplies
  `braidTensorUnitBothTriv β`; it is a hypothesis here, never restated) and `tR₁ β : wR6 ≅ wW₁`, `tR₂ β : wR8 ≅ wW₂` (the four
  braiding letters of the right faces); and the common pentagonator block
  `piBlock = (π₁ ▷ (a₃ ⊙ (U⊗a^•))) ; ((a₂ ⊙ (U⊗a) ⊙ a^•₃) ◁ π₂) : wW₁ ≅ wW₂`;
* the two **Π-claims** `fL2_fL3_eq_piBlock`, `fR7_fR8_eq_piBlock`: after the trivializations the two `π₁` (faces L2, R7) and
  the two `π₂` (L3, R8) are the same block `Π` on both sides (whisker exchange: the trivializations act on letters disjoint
  from the pentagonators'). The exchanges are the three generic lemmas of the namespace `Cattrace.Bicategory` at the top of
  this module, valid in any bicategory: `whiskerLeft_whisker_exchange` (Mathlib's `whisker_exchange` under a common left
  whiskering), `slot4_exchange` (four disjoint slots) and `headTail_exchange` (a head cell and a tail cell commute with
  everything in between); each side is brought to the nested slot form by `bicategory` and rewritten by them;
* `XL bb = L1 ; tL₁`, `XR β = R1 ; … ; R6 ; tR₁`, `YL bb = tL₂⁻¹ ; L4`, `YR β = tR₂⁻¹ ; R9 ; … ; R15`, the composite
  `Dleft β bb = XR⁻¹ ; XL : wW₁ ≅ wW₁`, `Dright β bb = YR ; YL⁻¹ : wW₂ ≅ wW₂`, and **(H) in class form** `H_class`:
  `cl(Dleft) = cl(Dright)` in `Aut(𝟙 ((I⊗(I⊗I))⊗I))` — the output of B3b, `eq_iff_autClass_eq` of the (EH) brick
  `lem_braiding_unit_agree_weak_aut_class_conj_invariant` (`Cattrace.Bicategory.autClass`) applied to `shuffle22_I_faces`
  once the two Π-claims hold (PLAN.md §10.5, §11.2).

B3c (the node's `hexR_III_eq_hexS_dressed`: `R_{I,I,I}` through `S_{I,I,I}` and a dressing) follows from `H_class` by the face
identifications of `lem_braiding_unit_agree_weak_hexagon_faces_at_unit` (L1, L4, R2, R3, R13, R14), the interchanger reading
`braidInterchange_I_eq_unit_constraints` (R6) and the (U2) treatment of `π₃`, `π₄` (PLAN.md §10.8-10.9), additively in the
abelian group `Aut(𝟙 ((I⊗(I⊗I))⊗I))` (§11.4); it is not in this module yet.

## Conventions

As in `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`: composition diagrammatic, `I = unitObj B`, `U = 𝟙`, `a = assoc`,
`a^• = assocInv`, `b = braid`, `π₁ … π₄ = pentVar₁ … pentVar₄` (`Cattrace.Bicategory.Monoidal.Weak.Basic`), `R = hexR`,
`S = hexS`, `⊗ = tensorFun B`; `≪⊗≫` the coherent composition of isomorphisms (the structural 2-cells of `B` inserted).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.Bicategory

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C]

/-- **Whisker exchange under a common left whiskering:** 2-cells `u : f ⇒ f'` and `v : g ⇒ g'` on consecutive letters of a
word, both whiskered on the left by `A`, commute (`whisker_exchange` inside `A ◁ −`). -/
@[reassoc]
theorem whiskerLeft_whisker_exchange {X Y Z W : C} (A : X ⟶ Y) {f f' : Y ⟶ Z} {g g' : Z ⟶ W} (u : f ⟶ f') (v : g ⟶ g') :
    A ◁ (f ◁ v) ≫ A ◁ (u ▷ g') = A ◁ (u ▷ g) ≫ A ◁ (f' ◁ v) := by
  rw [← whiskerLeft_comp, whisker_exchange, whiskerLeft_comp]

/-- **Four disjoint slots commute:** on a word `P ⊙ m₁ ⊙ m₂ ⊙ S`, the 2-cells `p` on `P` and `s` on `S` (applied first) and
`tm₁`, `tm₂` on the middle letters (applied second) equal `tm₁`, `tm₂` first and `p`, `s` second: four whisker exchanges. The
shape of region B3b's Π-claim on the right side of Stay's axiom (5) at `I⁴` (`fR7_fR8_eq_piBlock`). -/
theorem slot4_exchange {X₀ X₁ X₂ X₃ X₄ : C} {P P' : X₀ ⟶ X₁} {m₁ m₁' : X₁ ⟶ X₂} {m₂ m₂' : X₂ ⟶ X₃}
    {S S' : X₃ ⟶ X₄} (p : P ⟶ P') (tm₁ : m₁ ⟶ m₁') (tm₂ : m₂ ⟶ m₂') (s : S ⟶ S') :
    (p ▷ (m₁ ≫ m₂ ≫ S) ≫ P' ◁ (m₁ ◁ (m₂ ◁ s))) ≫
        (P' ◁ (tm₁ ▷ (m₂ ≫ S')) ≫ P' ◁ (m₁' ◁ (tm₂ ▷ S'))) =
      (P ◁ (tm₁ ▷ (m₂ ≫ S)) ≫ P ◁ (m₁' ◁ (tm₂ ▷ S))) ≫
        (p ▷ (m₁' ≫ m₂' ≫ S) ≫ P' ◁ (m₁' ◁ (m₂' ◁ s))) := by
  calc (p ▷ (m₁ ≫ m₂ ≫ S) ≫ P' ◁ (m₁ ◁ (m₂ ◁ s))) ≫
          (P' ◁ (tm₁ ▷ (m₂ ≫ S')) ≫ P' ◁ (m₁' ◁ (tm₂ ▷ S')))
        = p ▷ (m₁ ≫ m₂ ≫ S) ≫ P' ◁ (tm₁ ▷ (m₂ ≫ S)) ≫ P' ◁ (m₁' ◁ (m₂ ◁ s)) ≫
            P' ◁ (m₁' ◁ (tm₂ ▷ S')) := by
          rw [Category.assoc, whiskerLeft_whisker_exchange_assoc]
      _ = p ▷ (m₁ ≫ m₂ ≫ S) ≫ P' ◁ (tm₁ ▷ (m₂ ≫ S)) ≫ P' ◁ (m₁' ◁ (tm₂ ▷ S)) ≫
            P' ◁ (m₁' ◁ (m₂' ◁ s)) := by
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, whiskerLeft_whisker_exchange, whiskerLeft_comp,
            whiskerLeft_comp]
      _ = P ◁ (tm₁ ▷ (m₂ ≫ S) ≫ m₁' ◁ (tm₂ ▷ S)) ≫ p ▷ (m₁' ≫ m₂' ≫ S) ≫
            P' ◁ (m₁' ◁ (m₂' ◁ s)) := by
          rw [← whiskerLeft_comp_assoc, ← whisker_exchange_assoc]
      _ = (P ◁ (tm₁ ▷ (m₂ ≫ S)) ≫ P ◁ (m₁' ◁ (tm₂ ▷ S))) ≫
            (p ▷ (m₁' ≫ m₂' ≫ S) ≫ P' ◁ (m₁' ◁ (m₂' ◁ s))) := by
          rw [whiskerLeft_comp, Category.assoc]

/-- **A head cell and a tail cell commute with everything in between:** on a word `h ⊙ R ⊙ t`, given middle 2-cells
`Z₁ ; Z₂ = Z₁' ; Z₂'` on `R`, the composite `(h ◁ Z₁ ▷ t) ; (th ▷ _) ; (h' ◁ Z₂ ▷ t) ; (h' ◁ R'' ◁ tt)` equals
`(th ▷ _) ; (h' ◁ Z₁' ▷ t) ; (h' ◁ Rt ◁ tt) ; (h' ◁ Z₂' ▷ t')`: two whisker exchanges around the middle identity. The shape
of region B3b's Π-claims (`fL2_fL3_eq_piBlock`, `fR7_fR8_eq_piBlock`). -/
theorem headTail_exchange {X₀ X₁ X₂ X₃ : C} {h h' : X₀ ⟶ X₁} {R R' R'' Rt : X₁ ⟶ X₂} {t t' : X₂ ⟶ X₃}
    (th : h ⟶ h') (Z₁ : R ⟶ R') (Z₂ : R' ⟶ R'') (Z₁' : R ⟶ Rt) (Z₂' : Rt ⟶ R'') (tt : t ⟶ t')
    (hM : Z₁ ≫ Z₂ = Z₁' ≫ Z₂') :
    h ◁ (Z₁ ▷ t) ≫ th ▷ (R' ≫ t) ≫ h' ◁ (Z₂ ▷ t) ≫ h' ◁ (R'' ◁ tt) =
      th ▷ (R ≫ t) ≫ h' ◁ (Z₁' ▷ t) ≫ h' ◁ (Rt ◁ tt) ≫ h' ◁ (Z₂' ▷ t') := by
  rw [whisker_exchange_assoc]
  congr 1
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, hM, comp_whiskerRight, whiskerLeft_comp_assoc]
  congr 1
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

end Cattrace.Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

namespace Shuffle22

section Letters

variable (B : Type u) [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

local notation "I" => unitObj B

/-- `a = a_{I,I,I}`. -/
abbrev La : (I ⊗ I) ⊗ I ⟶ I ⊗ (I ⊗ I) := assoc I I I
/-- `a^• = a^•_{I,I,I}`. -/
abbrev Lā : I ⊗ (I ⊗ I) ⟶ (I ⊗ I) ⊗ I := assocInv I I I
/-- `a₁ = a_{I⊗I,I,I}`. -/
abbrev La₁ : ((I ⊗ I) ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ (I ⊗ I) := assoc (I ⊗ I) I I
/-- `a₂ = a_{I,I⊗I,I}`. -/
abbrev La₂ : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) := assoc I (I ⊗ I) I
/-- `a₃ = a_{I,I,I⊗I}`. -/
abbrev La₃ : (I ⊗ I) ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ (I ⊗ I)) := assoc I I (I ⊗ I)
/-- `a^•₁ = a^•_{I⊗I,I,I}`. -/
abbrev Lā₁ : (I ⊗ I) ⊗ (I ⊗ I) ⟶ ((I ⊗ I) ⊗ I) ⊗ I := assocInv (I ⊗ I) I I
/-- `a^•₂ = a^•_{I,I⊗I,I}`. -/
abbrev Lā₂ : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I := assocInv I (I ⊗ I) I
/-- `a^•₃ = a^•_{I,I,I⊗I}`. -/
abbrev Lā₃ : I ⊗ (I ⊗ (I ⊗ I)) ⟶ (I ⊗ I) ⊗ (I ⊗ I) := assocInv I I (I ⊗ I)
/-- `b = b_{I,I}`. -/
abbrev Lb : I ⊗ I ⟶ I ⊗ I := braid I I
/-- `b₂ = b_{I⊗I,I}`. -/
abbrev Lb₂ : (I ⊗ I) ⊗ I ⟶ I ⊗ (I ⊗ I) := braid (I ⊗ I) I
/-- `b₂' = b_{I,I⊗I}`. -/
abbrev Lb₂' : I ⊗ (I ⊗ I) ⟶ (I ⊗ I) ⊗ I := braid I (I ⊗ I)
/-- `b₂₂ = b_{I⊗I,I⊗I}`. -/
abbrev Lb₂₂ : (I ⊗ I) ⊗ (I ⊗ I) ⟶ (I ⊗ I) ⊗ (I ⊗ I) := braid (I ⊗ I) (I ⊗ I)

/-! ### The two words of (5) at `I⁴` and the intermediate words (PLAN.md §10.1) -/

/-- `P'' = (a^•⊗U) ⊙ (b₂⊗U) ⊙ a₂ ⊙ (U⊗b₂) ⊙ (U⊗a^•)`, the source of both sides of the axiom. -/
abbrev wP : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  (Lā B ⊗ₘ 𝟙 I) ≫ (Lb₂ B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B)
/-- `Q'' = a₂ ⊙ (U⊗a) ⊙ (U⊗b₂') ⊙ a^•₂ ⊙ (b₂'⊗U) ⊙ (a⊗U) ⊙ a₂`, the target of both sides. -/
abbrev wQ : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ Lb₂' B) ≫ Lā₂ B ≫ (Lb₂' B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B
/-- After L1: `(a^•⊗U) ⊙ a₁ ⊙ b₂₂ ⊙ a₃ ⊙ (U⊗a^•)`. -/
abbrev wL1 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  (Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)
/-- After L2: `a₂ ⊙ (U⊗a) ⊙ a^•₃ ⊙ b₂₂ ⊙ a₃ ⊙ (U⊗a^•)`. -/
abbrev wL2 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)
/-- After L3: `a₂ ⊙ (U⊗a) ⊙ a^•₃ ⊙ b₂₂ ⊙ a^•₁ ⊙ (a⊗U) ⊙ a₂`. -/
abbrev wL3 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lb₂₂ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B
/-- After R1: `(a^•⊗U) ⊙ (b₂⊗U) ⊙ (a^•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a^•) ⊙ (U⊗b₂) ⊙ (U⊗a^•)`. -/
abbrev wR1 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  (Lā B ⊗ₘ 𝟙 I) ≫ (Lb₂ B ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫
    (𝟙 I ⊗ₘ Lā B)
/-- After R2. -/
abbrev wR2 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫
    (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B)
/-- After R3. -/
abbrev wR3 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫
    (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R4. -/
abbrev wR4 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫
    (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R5. -/
abbrev wR5 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ La₃ B ≫
    (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R6. -/
abbrev wR6 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ (Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫
    (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R7. -/
abbrev wR7 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
    La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R8. -/
abbrev wR8 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
    Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R9. -/
abbrev wR9 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
    Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))
/-- After R10. -/
abbrev wR10 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
    Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B
/-- After R11. -/
abbrev wR11 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ Lā₃ B ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
    Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B
/-- After R12. -/
abbrev wR12 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≫ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ Lā₃ B ≫ Lā₁ B ≫
    ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B
/-- After R13. -/
abbrev wR13 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ Lb₂' B) ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫
    ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B
/-- After R14. -/
abbrev wR14 : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ (𝟙 I ⊗ₘ Lb₂' B) ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫
    (La B ⊗ₘ 𝟙 I) ≫ (Lb₂' B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B

/-! ### B3a: the trivialized words and the common pentagonator block `Π` (PLAN.md §10.5) -/

/-- `W₁ᵗ = (a^•⊗U) ⊙ a₁ ⊙ a₃ ⊙ (U⊗a^•)`: `wL1` with `b₂₂` trivialized, `wR6` with its four braiding letters trivialized. -/
abbrev wW₁ : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) := (Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)
/-- `W₂ᵗ = a₂ ⊙ (U⊗a) ⊙ a^•₃ ⊙ a^•₁ ⊙ (a⊗U) ⊙ a₂`: `wL3` / `wR8` trivialized. -/
abbrev wW₂ : (I ⊗ (I ⊗ I)) ⊗ I ⟶ I ⊗ ((I ⊗ I) ⊗ I) :=
  La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B

end Letters

section Faces

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

local notation "I" => unitObj B

/-! ### The 19 faces of (5) at `I⁴`, typed between the words; bodies = the axiom's terms (`shuffle_2_2 I I I I`) -/

/-- L1: `(a^•⊗U) ◁ (R⁻¹_{I⊗I,I,I} ▷ (U⊗a^•))` — the axiom's
`(assocInv X Y Z ⊗ₘ 𝟙 W) ◁ ((hexR (X ⊗ Y) Z W).inv ▷ (𝟙 Z ⊗ₘ assocInv W X Y))`. -/
def fL1 : wP B ≅ wL1 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerRightIso (hexR (I ⊗ I) I I).symm (𝟙 I ⊗ₘ Lā B)) ≪⊗≫
    Iso.refl _
/-- L2: `π₁ ▷ (b₂₂ ⊙ a₃ ⊙ (U⊗a^•))` — the axiom's
`(pentVar₁ X Y Z W).hom ▷ (braid (X ⊗ Y) (Z ⊗ W) ≫ assoc Z W (X ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv W X Y))`. -/
def fL2 : wL1 B ≅ wL2 B :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (pentVar₁ I I I I) (Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≪⊗≫ Iso.refl _
/-- L3: `(a₂ ⊙ (U⊗a) ⊙ a^•₃ ⊙ b₂₂) ◁ π₂` — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ assocInv X Y (Z ⊗ W) ◁ braid (X ⊗ Y) (Z ⊗ W) ◁ (pentVar₂ Z W X Y).hom`. -/
def fL3 : wL2 B ≅ wL3 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ La B) (whiskerLeftIso (Lā₃ B)
      (whiskerLeftIso (Lb₂₂ B) (pentVar₂ I I I I)))) ≪⊗≫
    Iso.refl _
/-- L4: `(a₂ ⊙ (U⊗a)) ◁ (S_{I,I,I⊗I} ▷ ((a⊗U) ⊙ a₂))` — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ ((hexS X Y (Z ⊗ W)).hom ▷ ((assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y))`. -/
def fL4 : wL3 B ≅ wQ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ La B)
      (whiskerRightIso (hexS I I (I ⊗ I)) ((La B ⊗ₘ 𝟙 I) ≫ La₂ B))) ≪⊗≫
    Iso.refl _
/-- R1: `((a^•⊗U) ⊙ (b₂⊗U)) ◁ (π₃ ▷ ((U⊗b₂) ⊙ (U⊗a^•)))` — the axiom's
`(assocInv X Y Z ⊗ₘ 𝟙 W) ◁ (braid (X ⊗ Y) Z ⊗ₘ 𝟙 W) ◁ ((pentVar₃ Z X Y W).hom ▷ ((𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y)))`. -/
def fR1 : wP B ≅ wR1 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerLeftIso (Lb₂ B ⊗ₘ 𝟙 I)
      (whiskerRightIso (pentVar₃ I I I I) ((𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B)))) ≪⊗≫
    Iso.refl _
/-- R2: `(S_{I,I,I} ⊗ U) ▷ (a₁ ⊙ a₃ ⊙ (U⊗a^•) ⊙ (U⊗b₂) ⊙ (U⊗a^•))` — the axiom's
`(tensorRightIso₃₃ (hexS X Y Z) W).hom ▷ (assoc (Z ⊗ X) Y W ≫ assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ assocInv X Y W) ≫ (𝟙 Z ⊗ₘ braid (X ⊗ Y) W) ≫ (𝟙 Z ⊗ₘ assocInv W X Y))`. -/
def fR2 : wR1 B ≅ wR2 B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₃₃ (hexS I I I) I)
      (La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ Lb₂ B) ≫ (𝟙 I ⊗ₘ Lā B)) ≪⊗≫
    Iso.refl _
/-- R3: `(((U⊗b)⊗U) ⊙ (a^•⊗U) ⊙ ((b⊗U)⊗U) ⊙ a₁ ⊙ a₃) ◁ (U ⊗ S_{I,I,I})` — the axiom's
`((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ ((braid X Z ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 W) ◁ assoc (Z ⊗ X) Y W ◁ assoc Z X (Y ⊗ W) ◁ (tensorLeftIso₃₃ Z (hexS X Y W)).hom`. -/
def fR3 : wR2 B ≅ wR3 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I)
      (whiskerLeftIso ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) (whiskerLeftIso (La₁ B)
        (whiskerLeftIso (La₃ B) (tensorLeftIso₃₃ I (hexS I I I)))))) ≪⊗≫
    Iso.refl _
/-- R4: `a_{(b,U,U)} ; (a₁ ◁ tensorIdRight)`, whiskered — the axiom's
`((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ (((assocNat (braid X Z) (𝟙 Y) (𝟙 W)).hom ≫ assoc (X ⊗ Z) Y W ◁ (tensorIdRight (braid X Z) Y W).hom) ▷ (assoc Z X (Y ⊗ W) ≫ (𝟙 Z ⊗ₘ (𝟙 X ⊗ₘ braid Y W)) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))))`. -/
def fR4 : wR3 B ≅ wR4 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I)
      (whiskerRightIso (assocNat (Lb B) (𝟙 I) (𝟙 I) ≪≫ whiskerLeftIso (La₁ B) (tensorIdRight (Lb B) I I))
        (La₃ B ≫ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))))) ≪⊗≫
    Iso.refl _
/-- R5: `a_{(U,U,b)}⁻¹ ; (tensorIdLeft ▷ a₃)`, whiskered — the axiom's
`((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁ (braid X Z ⊗ₘ 𝟙 (Y ⊗ W)) ◁ (((assocNat (𝟙 Z) (𝟙 X) (braid Y W)).inv ≫ (tensorIdLeft Z X (braid Y W)).hom ▷ assoc Z X (W ⊗ Y)) ▷ ((𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))))`. -/
def fR5 : wR4 B ≅ wR5 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerLeftIso (La₁ B)
      (whiskerLeftIso (Lb B ⊗ₘ 𝟙 (I ⊗ I))
        (whiskerRightIso ((assocNat (𝟙 I) (𝟙 I) (Lb B)).symm ≪≫ whiskerRightIso (tensorIdLeft I I (Lb B)) (La₃ B))
          ((𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))))))) ≪⊗≫
    Iso.refl _
/-- R6: the braid interchanger `braidInterchange I I I I`, whiskered — the axiom's
`((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ (assocInv X Z Y ⊗ₘ 𝟙 W) ◁ assoc (X ⊗ Z) Y W ◁ ((braidInterchange X Y Z W).hom ▷ (assoc Z X (W ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))))`
(its value: `braidInterchange_I_eq_unit_constraints`). -/
def fR6 : wR5 B ≅ wR6 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) (whiskerLeftIso (Lā B ⊗ₘ 𝟙 I) (whiskerLeftIso (La₁ B)
      (whiskerRightIso (braidInterchange I I I I)
        (La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))))) ≪⊗≫
    Iso.refl _
/-- R7: `((U⊗b)⊗U) ◁ (π₁ ▷ …)` — the axiom's
`((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ ((pentVar₁ X Z Y W).hom ▷ ((𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assoc Z X (W ⊗ Y) ≫ (𝟙 Z ⊗ₘ assocInv X W Y) ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y))))`. -/
def fR7 : wR6 B ≅ wR7 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I)
      (whiskerRightIso (pentVar₁ I I I I)
        ((𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    Iso.refl _
/-- R8: `(… ⊙ (U₂⊗b) ⊙ (b⊗U₂)) ◁ (π₂ ▷ (U⊗(b⊗U)))` — the axiom's
`((𝟙 X ⊗ₘ braid Y Z) ⊗ₘ 𝟙 W) ◁ assoc X (Z ⊗ Y) W ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁ assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁ ((pentVar₂ Z X W Y).hom ▷ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))`. -/
def fR8 : wR7 B ≅ wR8 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) (whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ La B)
      (whiskerLeftIso (Lā₃ B) (whiskerLeftIso (𝟙 (I ⊗ I) ⊗ₘ Lb B) (whiskerLeftIso (Lb B ⊗ₘ 𝟙 (I ⊗ I))
        (whiskerRightIso (pentVar₂ I I I I) (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))))))) ≪⊗≫
    Iso.refl _
/-- R9: `a_{(U,b,U)} ▷ …` (head) — the axiom's
`(assocNat (𝟙 X) (braid Y Z) (𝟙 W)).hom ▷ ((𝟙 X ⊗ₘ assoc Z Y W) ≫ assocInv X Z (Y ⊗ W) ≫ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ≫ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ assoc Z (X ⊗ W) Y ≫ (𝟙 Z ⊗ₘ (braid X W ⊗ₘ 𝟙 Y)))`. -/
def fR9 : wR8 B ≅ wR9 B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (assocNat (𝟙 I) (Lb B) (𝟙 I))
      ((𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫
        La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    Iso.refl _
/-- R10: `… ◁ a_{(U,b,U)}⁻¹` (tail) — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁ assocInv X Z (Y ⊗ W) ◁ (𝟙 (X ⊗ Z) ⊗ₘ braid Y W) ◁ (braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ◁ assocInv (Z ⊗ X) W Y ◁ (assoc Z X W ⊗ₘ 𝟙 Y) ◁ (assocNat (𝟙 Z) (braid X W) (𝟙 Y)).inv`. -/
def fR10 : wR9 B ≅ wR10 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) (whiskerLeftIso (𝟙 I ⊗ₘ La B)
      (whiskerLeftIso (Lā₃ B) (whiskerLeftIso (𝟙 (I ⊗ I) ⊗ₘ Lb B) (whiskerLeftIso (Lb B ⊗ₘ 𝟙 (I ⊗ I))
        (whiskerLeftIso (Lā₁ B) (whiskerLeftIso (La B ⊗ₘ 𝟙 I) (assocNat (𝟙 I) (Lb B) (𝟙 I)).symm))))))) ≪⊗≫
    Iso.refl _
/-- R11: `(a^•₃ ◁ tensorIdLeft⁻¹) ; a^•_{(U,U,b)}⁻¹`, whiskered — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁ ((assocInv X Z (Y ⊗ W) ◁ (tensorIdLeft X Z (braid Y W)).inv ≫ (assocInvNat (𝟙 X) (𝟙 Z) (braid Y W)).inv) ▷ ((braid X Z ⊗ₘ 𝟙 (W ⊗ Y)) ≫ assocInv (Z ⊗ X) W Y ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y))`. -/
def fR11 : wR10 B ≅ wR11 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) (whiskerLeftIso (𝟙 I ⊗ₘ La B)
      (whiskerRightIso
        (whiskerLeftIso (Lā₃ B) (tensorIdLeft I I (Lb B)).symm ≪≫ (assocInvNat (𝟙 I) (𝟙 I) (Lb B)).symm)
        ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)))) ≪⊗≫
    Iso.refl _
/-- R12: `(tensorIdRight⁻¹ ▷ a^•₁) ; a^•_{(b,U,U)}`, whiskered — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ (braid Y Z ⊗ₘ 𝟙 W)) ◁ (𝟙 X ⊗ₘ assoc Z Y W) ◁ (𝟙 X ⊗ₘ (𝟙 Z ⊗ₘ braid Y W)) ◁ assocInv X Z (W ⊗ Y) ◁ (((tensorIdRight (braid X Z) W Y).inv ▷ assocInv (Z ⊗ X) W Y ≫ (assocInvNat (braid X Z) (𝟙 W) (𝟙 Y)).hom) ▷ ((assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y))`. -/
def fR12 : wR11 B ≅ wR12 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) (whiskerLeftIso (𝟙 I ⊗ₘ La B)
      (whiskerLeftIso (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ Lb B)) (whiskerLeftIso (Lā₃ B)
        (whiskerRightIso
          (whiskerRightIso (tensorIdRight (Lb B) I I).symm (Lā₁ B) ≪≫ assocInvNat (Lb B) (𝟙 I) (𝟙 I))
          ((La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)))))) ≪⊗≫
    Iso.refl _
/-- R13: `a₂ ◁ ((U ⊗ R⁻¹_{I,I,I}) ▷ …)` — the axiom's
`assoc X (Y ⊗ Z) W ◁ ((tensorLeftIso₃₃ X (hexR Y Z W)).inv ▷ (assocInv X Z (W ⊗ Y) ≫ assocInv (X ⊗ Z) W Y ≫ ((braid X Z ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ (assoc Z X W ⊗ₘ 𝟙 Y) ≫ ((𝟙 Z ⊗ₘ braid X W) ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y))`. -/
def fR13 : wR12 B ≅ wR13 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B)
      (whiskerRightIso (tensorLeftIso₃₃ I (hexR I I I)).symm
        (Lā₃ B ≫ Lā₁ B ≫ ((Lb B ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    Iso.refl _
/-- R14: `… ◁ ((R⁻¹_{I,I,I} ⊗ U) ▷ a₂)` — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁ (𝟙 X ⊗ₘ assoc Z W Y) ◁ assocInv X Z (W ⊗ Y) ◁ assocInv (X ⊗ Z) W Y ◁ ((tensorRightIso₃₃ (hexR X Z W) Y).inv ▷ assoc Z (W ⊗ X) Y)`. -/
def fR14 : wR13 B ≅ wR14 B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ La B) (whiskerLeftIso (𝟙 I ⊗ₘ Lb₂' B)
      (whiskerLeftIso (𝟙 I ⊗ₘ La B) (whiskerLeftIso (Lā₃ B) (whiskerLeftIso (Lā₁ B)
        (whiskerRightIso (tensorRightIso₃₃ (hexR I I I) I).symm (La₂ B))))))) ≪⊗≫
    Iso.refl _
/-- R15: `(a₂ ⊙ (U⊗a) ⊙ (U⊗b₂')) ◁ (π₄ ▷ ((b₂'⊗U) ⊙ (a⊗U) ⊙ a₂))` — the axiom's
`assoc X (Y ⊗ Z) W ◁ (𝟙 X ⊗ₘ assoc Y Z W) ◁ (𝟙 X ⊗ₘ braid Y (Z ⊗ W)) ◁ ((pentVar₄ X Z W Y).hom ▷ ((braid X (Z ⊗ W) ⊗ₘ 𝟙 Y) ≫ (assoc Z W X ⊗ₘ 𝟙 Y) ≫ assoc Z (W ⊗ X) Y))`. -/
def fR15 : wR14 B ≅ wQ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B) (whiskerLeftIso (𝟙 I ⊗ₘ La B) (whiskerLeftIso (𝟙 I ⊗ₘ Lb₂' B)
      (whiskerRightIso (pentVar₄ I I I I) ((Lb₂' B ⊗ₘ 𝟙 I) ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B)))) ≪⊗≫
    Iso.refl _

/-- `Π = (π₁ ▷ (a₃ ⊙ (U⊗a^•))) ; ((a₂ ⊙ (U⊗a) ⊙ a^•₃) ◁ π₂) : W₁ᵗ ≅ W₂ᵗ`, the common pentagonator block of both sides after
B3a (PLAN.md §10.5). -/
def piBlock : wW₁ B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (pentVar₁ I I I I) (La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) (pentVar₂ I I I I) ≪⊗≫ Iso.refl _

/-! ### B3a: the braiding letters trivialized along `β : b_{I,I} ≅ U_{I⊗I}` (`β` under `⊗`, then the unit constraint `ι`) -/

/-- `U ⊗ b ≅ U_{I⊗(I⊗I)}`: `⊗(𝟙, β)` then `ι_{I,I⊗I}`. -/
def trivUb (β : Lb B ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ Lb B) ≅ 𝟙 (I ⊗ (I ⊗ I)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) β) ≪≫ (tensorFun B).mapId (I, I ⊗ I)
/-- `b ⊗ U ≅ U_{(I⊗I)⊗I}`: `⊗(β, 𝟙)` then `ι_{I⊗I,I}`. -/
def trivbU (β : Lb B ≅ 𝟙 (I ⊗ I)) : (Lb B ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ I) ⊗ I) :=
  (tensorFun B).map₂Iso (Iso.prod β (Iso.refl (𝟙 I))) ≪≫ (tensorFun B).mapId (I ⊗ I, I)
/-- `U₂ ⊗ b ≅ U_{(I⊗I)⊗(I⊗I)}`. -/
def trivU₂b (β : Lb B ≅ 𝟙 (I ⊗ I)) : (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (I ⊗ I))) β) ≪≫ (tensorFun B).mapId (I ⊗ I, I ⊗ I)
/-- `b ⊗ U₂ ≅ U_{(I⊗I)⊗(I⊗I)}`. -/
def trivbU₂ (β : Lb B ≅ 𝟙 (I ⊗ I)) : (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  (tensorFun B).map₂Iso (Iso.prod β (Iso.refl (𝟙 (I ⊗ I)))) ≪≫ (tensorFun B).mapId (I ⊗ I, I ⊗ I)
/-- `(U ⊗ b) ⊗ U ≅ U_{(I⊗(I⊗I))⊗I}`: `⊗(trivUb β, 𝟙)` then `ι`. -/
def trivUbU (β : Lb B ≅ 𝟙 (I ⊗ I)) : ((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ≅ 𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) :=
  (tensorFun B).map₂Iso (Iso.prod (trivUb β) (Iso.refl (𝟙 I))) ≪≫ (tensorFun B).mapId (I ⊗ (I ⊗ I), I)
/-- `U ⊗ (b ⊗ U) ≅ U_{I⊗((I⊗I)⊗I)}`: `⊗(𝟙, trivbU β)` then `ι`. -/
def trivUUb (β : Lb B ≅ 𝟙 (I ⊗ I)) : (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)) ≅ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 I)) (trivbU β)) ≪≫ (tensorFun B).mapId (I, (I ⊗ I) ⊗ I)

/-- B3a (left): `wL1 → W₁ᵗ`, the letter `b₂₂` trivialized in place by `bb : b_{I⊗I,I⊗I} ≅ U` (the brick's
`braidTensorUnitBothTriv β`, a hypothesis here). -/
def tL₁ (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : wL1 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) (whiskerRightIso bb (La₃ B ≫ (𝟙 I ⊗ₘ Lā B))) ≪⊗≫
    Iso.refl _
/-- B3a (left): `wL3 → W₂ᵗ`, the letter `b₂₂` trivialized in place by `bb`. -/
def tL₂ (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : wL3 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso bb (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≪⊗≫
    Iso.refl _
/-- B3a (right): `wR6 → W₁ᵗ`: head `(U⊗b)⊗U`, middle `U₂⊗b`, `b⊗U₂`, tail `U⊗(b⊗U)` trivialized in place along `β`. -/
def tR₁ (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR6 B ≅ wW₁ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trivUbU β)
      ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫
        (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B)
      (whiskerRightIso (trivU₂b β)
        ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B)
      (whiskerRightIso (trivbU₂ β) (La₃ B ≫ (𝟙 I ⊗ₘ Lā B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) (trivUUb β) ≪⊗≫
    Iso.refl _
/-- B3a (right): `wR8 → W₂ᵗ`, the same four letters trivialized along `β`. -/
def tR₂ (β : Lb B ≅ 𝟙 (I ⊗ I)) : wR8 B ≅ wW₂ B :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (trivUbU β)
      (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫
        (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivU₂b β)
        ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B)
      (whiskerRightIso (trivbU₂ β) (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I)))) ≪⊗≫
    whiskerLeftIso (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B) (trivUUb β) ≪⊗≫
    Iso.refl _

/-- **The two `π₁` (faces L2, R7) and the two `π₂` (faces L3, R8) are the one block `Π` after B3a, left side:**
`L2 ; L3 ; tL₂ = tL₁ ; Π`. Whisker exchange: `bb` acts on the letter `b₂₂`, the pentagonators on the disjoint letters
`(a^•⊗U) ⊙ a₁` and `a₃ ⊙ (U⊗a^•)`; the structural 2-cells by `bicategory`. -/
theorem fL2_fL3_eq_piBlock (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) :
    fL2 ≪≫ fL3 ≪≫ tL₂ bb = tL₁ bb ≪≫ piBlock := by
  ext
  simp only [fL2, fL3, tL₂, tL₁, piBlock, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  have key := Cattrace.Bicategory.headTail_exchange (𝟙 (𝟙 ((I ⊗ (I ⊗ I)) ⊗ I)))
    ((pentVar₁ I I I I).hom ▷ (Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)))
    ((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁ (Lb₂₂ B ◁ (pentVar₂ I I I I).hom) ≫
      (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁ (bb.hom ▷ (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B)))
    (((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ◁ (bb.hom ▷ (La₃ B ≫ (𝟙 I ⊗ₘ Lā B))))
    ((pentVar₁ I I I I).hom ▷ (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≫
      (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁ (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (pentVar₂ I I I I).hom))
    (𝟙 (𝟙 (I ⊗ ((I ⊗ I) ⊗ I))))
    (by
      rw [Cattrace.Bicategory.whiskerLeft_whisker_exchange, ← Category.assoc,
        ← whisker_exchange (pentVar₁ I I I I).hom (bb.hom ▷ (La₃ B ≫ (𝟙 I ⊗ₘ Lā B))), Category.assoc])
  calc _ = 𝟙 (wL1 B) ⊗≫
          (𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((pentVar₁ I I I I).hom ▷ (Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B))) ▷ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I))) ≫
            𝟙 (𝟙 ((I ⊗ (I ⊗ I)) ⊗ I)) ▷
              (((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ≫ Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≫
                𝟙 (I ⊗ ((I ⊗ I) ⊗ I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁ (Lb₂₂ B ◁ (pentVar₂ I I I I).hom) ≫
                (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁ (bb.hom ▷ (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B))) ▷
                𝟙 (I ⊗ ((I ⊗ I) ⊗ I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫
                  Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B) ◁ 𝟙 (𝟙 (I ⊗ ((I ⊗ I) ⊗ I))))) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wL1 B) ⊗≫
          (𝟙 (𝟙 ((I ⊗ (I ⊗ I)) ⊗ I)) ▷
              ((((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ≫ Lb₂₂ B ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≫ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ◁ (bb.hom ▷ (La₃ B ≫ (𝟙 I ⊗ₘ Lā B)))) ▷ 𝟙 (I ⊗ ((I ⊗ I) ⊗ I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ◁
                𝟙 (𝟙 (I ⊗ ((I ⊗ I) ⊗ I)))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((pentVar₁ I I I I).hom ▷ (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≫
                (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁ (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (pentVar₂ I I I I).hom)) ▷
                𝟙 (I ⊗ ((I ⊗ I) ⊗ I)))) ⊗≫
          𝟙 (wW₂ B) := by
        rw [key]
    _ = _ := by bicategory

/-- **The same on the right side:** `R7 ; R8 ; tR₂ = tR₁ ; Π`. Whisker exchange: `β` acts on the four braiding letters,
the pentagonators on the disjoint letters. -/
theorem fR7_fR8_eq_piBlock (β : Lb B ≅ 𝟙 (I ⊗ I)) :
    fR7 ≪≫ fR8 ≪≫ tR₂ β = tR₁ β ≪≫ piBlock := by
  ext
  simp only [fR7, fR8, tR₂, tR₁, piBlock, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  have key := Cattrace.Bicategory.headTail_exchange (trivUbU β).hom _ _ _ _ (trivUUb β).hom
    (Cattrace.Bicategory.slot4_exchange (pentVar₁ I I I I).hom (trivU₂b β).hom (trivbU₂ β).hom
      (pentVar₂ I I I I).hom)
  calc _ = 𝟙 (wR6 B) ⊗≫
          (((𝟙 I ⊗ₘ Lb B) ⊗ₘ 𝟙 I) ◁
              (((pentVar₁ I I I I).hom ▷
                    ((𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≫
                  (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁
                    ((𝟙 (I ⊗ I) ⊗ₘ Lb B) ◁ ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ◁ (pentVar₂ I I I I).hom))) ▷
                (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≫
            (trivUbU β).hom ▷
              (((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫
                  Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁
                    ((trivU₂b β).hom ▷ ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B)) ≫
                  (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁
                    (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ ((trivbU₂ β).hom ▷ (Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B)))) ▷
                (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫
                  Lā₁ B ≫ (La B ⊗ₘ 𝟙 I) ≫ La₂ B) ◁ (trivUUb β).hom)) ⊗≫
          𝟙 (wW₂ B) := by
        bicategory
    _ = 𝟙 (wR6 B) ⊗≫
          ((trivUbU β).hom ▷
              ((((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ≫ (𝟙 (I ⊗ I) ⊗ₘ Lb B) ≫ (Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫
                  (𝟙 I ⊗ₘ Lā B)) ≫ (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ◁
                    ((trivU₂b β).hom ▷ ((Lb B ⊗ₘ 𝟙 (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B))) ≫
                  ((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ◁
                    (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ ((trivbU₂ β).hom ▷ (La₃ B ≫ (𝟙 I ⊗ₘ Lā B))))) ▷
                (𝟙 I ⊗ₘ (Lb B ⊗ₘ 𝟙 I))) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              ((((Lā B ⊗ₘ 𝟙 I) ≫ La₁ B) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ La₃ B ≫
                  (𝟙 I ⊗ₘ Lā B)) ◁ (trivUUb β).hom) ≫
            𝟙 ((I ⊗ (I ⊗ I)) ⊗ I) ◁
              (((pentVar₁ I I I I).hom ▷
                    (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ≫ La₃ B ≫ (𝟙 I ⊗ₘ Lā B)) ≫
                  (La₂ B ≫ (𝟙 I ⊗ₘ La B) ≫ Lā₃ B) ◁
                    (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) ◁ (pentVar₂ I I I I).hom))) ▷
                𝟙 (I ⊗ ((I ⊗ I) ⊗ I)))) ⊗≫
          𝟙 (wW₂ B) := by
        rw [key]
    _ = _ := by bicategory

/-- `X_L := L1 ; tL₁ : P'' ≅ W₁ᵗ`. -/
def XL (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : wP B ≅ wW₁ B := fL1 ≪≫ tL₁ bb
/-- `X_R := R1 ; … ; R6 ; tR₁ : P'' ≅ W₁ᵗ`. -/
def XR (β : Lb B ≅ 𝟙 (I ⊗ I)) : wP B ≅ wW₁ B := fR1 ≪≫ fR2 ≪≫ fR3 ≪≫ fR4 ≪≫ fR5 ≪≫ fR6 ≪≫ tR₁ β
/-- `Y_L := tL₂⁻¹ ; L4 : W₂ᵗ ≅ Q''`. -/
def YL (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : wW₂ B ≅ wQ B := (tL₂ bb).symm ≪≫ fL4
/-- `Y_R := tR₂⁻¹ ; R9 ; … ; R15 : W₂ᵗ ≅ Q''`. -/
def YR (β : Lb B ≅ 𝟙 (I ⊗ I)) : wW₂ B ≅ wQ B :=
  (tR₂ β).symm ≪≫ fR9 ≪≫ fR10 ≪≫ fR11 ≪≫ fR12 ≪≫ fR13 ≪≫ fR14 ≪≫ fR15

/-- The exact composite `D`, left: `X_R⁻¹ ; X_L = tR₁⁻¹ ; R6⁻¹ ; … ; R1⁻¹ ; L1 ; tL₁ : W₁ᵗ ≅ W₁ᵗ`. -/
def Dleft (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : wW₁ B ≅ wW₁ B :=
  (XR β).symm ≪≫ XL bb
/-- The exact composite `D`, right: `Y_R ; Y_L⁻¹ = tR₂⁻¹ ; R9 ; … ; R15 ; L4⁻¹ ; tL₂ : W₂ᵗ ≅ W₂ᵗ`. -/
def Dright (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I))) : wW₂ B ≅ wW₂ B :=
  YR β ≪≫ (YL bb).symm

end Faces

section Axiom

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- **Stay's axiom (5) at `(I, I, I, I)` with the faces named:** `L1 ; L2 ; L3 ; L4 = R1 ; … ; R15` as isomorphisms `P'' ≅ Q''`,
i.e. `shuffle_2_2 I I I I` with its `⊗≫` glue absorbed into the faces (coherence of `B`). -/
theorem shuffle22_I_faces :
    fL1 (B := B) ≪≫ fL2 ≪≫ fL3 ≪≫ fL4 =
      fR1 ≪≫ fR2 ≪≫ fR3 ≪≫ fR4 ≪≫ fR5 ≪≫ fR6 ≪≫ fR7 ≪≫ fR8 ≪≫ fR9 ≪≫ fR10 ≪≫ fR11 ≪≫ fR12 ≪≫ fR13 ≪≫
        fR14 ≪≫ fR15 := by
  ext
  have h := BraidedMonoidalBicategoryWeak.shuffle_2_2 (B := B) I I I I
  simp only [fL1, fL2, fL3, fL4, fR1, fR2, fR3, fR4, fR5, fR6, fR7, fR8, fR9, fR10, fR11, fR12, fR13, fR14,
    fR15, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  convert h using 1 <;> bicategory

/-- **(H) in class form** — the output of B3b: for any invertible `β : b_{I,I} ≅ U`, any `bb : b_{I⊗I,I⊗I} ≅ U` and any
inverse data `ε₁ : W₁ᵗ ⊙ W₁' ≅ 𝟙`, `η₁ : 𝟙 ≅ W₁' ⊙ W₁ᵗ`, `ε₂ : W₂ᵗ ⊙ W₂' ≅ 𝟙` of the trivialized words,
`cl_{W₁ᵗ}(X_R⁻¹ ; X_L) = cl_{W₂ᵗ}(Y_R ; Y_L⁻¹)` in `Aut(𝟙 ((I⊗(I⊗I))⊗I))` (`Cattrace.Bicategory.autClass` of the (EH) brick
`lem_braiding_unit_agree_weak_aut_class_conj_invariant`). Proof: `shuffle22_I_faces` reads `X_L ; Π ; Y_L = X_R ; Π ; Y_R` by
the two Π-claims (`fL2_fL3_eq_piBlock`, `fR7_fR8_eq_piBlock`), and `eq_iff_autClass_eq` of the brick (which needs the unit
`η₁` of `W₁ᵗ`'s inverse data for the transport along `Π`) turns that into the claim — the pentagonator block `Π` drops out
(PLAN.md §10.5, §11.2). -/
theorem H_class (β : Lb B ≅ 𝟙 (I ⊗ I)) (bb : Lb₂₂ B ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)))
    {W₁' W₂' : I ⊗ ((I ⊗ I) ⊗ I) ⟶ (I ⊗ (I ⊗ I)) ⊗ I}
    (ε₁ : wW₁ B ≫ W₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ W₁' ≫ wW₁ B) (ε₂ : wW₂ B ≫ W₂' ≅ 𝟙 _) :
    Cattrace.Bicategory.autClass ε₁ (Dleft β bb) = Cattrace.Bicategory.autClass ε₂ (Dright β bb) := by
  have hL : XL bb ≪≫ piBlock ≪≫ YL bb = fL1 ≪≫ fL2 ≪≫ fL3 ≪≫ fL4 := by
    calc XL bb ≪≫ piBlock ≪≫ YL bb
        = fL1 ≪≫ (tL₁ bb ≪≫ piBlock) ≪≫ ((tL₂ bb).symm ≪≫ fL4) := by
          simp only [XL, YL, Iso.trans_assoc]
      _ = fL1 ≪≫ (fL2 ≪≫ fL3 ≪≫ tL₂ bb) ≪≫ ((tL₂ bb).symm ≪≫ fL4) := by
          rw [fL2_fL3_eq_piBlock]
      _ = fL1 ≪≫ fL2 ≪≫ fL3 ≪≫ fL4 := by
          simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  have hR : XR β ≪≫ piBlock ≪≫ YR β =
      fR1 ≪≫ fR2 ≪≫ fR3 ≪≫ fR4 ≪≫ fR5 ≪≫ fR6 ≪≫ fR7 ≪≫ fR8 ≪≫ fR9 ≪≫ fR10 ≪≫ fR11 ≪≫ fR12 ≪≫ fR13 ≪≫
        fR14 ≪≫ fR15 := by
    calc XR β ≪≫ piBlock ≪≫ YR β
        = fR1 ≪≫ fR2 ≪≫ fR3 ≪≫ fR4 ≪≫ fR5 ≪≫ fR6 ≪≫ (tR₁ β ≪≫ piBlock) ≪≫
            ((tR₂ β).symm ≪≫ fR9 ≪≫ fR10 ≪≫ fR11 ≪≫ fR12 ≪≫ fR13 ≪≫ fR14 ≪≫ fR15) := by
          simp only [XR, YR, Iso.trans_assoc]
      _ = fR1 ≪≫ fR2 ≪≫ fR3 ≪≫ fR4 ≪≫ fR5 ≪≫ fR6 ≪≫ (fR7 ≪≫ fR8 ≪≫ tR₂ β) ≪≫
            ((tR₂ β).symm ≪≫ fR9 ≪≫ fR10 ≪≫ fR11 ≪≫ fR12 ≪≫ fR13 ≪≫ fR14 ≪≫ fR15) := by
          rw [fR7_fR8_eq_piBlock]
      _ = _ := by
          simp only [Iso.trans_assoc, Iso.self_symm_id_assoc]
  have h : XL bb ≪≫ piBlock ≪≫ YL bb = XR β ≪≫ piBlock ≪≫ YR β := by
    rw [hL, hR]; exact shuffle22_I_faces
  exact (Cattrace.Bicategory.eq_iff_autClass_eq ε₁ ε₂ η₁ (XL bb) (XR β) piBlock (YL bb) (YR β)).mp h

end Axiom

end Shuffle22

end Cattrace.BraidedMonoidalBicategory
