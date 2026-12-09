import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink

/-!
# The merger square of the left column of `big_square_weak`, proved

Three definitions and five theorems, proved, no `sorry`, no hypothesis (proved by SHEAF G4 hand DT, 2026-12-02). The head theorem is
`TwoDualizableData.leftMergerSquare : LeftMergerSquare d M N P`, the proposition of
`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`.

## Notation

`B` is a weak symmetric monoidal bicategory, `I` its unit 0-cell, `U_X` an identity 1-cell, `R_A`, `R•_A` the right unitor and its
adjoint inverse; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events `C = d.coev`, `E = d.ev`,
`E* = d.evDual`, the triangle `△_A = d.triangle` into `T = d.T` (`Cattrace.Bicategory.Monoidal.Dualizable`), and `M N P : A ⟶ A`.
`⟨−⟩ = d.sh` (`Cattrace.Paper.PenumbraFunctorsB`). `𝖯 = d.splitP`, `𝖰 = d.splitQ` (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`),
`d.splitLeftIso : 𝖯 ⊙ 𝖰 ≅ T` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`). From
`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`: the generalized sink `genSink d P : A* ⊗ A ⟶ I`, the raw events
`genSinkEvents d P = (A*, C, genSink d P)` and `lowerEvents d = (A*, C, E)`, and `genSinkUnit d P`, the unit `C_E = d.evUnit` whiskered by the sink. From
`Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`: for a sink `F : A* ⊗ A ⟶ I` the frame `sinkFrame d F = (U_A ⊗ F) ⊙ R_A`, the zigzag
box `zigSinkFrame d F`, the 2-cells `sinkUnitCell d F : F ⟹ E ⊙ (E* ⊙ F)`, `sinkFrameOwn d F`, `sinkFrameSquarePC d F` and the theorem `sinkFrameOwn_eq_squarePC`. From
`Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`: `bigSqZigSplit`, `bigSqFrameScalar` and the merger
`bigSqMerge d F : Z(C, F) ⟹ scalarBox (E* ⊙ F)` inside the zigzag box `Z(C, F)`. From `Cattrace.Bicategory.Monoidal.ScalarBox`: the scalar
box `scalarBox s`, `zigScalar : Z(c, e ⊙ s) ≅ Z(c, e) ⊙ scalarBox s`, `scBox` (a scalar box between two boxes of a lower word is carried
out to the right end) and `sc` (the scalar tail of a sink inside a zigzag is carried out to the right end of the word).
`ShadowEvents.zigSinkMap` and `ShadowEvents.shSinkMapTgt` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`) whisker a 2-cell
of the sink inside the zigzag, respectively inside the zigzag of a closed word.

## The statements

* `leftMergerSquare` — with `F = genSink d P` and the scalar `s = E* ⊙ F`:
  `⟨N ◁ Z(C, C_E) ▷ M⟩ ; sc ; (⟨N ◁ (△_A⁻¹ ▷ M ; l_M)⟩ ▷ s) = ⟨N ◁ (bigSqMerge d F ▷ M)⟩ ; scBox`, where the first cell is
  `ShadowEvents.shSinkMapTgt (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N`: carrying `C_E` into the zigzag box, extracting the scalar and
  removing the triangle equals the merger inside the box followed by the extraction of the scalar box. No hypothesis.
* `bigSqMerge_eq_core F` — for any sink `F`, inside the zigzag box:
  `zigSinkMap (sinkUnitCell d F) ; zigScalar ; (△_A⁻¹ ▷ scalarBox (E* ⊙ F)) ; l = bigSqMerge d F`.
* `bigSq_srcOwn_frame F` — `sinkFrameOwn d F ; bigSqFrameScalar d F` is `U_A ⊗ sinkUnitCell d F` behind `𝖯`, the inverse tensorator
  `(tensorLeftComp A E (E* ⊙ F))⁻¹`, then the tail cell `bigSqTail` at the frame `(U_A ⊗ (E* ⊙ F)) ⊙ R_A`.
* `bigSqTailCell p q η δ K : p ⊙ (q ⊙ K) ⟹ r' ⊙ K` (any bicategory) — after `p ⊙ q`, a 2-cell `η : U ⟹ r ⊙ r'` is inserted in front of `K` and
  `δ : p ⊙ (q ⊙ r) ⟹ U` removes the first three 1-cells; `bigSqTailCell_natural` — it is natural in `K`.
* `bigSqTail d K` — `bigSqTailCell` at `𝖯`, `U_A ⊗ E`, the unit of `R_A ⊣ R•_A` (`runitAdj A`, `Cattrace.Bicategory.Monoidal.TriangleAdjunction`)
  and `△_A⁻¹` after `d.splitLeftIso`; `bigSqKappa d F : (U_A ⊗ E*) ⊙ sinkFrame d F ⟹ (U_A ⊗ (E* ⊙ F)) ⊙ R_A` — an associator and the
  tensorator `tensorLeftComp A E* F`.
* `bigSq_merger_chase` (any category) — the formal step: the associativity of `≫`.

## Proof

`leftMergerSquare`: `sc` is by definition a re-bracketing with `zigScalar` inside the word, then `scBox` at the boxes `(N ⊙ T, M)`, then
an associator; the landed `scBox_natural_left` (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`) carries the removal
`N ◁ △_A⁻¹ ; r_N : N ⊙ T ⟹ N` of the first box through `scBox`; what stands inside the word is then `bigSqMerge d F ▷ M` by
`bigSqMerge_eq_core`, the functoriality of `⟨−⟩` and bicategorical coherence (the tactic `bicategory`); `bigSq_merger_chase` assembles
the three facts. `bigSqMerge_eq_core`: `sinkFrameOwn_eq_squarePC` turns `sinkFrameSquarePC` inside `bigSqMerge` into `sinkFrameOwn`; `bigSq_srcOwn_frame`; the rest
is coherence. `bigSq_srcOwn_frame`: the tail cell commutes with `bigSqKappa` on its frame (`bigSqTailCell_natural`: the interchange law,
Mathlib's `whisker_exchange`, twice), and a tensorator cancels its inverse.

## The class, the source, the consumers

The statements about the datum bind `SymmetricMonoidalBicategoryWeak`; `bigSqTailCell` and its naturality hold in any bicategory,
`bigSq_merger_chase` in any category. No document states the square in this form; its content is Figure 6.25 of Campbell–Ponto
(`fig:dual_triangle_compare`), which enters through `sinkFrameOwn_eq_squarePC`. The right column has the same proof in
`Cattrace.Paper.UmbraSquareBWeak.RightMergerSquare` (`rightMergerSquare`). Consumer:
`Cattrace.Paper.UmbraSquareBWeak.LeftMergerFirst` (`leftColumn_eq_mergerFirst_of_scalarTail`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- A formal step, in any category: the chase of the merger square. -/
theorem bigSq_merger_chase {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ y : C}
    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {b' : x₂ ⟶ x₃} {w₃ : x₃ ⟶ x₄} {w₄ : x₄ ⟶ x₅}
    {n : x₂ ⟶ y} {b : y ⟶ x₅} {w : x₃ ⟶ x₅} {m : x₀ ⟶ y}
    (h34 : w₃ ≫ w₄ = w) (hnat : n ≫ b = b' ≫ w) (hB : a₁ ≫ a₂ ≫ n = m) :
    a₁ ≫ (a₂ ≫ b' ≫ w₃) ≫ w₄ = m ≫ b := by
  rw [← hB]
  simp only [Category.assoc]
  rw [hnat, ← h34]

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- Generic (any bicategory): after `p ⊙ q`, a unit `η : 1 ⟹ r ⊙ r'` is inserted in front of `K` and `δ : p ⊙ q ⊙ r ⟹ 1` removes the
first three 1-cells. -/
def bigSqTailCell {a b c x : B} (p : a ⟶ b) (q : b ⟶ c) {r : c ⟶ a} {r' : a ⟶ c} (η : 𝟙 c ⟶ r ≫ r')
    (δ : p ≫ (q ≫ r) ⟶ 𝟙 a) (K : c ⟶ x) : p ≫ (q ≫ K) ⟶ r' ≫ K :=
  𝟙 _ ⊗≫ p ◁ (q ◁ (η ▷ K)) ⊗≫ δ ▷ (r' ≫ K) ⊗≫ 𝟙 (r' ≫ K)

/-- `bigSqTailCell` is natural in `K` (the interchange law of `B`, twice). -/
theorem bigSqTailCell_natural {a b c x : B} (p : a ⟶ b) (q : b ⟶ c) {r : c ⟶ a} {r' : a ⟶ c} (η : 𝟙 c ⟶ r ≫ r')
    (δ : p ≫ (q ≫ r) ⟶ 𝟙 a) {K K' : c ⟶ x} (κ : K ⟶ K') :
    p ◁ (q ◁ κ) ≫ bigSqTailCell p q η δ K' = bigSqTailCell p q η δ K ≫ r' ◁ κ := by
  unfold bigSqTailCell
  calc p ◁ (q ◁ κ) ≫ (𝟙 _ ⊗≫ p ◁ (q ◁ (η ▷ K')) ⊗≫ δ ▷ (r' ≫ K') ⊗≫ 𝟙 (r' ≫ K'))
      = 𝟙 _ ⊗≫ p ◁ (q ◁ (𝟙 c ◁ κ ≫ η ▷ K')) ⊗≫ δ ▷ (r' ≫ K') ⊗≫ 𝟙 (r' ≫ K') := by bicategory
    _ = 𝟙 _ ⊗≫ p ◁ (q ◁ (η ▷ K ≫ (r ≫ r') ◁ κ)) ⊗≫ δ ▷ (r' ≫ K') ⊗≫ 𝟙 (r' ≫ K') := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ p ◁ (q ◁ (η ▷ K)) ⊗≫ ((p ≫ (q ≫ r)) ◁ (r' ◁ κ) ≫ δ ▷ (r' ≫ K')) ⊗≫ 𝟙 (r' ≫ K') := by bicategory
    _ = 𝟙 _ ⊗≫ p ◁ (q ◁ (η ▷ K)) ⊗≫ (δ ▷ (r' ≫ K) ≫ 𝟙 a ◁ (r' ◁ κ)) ⊗≫ 𝟙 (r' ≫ K') := by rw [whisker_exchange]
    _ = (𝟙 _ ⊗≫ p ◁ (q ◁ (η ▷ K)) ⊗≫ δ ▷ (r' ≫ K) ⊗≫ 𝟙 (r' ≫ K)) ≫ r' ◁ κ := by bicategory

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The re-merge of `U_A ⊗ (E* ⊙ F)` behind the unit of `R`: `(U_A ⊗ E*) ⊙ ((U_A ⊗ F) ⊙ R_A) ⟹ (U_A ⊗ (E* ⊙ F)) ⊙ R_A`. -/
abbrev bigSqKappa (F : d.dual ⊗ A ⟶ unitObj B) :
    (𝟙 A ⊗ₘ d.evDual) ≫ sinkFrame d F ⟶ (𝟙 A ⊗ₘ (d.evDual ≫ F)) ≫ runit A :=
  (α_ (𝟙 A ⊗ₘ d.evDual) (𝟙 A ⊗ₘ F) (runit A)).inv ≫ (tensorLeftComp A d.evDual F).hom ▷ runit A

/-- The tail of the column's own composite at a frame `K : A ⊗ I ⟶ A`: the unit of `R ⊣ R•` after `P ⊙ (U_A ⊗ E)`, then `△_A⁻¹` on
`P ⊙ Q ≅ T_A`. -/
abbrev bigSqTail (K : A ⊗ unitObj B ⟶ A) : d.splitP ≫ ((𝟙 A ⊗ₘ d.ev) ≫ K) ⟶ runitInv A ≫ K :=
  bigSqTailCell d.splitP (𝟙 A ⊗ₘ d.ev) (runitAdj A).unit (d.splitLeftIso.hom ≫ d.triangle.inv) K

/-- The column's own composite `sinkFrameOwn` followed by the reading of the frame as the scalar box: the second splitting of the tensorator
is undone. -/
theorem bigSq_srcOwn_frame (F : d.dual ⊗ A ⟶ unitObj B) :
    sinkFrameOwn d F ≫ (bigSqFrameScalar d F).hom =
      𝟙 _ ⊗≫ d.splitP ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ▷ runit A) ⊗≫
        d.splitP ◁ ((tensorLeftComp A d.ev (d.evDual ≫ F)).inv ▷ runit A) ⊗≫
        bigSqTail d ((𝟙 A ⊗ₘ (d.evDual ≫ F)) ≫ runit A) := by
  have hx := bigSqTailCell_natural d.splitP (𝟙 A ⊗ₘ d.ev) (runitAdj A).unit (d.splitLeftIso.hom ≫ d.triangle.inv)
    (bigSqKappa d F)
  calc sinkFrameOwn d F ≫ (bigSqFrameScalar d F).hom
      = 𝟙 _ ⊗≫ d.splitP ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ▷ runit A) ⊗≫
          d.splitP ◁ ((tensorLeftComp A d.ev (d.evDual ≫ F)).inv ▷ runit A) ⊗≫
          d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁ ((tensorLeftComp A d.evDual F).inv ▷ runit A)) ⊗≫
          (bigSqTail d ((𝟙 A ⊗ₘ d.evDual) ≫ sinkFrame d F) ≫ runitInv A ◁ bigSqKappa d F) := by
        unfold sinkFrameOwn bigSqFrameScalar bigSqTail bigSqTailCell
        dsimp only [sinkFrame, zigSinkFrame, splitLeftIso, Iso.trans_hom, Iso.symm_hom]
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.comp_whiskerRight,
          Bicategory.whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ d.splitP ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ▷ runit A) ⊗≫
          d.splitP ◁ ((tensorLeftComp A d.ev (d.evDual ≫ F)).inv ▷ runit A) ⊗≫
          d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁ ((tensorLeftComp A d.evDual F).inv ▷ runit A)) ⊗≫
          (d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁ bigSqKappa d F) ≫ bigSqTail d ((𝟙 A ⊗ₘ (d.evDual ≫ F)) ≫ runit A)) := by
        rw [hx]
    _ = 𝟙 _ ⊗≫ d.splitP ◁ ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ sinkUnitCell d F) ▷ runit A) ⊗≫
          d.splitP ◁ ((tensorLeftComp A d.ev (d.evDual ≫ F)).inv ▷ runit A) ⊗≫
          d.splitP ◁ ((𝟙 A ⊗ₘ d.ev) ◁
            (((tensorLeftComp A d.evDual F).inv ≫ (tensorLeftComp A d.evDual F).hom) ▷ runit A)) ⊗≫
          bigSqTail d ((𝟙 A ⊗ₘ (d.evDual ≫ F)) ≫ runit A) := by
        dsimp only [sinkFrame]
        simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]
        bicategory

/-- **The core identity**: inside the zigzag box, "the column's `C_E`, the scalar split off (`zigScalar`), `△_A⁻¹`" is `bigSqMerge`
(`△*_A` then `ε_P`, then the frame read as the scalar box). From `sinkFrameOwn_eq_squarePC` and `bigSq_srcOwn_frame`; the rest is coherence. -/
theorem bigSqMerge_eq_core (F : d.dual ⊗ A ⟶ unitObj B) :
    ShadowEvents.zigSinkMap (⟨d.dual, d.coev, F⟩ : ShadowEvents A) (sinkUnitCell d F) ≫
        (Cattrace.ScalarBox.zigScalar d.coev d.ev (d.evDual ≫ F)).hom ≫
        d.triangle.inv ▷ Cattrace.ScalarBox.scalarBox (d.evDual ≫ F) ≫ (λ_ (Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ F))).hom =
      bigSqMerge d F := by
  have hη : (runitAdj A).unit = (Cattrace.ScalarBox.rUnit A).hom := rfl
  have hOwn : sinkFrameSquarePC d F = sinkFrameOwn d F := (sinkFrameOwn_eq_squarePC d F).symm
  unfold bigSqMerge
  rw [hOwn, bigSq_srcOwn_frame]
  unfold ShadowEvents.zigSinkMap Cattrace.ScalarBox.zigScalar bigSqZigSplit bigSqTail bigSqTailCell
  rw [hη]
  dsimp only [zigSinkFrame, sinkFrame, splitLeftIso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, bicategoricalIsoComp,
    MonoidalBicategory.triangleOneCell]
  simp only [Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.comp_whiskerRight]
  bicategory

/-- **The merger square of the left half** (the proposition `LeftMergerSquare`), proved with no hypothesis. -/
theorem leftMergerSquare : LeftMergerSquare d M N P := by
  have hcore : ShadowEvents.zigSinkMap (genSinkEvents d P) (genSinkUnit d P) ≫
        (Cattrace.ScalarBox.zigScalar d.coev d.ev (d.evDual ≫ genSink d P)).hom ≫
        d.triangle.inv ▷ Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P) ≫
        (λ_ (Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ genSink d P))).hom =
      bigSqMerge d (genSink d P) := bigSqMerge_eq_core d (genSink d P)
  have hA : (α_ N d.T M).hom ≫ N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom) =
      (N ◁ d.triangle.inv ≫ (ρ_ N).hom) ▷ M := by
    bicategory
  have hB : N ◁ (ShadowEvents.zigSinkMap (genSinkEvents d P) (genSinkUnit d P) ▷ M) ≫
        (N ◁ ((Cattrace.ScalarBox.zigScalar d.coev d.ev (d.evDual ≫ genSink d P)).hom ▷ M ≫
            (α_ d.T (Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P)) M).hom) ≫
          (α_ N d.T (Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P) ≫ M)).inv) ≫
        (N ◁ d.triangle.inv ≫ (ρ_ N).hom) ▷ (Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P) ≫ M) =
      N ◁ (bigSqMerge d (genSink d P) ▷ M) := by
    rw [← hcore]
    bicategory
  have h34 : d.sh.map (α_ N d.T M).hom ▷ (d.evDual ≫ genSink d P) ≫
        d.sh.map (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ (d.evDual ≫ genSink d P) =
      d.sh.map ((N ◁ d.triangle.inv ≫ (ρ_ N).hom) ▷ M) ▷ (d.evDual ≫ genSink d P) := by
    rw [← Bicategory.comp_whiskerRight, ← CategoryTheory.Functor.map_comp, hA]
  have hnat := Cattrace.ScalarBox.scBox_natural_left d.coev d.ev (d.evDual ≫ genSink d P) (N ◁ d.triangle.inv ≫ (ρ_ N).hom) M
  have hB' : d.sh.map (N ◁ (ShadowEvents.zigSinkMap (genSinkEvents d P) (genSinkUnit d P) ▷ M)) ≫
        d.sh.map (N ◁ ((Cattrace.ScalarBox.zigScalar d.coev d.ev (d.evDual ≫ genSink d P)).hom ▷ M ≫
            (α_ d.T (Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P)) M).hom) ≫
          (α_ N d.T (Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P) ≫ M)).inv) ≫
        d.sh.map ((N ◁ d.triangle.inv ≫ (ρ_ N).hom) ▷ (Cattrace.ScalarBox.scalarBox (d.evDual ≫ genSink d P) ≫ M)) =
      d.sh.map (N ◁ (bigSqMerge d (genSink d P) ▷ M)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hB]
  exact bigSq_merger_chase h34 hnat hB'

end TwoDualizableData

end Cattrace
