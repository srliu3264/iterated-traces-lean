import Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTail
import Cattrace.Bicategory.Monoidal.Weak.TensorRightTailCounit
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Basic
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The cell `ρ` in its sink-slot form, from the braided zigzag at a scalar-tailed sink

Four theorems and one cell, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). `d : TwoDualizableData A` and `M P : A ⟶ A`.

* `rhoSinkSlot_of_scalarTail d M P (hST : ZigzagBraidedScalarTail d.evDual d.coevDual (shWord d M)) : RhoSinkSlot d M P`. The
  conclusion is the proposition of `Cattrace.Paper.UmbraSquareBWeak.RightPullbackOfSquares`, unchanged: `bigSqRho d M P = bigSqRhoSink d M P`;
  `bigSqRho` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) is `bigSqDropBr d` on the first factor, a unitor, `bigSqXiBA d P M` and
  the zigzag isomorphism of the upper events `upperEventsSnk d (lambdaEshRest d M)`. The hypothesis is the proposition of
  `Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTail` at the pair `(d.evDual, d.coevDual)` and the scalar
  `shWord d M`: the braided zigzag `Cattrace.ZigzagBraided.zigzagBraided` at a sink followed by a scalar, through the braided zigzag at the sink alone,
  the swap `bigSqBoxSwapZeta` and `Cattrace.ScalarBox.zigScalar`.
* `bigSqSinkHeadPC d M : d.coevDual ≫ shWord d M ⟶ lambdaEshRest d M` — the 2-cell at the head of the sink: an associator, `d.coevCounit`, a
  unitor.
* `rhoSinkSlot_assembly_abs` — over an arbitrary bicategory (Mathlib only): the assembly, a 2-cell of the first factor against the cells of the
  rest (one interchange), given the core.
* `rhoSinkSlot_core_abs` — over an arbitrary bicategory: the core, without `P`, from the cancellation `hΔ` of two triangle cells, the texts of
  the cells, a right triangle identity `htri`, a slot identity `htens`, the naturality `hnat` of the braided zigzag in its sink and
  the braided zigzag at a scalar-tailed sink `hST`. One interchange, then `rhoSinkSlot_tailCore_abs`.
* `rhoSinkSlot_tailCore_abs` — over an arbitrary bicategory: in front of the tail of an upper zigzag, "split, insert `a ⊙ a•`, then the counit"
  is "contract `L ⊙ L•`, merge, then `ξ`". Two interchanges.

**The class.** The statements about `d` bind `SymmetricMonoidalBicategoryWeak`.

**Proof.** `rhoSinkSlot_assembly_abs`, then `rhoSinkSlot_core_abs` with: `hΔ` the landed `triangleStarInv_comp_triangleStar`
(`Cattrace.Bicategory.Monoidal.TriangleStar`); the text of the counit, `adjP_counit_eq_own d`; `htri` the right triangle identity
`(assocAdj A A* A).right_triangle` of the adjoint equivalence of the associator; `htens` from `tensorRight_map₂_tailCounit`
(`Cattrace.Bicategory.Monoidal.Weak.TensorRightTailCounit`); `hnat` from `Cattrace.ZigzagBraided.zigzagBraided_natural_snk` at the 2-cell
`bigSqSinkHeadPC d M` of the sink; `hST` the hypothesis.

**Source.** No document states it; it is used in `Cattrace.Paper.UmbraSquareBWeak.Leaves.ZigzagBraidedScalarTailProof`, which
removes the hypothesis.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas (any bicategory) -/

/-- The mirror of `openLoSourceSlot_core_abs` (any bicategory): in front of the tail `a• ⊙ (F ⊗ U) ⊙ L` of an upper zigzag, "split `us` as
`c1 ⊙ f1` (`τ1`), insert `a ⊙ a•` (`uA`), then `ε_P` = (`εL`, `κ`, `cA`)" is "contract `L ⊙ L•` (`εL`), merge (`τ2`), then `ξ`", given
the right triangle identity `htri` of `(uA, cA)` and the slot identity `htens`. Two interchanges. -/
theorem rhoSinkSlot_tailCore_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia y w' : B'}
    {Ri : x ⟶ xi} {es : xi ⟶ w'} {ai : w' ⟶ y} {cs1 : y ⟶ ia} {L : ia ⟶ x} {Li : x ⟶ ia}
    {us : ia ⟶ ia} {c1 : ia ⟶ y} {a : y ⟶ w'} {f1 : y ⟶ ia} {csf1 : y ⟶ ia}
    (τ1 : us ⟶ c1 ≫ f1) (uA : 𝟙 y ⟶ a ≫ ai) (cA : ai ≫ a ⟶ 𝟙 w')
    (εL : L ≫ Li ⟶ 𝟙 ia) (κ : cs1 ≫ c1 ⟶ 𝟙 y) (τ2 : cs1 ≫ us ⟶ csf1) (ξ : csf1 ⟶ f1)
    (htri : ai ◁ uA ≫ (α_ ai a ai).inv ≫ cA ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv)
    (htens : τ2 ≫ ξ = cs1 ◁ τ1 ≫ (α_ cs1 c1 f1).inv ≫ κ ▷ f1 ≫ (λ_ f1).hom) :
    (Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ◁ (Li ◁ (τ1 ▷ L) ⊗≫ (Li ≫ c1) ◁ (uA ▷ (f1 ≫ L)) ⊗≫
          𝟙 ((Li ≫ (c1 ≫ a)) ≫ (ai ≫ (f1 ≫ L)))) ⊗≫
        (Ri ≫ es) ◁ ((𝟙 ((ai ≫ (cs1 ≫ L)) ≫ ((Li ≫ c1) ≫ a)) ⊗≫ ai ◁ (cs1 ◁ εL ▷ c1) ▷ a ⊗≫
          ai ◁ κ ▷ a ⊗≫ cA) ▷ (ai ≫ (f1 ≫ L))) ⊗≫ 𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L)))) =
      (𝟙 ((Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ≫ (Li ≫ (us ≫ L))) ⊗≫
          Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ (τ2 ▷ L)))) ≫
        Ri ◁ (es ◁ (ai ◁ (ξ ▷ L))) := by
  have hR : (𝟙 ((Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ≫ (Li ≫ (us ≫ L))) ⊗≫
          Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ (τ2 ▷ L)))) ≫
        Ri ◁ (es ◁ (ai ◁ (ξ ▷ L))) =
      𝟙 _ ⊗≫ Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ ((τ2 ≫ ξ) ▷ L))) := by
    bicategory
  rw [hR, htens]
  calc _ = 𝟙 _ ⊗≫ (Ri ≫ (es ≫ (ai ≫ cs1))) ◁ ((L ≫ Li) ◁ ((τ1 ⊗≫ c1 ◁ uA ▷ f1 ⊗≫ 𝟙 ((c1 ≫ a) ≫ (ai ≫ f1))) ▷ L) ≫
            εL ▷ (((c1 ≫ a) ≫ (ai ≫ f1)) ≫ L)) ⊗≫
          (Ri ≫ (es ≫ ai)) ◁ (κ ▷ (a ≫ (ai ≫ (f1 ≫ L)))) ⊗≫ (Ri ≫ es) ◁ (cA ▷ (ai ≫ (f1 ≫ L))) ⊗≫
          𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (Ri ≫ (es ≫ (ai ≫ cs1))) ◁ (εL ▷ (us ≫ L) ≫
            𝟙 ia ◁ ((τ1 ⊗≫ c1 ◁ uA ▷ f1 ⊗≫ 𝟙 ((c1 ≫ a) ≫ (ai ≫ f1))) ▷ L)) ⊗≫
          (Ri ≫ (es ≫ ai)) ◁ (κ ▷ (a ≫ (ai ≫ (f1 ≫ L)))) ⊗≫ (Ri ≫ es) ◁ (cA ▷ (ai ≫ (f1 ≫ L))) ⊗≫
          𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ ((cs1 ◁ τ1) ▷ L))) ⊗≫
          (Ri ≫ (es ≫ ai)) ◁ ((cs1 ≫ c1) ◁ (uA ▷ (f1 ≫ L)) ≫ κ ▷ ((a ≫ ai) ≫ (f1 ≫ L))) ⊗≫
          (Ri ≫ es) ◁ (cA ▷ (ai ≫ (f1 ≫ L))) ⊗≫ 𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L)))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ ((cs1 ◁ τ1) ▷ L))) ⊗≫
          (Ri ≫ (es ≫ ai)) ◁ (κ ▷ (𝟙 y ≫ (f1 ≫ L)) ≫ 𝟙 y ◁ (uA ▷ (f1 ≫ L))) ⊗≫
          (Ri ≫ es) ◁ (cA ▷ (ai ≫ (f1 ≫ L))) ⊗≫ 𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L)))) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ ((cs1 ◁ τ1) ▷ L))) ⊗≫
          (Ri ≫ (es ≫ ai)) ◁ (κ ▷ (f1 ≫ L)) ⊗≫
          (Ri ≫ es) ◁ ((ai ◁ uA ≫ (α_ ai a ai).inv ≫ cA ▷ ai) ▷ (f1 ≫ L)) ⊗≫ 𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L)))) := by
        bicategory
    _ = _ := by
        rw [htri]
        bicategory

/-- **The `P`-free core of `RhoSinkSlot`** (any bicategory): `drop ; bigSqOpenUp ; ζ₁ = zigScalar⁻¹ ; Z(P_C in the sink)`, from the cancellation
`hΔ` of the two dual triangles, the texts of the cells (`hTS`, `hδ`, `hSPLIT`, `hεP`, `hZTSi`), the right triangle identity (`htri`), the
slot identity (`htens`), the naturality of ζ in its sink (`hnat`) and ζ at a scalar-tailed sink (`hST`). One interchange, then
`rhoSinkSlot_tailCore_abs`. -/
theorem rhoSinkSlot_core_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia y w' : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {ts : xi ⟶ xi} {es : xi ⟶ w'} {ai : w' ⟶ y} {a : y ⟶ w'} {cs1 : y ⟶ ia}
    {c1 : ia ⟶ y} {f1 : y ⟶ ia} {L : ia ⟶ x} {Li : x ⟶ ia} {us : ia ⟶ ia} {csf1 : y ⟶ ia}
    {Zh Zt Zl Zlt : x ⟶ x}
    (ζ0 : Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L))) ≅ Zh)
    (TSi : (((Ri ≫ es) ≫ ai) ≫ cs1) ≫ L ≅ Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L))))
    (Δs : 𝟙 x ⟶ (((Ri ≫ es) ≫ ai) ≫ cs1) ≫ L) (Δsi : (((Ri ≫ es) ≫ ai) ≫ cs1) ≫ L ⟶ 𝟙 x)
    (SWZ : Ri ≫ (ts ≫ R) ≅ Li ≫ (us ≫ L))
    (SPLIT : Li ≫ (us ≫ L) ⟶ (Li ≫ (c1 ≫ a)) ≫ (ai ≫ (f1 ≫ L)))
    (δ : (Li ≫ c1) ≫ a ⟶ Ri ≫ es) (εP : (ai ≫ (cs1 ≫ L)) ≫ ((Li ≫ c1) ≫ a) ⟶ 𝟙 w')
    (ζ1 : Ri ≫ (es ≫ (ai ≫ (f1 ≫ L))) ≅ Zl) (ζt : Ri ≫ (es ≫ (ai ≫ (csf1 ≫ L))) ≅ Zlt)
    (ZTS : Ri ≫ (es ≫ (ai ≫ (csf1 ≫ L))) ≅ (Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ≫ (Li ≫ (us ≫ L)))
    (ZS : Zt ≅ Zh ≫ (Ri ≫ (ts ≫ R))) (ZSM : Zt ⟶ Zl) (LMS0 : Zt ⟶ Zlt) (LMS1 : Zlt ⟶ Zl)
    (τ1 : us ⟶ c1 ≫ f1) (uA : 𝟙 y ⟶ a ≫ ai) (cA : ai ≫ a ⟶ 𝟙 w')
    (εL : L ≫ Li ⟶ 𝟙 ia) (κ : cs1 ≫ c1 ⟶ 𝟙 y) (τ2 : cs1 ≫ us ⟶ csf1) (ξ : csf1 ⟶ f1)
    (hΔ : Δsi ≫ Δs = 𝟙 _)
    (hTS : TSi.inv = 𝟙 (Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ⊗≫ 𝟙 ((((Ri ≫ es) ≫ ai) ≫ cs1) ≫ L))
    (hδ : δ = (λ_ ((Li ≫ c1) ≫ a)).inv ≫ Δs ▷ ((Li ≫ c1) ≫ a) ⊗≫ (Ri ≫ es) ◁ εP ⊗≫ 𝟙 (Ri ≫ es))
    (hSPLIT : SPLIT = Li ◁ (τ1 ▷ L) ⊗≫ (Li ≫ c1) ◁ (uA ▷ (f1 ≫ L)) ⊗≫
          𝟙 ((Li ≫ (c1 ≫ a)) ≫ (ai ≫ (f1 ≫ L))))
    (hεP : εP = 𝟙 ((ai ≫ (cs1 ≫ L)) ≫ ((Li ≫ c1) ≫ a)) ⊗≫ ai ◁ (cs1 ◁ εL ▷ c1) ▷ a ⊗≫ ai ◁ κ ▷ a ⊗≫ cA)
    (hZTSi : ZTS.inv = 𝟙 ((Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ≫ (Li ≫ (us ≫ L))) ⊗≫
          Ri ◁ (es ◁ (ai ◁ (cs1 ◁ (εL ▷ (us ≫ L))))) ⊗≫ Ri ◁ (es ◁ (ai ◁ (τ2 ▷ L))))
    (htri : ai ◁ uA ≫ (α_ ai a ai).inv ≫ cA ▷ ai = (ρ_ ai).hom ≫ (λ_ ai).inv)
    (htens : τ2 ≫ ξ = cs1 ◁ τ1 ≫ (α_ cs1 c1 f1).inv ≫ κ ▷ f1 ≫ (λ_ f1).hom)
    (hnat : Ri ◁ (es ◁ (ai ◁ (ξ ▷ L))) ≫ ζ1.hom = ζt.hom ≫ LMS1)
    (hST : ζt.hom = ZTS.hom ≫ (Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ◁ SWZ.inv ≫ ζ0.hom ▷ (Ri ≫ (ts ≫ R)) ≫ ZS.inv ≫ LMS0)
    (hZSM : ZSM = LMS0 ≫ LMS1) :
    (ζ0.inv ≫ TSi.inv ≫ Δsi) ▷ (Ri ≫ (ts ≫ R)) ≫ (λ_ (Ri ≫ (ts ≫ R))).hom ≫
        (SWZ.hom ≫ SPLIT ≫ (α_ Li c1 a).symm.hom ▷ (ai ≫ (f1 ≫ L)) ≫ δ ▷ (ai ≫ (f1 ≫ L)) ≫
          (α_ Ri es (ai ≫ (f1 ≫ L))).hom) ≫ ζ1.hom = ZS.inv ≫ ZSM := by
  have hcore := rhoSinkSlot_tailCore_abs (Ri := Ri) (es := es) (L := L) (Li := Li) τ1 uA cA εL κ τ2 ξ htri htens
  rw [← hSPLIT, ← hεP, ← hZTSi] at hcore
  rw [hδ, hTS]
  calc _ = ζ0.inv ▷ (Ri ≫ (ts ≫ R)) ⊗≫
          (Δsi ▷ (Ri ≫ (ts ≫ R)) ≫ 𝟙 x ◁ (SWZ.hom ≫ SPLIT ≫ (α_ Li c1 a).symm.hom ▷ (ai ≫ (f1 ≫ L)))) ⊗≫
          Δs ▷ (((Li ≫ c1) ≫ a) ≫ (ai ≫ (f1 ≫ L))) ⊗≫ (Ri ≫ es) ◁ (εP ▷ (ai ≫ (f1 ≫ L))) ⊗≫ ζ1.hom := by
        simp only [Iso.symm_hom]
        bicategory
    _ = ζ0.inv ▷ (Ri ≫ (ts ≫ R)) ⊗≫
          ((((Ri ≫ es) ≫ ai) ≫ cs1) ≫ L) ◁ (SWZ.hom ≫ SPLIT ≫ (α_ Li c1 a).symm.hom ▷ (ai ≫ (f1 ≫ L))) ⊗≫
          (Δsi ≫ Δs) ▷ (((Li ≫ c1) ≫ a) ≫ (ai ≫ (f1 ≫ L))) ⊗≫ (Ri ≫ es) ◁ (εP ▷ (ai ≫ (f1 ≫ L))) ⊗≫ ζ1.hom := by
        rw [← whisker_exchange]
        simp only [Iso.symm_hom]
        bicategory
    _ = ζ0.inv ▷ (Ri ≫ (ts ≫ R)) ≫ (Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ◁ SWZ.hom ≫
          ((Ri ≫ (es ≫ (ai ≫ (cs1 ≫ L)))) ◁ SPLIT ⊗≫ (Ri ≫ es) ◁ (εP ▷ (ai ≫ (f1 ≫ L))) ⊗≫
            𝟙 (Ri ≫ (es ≫ (ai ≫ (f1 ≫ L))))) ≫ ζ1.hom := by
        rw [hΔ]
        simp only [Iso.symm_hom]
        bicategory
    _ = _ := by
        rw [hcore, Category.assoc, hnat, hST, hZSM]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc,
          Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The assembly of `RhoSinkSlot` (any bicategory): a 2-cell `drop` of the first factor against the cells `mU`, `sbn` of the rest (one
interchange), given the `P`-free core `hA`. -/
theorem rhoSinkSlot_assembly_abs {B' : Type u} [Bicategory.{w, v} B'] {x : B'}
    {Zh Zt Zl Zu Pb ZG box : x ⟶ x}
    (drop : Zh ⟶ 𝟙 x) (mU : ZG ⟶ box) (sbn : box ≫ Pb ≅ Pb ≫ box) (ou : box ⟶ Zu) (z1 : Zu ⟶ Zl)
    (ZS : Zt ≅ Zh ≫ box) (ZSM : Zt ⟶ Zl)
    (hA : drop ▷ box ≫ (λ_ box).hom ≫ ou ≫ z1 = ZS.inv ≫ ZSM) :
    drop ▷ (Pb ≫ ZG) ≫ (λ_ (Pb ≫ ZG)).hom ≫ (Pb ◁ mU ≫ sbn.inv ≫ ou ▷ Pb) ≫ z1 ▷ Pb =
      Zh ◁ (Pb ◁ mU) ≫ (whiskerRightIso ZS Pb ≪≫ α_ Zh box Pb ≪≫ whiskerLeftIso Zh sbn).inv ≫ ZSM ▷ Pb := by
  have hRHS : Zh ◁ (Pb ◁ mU) ≫ (whiskerRightIso ZS Pb ≪≫ α_ Zh box Pb ≪≫ whiskerLeftIso Zh sbn).inv ≫ ZSM ▷ Pb =
      Zh ◁ (Pb ◁ mU ≫ sbn.inv) ⊗≫ (ZS.inv ≫ ZSM) ▷ Pb := by
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  rw [hRHS, ← hA]
  calc _ = (drop ▷ (Pb ≫ ZG) ≫ 𝟙 x ◁ (Pb ◁ mU ≫ sbn.inv)) ⊗≫ (ou ≫ z1) ▷ Pb := by
        bicategory
    _ = (Zh ◁ (Pb ◁ mU ≫ sbn.inv) ≫ drop ▷ (box ≫ Pb)) ⊗≫ (ou ≫ z1) ▷ Pb := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M P : A ⟶ A)

/-- The 2-cell `P_C` at the head of the sink `C* ⊙ ⟨M⟩`: `C* ⊙ (C ⊙ X_M b E) ⟹ X_M b E` (an associator, `d.coevCounit`, a unitor);
`bigSqSinkPC d M` is `a ; b′ ◁ bigSqSinkHeadPC d M`. -/
def bigSqSinkHeadPC : d.coevDual ≫ shWord d M ⟶ lambdaEshRest d M :=
  (α_ d.coevDual d.coev (lambdaEshRest d M)).inv ≫ d.coevCounit ▷ lambdaEshRest d M ≫ (λ_ (lambdaEshRest d M)).hom

/-- **`ρ` in its sink-slot form, from ζ at a scalar-tailed sink**: `RhoSinkSlot d M P` follows from the braided
zigzag at a scalar-tailed sink, for the genuine upper pair
`(E*, C*)` and the scalar `⟨M⟩` (`ZigzagBraidedScalarTail`). Steps: `rhoSinkSlot_assembly_abs` (one interchange), `rhoSinkSlot_core_abs`
(`triangleStarInv_comp_triangleStar`, `adjP_counit_eq_own`, `(assocAdj A A* A).right_triangle`, `tensorRight_map₂_tailCounit`,
`zigzagBraided_natural_snk`). -/
theorem rhoSinkSlot_of_scalarTail
    (hST : ZigzagBraidedScalarTail d.evDual d.coevDual (shWord d M)) : RhoSinkSlot d M P := by
  have htri : assocInv A d.dual A ◁ (assocUnit A d.dual A).hom ≫
        (α_ (assocInv A d.dual A) (assoc A d.dual A) (assocInv A d.dual A)).inv ≫
        (assocAdj A d.dual A).counit ▷ assocInv A d.dual A =
      (ρ_ (assocInv A d.dual A)).hom ≫ (λ_ (assocInv A d.dual A)).inv := by
    rw [← (assocAdj A d.dual A).right_triangle]
    show _ = Bicategory.rightZigzag (assocUnit A d.dual A).hom (assocAdj A d.dual A).counit
    unfold Bicategory.rightZigzag
    bicategory
  have hL : (bigSqLUnit A).inv = (lunitInvAdj A).counit := rfl
  have hZSM : ShadowEvents.zigSinkMap (bigSqEvTail d M) (bigSqSinkPC d M) =
      Cattrace.ZigzagBraided.zbLoMapSnk (d.evDual ≫ braid d.dual A) (α_ (braid d.dual A) d.coevDual (shWord d M)).hom ≫
        Cattrace.ZigzagBraided.zbLoMapSnk (d.evDual ≫ braid d.dual A) (braid d.dual A ◁ bigSqSinkHeadPC d M) := by
    unfold ShadowEvents.zigSinkMap Cattrace.ZigzagBraided.zbLoMapSnk bigSqSinkPC bigSqSinkHeadPC
    rw [← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp,
      ← Bicategory.comp_whiskerRight, map₂_id_mkHom_comp]
  have hcore := rhoSinkSlot_core_abs
    (Ri := runitInv A) (R := runit A) (ts := 𝟙 A ⊗ₘ shWord d M) (es := 𝟙 A ⊗ₘ d.evDual)
    (ai := assocInv A d.dual A) (a := assoc A d.dual A) (cs1 := d.coevDual ⊗ₘ 𝟙 A) (c1 := d.coev ⊗ₘ 𝟙 A)
    (f1 := lambdaEshRest d M ⊗ₘ 𝟙 A) (L := lunit A) (Li := lunitInv A) (us := shWord d M ⊗ₘ 𝟙 A)
    (csf1 := (d.coevDual ≫ shWord d M) ⊗ₘ 𝟙 A)
    (Zh := (upperEvents d).braided.T) (Zt := (bigSqEvTail d M).T) (Zl := (upperEventsSnk d (lambdaEshRest d M)).braided.T)
    (Zlt := MonoidalBicategory.triangleOneCell (d.evDual ≫ braid d.dual A)
      (braid d.dual A ≫ (d.coevDual ≫ shWord d M)))
    (upperEvents d).zigzagIso (bigSqTStarIso d) d.triangleStar d.triangleStarInv
    (bigSqBoxSwapZeta A (shWord d M)) (bigSqBoxLeftSplit d.coev (lambdaEshRest d M)).hom
    (SaddleFrame.delta d) d.adjP.counit
    (upperEventsSnk d (lambdaEshRest d M)).zigzagIso (Cattrace.ZigzagBraided.zigzagBraided d.evDual (d.coevDual ≫ shWord d M))
    (bigSqZigTailScalarUp d.evDual d.coevDual (shWord d M))
    (Cattrace.ScalarBox.zigScalar (upperEvents d).braided.coev (upperEvents d).braided.ev (shWord d M))
    (ShadowEvents.zigSinkMap (bigSqEvTail d M) (bigSqSinkPC d M))
    (Cattrace.ZigzagBraided.zbLoMapSnk (d.evDual ≫ braid d.dual A) (α_ (braid d.dual A) d.coevDual (shWord d M)).hom)
    (Cattrace.ZigzagBraided.zbLoMapSnk (d.evDual ≫ braid d.dual A) (braid d.dual A ◁ bigSqSinkHeadPC d M))
    (tensorRightComp d.coev (lambdaEshRest d M) A).inv (assocUnit A d.dual A).hom (assocAdj A d.dual A).counit
    (lunitInvAdj A).counit
    ((tensorRightComp d.coevDual d.coev A).hom ≫ (tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 (𝟙 A)) ≫
      ((tensorFun B).mapId (A ⊗ d.dual, A)).hom)
    (tensorRightComp d.coevDual (shWord d M) A).hom
    ((tensorFun B).map₂ (bigSqSinkHeadPC d M ×ₘ 𝟙 (𝟙 A)))
    d.triangleStarInv_comp_triangleStar ?hTS ?hδ ?hSPLIT ?hεP ?hZTSi htri
    (tensorRight_map₂_tailCounit d.coevCounit (lambdaEshRest d M) A)
    (Cattrace.ZigzagBraided.zigzagBraided_natural_snk d.evDual (bigSqSinkHeadPC d M))
    (congrArg Iso.hom hST) hZSM
  case hTS =>
    unfold bigSqTStarIso bicategoricalIso
    bicategory
  case hδ =>
    simp only [SaddleFrame.delta, splitRightIso, Iso.trans_inv, Iso.symm_inv]
    bicategory
  case hSPLIT =>
    simp only [bigSqBoxLeftSplit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  case hεP =>
    exact adjP_counit_eq_own d
  case hZTSi =>
    rw [← hL]
    simp only [bigSqZigTailScalarUp, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_inv]
    bicategory
  exact rhoSinkSlot_assembly_abs (bigSqDropBr d) (bigSqMergeUp d M) (Cattrace.ScalarBox.scalarBoxNat P (shWord d M)) (bigSqOpenUp d M)
    (upperEventsSnk d (lambdaEshRest d M)).zigzagIso.hom
    (Cattrace.ScalarBox.zigScalar (upperEvents d).braided.coev (upperEvents d).braided.ev (shWord d M))
    (ShadowEvents.zigSinkMap (bigSqEvTail d M) (bigSqSinkPC d M)) hcore

end TwoDualizableData

end Cattrace
