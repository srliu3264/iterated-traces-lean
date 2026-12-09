import Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares
import Cattrace.Paper.UmbraSquareBWeak.Leaves.BoxSwapNatural
import Cattrace.Bicategory.Monoidal.Weak.TensorRightHeadCounit
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.FrameDerivation

/-!
# The lower opening of the scalar box is its opening followed by the source cell in the source slot

Three theorems, proved, no `sorry` (proved by SHEAF G4 hand RF, 2026-12-02). `d : TwoDualizableData A` and `P : A ⟶ A`.

* `openLoSourceSlot d P : OpenLoSourceSlot d P` — the proposition of `Cattrace.Paper.UmbraSquareBWeak.LeftSecondMergerOfSquares`, unchanged:
  `bigSqOpenLo d P = (bigSqOp d (d.evDual ≫ genSink d P)).hom ≫ ShadowEvents.zigSourceMap (bigSqEvHead d P) (bigSqSrcPC d P)`.
  Left: the lower opening `bigSqOpenLo d P` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) of the scalar box at the scalar
  `d.evDual ≫ genSink d P` — the re-bracketing `bigSqScalarLoIso` of the scalar, the swap `bigSqBoxSwap`, the split `bigSqBoxLeftSplit`,
  the cell `SaddleFrame.deltaO d` and a re-bracketing. Right: the opening `bigSqOp d s` of the scalar box at a scalar `s` — the swap, the
  triangle `d.triangle` behind the head, the merge `bigSqZigHeadScalar` inverted — followed by the zigzag on the source cell
  `bigSqSrcPC d P` (`ShadowEvents.zigSourceMap`).
* `openLoSourceSlot_abs`, `openLoSourceSlot_core_abs` — the formal content over an arbitrary bicategory (Mathlib only), with the facts as
  hypotheses: the naturality of the swap (`hSW`), the texts of the split, of `deltaO`, of the counit and of the merge (`hSPLIT`,
  `hδ`, `hεP`, `hZHi`), a triangle identity (`htri`) and a slot identity (`htens`). Three interchanges in all.

**The class.** `openLoSourceSlot` binds `SymmetricMonoidalBicategoryWeak`.

**Proof.** `openLoSourceSlot_abs`, with its hypotheses closed as follows. `hSW`: `bigSqBoxSwap_natural`
(`Cattrace.Paper.UmbraSquareBWeak.Leaves.BoxSwapNatural`) — the re-bracketing of the scalar passes the swap. `hεP`:
`adjP_counit_eq_own d` (`Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`), the counit of the adjunction `d.adjP` in its own cells. `htri`:
the triangle identity `(assocAdj A A* A).left_triangle` of the adjoint equivalence of the associator — an axiom of the monoidal
bicategory, not a zigzag identity of `d`. `htens`: `tensorRight_map₂_headCounit`
(`Cattrace.Bicategory.Monoidal.Weak.TensorRightHeadCounit`) — the tensorator split followed by the counit under `− ⊗ U_A` is
the tensorator merge followed by the slot on `bigSqSrcPC`. `hSPLIT`, `hδ`, `hZHi`: by unfolding the cells. The triangle `d.triangle` enters
each side once — through `deltaO` on the left (`hδ`), through `bigSqOp` on the right — and is carried across the swap and the split by one
interchange.

**Source.** No document states it; it is used in the assembly of the route (a later module).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas (any bicategory) -/

/-- The core of `OpenLoSourceSlot` (any bicategory): "split `us'` as `g1 ⊙ cs1` (`τ1`), insert `a ⊙ a•` (`uA`), then
`ε_P` = (`εL`, `κ`, `cA`)" is "contract `L ⊙ L•` (`εL`), merge (`τ2`), then `ξ`", given the triangle identity `htri` of `(uA, cA)` and the
slot identity `htens`. Two interchanges. -/
theorem openLoSourceSlot_core_abs {B' : Type u} [Bicategory.{w, v} B'] {x ia y w' : B'}
    {Li : x ⟶ ia} {L : ia ⟶ x} {us us' : ia ⟶ ia} {g1 : ia ⟶ y} {cs1 : y ⟶ ia} {c1 : ia ⟶ y}
    {a : y ⟶ w'} {ai : w' ⟶ y} {q : w' ⟶ x} {sc1 : ia ⟶ y}
    (m2 : us ⟶ us') (τ1 : us' ⟶ g1 ≫ cs1) (uA : 𝟙 y ⟶ a ≫ ai) (cA : ai ≫ a ⟶ 𝟙 w')
    (εL : L ≫ Li ⟶ 𝟙 ia) (κ : cs1 ≫ c1 ⟶ 𝟙 y) (τ2 : us ≫ c1 ⟶ sc1) (ξ : sc1 ⟶ g1)
    (htri : uA ▷ a ≫ (α_ a ai a).hom ≫ a ◁ cA = (λ_ a).hom ≫ (ρ_ a).inv)
    (htens : τ2 ≫ ξ = m2 ▷ c1 ≫ τ1 ▷ c1 ≫ (α_ g1 cs1 c1).hom ≫ g1 ◁ κ ≫ (ρ_ g1).hom) :
    (Li ◁ (m2 ▷ L) ≫ (Li ◁ (τ1 ▷ L) ⊗≫ (Li ≫ g1) ◁ (uA ▷ (cs1 ≫ L)) ⊗≫
          𝟙 ((Li ≫ (g1 ≫ a)) ≫ (ai ≫ (cs1 ≫ L))))) ▷ (Li ≫ (c1 ≫ (a ≫ q))) ⊗≫
        (Li ≫ (g1 ≫ a)) ◁ ((𝟙 ((ai ≫ (cs1 ≫ L)) ≫ ((Li ≫ c1) ≫ a)) ⊗≫ ai ◁ (cs1 ◁ εL ▷ c1) ▷ a ⊗≫
          ai ◁ κ ▷ a ⊗≫ cA) ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) =
      (𝟙 ((Li ≫ (us ≫ L)) ≫ (Li ≫ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫
          Li ◁ (τ2 ▷ (a ≫ q))) ≫ Li ◁ (ξ ▷ (a ≫ q)) := by
  have hR : (𝟙 ((Li ≫ (us ≫ L)) ≫ (Li ≫ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫
          Li ◁ (τ2 ▷ (a ≫ q))) ≫ Li ◁ (ξ ▷ (a ≫ q)) =
      𝟙 _ ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ ((τ2 ≫ ξ) ▷ (a ≫ q)) := by
    bicategory
  rw [hR, htens]
  calc _ = 𝟙 _ ⊗≫ Li ◁ (((m2 ≫ τ1) ⊗≫ g1 ◁ uA ▷ cs1 ⊗≫ 𝟙 ((g1 ≫ a) ≫ (ai ≫ cs1))) ▷ ((L ≫ Li) ≫ (c1 ≫ (a ≫ q))) ≫
            ((g1 ≫ a) ≫ (ai ≫ cs1)) ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫
          (Li ≫ ((g1 ≫ a) ≫ ai)) ◁ (κ ▷ (a ≫ q)) ⊗≫ (Li ≫ (g1 ≫ a)) ◁ (cA ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q))) ≫
            ((m2 ≫ τ1) ⊗≫ g1 ◁ uA ▷ cs1 ⊗≫ 𝟙 ((g1 ≫ a) ≫ (ai ≫ cs1))) ▷ (𝟙 ia ≫ (c1 ≫ (a ≫ q)))) ⊗≫
          (Li ≫ ((g1 ≫ a) ≫ ai)) ◁ (κ ▷ (a ≫ q)) ⊗≫ (Li ≫ (g1 ≫ a)) ◁ (cA ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ ((m2 ≫ τ1) ▷ (c1 ≫ (a ≫ q))) ⊗≫
          (Li ≫ g1) ◁ (uA ▷ ((cs1 ≫ c1) ≫ (a ≫ q)) ≫ (a ≫ ai) ◁ (κ ▷ (a ≫ q))) ⊗≫
          (Li ≫ (g1 ≫ a)) ◁ (cA ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        bicategory
    _ = 𝟙 _ ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ ((m2 ≫ τ1) ▷ (c1 ≫ (a ≫ q))) ⊗≫
          (Li ≫ g1) ◁ (𝟙 y ◁ (κ ▷ (a ≫ q)) ≫ uA ▷ (𝟙 y ≫ (a ≫ q))) ⊗≫
          (Li ≫ (g1 ≫ a)) ◁ (cA ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ ((m2 ≫ τ1) ▷ (c1 ≫ (a ≫ q))) ⊗≫
          (Li ≫ g1) ◁ (κ ▷ (a ≫ q)) ⊗≫
          (Li ≫ g1) ◁ ((uA ▷ a ≫ (α_ a ai a).hom ≫ a ◁ cA) ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        bicategory
    _ = _ := by
        rw [htri]
        bicategory

/-- **The formal content of `OpenLoSourceSlot`** (any bicategory): from the naturality of the swap (`hSW`), the texts of the split, of
`δ°`, of `ε_P` and of the merge (`hSPLIT`, `hδ`, `hεP`, `hZHi`), the triangle identity (`htri`) and the slot identity (`htens`). One
interchange (the triangle `Δ` against the swap and the split), then `openLoSourceSlot_core_abs`. -/
theorem openLoSourceSlot_abs {B' : Type u} [Bicategory.{w, v} B'] {x xi ia y w' : B'}
    {Ri : x ⟶ xi} {R : xi ⟶ x} {ts ts' : xi ⟶ xi}
    {Li : x ⟶ ia} {L : ia ⟶ x} {us us' : ia ⟶ ia} {g1 : ia ⟶ y} {cs1 : y ⟶ ia} {c1 : ia ⟶ y}
    {a : y ⟶ w'} {ai : w' ⟶ y} {q : w' ⟶ x} {sc1 : ia ⟶ y}
    (m : ts ⟶ ts') (m2 : us ⟶ us')
    (SW : Ri ≫ (ts ≫ R) ⟶ Li ≫ (us ≫ L)) (SW' : Ri ≫ (ts' ≫ R) ⟶ Li ≫ (us' ≫ L))
    (τ1 : us' ⟶ g1 ≫ cs1) (uA : 𝟙 y ⟶ a ≫ ai) (cA : ai ≫ a ⟶ 𝟙 w')
    (εL : L ≫ Li ⟶ 𝟙 ia) (κ : cs1 ≫ c1 ⟶ 𝟙 y) (τ2 : us ≫ c1 ⟶ sc1) (ξ : sc1 ⟶ g1)
    (Δ : 𝟙 x ⟶ Li ≫ (c1 ≫ (a ≫ q)))
    (SPLIT : Li ≫ (us' ≫ L) ⟶ (Li ≫ (g1 ≫ a)) ≫ (ai ≫ (cs1 ≫ L)))
    (δO : ai ≫ (cs1 ≫ L) ⟶ q) (εP : (ai ≫ (cs1 ≫ L)) ≫ ((Li ≫ c1) ≫ a) ⟶ 𝟙 w')
    (ZHi : (Li ≫ (us ≫ L)) ≫ (Li ≫ (c1 ≫ (a ≫ q))) ⟶ Li ≫ (sc1 ≫ (a ≫ q)))
    (hSW : Ri ◁ (m ▷ R) ≫ SW' = SW ≫ Li ◁ (m2 ▷ L))
    (hSPLIT : SPLIT = Li ◁ (τ1 ▷ L) ⊗≫ (Li ≫ g1) ◁ (uA ▷ (cs1 ≫ L)) ⊗≫
          𝟙 ((Li ≫ (g1 ≫ a)) ≫ (ai ≫ (cs1 ≫ L))))
    (hδ : δO = (ρ_ (ai ≫ (cs1 ≫ L))).inv ≫ (ai ≫ (cs1 ≫ L)) ◁ Δ ⊗≫ εP ▷ q ⊗≫ 𝟙 q)
    (hεP : εP = 𝟙 ((ai ≫ (cs1 ≫ L)) ≫ ((Li ≫ c1) ≫ a)) ⊗≫ ai ◁ (cs1 ◁ εL ▷ c1) ▷ a ⊗≫ ai ◁ κ ▷ a ⊗≫ cA)
    (hZHi : ZHi = 𝟙 ((Li ≫ (us ≫ L)) ≫ (Li ≫ (c1 ≫ (a ≫ q)))) ⊗≫ Li ◁ (us ◁ (εL ▷ (c1 ≫ (a ≫ q)))) ⊗≫
          Li ◁ (τ2 ▷ (a ≫ q)))
    (htri : uA ▷ a ≫ (α_ a ai a).hom ≫ a ◁ cA = (λ_ a).hom ≫ (ρ_ a).inv)
    (htens : τ2 ≫ ξ = m2 ▷ c1 ≫ τ1 ▷ c1 ≫ (α_ g1 cs1 c1).hom ≫ g1 ◁ κ ≫ (ρ_ g1).hom) :
    Ri ◁ (m ▷ R) ≫ SW' ≫ SPLIT ≫ (Li ≫ (g1 ≫ a)) ◁ δO ≫
        (α_ Li (g1 ≫ a) q ≪≫ whiskerLeftIso Li (α_ g1 a q)).hom =
      (SW ≫ (ρ_ (Li ≫ (us ≫ L))).inv ≫ (Li ≫ (us ≫ L)) ◁ Δ ≫ ZHi) ≫ Li ◁ (ξ ▷ (a ≫ q)) := by
  have hcore := openLoSourceSlot_core_abs m2 τ1 uA cA εL κ τ2 ξ (q := q) (L := L) (Li := Li) htri htens
  rw [← hSPLIT, ← hεP, ← hZHi] at hcore
  rw [reassoc_of% hSW, hδ]
  simp only [Category.assoc]
  congr 1
  calc _ = (ρ_ (Li ≫ (us ≫ L))).inv ≫ ((Li ◁ (m2 ▷ L) ≫ SPLIT) ▷ 𝟙 x ≫
            ((Li ≫ (g1 ≫ a)) ≫ (ai ≫ (cs1 ≫ L))) ◁ Δ) ⊗≫
          (Li ≫ (g1 ≫ a)) ◁ (εP ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom]
        bicategory
    _ = (ρ_ (Li ≫ (us ≫ L))).inv ≫ ((Li ≫ (us ≫ L)) ◁ Δ ≫
            (Li ◁ (m2 ▷ L) ≫ SPLIT) ▷ (Li ≫ (c1 ≫ (a ≫ q)))) ⊗≫
          (Li ≫ (g1 ≫ a)) ◁ (εP ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q))) := by
        rw [whisker_exchange]
    _ = (ρ_ (Li ≫ (us ≫ L))).inv ≫ (Li ≫ (us ≫ L)) ◁ Δ ≫
          ((Li ◁ (m2 ▷ L) ≫ SPLIT) ▷ (Li ≫ (c1 ≫ (a ≫ q))) ⊗≫
            (Li ≫ (g1 ≫ a)) ◁ (εP ▷ q) ⊗≫ 𝟙 (Li ≫ (g1 ≫ (a ≫ q)))) := by
        bicategory
    _ = _ := by rw [hcore]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (P : A ⟶ A)

/-- **`bigSqOpenLo` is `bigSqOp` followed by `bigSqSrcPC` in the source slot** — `OpenLoSourceSlot d P` holds. Steps: `bigSqBoxSwap_natural`,
`adjP_counit_eq_own`, the triangle identity `(assocAdj A A* A).left_triangle`, `tensorRight_map₂_headCounit`, three
interchanges (`openLoSourceSlot_abs`). -/
theorem openLoSourceSlot : OpenLoSourceSlot d P := by
  have htri : (assocUnit A d.dual A).hom ▷ assoc A d.dual A ≫
        (α_ (assoc A d.dual A) (assocInv A d.dual A) (assoc A d.dual A)).hom ≫
        assoc A d.dual A ◁ (assocAdj A d.dual A).counit =
      (λ_ (assoc A d.dual A)).hom ≫ (ρ_ (assoc A d.dual A)).inv := by
    rw [← (assocAdj A d.dual A).left_triangle]
    show _ = Bicategory.leftZigzag (assocUnit A d.dual A).hom (assocAdj A d.dual A).counit
    unfold Bicategory.leftZigzag
    bicategory
  have hL : (bigSqLUnit A).inv = (lunitInvAdj A).counit := rfl
  refine openLoSourceSlot_abs
    (Ri := runitInv A) (R := runit A) (Li := lunitInv A) (L := lunit A)
    (ts := 𝟙 A ⊗ₘ (d.evDual ≫ genSink d P)) (ts' := 𝟙 A ⊗ₘ (bigSqSrcLo d P ≫ d.coevDual))
    (us := (d.evDual ≫ genSink d P) ⊗ₘ 𝟙 A) (us' := (bigSqSrcLo d P ≫ d.coevDual) ⊗ₘ 𝟙 A)
    (g1 := bigSqSrcLo d P ⊗ₘ 𝟙 A) (cs1 := d.coevDual ⊗ₘ 𝟙 A) (c1 := d.coev ⊗ₘ 𝟙 A)
    (a := assoc A d.dual A) (ai := assocInv A d.dual A) (q := (𝟙 A ⊗ₘ d.ev) ≫ runit A)
    (sc1 := ((d.evDual ≫ genSink d P) ≫ d.coev) ⊗ₘ 𝟙 A)
    ((tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (bigSqScalarLoIso d P).hom))
    ((tensorFun B).map₂ ((bigSqScalarLoIso d P).hom ×ₘ 𝟙 (𝟙 A)))
    (bigSqBoxSwap A (d.evDual ≫ genSink d P)).hom (bigSqBoxSwap A (bigSqSrcLo d P ≫ d.coevDual)).hom
    (tensorRightComp (bigSqSrcLo d P) d.coevDual A).inv (assocUnit A d.dual A).hom (assocAdj A d.dual A).counit
    (lunitInvAdj A).counit
    ((tensorRightComp d.coevDual d.coev A).hom ≫ (tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 (𝟙 A)) ≫
      ((tensorFun B).mapId (A ⊗ d.dual, A)).hom)
    (tensorRightComp (d.evDual ≫ genSink d P) d.coev A).hom
    ((tensorFun B).map₂ (bigSqSrcPC d P ×ₘ 𝟙 (𝟙 A)))
    d.triangle.hom
    (bigSqBoxLeftSplit (bigSqSrcLo d P) d.coevDual).hom (SaddleFrame.deltaO d) d.adjP.counit
    (bigSqZigHeadScalar d.coev d.ev (d.evDual ≫ genSink d P)).inv
    (bigSqBoxSwap_natural A (bigSqScalarLoIso d P).hom) ?hSPLIT ?hδ ?hεP ?hZHi htri
    (tensorRight_map₂_headCounit (bigSqScalarLoIso d P).hom d.coevCounit A)
  case hSPLIT =>
    simp only [bigSqBoxLeftSplit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  case hδ =>
    simp only [SaddleFrame.deltaO, splitLeftIso, Iso.trans_inv]
    bicategory
  case hεP =>
    exact adjP_counit_eq_own d
  case hZHi =>
    rw [← hL]
    simp only [bigSqZigHeadScalar, bicategoricalIsoComp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Iso.refl_inv]
    bicategory

end TwoDualizableData

end Cattrace
