import Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm

/-!
# The right bridge from two named squares

Seven theorems, proved, no `sorry`, no definition (proved by SHEAF G4 hand TR2, 2026-12-02). The right bridge — the right column of
`big_square_weak` is the insertion of the two triangles, a re-bracketing and the right normal form — is proved from two propositions
taken as hypotheses.

## Notation

`B` is a weak symmetric monoidal bicategory; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the triangle
`△_A = d.triangle` into the zigzag 1-cell `T = d.T` (`Cattrace.Bicategory.Monoidal.Dualizable`), the triangle `△*_A = d.triangleStar`
(`Cattrace.Bicategory.Monoidal.TriangleStar`) into `T* = d.TStar` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`), the upper datum
`d.upperShadowDatum` (`Cattrace.Paper.ShadowEitherSide`) with its triangle `△°`, and `M N P : A ⟶ A`. `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩` are
`d.sh`, `d.dsh`, `d.csh`, `d.esh` (`Cattrace.Paper.PenumbraFunctorsB`). From `Cattrace.Paper.UmbraSquareBWeak.RightHalf`: the
raw upper events `upperEvents d` with their zigzag `Z°`, the generalized source `G = genSource d f`, the events `genSourceEvents d f = (A*, G, C*)`,
the scalar `⟨M⟩ = shWord d M`, `pre° = kappaCshHeadUp`. From `Cattrace.Paper.UmbraSquareBWeak.RightNormalForm`: `bigSqTStarIso d :
T* ≅ Z°`, `bigSqMergeFrameUp`, `rightNormalForm`. From `Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`: `bigSqIns d M N : M ⊙ N ⟹
M ⊙ (T ⊙ (N ⊙ T*))`, the insertion of `△_A` in front of `N` and of `△*_A` behind it. From
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`: the re-bracketing `bigSqSrcCompare d M N P : (M ⊙ (T ⊙ (N ⊙ T*))) ⊙ P ⟹
M ⊙ ((T ⊙ N) ⊙ (Z° ⊙ P))` and the proposition
`RightBridge d M N P`: the right column `⟨⟨a⟩ ; κ_csh(M, N ⊙ P) ; (⟨M⟩ ◁ θ'_{N,P}) ; γ_T ; λ_esh(P ⊙ N, M) ; ⟨a⟩⟩` of `big_square_weak`
equals `⟨⟨(bigSqIns d M N ▷ P) ; bigSqSrcCompare d M N P⟩ ; rightNormalForm d M N P ; ⟨a_{P,N,M}⟩⟩`.
`Γ° = ShadowEventsUpper.gammaUpper` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Upper`) is the raw upper rotation and
`ShadowEventsUpper.shMap` (`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural`) the closed upper word on 2-cells.

## The theorems

* `rightBridge_of_squares` — **the right bridge from the two squares**: given
  `hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P`
  (`Cattrace.Paper.UmbraSquareBWeak.RightHalfScalar`) and `hMerge : RightMergerSquare d M N P`
  (`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`), `RightBridge d M N P` holds.
* `kappaCshHeadUp_natural_right f χ` — `pre°` is natural in its second argument: for `χ : g ⟹ g'`,
  `⟨⟨f ◁ χ⟩ ; pre°(f, g') = pre°(f, g) ; sh°_{(G, C*)}(χ)`. Proof: `χ` passes the inverse tensorator by the landed
  `tensorRightComp_inv_natural_right` (`Cattrace.Paper.PenumbraMapsBNatural`) and the inverse syllepsis by the interchange law (Mathlib's
  `whisker_exchange`); the steps between are bicategorical coherence (the tactic `bicategory`).
* `bigSqIns_srcCompare` — the two insertions agree: `a_{M,N,P} ; (M ◁ (N ◁ ins △°)) ; (M ◁ (ins △_A ▷ (Z° ⊙ P)))`, the insertions of the
  right column (the triangle of the upper datum in front of `P`, then `△_A` in front of `N`), equals
  `(bigSqIns d M N ▷ P) ; bigSqSrcCompare d M N P`. `bigSqIns_srcCompare_aux` is the same with `△°` written as `△*_A` followed by
  `bigSqTStarIso`, which is what `upperShadowDatum_triangle_hom` says (`rfl`). Proof: one interchange (`whisker_exchange`), the
  definitions unfolded, bicategorical coherence.
* `shMap_upperEvents` — at `upperEvents d` the closed upper word on 2-cells is `d.dsh.map` (`rfl`).
* `bigSq_bridge_chase` (any category) — the formal chase: the associativity of `≫`.

## Proof of the bridge

`rightColumn_eq_mergerFirst` (`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`) gives the column with the merger inside the
zigzag box; that merger is the insertion of `△_A` followed by the merger in the frame (`bigSqMergeUp_eq_insert_mergeFrameUp`, the same
module, and the functoriality of `⟨⟨−⟩⟩`); the insertion `N ⟹ T ⊙ N`, a 2-cell of the first box, passes the raw upper rotation by the
landed `ShadowEventsUpper.gammaUpper_natural_left` (`Cattrace.Bicategory.Monoidal.ShadowEvents.UpperNatural`) and `pre°` by
`kappaCshHeadUp_natural_right`; the insertions then compose to `(bigSqIns ▷ P) ; bigSqSrcCompare` by `bigSqIns_srcCompare` and the
functoriality of `⟨⟨−⟩`; `bigSq_bridge_chase` assembles the five facts.

## The class, the source, the consumers

Every statement binds `SymmetricMonoidalBicategoryWeak` except `bigSq_bridge_chase`. No document states the bridge; it is one of the
three hypotheses of `bigSquare_of_bridges` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`), which concludes the equation of
`big_square_weak` at the datum `d`. Consumer: a later module (there
the hypothesis `hMerge` is discharged).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-- At the genuine upper events the raw box map (`ShadowEventsUpper.shMap`) is the second shadow on 2-cells (`rfl`). -/
theorem shMap_upperEvents {X X' : A ⟶ A} (χ : X ⟶ X') : (upperEvents d).shMap χ = d.dsh.map χ := rfl

/-- **`pre°` is natural in its second argument**: for `χ : g ⟹ g'`, `⟨⟨f ◁ χ⟩ ; pre°(f, g') = pre°(f, g) ; sh°_{(G, C*)}(χ)` — `χ` passes the
splitting `φ⁻¹` (`tensorRightComp_inv_natural_right`) and the inverse syllepsis (`whisker_exchange`). The first two steps of the landed
`kappaCsh_natural_right`. -/
theorem kappaCshHeadUp_natural_right (f : A ⟶ A) {g g' : A ⟶ A} (χ : g ⟶ g') :
    d.csh.map (f ◁ χ) ≫ kappaCshHeadUp d f g' = kappaCshHeadUp d f g ≫ (genSourceEvents d f).shMap χ := by
  dsimp only [kappaCshHeadUp, csh_map, ShadowEventsUpper.shMap]
  calc _ = d.coev ◁ (((tensorFun B).map₂ ((f ◁ χ) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp f g' d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual)) ≫ (braid d.dual A ≫ ((g' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        bicategory
    _ = d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 (A ⊗ d.dual) ◁ ((tensorFun B).map₂ (χ ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.coevDual)) ≫
          ((syllepsis A d.dual).inv ▷ ((g' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)))) ⊗≫
        𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual)) ≫ (braid d.dual A ≫ ((g' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        rw [tensorRightComp_inv_natural_right]
        bicategory
    _ = d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((braid A d.dual ≫ braid d.dual A) ◁
          ((tensorFun B).map₂ (χ ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.coevDual))) ⊗≫
        𝟙 ((d.coev ≫ ((f ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual)) ≫ (braid d.dual A ≫ ((g' ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) := by
        rw [whisker_exchange (f := 𝟙 (A ⊗ d.dual)) (g := (braid A d.dual ≫ braid d.dual A)) ((syllepsis A d.dual).inv)
          ((tensorFun B).map₂ (χ ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.coevDual)]
        bicategory
    _ = _ := by
        bicategory

/-- The triangle of the upper datum is `△*_A` followed by the re-bracketing of the upper zigzag (`rfl`: the definition of
`TwoDualizableData.starOneDualizableData`). -/
theorem upperShadowDatum_triangle_hom : d.upperShadowDatum.triangle.hom = d.triangleStar ≫ (bigSqTStarIso d).hom := rfl

/-- `bigSqIns_srcCompare` with the upper datum's triangle written as `△*_A` followed by the re-bracketing (`upperShadowDatum_triangle_hom`). -/
theorem bigSqIns_srcCompare_aux :
    (α_ M N P).hom ≫ M ◁ (N ◁ ((λ_ P).inv ≫ (d.triangleStar ≫ (bigSqTStarIso d).hom) ▷ P)) ≫
        M ◁ (((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ ((upperEvents d).T ≫ P)) =
      bigSqIns d M N ▷ P ≫ bigSqSrcCompare d M N P := by
  have hx := whisker_exchange ((λ_ N).inv ≫ d.triangle.hom ▷ N)
    ((λ_ P).inv ≫ (d.triangleStar ≫ (bigSqTStarIso d).hom) ▷ P)
  calc (α_ M N P).hom ≫ M ◁ (N ◁ ((λ_ P).inv ≫ (d.triangleStar ≫ (bigSqTStarIso d).hom) ▷ P)) ≫
          M ◁ (((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ ((upperEvents d).T ≫ P))
      = (α_ M N P).hom ≫ M ◁ (N ◁ ((λ_ P).inv ≫ (d.triangleStar ≫ (bigSqTStarIso d).hom) ▷ P) ≫
          ((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ ((upperEvents d).T ≫ P)) :=
        congrArg (fun t => (α_ M N P).hom ≫ t) (Bicategory.whiskerLeft_comp M _ _).symm
    _ = (α_ M N P).hom ≫ M ◁ (((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ P ≫
          (d.T ≫ N) ◁ ((λ_ P).inv ≫ (d.triangleStar ≫ (bigSqTStarIso d).hom) ▷ P)) := by
        rw [hx]
    _ = bigSqIns d M N ▷ P ≫ bigSqSrcCompare d M N P := by
        dsimp only [bigSqIns, bigSqSrcCompare]
        simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
        bicategory

/-- **The two insertions agree**: the insertions of the right column — `△° = △*` at the gap `N | P`, then `△` in front of `N`, after the
associator `a_{M,N,P}` — are the insertion `bigSqIns ▷ P` of the left reading (`△` at `M | N`, `△*` after `N`) followed by the re-bracketing
`bigSqSrcCompare`. The interchange law and the coherence of `B`. -/
theorem bigSqIns_srcCompare :
    (α_ M N P).hom ≫ M ◁ (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P)) ≫
        M ◁ (((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ ((upperEvents d).T ≫ P)) =
      bigSqIns d M N ▷ P ≫ bigSqSrcCompare d M N P :=
  Cattrace.TwoDualizableData.bigSqIns_srcCompare_aux d M N P

omit [SymmetricMonoidalBicategoryWeak B] in
/-- The chase of the right bridge, in any category: from the merger-first form `L = a₀ ≫ a₁ ≫ p₁ ≫ g₁ ≫ m ≫ u₁ ≫ u₂ ≫ u₃ ≫ e`, the splitting
`m = b ≫ m'`, the box square `s ≫ g₂ = g₁ ≫ b`, the square `c ≫ p₂ = p₁ ≫ s` and `a₀ ≫ a₁ ≫ c = i`:
`L = i ≫ (p₂ ≫ g₂ ≫ m' ≫ u₁ ≫ u₂ ≫ u₃) ≫ e`. Only the associativity of `≫` is used. -/
theorem bigSq_bridge_chase {C : Type*} [Category C] {x x₁ x₂ x₃ w₁ w₂ v₁ v₂ y y₁ y₂ y₃ z : C}
    {L : x ⟶ z} {a₀ : x ⟶ x₁} {a₁ : x₁ ⟶ x₂} {p₁ : x₂ ⟶ w₁} {g₁ : w₁ ⟶ v₁} {m : v₁ ⟶ y}
    {u₁ : y ⟶ y₁} {u₂ : y₁ ⟶ y₂} {u₃ : y₂ ⟶ y₃} {e : y₃ ⟶ z}
    {b : v₁ ⟶ v₂} {m' : v₂ ⟶ y} {s : w₁ ⟶ w₂} {g₂ : w₂ ⟶ v₂} {c : x₂ ⟶ x₃} {p₂ : x₃ ⟶ w₂} {i : x ⟶ x₃}
    (hcol : L = a₀ ≫ a₁ ≫ p₁ ≫ g₁ ≫ m ≫ u₁ ≫ u₂ ≫ u₃ ≫ e) (hFrame : m = b ≫ m') (hBox : s ≫ g₂ = g₁ ≫ b)
    (hPre : c ≫ p₂ = p₁ ≫ s) (hIns : a₀ ≫ a₁ ≫ c = i) :
    L = i ≫ (p₂ ≫ g₂ ≫ m' ≫ u₁ ≫ u₂ ≫ u₃) ≫ e := by
  subst hcol hFrame hIns
  simp only [Category.assoc]
  rw [← reassoc_of% hBox, ← reassoc_of% hPre]

/-- **THE RIGHT BRIDGE, from the two named squares.** Given the scalar-head square (`ScalarHeadSquare`) and the merger square (`RightMergerSquare`), the
right column of `big_square_weak` is the insertion of the two triangles into the nine-event loop, the re-bracketing and the right normal
form (the proposition `RightBridge`). Proof: `rightColumn_eq_mergerFirst`; the merger inside the box is the insertion of `△` followed by the
merger in the frame (`bigSqMergeUp_eq_insert_mergeFrameUp`, functoriality of `⟨⟨−⟩⟩`); the insertion passes the raw upper rotation
(`gammaUpper_natural_left`) and `pre°` (`kappaCshHeadUp_natural_right`); the insertions compose to `bigSqIns ▷ P ; bigSqSrcCompare`
(`bigSqIns_srcCompare`, functoriality of `⟨⟨−⟩`). -/
theorem rightBridge_of_squares
    (hN3 : ShadowEventsUpper.ScalarHeadSquare (upperEvents d) (upperEvents d) (shWord d M) N P)
    (hMerge : RightMergerSquare d M N P) :
    RightBridge d M N P := by
  have h2 : bigSqMergeUp d M ▷ N =
      (genSourceEvents d M).T ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N) ≫ (α_ (genSourceEvents d M).T d.T N).inv ≫
        bigSqMergeFrameUp d M ▷ N := by
    rw [bigSqMergeUp_eq_insert_mergeFrameUp]
    bicategory
  have hFrame : d.dsh.map (P ◁ (bigSqMergeUp d M ▷ N)) =
      (upperEvents d).shMap (P ◁ ((genSourceEvents d M).T ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N))) ≫
        d.dsh.map (P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N)) := by
    exact (congrArg (fun χ => d.dsh.map (P ◁ χ)) h2).trans
      ((congrArg d.dsh.map (Bicategory.whiskerLeft_comp P _ _)).trans (d.dsh.map_comp _ _))
  have hIns : d.csh.map (α_ M N P).hom ≫
      d.csh.map (M ◁ (N ◁ ((λ_ P).inv ≫ d.upperShadowDatum.triangle.hom ▷ P))) ≫
        d.csh.map (M ◁ (((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ ((upperEvents d).T ≫ P))) =
      d.csh.map (bigSqIns d M N ▷ P ≫ bigSqSrcCompare d M N P) := by
    rw [← d.csh.map_comp, ← d.csh.map_comp]
    exact congrArg d.csh.map (Cattrace.TwoDualizableData.bigSqIns_srcCompare d M N P)
  exact bigSq_bridge_chase (hcol := d.rightColumn_eq_mergerFirst M N P hN3 hMerge) (hFrame := hFrame)
    (hBox := ShadowEventsUpper.gammaUpper_natural_left (genSourceEvents d M) (upperEvents d) P ((λ_ N).inv ≫ d.triangle.hom ▷ N))
    (hPre := Cattrace.TwoDualizableData.kappaCshHeadUp_natural_right d M (((λ_ N).inv ≫ d.triangle.hom ▷ N) ▷ ((upperEvents d).T ≫ P)))
    (hIns := hIns)

end

end TwoDualizableData

end Cattrace
