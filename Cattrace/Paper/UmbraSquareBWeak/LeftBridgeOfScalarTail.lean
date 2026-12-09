import Cattrace.Paper.UmbraSquareBWeak.LeftMergerFirst
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftBridgeParts
import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar
import Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm

/-!
# The left bridge, given the scalar-tail square alone

One definition and four theorems, proved, no `sorry` (proved by SHEAF G4 hand DT, 2026-12-02). The left bridge — the left column of
`big_square_weak` is the insertion of the two triangles followed by the left normal form — is proved from one proposition taken as
a hypothesis.

## Notation

`B` is a weak symmetric monoidal bicategory; `d : TwoDualizableData A` (`Cattrace.Bicategory.Monoidal.TwoDualizable`) with the events
`C = d.coev`, `E = d.ev`, `E* = d.evDual`, the triangle `△_A = d.triangle` into `T = d.T` (`Cattrace.Bicategory.Monoidal.Dualizable`), the
triangle `△*_A = d.triangleStar` (`Cattrace.Bicategory.Monoidal.TriangleStar`) into `T* = d.TStar`
(`Cattrace.Bicategory.Monoidal.TriangleAdjunction`), and `M N P : A ⟶ A`. `⟨−⟩ = d.sh`, `⟨⟨−⟩⟩ = d.dsh`, `⟨⟨−⟩ = d.csh`, `⟨−⟩⟩ = d.esh`
(`Cattrace.Paper.PenumbraFunctorsB`), `κ_csh = d.kappaCsh`, `λ_esh = d.lambdaEsh` (`Cattrace.Paper.PenumbraMapsB`), `θ` the shadow
isomorphism `ShadowDatum.thetaLower` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`) of the lower datum, `γ_T` the symmetry of
`B(I, I)`. For raw events `dR : ShadowEvents R` (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`): `dR.sh X` the closed word, `dR.T` the
zigzag, `ShadowEvents.gammaLower` the raw rotation, `ShadowEvents.shMap` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`) the
closed word on 2-cells. From `Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`: the generalized sink
`F = genSink d g : A* ⊗ A ⟶ I`, the events `genSinkEvents d g = (A*, C, F)` and `lowerEvents d = (A*, C, E)`, and
`pre = kappaCshHead d f g : ⟨⟨f ⊙ g⟩ ⟹ sh_{(C, F)}(f)` — an inverse tensorator and an inverse syllepsis, the steps that the docstring of
`kappaCsh` numbers [H1] and [H3]. From `Cattrace.Paper.UmbraSquareBWeak.LeftNormalForm`: the merger `bigSqMerge`, the merger in the
frame `bigSqMergeFrame`, `leftNormalForm`, the insertion `bigSqIns d M N : M ⊙ N ⟹ M ⊙ (T ⊙ (N ⊙ T*))` of `△_A` in front of `N` and of `△*_A`
behind it, and the proposition
`LeftBridge d M N P`: `κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) = ⟨⟨bigSqIns d M N ▷ P⟩ ; leftNormalForm d M N P`,
whose left side is the left column of `big_square_weak`. `ShadowEvents.ScalarTailSquare` is the proposition of
`Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar` about the raw rotation at a sink with a scalar tail.

## The statements

* `leftBridge_of_scalarTail` — if `hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N` holds (the
  scalar-tail square at the events `(C, E)` of the datum and the scalar `⟨⟨P⟩⟩ = E* ⊙ genSink d P`), then `LeftBridge d M N P` holds.
* `kappaCshHead_natural_left θ g` — `pre` is natural in its first argument: for `θ : f ⟹ f'`,
  `⟨⟨θ ▷ g⟩ ; pre(f', g) = pre(f, g) ; sh_{(C, F)}(θ)`. Proof: `θ` passes the inverse tensorator by the landed
  `tensorRightComp_inv_natural_left` (`Cattrace.Paper.PenumbraMapsBNatural`) and the inverse syllepsis by the interchange law (Mathlib's
  `whisker_exchange`); the steps between are bicategorical coherence (the tactic `bicategory`).
* `bigSqIota d N : N ⟹ N ⊙ T*` — the insertion `r_N⁻¹ ; (N ◁ △*_A)` of `△*_A` behind the box `N`.
* `shMap_lowerEvents` — at `lowerEvents d` the closed word on 2-cells is `d.sh.map` (`rfl`).
* `bigSq_bridge_chase_left` (any category) — the formal chase: the associativity of `≫`.

## Proof of the bridge

`leftColumn_eq_mergerFirst_of_scalarTail` (`Cattrace.Paper.UmbraSquareBWeak.LeftMergerFirst`) gives the column with the merger
inside the zigzag box; that merger is the insertion `bigSqIota d N ▷ −` followed by the merger in the frame
(`bigSqMerge_eq_insert_mergeFrame`, `Cattrace.Paper.UmbraSquareBWeak.LeftBridgeParts`, and the functoriality of `⟨−⟩`); the
insertion, a 2-cell of the second box, passes the raw rotation by the landed `ShadowEvents.gammaLower_natural_right`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`) and `pre` by `kappaCshHead_natural_left`; the two insertions then compose
to `bigSqIns d M N ▷ P` by bicategorical coherence and the functoriality of `⟨⟨−⟩`; `bigSq_bridge_chase_left` assembles the five facts.

## The class, the source, the consumers

Every statement binds `SymmetricMonoidalBicategoryWeak` except `bigSq_bridge_chase_left`. No document states the bridge; it is one of
the three hypotheses of `bigSquare_of_bridges` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`), which concludes the equation
of `big_square_weak` at the datum `d`. The right column has the same step in
`Cattrace.Paper.UmbraSquareBWeak.RightBridgeOfScalarHead` (`rightBridge_of_scalarHead`). Consumer:
`Cattrace.Paper.UmbraSquareBWeak.LeftBridgeClosed`, where `leftBridge : LeftBridge d M N P` has no hypothesis.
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

/-- At the genuine events the raw box map (`ShadowEvents.shMap`) is the first shadow on 2-cells (`rfl`). -/
theorem shMap_lowerEvents {X X' : A ⟶ A} (χ : X ⟶ X') : (lowerEvents d).shMap χ = d.sh.map χ := rfl

/-- **`pre` is natural in its first argument**: for `θ : f ⟹ f'`, `⟨⟨θ ▷ g⟩ ; pre(f', g) = pre(f, g) ; sh_{(C₁, F)}(θ)`, `F = b′ ⊙ X_g ⊙ C*` — `θ`
passes the splitting `φ⁻¹` (`tensorRightComp_inv_natural_left`) and the inverse syllepsis (`whisker_exchange`). The first two steps of the
landed `kappaCsh_natural_left`; the mirror of `kappaCshHeadUp_natural_right`. -/
theorem kappaCshHead_natural_left {f f' : A ⟶ A} (θ : f ⟶ f') (g : A ⟶ A) :
    d.csh.map (θ ▷ g) ≫ kappaCshHead d f' g = kappaCshHead d f g ≫ (genSinkEvents d g).shMap θ := by
  dsimp only [kappaCshHead, csh_map, ShadowEvents.shMap]
  calc _ = d.coev ◁ (((tensorFun B).map₂ ((θ ▷ g) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp f' g d.dual).inv) ▷ d.coevDual) ⊗≫
        d.coev ◁ ((f' ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        𝟙 (d.coev ≫ ((f' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ genSink d g))) := by
        bicategory
    _ = d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
        d.coev ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 d.dual)) ▷ (𝟙 (A ⊗ d.dual) ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫
          (f' ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        𝟙 (d.coev ≫ ((f' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ genSink d g))) := by
        rw [tensorRightComp_inv_natural_left]
        bicategory
    _ = d.coev ◁ ((tensorRightComp f g d.dual).inv ▷ d.coevDual) ⊗≫
        d.coev ◁ ((f ⊗ₘ 𝟙 d.dual) ◁ ((syllepsis A d.dual).inv ▷ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual)) ≫
          (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 d.dual)) ▷
            ((braid A d.dual ≫ braid d.dual A) ≫ ((g ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ⊗≫
        𝟙 (d.coev ≫ ((f' ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ genSink d g))) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

omit [SymmetricMonoidalBicategoryWeak B] in
/-- The chase of the left bridge, in any category (`bigSq_bridge_chase` without the head cell and the closing cell): from the
merger-first form `L = a₁ ≫ p₁ ≫ g₁ ≫ m ≫ u₁ ≫ u₂ ≫ u₃`, the splitting `m = b ≫ m'`, the box square `s ≫ g₂ = g₁ ≫ b`, the square
`c ≫ p₂ = p₁ ≫ s` and `a₁ ≫ c = i`: `L = i ≫ (p₂ ≫ g₂ ≫ m' ≫ u₁ ≫ u₂ ≫ u₃)`. Only the associativity of `≫` is used. -/
theorem bigSq_bridge_chase_left {C : Type*} [Category C] {x x₂ x₃ w₁ w₂ v₁ v₂ y y₁ y₂ z : C}
    {L : x ⟶ z} {a₁ : x ⟶ x₂} {p₁ : x₂ ⟶ w₁} {g₁ : w₁ ⟶ v₁} {m : v₁ ⟶ y}
    {u₁ : y ⟶ y₁} {u₂ : y₁ ⟶ y₂} {u₃ : y₂ ⟶ z}
    {b : v₁ ⟶ v₂} {m' : v₂ ⟶ y} {s : w₁ ⟶ w₂} {g₂ : w₂ ⟶ v₂} {c : x₂ ⟶ x₃} {p₂ : x₃ ⟶ w₂} {i : x ⟶ x₃}
    (hcol : L = a₁ ≫ p₁ ≫ g₁ ≫ m ≫ u₁ ≫ u₂ ≫ u₃) (hFrame : m = b ≫ m') (hBox : s ≫ g₂ = g₁ ≫ b)
    (hPre : c ≫ p₂ = p₁ ≫ s) (hIns : a₁ ≫ c = i) :
    L = i ≫ (p₂ ≫ g₂ ≫ m' ≫ u₁ ≫ u₂ ≫ u₃) := by
  subst hcol hFrame hIns
  simp only [Category.assoc]
  rw [← reassoc_of% hBox, ← reassoc_of% hPre]

/-- The insertion of `△*_A` behind the box `N`: `ι = r_N⁻¹ ; (N ◁ △*_A) : N ⟹ N ⊙ T*_A`. -/
abbrev bigSqIota : N ⟶ N ≫ d.TStar := (ρ_ N).inv ≫ N ◁ d.triangleStar

/-- **The left bridge, given the scalar-tail square alone**: if the scalar-tail square of the raw rearrangement holds at the genuine events and the scalar
`⟨⟨P⟩⟩`, the left column of `big_square_weak` is `⟨⟨ins(△, △*) ▷ P⟩ ; leftNormalForm` (the proposition `LeftBridge`). -/
theorem leftBridge_of_scalarTail
    (hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N) :
    LeftBridge d M N P := by
  have h2 : N ◁ (bigSqMerge d (genSink d P) ▷ M) =
      bigSqIota d N ▷ ((genSinkEvents d P).T ≫ M) ≫ (α_ N d.TStar ((genSinkEvents d P).T ≫ M)).hom ≫
        N ◁ ((α_ d.TStar ((genSinkEvents d P).T) M).inv ≫ bigSqMergeFrame d (genSink d P) ▷ M) := by
    rw [bigSqMerge_eq_insert_mergeFrame]
    bicategory
  have hFrame : d.sh.map (N ◁ (bigSqMerge d (genSink d P) ▷ M)) =
      (lowerEvents d).shMap (bigSqIota d N ▷ ((genSinkEvents d P).T ≫ M)) ≫
        d.sh.map ((α_ N d.TStar ((genSinkEvents d P).T ≫ M)).hom ≫
          N ◁ ((α_ d.TStar ((genSinkEvents d P).T) M).inv ≫ bigSqMergeFrame d (genSink d P) ▷ M)) := by
    exact (congrArg d.sh.map h2).trans (d.sh.map_comp _ _)
  have h3 : (M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P ≫ (M ◁ ((lowerEvents d).T ◁ bigSqIota d N)) ▷ P = bigSqIns d M N ▷ P := by
    dsimp only [bigSqIns]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    bicategory
  have hIns : d.csh.map ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P) ≫
        d.csh.map ((M ◁ ((lowerEvents d).T ◁ bigSqIota d N)) ▷ P) =
      d.csh.map (bigSqIns d M N ▷ P) := by
    rw [← d.csh.map_comp]
    exact congrArg d.csh.map h3
  exact bigSq_bridge_chase_left (hcol := d.leftColumn_eq_mergerFirst_of_scalarTail M N P hN3) (hFrame := hFrame)
    (hBox := ShadowEvents.gammaLower_natural_right (genSinkEvents d P) (lowerEvents d) M (bigSqIota d N))
    (hPre := Cattrace.TwoDualizableData.kappaCshHead_natural_left d (M ◁ ((lowerEvents d).T ◁ bigSqIota d N)) P)
    (hIns := hIns)

end

end TwoDualizableData

end Cattrace
