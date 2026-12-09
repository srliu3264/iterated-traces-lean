import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings
import Cattrace.Bicategory.Monoidal.ScalarBoxNatural
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftHalf
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The right column pulled back to the left frame, from four named squares

Four definitions, three propositions and four theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN2, 2026-12-02). The
module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (two formal lemmas apart: `bigSq_tailBox_aux`
holds in any bicategory, `bigSq_xnat_chase` for any functor). Data: `d : TwoDualizableData A`, `M N P : A ⟶ A`. The notation is that of
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`: `C = d.coev`, `E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `b′ = braid A* A`,
`G_M = genSource d M`, the scalar `s_M = shWord d M` (it is `⟨M⟩`), `[s]` the scalar box, `P̂ = (upperEvents d).braided = (A*, E* ⊙ b′, b′ ⊙ C*)`
with zigzag `Ẑ = P̂.T`.

The module reduces the proposition `RightPullback d M N P` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements` (the last four
cells of the right normal form, behind the transfer at the sink `C*`, are `⟨N ◁ bigSqRho d M P⟩`, the transfer at the sink `lambdaEshRest d M`
and `bigSqRemTail d M N P`) to four propositions.

## The cells

* `bigSqSinkPC d M : (b′ ⊙ C*) ⊙ s_M ⟶ b′ ⊙ lambdaEshRest d M` — associators, the counit `d.coevCounit : C* ⊙ C ⟶ 1`, a left unitor.
* `bigSqEvTail d M = P̂.withSink ((b′ ⊙ C*) ⊙ s_M)` — the braided pair with the scalar `s_M` at the tail of its sink.
* `bigSqTailBoxIso d M P : (bigSqEvTail d M).T ⊙ P ≅ Ẑ ⊙ (P ⊙ [s_M])` — `Cattrace.ScalarBox.zigScalar`, an associator, `Cattrace.ScalarBox.scalarBoxNat P s_M`
  (`Cattrace.Bicategory.Monoidal.ScalarBox`).
* `bigSqRhoSink d M P : Ẑ ⊙ (P ⊙ Z°(G_M, C*)) ⟶ Z(E* ⊙ b′, b′ ⊙ lambdaEshRest d M) ⊙ P` — `bigSqMergeUp d M` behind `Ẑ ⊙ P`
  (`Cattrace.Paper.UmbraSquareBWeak.RightMergerFirst`), `bigSqTailBoxIso` inverted, then `bigSqSinkPC d M` in the sink slot of
  the zigzag (`ShadowEvents.zigSinkMap`, `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`).

## The statements

* `RhoSinkSlot d M P : Prop := bigSqRho d M P = bigSqRhoSink d M P` — no `N`, no rotation. Not proved in this module.
* `ScalarBoxSndSquare_xnat d M N P : Prop := ShadowEvents.ScalarBoxSndSquare (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P`
  — the instance of the box square of the second box (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`): the raw rotation
  commutes with the extraction of a scalar box standing at the end of its second box. Not proved in this module.
* `RightTailNuFrame d M N P : Prop` — no rotation: `(bigSqNuTgt d M N P).inv` followed by the last four cells of the right normal form
  (`bigSqMergeFrameUp d M` inside the word, `Cattrace.ScalarBox.scBoxUp`, `γ_T`, `λ_esh(P ⊙ N, M)`) equals `P̂.shMap` of `bigSqMergeUp d M` in the box, a
  re-bracketing, `Cattrace.ScalarBox.scBox` on the braided lower word, `ShadowEvents.shTailIso` inverted (the scalar read as the tail of the closure
  sink), `bigSqSinkPC d M` at that sink (`ShadowEvents.shSinkMapSrc`), then `bigSqRemTail d M N P`. Not proved in this module.
* The fourth is `ScalarTailSquareSnd_braidedUpper d M N P` of `Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Siblings`: the scalar-tail square of
  the raw rotation at the sink of its SECOND pair, at the same instance.

## The theorems

* `bigSq_sc_hom_tailBox` — for raw events: `(Cattrace.ScalarBox.sc cS eS cR eR s N M).hom` is `shLoMap` of "the tail read as a box at the end of
  the box" (`Cattrace.ScalarBox.zigScalar`, an associator, `Cattrace.ScalarBox.scalarBoxNat M s`), `shLoMap` of a re-bracketing, and `Cattrace.ScalarBox.scBoxEnd`. Proof: the
  definitions of `Cattrace.ScalarBox.sc`, `Cattrace.ScalarBox.scBox` unfolded, `Cattrace.ScalarBox.scBoxEnd_natural` at an associator
  (`Cattrace.Bicategory.Monoidal.ScalarBoxNatural`) and `bigSq_tailBox_aux`.
* `RightPullback_of_squares : RhoSinkSlot d M P → ScalarTailSquareSnd_braidedUpper d M N P → ScalarBoxSndSquare_xnat d M N P →
  RightTailNuFrame d M N P → RightPullback d M N P`. Proof: the assembly `bigSq_xnat_chase` at the functor `d.sh`, with two
  naturalities of the raw rotation — in its second box at `P ◁ bigSqMergeUp d M` (`ShadowEvents.gammaLower_natural_right`,
  `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`) and in the sink of its second pair at `bigSqSinkPC d M`
  (`ShadowEvents.gammaLower_natural_sinkSnd`, `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSnd`) — `bigSq_sc_hom_tailBox`, and the
  four hypotheses.

**Source.** No document states it. It is a step of the direct route for the weak big square: the second level of the chase that proves
the two normal forms equal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas -/

/-- The 2-cells of boxes of `Cattrace.ScalarBox.sc`, re-bracketed (any bicategory): "the tail to a box in the middle, the box past `M`,
re-bracket" is "the tail to a box at the end, re-bracket". -/
theorem bigSq_tailBox_aux {B' : Type u} [Bicategory.{w, v} B'] {a b : B'}
    (N : a ⟶ b) {Z' Z S1 : b ⟶ b} {M : b ⟶ a} {S2 : a ⟶ a} (y : Z' ⟶ Z ≫ S1) (x : S1 ≫ M ⟶ M ≫ S2) :
    (N ◁ (y ▷ M ≫ (α_ Z S1 M).hom) ≫ (α_ N Z (S1 ≫ M)).inv) ≫ ((N ≫ Z) ◁ x ≫ (α_ (N ≫ Z) M S2).inv) ≫
        (α_ N Z M).hom ▷ S2 =
      N ◁ (y ▷ M ≫ (α_ Z S1 M).hom ≫ Z ◁ x) ≫ (N ◁ (α_ Z M S2).inv ≫ (α_ N (Z ≫ M) S2).inv) := by
  bicategory

/-- **The assembly of the second-level chase of `RightPullback`**, for any functor `F : D ⥤ C` (here `⟨−⟩ = d.sh`). -/
theorem bigSq_xnat_chase {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {p0 p1 p2 p3 p4 : D} {t0 t1 t2 t3 t4 t5 y z : C}
    {X0P : F.obj p0 ⟶ t0} {a : p0 ⟶ p1} {X0S : F.obj p1 ⟶ t1} {shcU : t0 ⟶ t1}
    {tbi : p1 ⟶ p2} {tb : p2 ⟶ p1} {c : p2 ⟶ p3} {nρ : p0 ⟶ p3}
    {X1 : F.obj p2 ⟶ t2} {X2 : F.obj p3 ⟶ t3} {snk : t2 ⟶ t3} {tailI : t2 ≅ t4}
    {sc : F.obj p2 ⟶ y} {X0w : y ⟶ t4} {v : p1 ⟶ p4} {sbe : F.obj p4 ⟶ y}
    {m5 : t1 ⟶ t5} {scS : t5 ⟶ t4} {rT : t3 ⟶ z} {L' : t0 ⟶ z}
    (hρ : nρ = a ≫ tbi ≫ c) (htb : tbi ≫ tb = 𝟙 p1)
    (hD : F.map a ≫ X0S = X0P ≫ shcU)
    (hB : F.map c ≫ X2 = X1 ≫ snk)
    (hC : X1 ≫ tailI.hom = sc ≫ X0w)
    (hK7 : sc = F.map tb ≫ F.map v ≫ sbe)
    (hSB : X0S ≫ m5 ≫ scS = F.map v ≫ sbe ≫ X0w)
    (hS2 : L' = shcU ≫ m5 ≫ scS ≫ tailI.inv ≫ snk ≫ rT) :
    X0P ≫ L' = F.map nρ ≫ X2 ≫ rT := by
  have hX1 : X1 = sc ≫ X0w ≫ tailI.inv := by
    rw [← Category.assoc, ← hC, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have htb' : F.map tbi ≫ F.map tb = 𝟙 _ := by rw [← F.map_comp, htb, F.map_id]
  calc X0P ≫ L' = (X0P ≫ shcU) ≫ m5 ≫ scS ≫ tailI.inv ≫ snk ≫ rT := by rw [hS2]; simp only [Category.assoc]
    _ = F.map a ≫ (X0S ≫ m5 ≫ scS) ≫ tailI.inv ≫ snk ≫ rT := by rw [← hD]; simp only [Category.assoc]
    _ = F.map a ≫ (F.map tbi ≫ F.map tb) ≫ F.map v ≫ sbe ≫ X0w ≫ tailI.inv ≫ snk ≫ rT := by
        rw [hSB, htb']; simp only [Category.assoc, Category.id_comp]
    _ = F.map a ≫ F.map tbi ≫ (sc ≫ X0w ≫ tailI.inv) ≫ snk ≫ rT := by rw [hK7]; simp only [Category.assoc]
    _ = F.map a ≫ F.map tbi ≫ (F.map c ≫ X2) ≫ rT := by rw [← hX1, hB]; simp only [Category.assoc]
    _ = F.map nρ ≫ X2 ≫ rT := by rw [hρ]; simp only [Functor.map_comp, Category.assoc]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **`Cattrace.ScalarBox.sc`, by its definition, is "the tail as a box at the END, then `scBoxEnd`"**: for raw events,
`sc = ⟨N ◁ (zigScalar ▷ M ; a ; Z ◁ cross_M)⟩ ; ⟨re-bracketing⟩ ; scBoxEnd(N ⊙ (Z ⊙ M))` — from the definitions of `Cattrace.ScalarBox.sc`, `Cattrace.ScalarBox.scBox`
and `Cattrace.ScalarBox.scBoxEnd_natural` at the associator. Rotation-free. -/
theorem bigSq_sc_hom_tailBox {R S R' S' : B} (cS : unitObj B ⟶ S ⊗ S') (eS : S' ⊗ S ⟶ unitObj B)
    (cR : unitObj B ⟶ R ⊗ R') (eR : R' ⊗ R ⟶ unitObj B) (s : unitObj B ⟶ unitObj B) (N : S ⟶ R) (M : R ⟶ S) :
    (Cattrace.ScalarBox.sc cS eS cR eR s N M).hom =
      Cattrace.ScalarBox.shLoMap cS eS (N ◁ ((Cattrace.ScalarBox.zigScalar cR eR s).hom ▷ M ≫
          (α_ (MonoidalBicategory.triangleOneCell cR eR) (Cattrace.ScalarBox.scalarBox s) M).hom ≫
          MonoidalBicategory.triangleOneCell cR eR ◁ (Cattrace.ScalarBox.scalarBoxNat M s).hom)) ≫
        Cattrace.ScalarBox.shLoMap cS eS (N ◁ (α_ (MonoidalBicategory.triangleOneCell cR eR) M (Cattrace.ScalarBox.scalarBox s)).inv ≫
          (α_ N (MonoidalBicategory.triangleOneCell cR eR ≫ M) (Cattrace.ScalarBox.scalarBox s)).inv) ≫
        (Cattrace.ScalarBox.scBoxEnd cS eS s (N ≫ (MonoidalBicategory.triangleOneCell cR eR ≫ M))).hom := by
  unfold Cattrace.ScalarBox.sc Cattrace.ScalarBox.scBox
  simp only [Iso.trans_hom, Cattrace.ScalarBox.shLoMapIso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [← Cattrace.ScalarBox.scBoxEnd_natural cS eS s (α_ N (MonoidalBicategory.triangleOneCell cR eR) M).hom]
  have h := congrArg
    (fun t => Cattrace.ScalarBox.shLoMap cS eS t ≫ (Cattrace.ScalarBox.scBoxEnd cS eS s (N ≫ (MonoidalBicategory.triangleOneCell cR eR ≫ M))).hom)
    (bigSq_tailBox_aux N (Cattrace.ScalarBox.zigScalar cR eR s).hom (Cattrace.ScalarBox.scalarBoxNat M s).hom)
  simp only [Cattrace.ScalarBox.shLoMap_comp, Category.assoc] at h ⊢
  exact h

variable {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-! ### The cells of the sink-slot form -/

/-- **`P_C` in the sink slot of the braided pair**: `(b′ ⊙ C*) ⊙ ⟨M⟩ = (b′ ⊙ C*) ⊙ (C ⊙ X_M b E) ⟹ b′ ⊙ X_M b E` — the associators, the
counit `P_C = d.coevCounit : C* ⊙ C ⟹ 1` (the first cell of `λ_esh`), the unitor. Triangle-free. -/
def bigSqSinkPC : (upperEvents d).braided.ev ≫ shWord d M ⟶ braid d.dual A ≫ lambdaEshRest d M :=
  (α_ (braid d.dual A) d.coevDual (shWord d M)).hom ≫
    braid d.dual A ◁ ((α_ d.coevDual d.coev (lambdaEshRest d M)).inv ≫ d.coevCounit ▷ lambdaEshRest d M ≫ (λ_ (lambdaEshRest d M)).hom)

/-- The braided pair `(E* b′, b′ C* ⊙ ⟨M⟩)` with the scalar `⟨M⟩` at the TAIL of its sink. -/
abbrev bigSqEvTail : ShadowEvents A := (upperEvents d).braided.withSink ((upperEvents d).braided.ev ≫ shWord d M)

/-- The zigzag with the scalar-tailed sink, followed by `P`, is the braided zigzag, `P`, and the scalar box of `⟨M⟩` at the end:
`Z(E* b′, b′C* ⊙ ⟨M⟩) ⊙ P ≅ Ẑ ⊙ (P ⊙ [⟨M⟩])` — `Cattrace.ScalarBox.zigScalar`, an associator, the box past `P` (`scalarBoxNat P`). -/
def bigSqTailBoxIso :
    (bigSqEvTail d M).T ≫ P ≅ (upperEvents d).braided.T ≫ (P ≫ Cattrace.ScalarBox.scalarBox (shWord d M)) :=
  whiskerRightIso (Cattrace.ScalarBox.zigScalar (upperEvents d).braided.coev (upperEvents d).braided.ev (shWord d M)) P ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (upperEvents d).braided.T (Cattrace.ScalarBox.scalarBoxNat P (shWord d M))

/-- **`ρ` in sink-slot form**: on `Ẑ ⊙ (P ⊙ Z°(G_M, C*))`, `Ẑ = Z(E* b′, b′C*)` —
`closeUp` (merger B, `bigSqMergeUp`) behind `Ẑ ⊙ P`, the scalar box of `⟨M⟩` carried back past `P` and read as the tail of
the sink of `Ẑ` (`bigSqTailBoxIso` inverted), `P_C` in that sink slot (`bigSqSinkPC` through `ShadowEvents.zigSinkMap`). -/
def bigSqRhoSink :
    (upperEvents d).braided.T ≫ (P ≫ (genSourceEvents d M).T) ⟶ (upperEventsSnk d (lambdaEshRest d M)).braided.T ≫ P :=
  (upperEvents d).braided.T ◁ (P ◁ bigSqMergeUp d M) ≫ (bigSqTailBoxIso d M P).inv ≫
    ShadowEvents.zigSinkMap (bigSqEvTail d M) (bigSqSinkPC d M) ▷ P

/-! ### The four statements -/

/-- **`ρ` is its sink-slot form** (a proposition; NOT proved here; rotation-free, no `N`): `bigSqRho = bigSqRhoSink`,
2-cells `Ẑ ⊙ (P ⊙ Z°(G_M, C*)) ⟹ Z(E* b′, b′ X_M b E) ⊙ P`. Left: drop `Ẑ` (`ζ(E*, C*)⁻¹`, `(△*)⁻¹`), `closeUp`, the scalar back past
`P`, `openUp` (`ℓ` through `ζ_A`, the split, `δ` = "`△*` then `ε_P`"), `ζ(E*, X_M b E)`. Right: `closeUp`, the scalar to the tail of the
sink of `Ẑ`, `P_C` there. -/
def RhoSinkSlot : Prop :=
  bigSqRho d M P = bigSqRhoSink d M P

/-- **The box square of the second box at the instance of `RightPullback`** (`ShadowEvents.ScalarBoxSndSquare`; a proposition;
NOT proved here): the transfer
`𝒳(C*; −) = Γ(C, E; E* b′, b′C*; N, −)` commutes with the extraction of the scalar box of `⟨M⟩` standing at the END of its second box
`P ⊙ [⟨M⟩]`. First pair `(C, E)`, second pair the braided upper pair, boxes `N`, `P`. -/
def ScalarBoxSndSquare_xnat : Prop :=
  ShadowEvents.ScalarBoxSndSquare (lowerEvents d) (lowerEventsBraidedUpper d) ((lowerEvents d).sh M) N P

/-- **The tail of the right normal form in the ν-opened frame** (a proposition; NOT proved here; rotation-free: no `Γ`):
on `Sh_{(E* b′, b′C*)}((P ⊙ Z°(G_M, C*)) ⊙ (T ⊙ N))`,
`nuTgt⁻¹ ; [R3] ; [R4] ; [R5] ; [R6] = Sh(closeUp) ; ⟨re-bracketing⟩ ; scBox ; (tail)⁻¹ ; (P_C at the closure sink) ; rem △ ; nuClose ; seam`,
2-cells into `⟨(P ⊙ N) ⊙ M⟩⟩`. Left: close the two braidings (`nuOpen⁻¹`), merger B in the frame `Z°(G_M, C*) ⊙ T`, the scalar box of `⟨M⟩`
out to the LEFT of the upper word (`scBoxUp`), the symmetry `γ_T`, `λ_esh(P ⊙ N, M)`. Right: `closeUp` in the box, the scalar box of
`⟨M⟩` out to the RIGHT of the braided lower word (`scBox`) and read as the tail of its sink (`shTailIso⁻¹`), `P_C` at that sink
(`bigSqSinkPC`), then `bigSqRemTail`. -/
def RightTailNuFrame : Prop :=
  (bigSqNuTgt d M N P).inv ≫
      d.dsh.map (P ◁ ((α_ (genSourceEvents d M).T d.T N).inv ≫ bigSqMergeFrameUp d M ▷ N)) ≫
      (Cattrace.ScalarBox.scBoxUp d.evDual d.coevDual (shWord d M) P N).hom ≫
      (β_ (d.sh.obj M) (d.dsh.obj (P ≫ N))).hom ≫ d.lambdaEsh (P ≫ N) M =
    (upperEvents d).braided.shMap ((P ◁ bigSqMergeUp d M) ▷ ((lowerEvents d).T ≫ N)) ≫
      (Cattrace.ScalarBox.shLoMapIso (upperEvents d).braided.coev (upperEvents d).braided.ev
        (α_ P (Cattrace.ScalarBox.scalarBox (shWord d M)) ((lowerEvents d).T ≫ N))).hom ≫
      (Cattrace.ScalarBox.scBox (upperEvents d).braided.coev (upperEvents d).braided.ev (shWord d M) P ((lowerEvents d).T ≫ N)).hom ≫
      ((upperEvents d).braided.shTailIso (shWord d M) (P ≫ ((lowerEvents d).T ≫ N))).inv ≫
      ShadowEvents.shSinkMapSrc (bigSqEvTail d M) (lowerEvents d) (bigSqSinkPC d M) P N ≫
      bigSqRemTail d M N P

/-! ### The reduction -/

/-- **`RightPullback` from its four squares**: `RightPullback` follows from `RhoSinkSlot`, the scalar-tail square at the second pair
in its TAIL form (`ScalarTailSquareSnd_braidedUpper`), the ONE box square (`ScalarBoxSndSquare_xnat`) and `RightTailNuFrame` — by the
naturality of the raw rotation in its second box (`gammaLower_natural_right`, for `closeUp`) and in the sink of its second pair
(`gammaLower_natural_sinkSnd`, for `P_C`), `bigSq_sc_hom_tailBox`, and the functoriality of `⟨−⟩`. -/
theorem RightPullback_of_squares (hRho : RhoSinkSlot d M P) (hTail : ScalarTailSquareSnd_braidedUpper d M N P)
    (hSB : ScalarBoxSndSquare_xnat d M N P) (hNu : RightTailNuFrame d M N P) :
    RightPullback d M N P := by
  have hρ : N ◁ bigSqRho d M P =
      N ◁ ((upperEvents d).braided.T ◁ (P ◁ bigSqMergeUp d M)) ≫ N ◁ (bigSqTailBoxIso d M P).inv ≫
        N ◁ (ShadowEvents.zigSinkMap (bigSqEvTail d M) (bigSqSinkPC d M) ▷ P) := by
    rw [hRho, bigSqRhoSink, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  have htb : N ◁ (bigSqTailBoxIso d M P).inv ≫ N ◁ (bigSqTailBoxIso d M P).hom = 𝟙 _ := by
    rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  exact bigSq_xnat_chase d.sh
    (a := N ◁ ((upperEvents d).braided.T ◁ (P ◁ bigSqMergeUp d M)))
    (tbi := N ◁ (bigSqTailBoxIso d M P).inv) (tb := N ◁ (bigSqTailBoxIso d M P).hom)
    (c := N ◁ (ShadowEvents.zigSinkMap (bigSqEvTail d M) (bigSqSinkPC d M) ▷ P))
    (v := N ◁ (α_ (upperEvents d).braided.T P (Cattrace.ScalarBox.scalarBox (shWord d M))).inv ≫
      (α_ N ((upperEvents d).braided.T ≫ P) (Cattrace.ScalarBox.scalarBox (shWord d M))).inv)
    (tailI := (upperEvents d).braided.shTailIso (shWord d M) (P ≫ ((lowerEvents d).T ≫ N)))
    hρ htb
    (ShadowEvents.gammaLower_natural_right (lowerEvents d) (upperEvents d).braided N (P ◁ bigSqMergeUp d M))
    (ShadowEvents.gammaLower_natural_sinkSnd (lowerEvents d) (bigSqEvTail d M) (bigSqSinkPC d M) N P)
    hTail
    (bigSq_sc_hom_tailBox d.coev d.ev (upperEvents d).braided.coev (upperEvents d).braided.ev (shWord d M) N P)
    hSB hNu

end

end TwoDualizableData

end Cattrace
