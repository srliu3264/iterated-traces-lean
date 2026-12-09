import Cattrace.Paper.UmbraSquareBWeak.BraidedPairDatum
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSource
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSinkFst
import Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd
import Cattrace.Bicategory.Monoidal.ShadowEvents.Upper
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements
import Cattrace.Paper.UmbraSquareBWeak.RightHalf
import Cattrace.Paper.UmbraSquareBWeak.RightNormalForm
import Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement

/-!
# The frames agree at the source, from the cocycle at one instance, three passengers and three frame statements

Thirteen definitions, three propositions and six theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN3, 2026-12-02).
The module is typed over `[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (three formal lemmas apart: `bigSq_mid_m1`,
`bigSq_mid_m2`, `bigSq_mid_chase` hold in any category). Data: `d : TwoDualizableData A`, `M N P : A ⟶ A`. The notation is that of
`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells` and `Cattrace.Paper.UmbraSquareBWeak.BraidedPairDatum`: `C = d.coev`,
`E = d.ev`, `C* = d.coevDual`, `E* = d.evDual`, `b′ = braid A* A`, `F_P = genSink d P`, `G_M = genSource d M`, `Q = (genSinkEvents d P).T = Z(C, F_P)`,
`P̂ = (upperEvents d).braided = (A*, E* ⊙ b′, b′ ⊙ C*)`, `T̂ = P̂.T`, `ζ` the conversion `ShadowEventsUpper.zigzagIso`; (LS) and (LC) in the
declaration docstrings are the passenger isomorphisms `Cattrace.ZigzagBraided.passLoSnk` and `Cattrace.ZigzagBraided.passLoSrc` of a zigzag
(`Cattrace.Bicategory.Monoidal.ZigzagBraided.Passenger`).

The module reduces the proposition `FramesAgreeSrc d M N P` of `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeStatements` to eight
propositions: the cocycle instance `MidCocycle d M N P`, `UAtSource d M N P`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.Statement`), three passenger propositions of the raw rotation, and three frame statements
that hold no rotation.

## The cells

* `bigSqShSinkIso dR φ X`, `bigSqShSourceIso dR χ X` — a 2-isomorphism of the closure sink, of the closure source, on the closed word
  (no datum).
* `bigSqEvK d = (A*, C, b′ ⊙ C*) : ShadowEvents A`, with zigzag `K̂ = (bigSqEvK d).T`; `bigSqUps d : T* ≅ T̂` (`bigSqTStarIso d`, then `ζ(E*, C*)`).
* `bigSqBeta1 d N P : (N ⊙ T*) ⊙ Q ≅ N ⊙ (T̂ ⊙ Q)`; `bigSqBeta2 d P : P ⊙ K̂ ≅ Q` (`Cattrace.ZigzagBraided.passLoSnk`, then `bigSqSinkPass d P` inverted in the sink
  slot).
* The conversion: `μK : b′ ⊙ C* ≅ (U_{A*} ⊗ K̂) ⊙ E` is a VARIABLE, an arbitrary isomorphism; every cell and statement below takes it as a
  parameter. `bigSqMuF d P μK : F_P ≅ (U_{A*} ⊗ Q) ⊙ E` is derived from it (`bigSqSinkPass`, `μK`, the tensorator `tensorLeftComp`,
  `bigSqBeta2`); `bigSqZetaF d P μK : Q ⊙ T ≅ Q`; `bigSqBeta3 d M P μK : Q ⊙ (T ⊙ M) ≅ P ⊙ Z°(G_M, C*)` (`bigSqZetaF`, then `bigSqCurl d P M`).
* `bigSqMidA1`, `bigSqMidB1`, `bigSqMidA2`, `bigSqMidB2` (each at `d M N P μK`) — the source and target readings of two rotations: slot
  isomorphisms at `bigSqMuF` or `μK` and at `bigSqSrcNu d M`, the closure-level passengers `ShadowEvents.shPassSnk`,
  `ShadowEvents.shPassSrc` (`Cattrace.Bicategory.Monoidal.ShadowEvents.PassengerSnd`), re-bracketings, `bigSqBeta1`, `bigSqBeta2`.

## The two matchings (proved)

* `bigSq_gammaL_of_passenger` — from `ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEvents d) M (N ⊙ T*) Q`:
  `(gammaLower (genSinkEvents d P) (lowerEvents d) M (N ⊙ T*)).hom = bigSqMidA1 ≫ (gammaLower (lowerEvents d) (lowerEvents d) M (N ⊙ (T̂ ⊙ Q))).hom ≫ bigSqMidB1`.
  Proof: `bigSq_mid_m1` with `ShadowEvents.gammaLower_natural_sink` at `bigSqMuF`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSink`) and `ShadowEvents.gammaLower_natural_right` at `bigSqBeta1`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerNatural`).
* `bigSq_gammaBr_of_passengers` — from `ShadowEvents.GammaPassSrcFst (bigSqEvK d) P̂ M (T ⊙ N) P` and
  `ShadowEvents.GammaPassSnkFst (lowerEvents d) P̂ (M ⊙ T ⊙ N) P K̂`:
  `(gammaLower (genSourceEvents d M).braided P̂ (T ⊙ N) P).hom = bigSqMidA2 ≫ (gammaLower (lowerEvents d) P̂ (M ⊙ T ⊙ N) Q).hom ≫ bigSqMidB2`.
  Proof: `bigSq_mid_m2` with `ShadowEvents.gammaLower_natural_source` at `bigSqSrcNu d M`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerInnerSource`), `gammaLower_natural_sink` at `μK` and `gammaLower_natural_right` at
  `bigSqBeta2`.

## The three frame statements (propositions, not proved in this module; no rotation)

* `MidSourceFrame d M N P μK` — `kappaCshHead d (M ⊙ T ⊙ N ⊙ T*) P ≫ bigSqMidA1` equals `⟨⟨bigSqSrcCompare d M N P⟩`, `kappaCshHeadUp`,
  `ζ(E*, C*)` on `T°`, `nuOpen`, `bigSqMidA2` and the first re-bracketing of the cocycle.
* `MidBoxFrame d M N P μK` — `bigSqMidB1 ≫ ⟨bigSqMidBox d M N P⟩ ≫ ⟨N ◁ (T̂ ◁ bigSqBeta3⁻¹)⟩` is the second re-bracketing of the cocycle.
* `MidTargetFrame d M N P μK` — `P̂.shMapIso (bigSqBeta3 ▷ (T ⊙ N))` equals the third re-bracketing of the cocycle, `bigSqMidB2`, `nuOpen`
  inverted, `ζ(G_M, C*)⁻¹` in the box of the upper word, and `bigSqNuTgt d M N P`.

## The reduction

`FramesAgreeSrc_of_cocycle (μK) : MidCocycle d M N P → UAtSource d M N P → GammaPassSnkFst … Q → GammaPassSnkFst … K̂ →
GammaPassSrcFst … → MidSourceFrame d M N P μK → MidBoxFrame d M N P μK → MidTargetFrame d M N P μK → FramesAgreeSrc d M N P` — for
every `μK`. Proof: the assembly `bigSq_mid_chase` at the two matchings, the naturality of the transfer in its second box along
`bigSqBeta3` (`gammaLower_natural_right`), and the hypotheses. `MidCocycle d M N P` is a theorem, `midCocycle_landed` of
`Cattrace.Paper.UmbraSquareBWeak.BraidedPairDatum`; this module takes it as a hypothesis.

**Source.** No document states it. It is a step of the direct route for the weak big square: the second level of the chase that proves
the two normal forms equal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-! ### Formal lemmas (any category) -/

/-- The middle-factor matching: a rotation conjugated by a slot isomorphism, a passenger form, a box isomorphism. -/
theorem bigSq_mid_m1 {C : Type*} [Category C] {X0 X1 X2 X3 X4 Y0 Y1 Y2 Y3 : C}
    {Γ : X0 ⟶ Y0} {Γ' : X1 ⟶ Y1} {Γ'' : X3 ⟶ Y2} {Γm : X4 ⟶ Y3}
    (sμ : X0 ≅ X1) (tμ : Y0 ≅ Y1) {pS : X1 ⟶ X2} {a : X2 ⟶ X3} {θs : Y2 ⟶ Y1} (F1 : X3 ≅ X4) (G1 : Y2 ≅ Y3)
    (h1 : sμ.hom ≫ Γ' = Γ ≫ tμ.hom) (h2 : Γ' = pS ≫ a ≫ Γ'' ≫ θs) (h3 : F1.hom ≫ Γm = Γ'' ≫ G1.hom) :
    Γ = (sμ.hom ≫ pS ≫ a ≫ F1.hom) ≫ Γm ≫ (G1.inv ≫ θs ≫ tμ.inv) := by
  have e1 : Γ = sμ.hom ≫ Γ' ≫ tμ.inv := by
    rw [← Category.assoc, h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e3 : Γ'' = F1.hom ≫ Γm ≫ G1.inv := by
    rw [← Category.assoc, h3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e1, h2, e3]; simp only [Category.assoc]

/-- The left-side matching: two slot isomorphisms, two passenger forms, a box isomorphism. -/
theorem bigSq_mid_m2 {C : Type*} [Category C] {XKM Xbr YKM Ybr X5 XK YK XK' YK' X6 XK'' YK'' Xl Yl : C}
    {Γbr : Xbr ⟶ Ybr} {ΓKM : XKM ⟶ YKM} {ΓK : XK ⟶ YK} {ΓK' : XK' ⟶ YK'} {ΓK'' : XK'' ⟶ YK''} {Γl : Xl ⟶ Yl}
    (sχ : XKM ≅ Xbr) (tχ : YKM ≅ Ybr) {pC : XKM ⟶ X5} {a2 : X5 ⟶ XK} {θ2s : YK ⟶ YKM}
    (sμ : XK ≅ XK') (tμ : YK ≅ YK') {pS : XK' ⟶ X6} {a3 : X6 ⟶ XK''} {θ3s : YK'' ⟶ YK'}
    (F2 : XK'' ≅ Xl) (G2 : YK'' ≅ Yl)
    (h1 : sχ.hom ≫ Γbr = ΓKM ≫ tχ.hom) (h2 : ΓKM = pC ≫ a2 ≫ ΓK ≫ θ2s)
    (h3 : sμ.hom ≫ ΓK' = ΓK ≫ tμ.hom) (h4 : ΓK' = pS ≫ a3 ≫ ΓK'' ≫ θ3s)
    (h5 : F2.hom ≫ Γl = ΓK'' ≫ G2.hom) :
    Γbr = (sχ.inv ≫ pC ≫ a2 ≫ sμ.hom ≫ pS ≫ a3 ≫ F2.hom) ≫ Γl ≫ (G2.inv ≫ θ3s ≫ tμ.inv ≫ θ2s ≫ tχ.hom) := by
  have e1 : Γbr = sχ.inv ≫ ΓKM ≫ tχ.hom := by
    rw [← h1, Iso.inv_hom_id_assoc]
  have e3 : ΓK = sμ.hom ≫ ΓK' ≫ tμ.inv := by
    rw [← Category.assoc, h3, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e5 : ΓK'' = F2.hom ≫ Γl ≫ G2.inv := by
    rw [← Category.assoc, h5, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e1, h2, e3, h4, e5]; simp only [Category.assoc]

/-- **The assembly of the second-level chase of `FramesAgreeSrc`** (any category). -/
theorem bigSq_mid_chase {C : Type*} [Category C] {Z0 Z0' X0 Y0 Xm Ym W X3 Y3 Xbr Ybr Xl Yl U0 U1 U2 U3 V : C}
    {pre : Z0 ⟶ X0} {ΓL : X0 ⟶ Y0} {mid : Y0 ⟶ W} {𝒳 : W ⟶ V}
    {cmp : Z0 ⟶ Z0'} {pre' : Z0' ⟶ U0} {Γup : U0 ⟶ U3} {nuT : U3 ⟶ V}
    {A1 : X0 ⟶ Xm} {Γm : Xm ⟶ Ym} {B1 : Ym ⟶ Y0}
    (F3 : X3 ≅ W) {Γ3 : X3 ⟶ Y3} {G3 : Y3 ⟶ V}
    {A2 : Xbr ⟶ Xl} {Γl : Xl ⟶ Yl} {B2 : Yl ⟶ Ybr} {Γbr : Xbr ⟶ Ybr}
    {u1a : U0 ⟶ U1} {u1b : U1 ⟶ Xbr} {u2a : Ybr ⟶ U2} {u2b : U2 ⟶ U3}
    {c1 : Xl ⟶ Xm} {c2 : Ym ⟶ X3} {c3 : Y3 ⟶ Yl}
    (hL : ΓL = A1 ≫ Γm ≫ B1) (hX : F3.hom ≫ 𝒳 = Γ3 ≫ G3) (hBr : Γbr = A2 ≫ Γl ≫ B2)
    (hU : Γup = u1a ≫ u1b ≫ Γbr ≫ u2a ≫ u2b) (hCoc : Γl = c1 ≫ Γm ≫ c2 ≫ Γ3 ≫ c3)
    (hS : pre ≫ A1 = cmp ≫ pre' ≫ u1a ≫ u1b ≫ A2 ≫ c1)
    (hB : B1 ≫ mid ≫ F3.inv = c2)
    (hT : G3 = c3 ≫ B2 ≫ u2a ≫ u2b ≫ nuT) :
    pre ≫ ΓL ≫ mid ≫ 𝒳 = cmp ≫ pre' ≫ Γup ≫ nuT := by
  have eX : 𝒳 = F3.inv ≫ Γ3 ≫ G3 := by rw [← hX, Iso.inv_hom_id_assoc]
  calc pre ≫ ΓL ≫ mid ≫ 𝒳 = (pre ≫ A1) ≫ Γm ≫ (B1 ≫ mid ≫ F3.inv) ≫ Γ3 ≫ G3 := by
        rw [hL, eX]; simp only [Category.assoc]
    _ = cmp ≫ pre' ≫ u1a ≫ u1b ≫ A2 ≫ (c1 ≫ Γm ≫ c2 ≫ Γ3 ≫ c3) ≫ B2 ≫ u2a ≫ u2b ≫ nuT := by
        rw [hS, hB, hT]; simp only [Category.assoc]
    _ = cmp ≫ pre' ≫ Γup ≫ nuT := by
        rw [← hCoc, hU, hBr]; simp only [Category.assoc]

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

noncomputable section

/-! ### Slot isomorphisms on the closed word -/

/-- A 2-isomorphism of the closure SINK on the closed word (`ShadowEvents.shSinkMapSrc` on an isomorphism; the same text). -/
def bigSqShSinkIso {R : B} (dR : ShadowEvents R) {e' : dR.dual ⊗ R ⟶ unitObj B} (φ : dR.ev ≅ e') (X : R ⟶ R) :
    dR.sh X ≅ (dR.withSink e').sh X :=
  whiskerLeftIso dR.coev (whiskerLeftIso (X ⊗ₘ 𝟙 dR.dual) (whiskerLeftIso (braid R dR.dual) φ))

/-- A 2-isomorphism of the closure SOURCE on the closed word (`ShadowEvents.shSourceMapSrc` on an isomorphism; the same text). -/
def bigSqShSourceIso {R : B} (dR : ShadowEvents R) {c' : unitObj B ⟶ R ⊗ dR.dual} (χ : dR.coev ≅ c') (X : R ⟶ R) :
    dR.sh X ≅ (dR.withSource c').sh X :=
  whiskerRightIso χ ((X ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))

variable {A : B} (d : TwoDualizableData A) (M N P : A ⟶ A)

/-! ### The cells -/

/-- The raw pair `(C, b′ ⊙ C*)`: the genuine source with the braided sink of the upper pair (NOT the events of a datum:
its zigzag `K̂ = Z(C, b′C*)` is the curl). -/
abbrev bigSqEvK : ShadowEvents A := ⟨d.dual, d.coev, braid d.dual A ≫ d.coevDual⟩

/-- `T* ≅ Z(E* b′, b′ C*)`: the re-bracketing `T* ≅ Z°(E*, C*)` and `ζ(E*, C*)`. Triangle-free. -/
def bigSqUps : d.TStar ≅ (upperEvents d).braided.T := bigSqTStarIso d ≪≫ (upperEvents d).zigzagIso

/-- The second box of the middle factor: `(N ⊙ T*) ⊙ Q ≅ N ⊙ (T̂ ⊙ Q)` (`ζ(E*, C*)` in the second box). -/
def bigSqBeta1 : (N ≫ d.TStar) ≫ (genSinkEvents d P).T ≅ N ≫ ((upperEvents d).braided.T ≫ (genSinkEvents d P).T) :=
  α_ N d.TStar ((genSinkEvents d P).T) ≪≫ whiskerLeftIso N (whiskerRightIso (bigSqUps d) ((genSinkEvents d P).T))

/-- `P ⊙ K̂ ≅ Q`: `P` into the sink of `K̂ = Z(C, b′C*)` ((LS), `Cattrace.ZigzagBraided.passLoSnk`), then `(U ⊗ P) ⊙ b′ ⊙ C* ≅ F_P` (`bigSqSinkPass`, inverted) in
the sink slot. The first factor of `bigSqCurl`, inverted. -/
def bigSqBeta2 : P ≫ (bigSqEvK d).T ≅ (genSinkEvents d P).T :=
  Cattrace.ZigzagBraided.passLoSnk P d.coev (braid d.dual A ≫ d.coevDual) ≪≫ Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqSinkPass d P).symm

variable (μK : braid d.dual A ≫ d.coevDual ≅ (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) ≫ d.ev)

/-- **The conversion of the sink `F_P`, derived from `μK`**: `F_P ≅ (U ⊗ P) ⊙ (b′ C*) ≅ (U ⊗ P) ⊙ (U ⊗ K̂) ⊙ E ≅ (U ⊗ (P ⊙ K̂)) ⊙ E ≅
(U ⊗ Q) ⊙ E` — `bigSqSinkPass`, `μK`, the tensorator of `U_{A*} ⊗ −`, `bigSqBeta2`. -/
def bigSqMuF : genSink d P ≅ (𝟙 d.dual ⊗ₘ (genSinkEvents d P).T) ≫ d.ev :=
  bigSqSinkPass d P ≪≫ whiskerLeftIso (𝟙 d.dual ⊗ₘ P) μK ≪≫
    (α_ (𝟙 d.dual ⊗ₘ P) (𝟙 d.dual ⊗ₘ (bigSqEvK d).T) d.ev).symm ≪≫
    whiskerRightIso (tensorLeftComp d.dual P (bigSqEvK d).T ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 d.dual)) (bigSqBeta2 d P))) d.ev

/-- `Q ⊙ T ≅ Q`: `Q` into the sink of `T` ((LS), `Cattrace.ZigzagBraided.passLoSnk`), then the conversion `bigSqMuF` inverted in the sink slot. -/
def bigSqZetaF : (genSinkEvents d P).T ≫ (lowerEvents d).T ≅ (genSinkEvents d P).T :=
  Cattrace.ZigzagBraided.passLoSnk ((genSinkEvents d P).T) d.coev d.ev ≪≫ Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK).symm

/-- The second box of the third factor: `Q ⊙ (T ⊙ M) ≅ P ⊙ Z°(G_M, C*)` — `Q ⊙ T ≅ Q` (`bigSqZetaF`), then `curl`. -/
def bigSqBeta3 : (genSinkEvents d P).T ≫ ((lowerEvents d).T ≫ M) ≅ P ≫ (genSourceEvents d M).T :=
  (α_ ((genSinkEvents d P).T) (lowerEvents d).T M).symm ≪≫ whiskerRightIso (bigSqZetaF d P μK) M ≪≫ bigSqCurl d P M

/-- **`A₁`**: the source reading of the middle factor, `Sh_{(C,F_P)}(M ⊙ T ⊙ N ⊙ T*) ⟶ ⟨M ⊙ (T ⊙ (N ⊙ (T̂ ⊙ Q)))⟩` — the sink `F_P` read as
`(U ⊗ Q) ⊙ E` (`bigSqMuF`), the passenger `Q` out of the closure sink (`shPassSnk`), two associators, `ζ(E*, C*)` on `T*`. -/
def bigSqMidA1 :
    (genSinkEvents d P).sh (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) ⟶
      (lowerEvents d).sh (M ≫ ((lowerEvents d).T ≫ (N ≫ ((upperEvents d).braided.T ≫ (genSinkEvents d P).T)))) :=
  (bigSqShSinkIso (genSinkEvents d P) (bigSqMuF d P μK) (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar)))).hom ≫
    ((lowerEvents d).shPassSnk ((genSinkEvents d P).T) (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar)))).hom ≫
    ((lowerEvents d).shMapIso (α_ M ((lowerEvents d).T ≫ (N ≫ d.TStar)) ((genSinkEvents d P).T) ≪≫
      whiskerLeftIso M (α_ (lowerEvents d).T (N ≫ d.TStar) ((genSinkEvents d P).T)))).hom ≫
    ((lowerEvents d).shMapIso (whiskerLeftIso M (whiskerLeftIso (lowerEvents d).T (bigSqBeta1 d N P)))).hom

/-- **`B₁`**: the target reading of the middle factor, `⟨(N ⊙ (T̂ ⊙ Q)) ⊙ (T ⊙ M)⟩ ⟶ ⟨(N ⊙ T*) ⊙ (Q ⊙ M)⟩` — `ζ(E*, C*)⁻¹`, `Q` into the
sink of `T` ((LS)), the conversion `bigSqMuF` inverted in the sink of the zigzag. -/
def bigSqMidB1 :
    (lowerEvents d).sh ((N ≫ ((upperEvents d).braided.T ≫ (genSinkEvents d P).T)) ≫ ((lowerEvents d).T ≫ M)) ⟶
      (lowerEvents d).sh ((N ≫ d.TStar) ≫ ((genSinkEvents d P).T ≫ M)) :=
  ((lowerEvents d).shMapIso (whiskerRightIso (bigSqBeta1 d N P) ((lowerEvents d).T ≫ M))).inv ≫
    ((lowerEvents d).shMapIso (whiskerLeftIso (N ≫ d.TStar)
        (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk ((genSinkEvents d P).T) d.coev d.ev).symm M ≪≫ α_ ((genSinkEvents d P).T) (lowerEvents d).T M) ≪≫
      (α_ (N ≫ d.TStar) ((genSinkEvents d P).T) ((lowerEvents d).T ≫ M)).symm)).inv ≫
    ((lowerEvents d).shMapIso (whiskerLeftIso (N ≫ d.TStar)
      (whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK)) M))).inv

/-- **`A₂`**: the source reading of the left side, `Sh_{(G_M b′, b′C*)}((T ⊙ N) ⊙ (T̂ ⊙ P)) ⟶ ⟨(M ⊙ (T ⊙ N)) ⊙ (T̂ ⊙ Q)⟩` — `ν_{A,A*}` closes
the pair behind `C ⊙ X_M` (`bigSqSrcNu⁻¹`), the passenger `M` out of the closure source (`shPassSrc`), an associator, the sink `b′C*` read
as `(U ⊗ K̂) ⊙ E` (`μK`), the passenger `K̂` out of the closure sink (`shPassSnk`), two associators, `P ⊙ K̂ ≅ Q`. -/
def bigSqMidA2 :
    (genSourceEvents d M).braided.sh (((lowerEvents d).T ≫ N) ≫ ((upperEvents d).braided.T ≫ P)) ⟶
      (lowerEvents d).sh ((M ≫ ((lowerEvents d).T ≫ N)) ≫ ((upperEvents d).braided.T ≫ (genSinkEvents d P).T)) :=
  (bigSqShSourceIso ((bigSqEvK d).withSource (d.coev ≫ (M ⊗ₘ 𝟙 d.dual))) (bigSqSrcNu d M)
      (((lowerEvents d).T ≫ N) ≫ ((upperEvents d).braided.T ≫ P))).inv ≫
    ((bigSqEvK d).shPassSrc M (((lowerEvents d).T ≫ N) ≫ ((upperEvents d).braided.T ≫ P))).hom ≫
    ((bigSqEvK d).shMapIso (α_ M ((lowerEvents d).T ≫ N) ((upperEvents d).braided.T ≫ P)).symm).hom ≫
    (bigSqShSinkIso (bigSqEvK d) μK ((M ≫ ((lowerEvents d).T ≫ N)) ≫ ((upperEvents d).braided.T ≫ P))).hom ≫
    ((lowerEvents d).shPassSnk (bigSqEvK d).T ((M ≫ ((lowerEvents d).T ≫ N)) ≫ ((upperEvents d).braided.T ≫ P))).hom ≫
    ((lowerEvents d).shMapIso (α_ (M ≫ ((lowerEvents d).T ≫ N)) ((upperEvents d).braided.T ≫ P) (bigSqEvK d).T ≪≫
      whiskerLeftIso (M ≫ ((lowerEvents d).T ≫ N)) (α_ (upperEvents d).braided.T P (bigSqEvK d).T))).hom ≫
    ((lowerEvents d).shMapIso (whiskerLeftIso (M ≫ ((lowerEvents d).T ≫ N))
      (whiskerLeftIso (upperEvents d).braided.T (bigSqBeta2 d P)))).hom

/-- **`B₂`**: the target reading of the left side, `Sh_P̂(Q ⊙ (T ⊙ (M ⊙ (T ⊙ N)))) ⟶ Sh_P̂(P ⊙ (Z(G_M b′, b′C*) ⊙ (T ⊙ N)))` — `Q ≅ P ⊙ K̂`,
`K̂` into the sink of `T` ((LS)), `μK⁻¹` in the sink of the zigzag, `M` into the source of `K̂` ((LC)), `ν_{A,A*}⁻¹` in the source slot
(`bigSqSrcNu`). -/
def bigSqMidB2 :
    (upperEvents d).braided.sh ((genSinkEvents d P).T ≫ ((lowerEvents d).T ≫ (M ≫ ((lowerEvents d).T ≫ N)))) ⟶
      (upperEvents d).braided.sh (P ≫ ((genSourceEvents d M).braided.T ≫ ((lowerEvents d).T ≫ N))) :=
  ((upperEvents d).braided.shMapIso
      (whiskerRightIso (bigSqBeta2 d P) ((lowerEvents d).T ≫ (M ≫ ((lowerEvents d).T ≫ N))))).inv ≫
    ((upperEvents d).braided.shMapIso (whiskerLeftIso P
        (whiskerRightIso (Cattrace.ZigzagBraided.passLoSnk (bigSqEvK d).T d.coev d.ev).symm (M ≫ ((lowerEvents d).T ≫ N)) ≪≫
          α_ (bigSqEvK d).T (lowerEvents d).T (M ≫ ((lowerEvents d).T ≫ N))) ≪≫
      (α_ P (bigSqEvK d).T ((lowerEvents d).T ≫ (M ≫ ((lowerEvents d).T ≫ N)))).symm)).inv ≫
    ((upperEvents d).braided.shMapIso (whiskerLeftIso P
      (whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev μK) (M ≫ ((lowerEvents d).T ≫ N))))).inv ≫
    ((upperEvents d).braided.shMapIso (whiskerLeftIso P
      (whiskerRightIso (Cattrace.ZigzagBraided.passLoSrc d.coev (braid d.dual A ≫ d.coevDual) M).symm ((lowerEvents d).T ≫ N) ≪≫
        α_ (bigSqEvK d).T M ((lowerEvents d).T ≫ N)))).inv ≫
    ((upperEvents d).braided.shMapIso (whiskerLeftIso P
      (whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSrcIso (bigSqSrcNu d M) (braid d.dual A ≫ d.coevDual)) ((lowerEvents d).T ≫ N)))).hom

/-! ### The matchings -/

/-- **The middle factor of the cocycle is `Γ_L`** (from the sink passenger `Q` of the first pair `(C, E)`): by the
naturality of the raw rotation in the sink of its first pair (at the conversion `bigSqMuF`) and in its second box (at `bigSqBeta1`). -/
theorem bigSq_gammaL_of_passenger
    (hSnkF : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEvents d) M (N ≫ d.TStar) ((genSinkEvents d P).T)) :
    (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M (N ≫ d.TStar)).hom =
      bigSqMidA1 d M N P μK ≫
        (ShadowEvents.gammaLower (lowerEvents d) (lowerEvents d) M (N ≫ ((upperEvents d).braided.T ≫ (genSinkEvents d P).T))).hom ≫
        bigSqMidB1 d M N P μK :=
  bigSq_mid_m1
    (bigSqShSinkIso (genSinkEvents d P) (bigSqMuF d P μK) (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))))
    ((lowerEvents d).shMapIso (whiskerLeftIso (N ≫ d.TStar)
      (whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev (bigSqMuF d P μK)) M)))
    ((lowerEvents d).shMapIso (whiskerLeftIso M (whiskerLeftIso (lowerEvents d).T (bigSqBeta1 d N P))))
    ((lowerEvents d).shMapIso (whiskerRightIso (bigSqBeta1 d N P) ((lowerEvents d).T ≫ M)))
    (ShadowEvents.gammaLower_natural_sink (genSinkEvents d P) (lowerEvents d) (bigSqMuF d P μK).hom M (N ≫ d.TStar))
    (congrArg Iso.hom hSnkF)
    (ShadowEvents.gammaLower_natural_right (lowerEvents d) (lowerEvents d) M (bigSqBeta1 d N P).hom)

/-- **The left side of the cocycle is the braided rotation of `UAtSource`** (from the source passenger `M` of the first pair `(C, b′C*)` and the sink
passenger `K̂` of the first pair `(C, E)`): by the naturality of the raw rotation in the source of its first pair (at
`bigSqSrcNu d M`), in the sink of its first pair (at `μK`) and in its second box (at `bigSqBeta2`). -/
theorem bigSq_gammaBr_of_passengers
    (hSrcM : ShadowEvents.GammaPassSrcFst (bigSqEvK d) (upperEvents d).braided M ((lowerEvents d).T ≫ N) P)
    (hSnkK : ShadowEvents.GammaPassSnkFst (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) P (bigSqEvK d).T) :
    (ShadowEvents.gammaLower (genSourceEvents d M).braided (upperEvents d).braided ((lowerEvents d).T ≫ N) P).hom =
      bigSqMidA2 d M N P μK ≫
        (ShadowEvents.gammaLower (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) ((genSinkEvents d P).T)).hom ≫
        bigSqMidB2 d M N P μK :=
  bigSq_mid_m2
    (bigSqShSourceIso ((bigSqEvK d).withSource (d.coev ≫ (M ⊗ₘ 𝟙 d.dual))) (bigSqSrcNu d M)
      (((lowerEvents d).T ≫ N) ≫ ((upperEvents d).braided.T ≫ P)))
    ((upperEvents d).braided.shMapIso (whiskerLeftIso P
      (whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSrcIso (bigSqSrcNu d M) (braid d.dual A ≫ d.coevDual)) ((lowerEvents d).T ≫ N))))
    (bigSqShSinkIso (bigSqEvK d) μK ((M ≫ ((lowerEvents d).T ≫ N)) ≫ ((upperEvents d).braided.T ≫ P)))
    ((upperEvents d).braided.shMapIso (whiskerLeftIso P
      (whiskerRightIso (Cattrace.ZigzagBraided.zbLoMapSnkIso d.coev μK) (M ≫ ((lowerEvents d).T ≫ N)))))
    ((lowerEvents d).shMapIso (whiskerLeftIso (M ≫ ((lowerEvents d).T ≫ N))
      (whiskerLeftIso (upperEvents d).braided.T (bigSqBeta2 d P))))
    ((upperEvents d).braided.shMapIso
      (whiskerRightIso (bigSqBeta2 d P) ((lowerEvents d).T ≫ (M ≫ ((lowerEvents d).T ≫ N)))))
    (ShadowEvents.gammaLower_natural_source ((bigSqEvK d).withSource (d.coev ≫ (M ⊗ₘ 𝟙 d.dual))) (upperEvents d).braided
      (bigSqSrcNu d M).hom ((lowerEvents d).T ≫ N) P)
    (congrArg Iso.hom hSrcM)
    (ShadowEvents.gammaLower_natural_sink (bigSqEvK d) (upperEvents d).braided μK.hom (M ≫ ((lowerEvents d).T ≫ N)) P)
    (congrArg Iso.hom hSnkK)
    (ShadowEvents.gammaLower_natural_right (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) (bigSqBeta2 d P).hom)

/-! ### The three frame statements -/

/-- **The source frames agree** (a proposition; NOT proved here; rotation-free: no `Γ`; for a conversion `μK`): on
`⟨⟨(M ⊙ (T ⊙ (N ⊙ T*))) ⊙ P⟩`, into `⟨M ⊙ (T ⊙ (N ⊙ (T̂ ⊙ Q)))⟩`,
`pre ; A₁ = ⟨⟨re-bracketing⟩ ; pre° ; ⟨(T ⊙ N) ◁ ζ(E*, C*) ▷ P⟩° ; nuOpen ; A₂ ; ⟨a⟩`.
Left: `pre` (the tensorator and `ν_{A,A*}⁻¹` at the gap `N T* | P`, into the word of `(C, F_P)`), then `bigSqMidA1`. Right:
`bigSqSrcCompare`, `pre°` (`ν_{A,A*}⁻¹` at the gap `M | T N`, into the upper word of `(G_M, C*)`), `ζ(E*, C*)` on `T°`, `nuOpen`
(`ν_{A,A*}⁻¹` before `C*`) — the source conversion of `UAtSource` — then `bigSqMidA2` and the first re-bracketing of the cocycle. -/
def MidSourceFrame : Prop :=
  kappaCshHead d (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) P ≫ bigSqMidA1 d M N P μK =
    d.csh.map (bigSqSrcCompare d M N P) ≫ kappaCshHeadUp d M ((d.T ≫ N) ≫ ((upperEvents d).T ≫ P)) ≫
      ((genSourceEvents d M).shMapIso (whiskerLeftIso (d.T ≫ N) (whiskerRightIso (upperEvents d).zigzagIso P))).hom ≫
      ((genSourceEvents d M).nuOpen ((d.T ≫ N) ≫ ((upperEvents d).braided.T ≫ P))).hom ≫
      bigSqMidA2 d M N P μK ≫
      ((lowerEvents d).shMapIso (α_ M ((lowerEvents d).T ≫ N) ((upperEvents d).braided.T ≫ (genSinkEvents d P).T) ≪≫
        whiskerLeftIso M (α_ (lowerEvents d).T N ((upperEvents d).braided.T ≫ (genSinkEvents d P).T)))).hom

/-- **The middle frames agree** (a proposition; NOT proved here; rotation-free; `⟨−⟩` of an identity of 2-cells of `B(A, A)`): between the
middle factor and the third factor of the cocycle, `B₁ ; ⟨bigSqMidBox⟩ ; ⟨N ◁ (T̂ ◁ bigSqBeta3⁻¹)⟩ = ⟨a⟩` (the second re-bracketing of the
cocycle), 2-cells `⟨(N ⊙ (T̂ ⊙ Q)) ⊙ (T ⊙ M)⟩ ⟶ ⟨N ⊙ (T̂ ⊙ (Q ⊙ (T ⊙ M)))⟩`. -/
def MidBoxFrame : Prop :=
  bigSqMidB1 d M N P μK ≫ d.sh.map (bigSqMidBox d M N P) ≫
      ((lowerEvents d).shMapIso (whiskerLeftIso N (whiskerLeftIso (upperEvents d).braided.T (bigSqBeta3 d M P μK)))).inv =
    ((lowerEvents d).shMapIso (α_ N ((upperEvents d).braided.T ≫ (genSinkEvents d P).T) ((lowerEvents d).T ≫ M) ≪≫
      whiskerLeftIso N (α_ (upperEvents d).braided.T (genSinkEvents d P).T ((lowerEvents d).T ≫ M)))).hom

/-- **The target frames agree** (a proposition; NOT proved here; rotation-free; for a conversion `μK`): on
`Sh_P̂((Q ⊙ (T ⊙ M)) ⊙ (T ⊙ N))`, into `Sh_P̂((P ⊙ Z°(G_M, C*)) ⊙ (T ⊙ N))`,
`Sh_P̂(bigSqBeta3 ▷ (T ⊙ N)) = Sh_P̂(a) ; B₂ ; nuOpen⁻¹ ; ⟨P ◁ ζ(G_M, C*)⁻¹ ▷ (T ⊙ N)⟩° ; nuTgt`.
Left: `Q ⊙ T ≅ Q` (`bigSqZetaF`), then `curl` (`P` out of the sink, `M` into the source, `ν_{A,A*}⁻¹` in the source slot, `ζ(G_M, C*)⁻¹`).
Right: the third re-bracketing of the cocycle, `bigSqMidB2`, the target conversion of `UAtSource` (`nuOpen⁻¹`, `ζ(G_M, C*)⁻¹` in the box of the
upper word), `bigSqNuTgt` (the re-bracketing and `nuOpen`). -/
def MidTargetFrame : Prop :=
  ((upperEvents d).braided.shMapIso (whiskerRightIso (bigSqBeta3 d M P μK) ((lowerEvents d).T ≫ N))).hom =
    ((upperEvents d).braided.shMapIso (α_ (genSinkEvents d P).T ((lowerEvents d).T ≫ M) ((lowerEvents d).T ≫ N) ≪≫
        whiskerLeftIso (genSinkEvents d P).T (α_ (lowerEvents d).T M ((lowerEvents d).T ≫ N)))).hom ≫
      bigSqMidB2 d M N P μK ≫
      ((upperEvents d).nuOpen (P ≫ ((genSourceEvents d M).braided.T ≫ (d.T ≫ N)))).inv ≫
      ((upperEvents d).shMapIso (whiskerLeftIso P (whiskerRightIso (genSourceEvents d M).zigzagIso.symm (d.T ≫ N)))).hom ≫
      (bigSqNuTgt d M N P).hom

/-! ### The reduction -/

/-- **`FramesAgreeSrc` from the cocycle at ONE instance**: `FramesAgreeSrc` follows, for any conversion `μK`, from the cocycle instance
`MidCocycle` (`ShadowDatum.gammaLower_cocycle_weak` at the genuine datum `bigSqBrDatum d`: `midCocycle_landed`), the
proposition `UAtSource`, the sink passenger of the first pair twice (`GammaPassSnkFst`: the box `Q = Z(C, F_P)` for the middle
factor, the box `K̂ = Z(C, b′C*)` for the left side), the source passenger of the first pair once (`GammaPassSrcFst`, the passenger `M`)
and the three frame statements — by the naturality of the raw rotation in the sink and the source of its first pair and
in its second box. -/
theorem FramesAgreeSrc_of_cocycle
    (hCoc : MidCocycle d M N P) (hU : UAtSource d M N P)
    (hSnkF : ShadowEvents.GammaPassSnkFst (lowerEvents d) (lowerEvents d) M (N ≫ d.TStar) ((genSinkEvents d P).T))
    (hSnkK : ShadowEvents.GammaPassSnkFst (lowerEvents d) (upperEvents d).braided (M ≫ ((lowerEvents d).T ≫ N)) P (bigSqEvK d).T)
    (hSrcM : ShadowEvents.GammaPassSrcFst (bigSqEvK d) (upperEvents d).braided M ((lowerEvents d).T ≫ N) P)
    (hS : MidSourceFrame d M N P μK) (hB : MidBoxFrame d M N P μK) (hT : MidTargetFrame d M N P μK) :
    FramesAgreeSrc d M N P :=
  bigSq_mid_chase
    ((lowerEvents d).shMapIso (whiskerLeftIso N (whiskerLeftIso (upperEvents d).braided.T (bigSqBeta3 d M P μK))))
    (bigSq_gammaL_of_passenger d M N P μK hSnkF)
    (ShadowEvents.gammaLower_natural_right (lowerEvents d) (upperEvents d).braided N (bigSqBeta3 d M P μK).hom)
    (bigSq_gammaBr_of_passengers d M N P μK hSrcM hSnkK)
    (congrArg Iso.hom hU)
    hCoc hS hB hT

end

end TwoDualizableData

end Cattrace
