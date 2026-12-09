import Cattrace.Paper.UmbraSquareBWeak.LeftHalfOfScalarTail
import Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.TriangleStar
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak.Words
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Paper.UmbraSquareBWeak.LeftHalfScalar

/-!
# The left column of `big_square_weak`, merger first, and the left normal form

Six definitions, two propositions and two theorems, both proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). A 0-cell
`A` of a weak symmetric monoidal bicategory with data `d : TwoDualizableData A` and 1-cells `M N P : A ⟶ A`; the module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (`bigSq_replace_tail` holds in any category). The left column is the
left side of the target `Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`, written here on the data `d` as in
`Cattrace.Paper.UmbraSquareBWeak.LeftHalf`; the target itself is not described here.

Letters: `C = d.coev`, `E* = d.evDual`, `△ = d.triangle`, `△* = d.triangleStar : U_A ⟶ T*` (`Cattrace.Bicategory.Monoidal.TriangleStar`),
`T* = d.TStar`; `P_A = d.splitP`, `P*_A = d.splitPStar`, `Q* = d.splitQStar` (`Cattrace.Bicategory.Monoidal.DualTriangleCompare`) and
`ε_P = d.adjP.counit` (`Cattrace.Bicategory.Monoidal.TriangleAdjunction`); `F = genSink d P` is the generalized sink, `s = E* ⊙ F`,
`C_E = genSinkUnit d P`, `pre = kappaCshHead` (`Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`);
`Z(C, F) = MonoidalBicategory.triangleOneCell d.coev F` is the zigzag 1-cell at the sink `F`; `Cattrace.ScalarBox.scalarBox s : A ⟶ A` is the scalar
box `R•_A ⊙ (U_A ⊗ s) ⊙ R_A`, `Cattrace.ScalarBox.sc` and `Cattrace.ScalarBox.scBox` the extractions of a scalar from a zigzag box and of a scalar box between two
boxes of a lower word (`Cattrace.Bicategory.Monoidal.ScalarBox`). `zigSinkFrame`, `sinkFrame`, `sinkFrameSquarePC` are the frames and the side
"`△*` then `ε_P`" of Figure 6.25 in the sink frame (`Cattrace.Paper.UmbraSquareBWeak.DualTriangleFrames`).

## The merger inside the zigzag box

* `bigSq_replace_tail` — formal, in any category: three composable arrows replaced by two under three prefixes and one suffix.
* `bigSqZigSplit d F : Z(C, F) ≅ zigSinkFrame d F` — `Z(C, F) ≅ P_A ⊙ ((U_A ⊗ F) ⊙ R_A)`, two associators.
* `bigSqFrameScalar d F : Q* ⊙ sinkFrame d F ≅ Cattrace.ScalarBox.scalarBox (E* ⊙ F)` — two associators and the tensorator `tensorLeftComp A E* F`.
* `bigSqMerge d F : Z(C, F) ⟶ Cattrace.ScalarBox.scalarBox (E* ⊙ F)` — `bigSqZigSplit`, then `sinkFrameSquarePC d F` (`△*` inserted in front of `P_A`, then
  `ε_P` on `P*_A ⊙ P_A`), then `bigSqFrameScalar`.
* `LeftMergerSquare d M N P : Prop` —
  `shSinkMapTgt … C_E … ≫ (Cattrace.ScalarBox.sc d.coev d.ev d.coev d.ev s N M).hom ≫ ⟨N ◁ (△⁻¹ ▷ M ≫ l_M)⟩ ▷ s =
  ⟨N ◁ (bigSqMerge d F ▷ M)⟩ ≫ (Cattrace.ScalarBox.scBox d.coev d.ev s N M).hom`: carrying `C_E` into the zigzag box, extracting the scalar and
  removing the triangle is the merger inside the zigzag box followed by the extraction of the scalar box. Not proved in this
  module; the route proves it in a later module, with no hypothesis.
* `leftColumn_eq_mergerFirst` — from `hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) s M N` and
  `hMerge : LeftMergerSquare d M N P`, the left column equals
  `⟨⟨(M ◁ (l_N⁻¹ ≫ △ ▷ N)) ▷ P⟩ ≫ pre ≫ Γ ≫ ⟨N ◁ (bigSqMerge d F ▷ M)⟩ ≫ scBox ≫ γ_T ≫ λ_esh(P, N ⊙ M)`,
  `Γ = (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom`. Proof: `leftColumn_eq_rawRotation_of_scalarTail` of
  `Cattrace.Paper.UmbraSquareBWeak.LeftHalfOfScalarTail`, then `bigSq_replace_tail` at `hMerge`.

## The left normal form

* `bigSqMergeFrame d F : T* ⊙ Z(C, F) ⟶ Cattrace.ScalarBox.scalarBox (E* ⊙ F)` — the merger in the frame of the rotation at the boxes `(M, N ⊙ T*)`:
  `T* ⊙ Z(C, F)` is re-bracketed to `Q* ⊙ (P*_A ⊙ P_A) ⊙ sinkFrame d F` (`d.splitRightIso` inverted, `bigSqZigSplit`, two
  associators), `ε_P` is applied, a left unitor, then `bigSqFrameScalar`.
* `leftNormalForm d M N P : ⟨⟨(M ⊙ T ⊙ N ⊙ T*) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` — `pre` at `(M ⊙ T ⊙ N ⊙ T*, P)`; the raw rotation
  `(ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M (N ⊙ T*)).hom`; `bigSqMergeFrame d F` inside the word (between two
  associators); `(Cattrace.ScalarBox.scBox d.coev d.ev s N M).hom`; `γ_T`; `λ_esh(P, N ⊙ M)`. It is the left side of the proposition `NormalFormsAgree` of
  `Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgree`.
* `bigSqIns d M N : M ⊙ N ⟶ M ⊙ T ⊙ N ⊙ T*` — the insertion of the two triangles: `△` between `M` and `N`, `△*` after `N`.
* `LeftBridge d M N P : Prop` — the left column equals `⟨⟨bigSqIns d M N ▷ P⟩ ≫ leftNormalForm d M N P`. Not proved in this module;
  the route proves it in a later module, with no hypothesis.

No statement of the module mentions the field `triangleDual`.

**Source.** No document states it. The merger is the side "`△*` then `P_C`" of Figure 6.25 of Campbell–Ponto (`fig:dual_triangle_compare`;
`dualTriangleCompare`, `Cattrace.Bicategory.Monoidal.DualTriangleCompare`) read in the frame of a generalized sink. It is a step of the
direct route for the weak big square.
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

omit [SymmetricMonoidalBicategoryWeak B] in
/-- A formal step, in any category: three composable arrows replaced by two under three prefixes and one suffix. -/
theorem bigSq_replace_tail {C : Type*} [Category C] {x₀ x₁ x₂ x₃ y₁ y₂ y₃ y' z : C}
    {a₁ : x₀ ⟶ x₁} {a₂ : x₁ ⟶ x₂} {a₃ : x₂ ⟶ x₃} {p : x₃ ⟶ y₁} {q : y₁ ⟶ y₂} {r : y₂ ⟶ y₃}
    {u : x₃ ⟶ y'} {v : y' ⟶ y₃} {t : y₃ ⟶ z} (h : p ≫ q ≫ r = u ≫ v) :
    a₁ ≫ a₂ ≫ a₃ ≫ p ≫ q ≫ r ≫ t = a₁ ≫ a₂ ≫ a₃ ≫ u ≫ v ≫ t := by
  calc a₁ ≫ a₂ ≫ a₃ ≫ p ≫ q ≫ r ≫ t = a₁ ≫ a₂ ≫ a₃ ≫ (p ≫ q ≫ r) ≫ t := by simp only [Category.assoc]
    _ = a₁ ≫ a₂ ≫ a₃ ≫ (u ≫ v) ≫ t := by rw [h]
    _ = _ := by simp only [Category.assoc]

/-- The zigzag 1-cell at a generalized sink `F : A* ⊗ A ⟶ I`, in the frame of Figure 6.25: `Z(C₁, F) ≅ P ⊙ ((U_A ⊗ F) ⊙ R_A)` with
`P = d.splitP` (`zigSinkFrame d F`). Two associators of `B`. -/
def bigSqZigSplit (F : d.dual ⊗ A ⟶ unitObj B) : MonoidalBicategory.triangleOneCell d.coev F ≅ zigSinkFrame d F :=
  (α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A ≫ ((𝟙 A ⊗ₘ F) ≫ runit A))).symm ≪≫
    (α_ (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) (assoc A d.dual A) ((𝟙 A ⊗ₘ F) ≫ runit A)).symm

/-- What the merger leaves of the zigzag box is the scalar box: `Q* ⊙ ((U_A ⊗ F) ⊙ R_A) ≅ R•_A ⊙ (U_A ⊗ (E* ⊙ F)) ⊙ R_A`
(`Q* = d.splitQStar = R•_A ⊙ (U_A ⊗ E*)`): two associators of `B` and the tensorator of `U_A ⊗ −` at `(E*, F)`. -/
def bigSqFrameScalar (F : d.dual ⊗ A ⟶ unitObj B) :
    d.splitQStar ≫ sinkFrame d F ≅ Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ F) :=
  α_ (runitInv A) (𝟙 A ⊗ₘ d.evDual) ((𝟙 A ⊗ₘ F) ≫ runit A) ≪≫
    whiskerLeftIso (runitInv A)
      ((α_ (𝟙 A ⊗ₘ d.evDual) (𝟙 A ⊗ₘ F) (runit A)).symm ≪≫ whiskerRightIso (tensorLeftComp A d.evDual F) (runit A))

/-- **The merger inside the zigzag box**: `Z(C₁, F) ⟹ scalarBox(E* ⊙ F)` — `△*_A` inserted in front of `P`, then the counit `ε_P` of
`adj_P` on `P* ⊙ P` (the figure's `P_C` on `C* ⊙ C` with its through-strand; side (i) of Figure 6.25 in the sink frame,
`sinkFrameSquarePC`), then the remaining frame read as the scalar box. -/
def bigSqMerge (F : d.dual ⊗ A ⟶ unitObj B) :
    MonoidalBicategory.triangleOneCell d.coev F ⟶ Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ F) :=
  (bigSqZigSplit d F).hom ≫ sinkFrameSquarePC d F ≫ (bigSqFrameScalar d F).hom

/-- **The merger square of the left half** (a proposition; NOT proved here). In the shadow word `sh(N ⊙ Z(C₁, F) ⊙ M)`, `F = b′ ⊙ X_P ⊙ C*₂`,
`s = ⟨⟨P⟩⟩ = E* ⊙ F`: carrying the column's `C_E : F ⟹ E ⊙ s` into the zigzag box, extracting the scalar by `sc` and removing the triangle
by `△_A⁻¹` equals the merger `△* ; ε_P` inside the zigzag box followed by the extraction `scBox` of the scalar box:
`⟨N ◁ Z(C₁, C_E) ▷ M⟩ ; sc ; (⟨N ◁ (△⁻¹ ▷ M ; l_M)⟩ ▷ s) = ⟨N ◁ (bigSqMerge ▷ M)⟩ ; scBox`.
Proof in words: (1) `sc = ⟨N ◁ (zigScalar ▷ M)⟩ ; scBox(N ⊙ T, M)` up to associators, by definition (`Cattrace.ScalarBox.sc`); (2) `scBox` is natural in
the 2-cells of its first box (it is built from structure cells and pseudonaturality cells at the scalar box), so the removal
`N ⊙ T ⟹ N` passes it and becomes `△⁻¹ ▷ scalarBox s` inside; (3) the 2-cell `Z(C₁, F) ⟹ scalarBox s` so obtained — `U_A ⊗ C_E`, the
tensorator at `(E, s)`, the unit of `R ⊣ R•`, `△⁻¹` on `P ⊙ Q ≅ T` — is `sinkFrameOwn d F` followed by `bigSqFrameScalar`: the two
differ by splitting and re-merging `U_A ⊗ (E* ⊙ F)` with the tensorator (naturality and associativity of `tensorLeftComp`, the interchange
law); (4) `sinkFrameOwn d F` is side (i) "`△*` then `ε_P`" by Figure 6.25 in the sink frame (`sinkFrameOwn_eq_squarePC`). -/
def LeftMergerSquare : Prop :=
  ShadowEvents.shSinkMapTgt (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N ≫
      (Cattrace.ScalarBox.sc d.coev d.ev d.coev d.ev (d.evDual ≫ genSink d P) N M).hom ≫
      d.sh.map (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ (d.evDual ≫ genSink d P) =
    d.sh.map (N ◁ (bigSqMerge d (genSink d P) ▷ M)) ≫
      (Cattrace.ScalarBox.scBox d.coev d.ev (d.evDual ≫ genSink d P) N M).hom

/-- **The left column of `big_square_weak`, merger first.** Given the scalar-tail square
(`ShadowEvents.ScalarTailSquare` at the genuine events and the scalar
`⟨⟨P⟩⟩`) and the merger square (`LeftMergerSquare`):
`κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) =
⟨⟨ins △ ▷ P⟩ ; pre ; Γ(C₁, F; C₁, E; M, N) ; ⟨N ◁ (△* ; ε_P) ▷ M⟩ ; scBox ; γ_T ; λ_esh(P, N ⊙ M)`:
after the rotation the two events `C*₇ ; C₁` are merged inside the zigzag box, and the scalar `⟨⟨P⟩⟩` left in the gap is carried out. -/
theorem leftColumn_eq_mergerFirst
    (hN3 : ShadowEvents.ScalarTailSquare (lowerEvents d) (lowerEvents d) (d.evDual ≫ genSink d P) M N)
    (hMerge : LeftMergerSquare d M N P) :
    d.kappaCsh (M ≫ N) P ≫
        (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.csh.map ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead d (M ≫ ((lowerEvents d).T ≫ N)) P ≫
        (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom ≫
        d.sh.map (N ◁ (bigSqMerge d (genSink d P) ▷ M)) ≫
        (Cattrace.ScalarBox.scBox d.coev d.ev (d.evDual ≫ genSink d P) N M).hom ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) :=
  (d.leftColumn_eq_rawRotation_of_scalarTail M N P hN3).trans
    (bigSq_replace_tail (t := (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M)) hMerge)

/-! ### The left normal form (the left side of the proposition `NormalFormsAgree`) -/

/-- **The merger in the frame of the rotation at `(M, N ⊙ T*)`**: `T*_A ⊙ Z(C₁, F) ⟹ scalarBox(E* ⊙ F)`. The box `T* ⊙ Z(C₁, F)` is
`Q* ⊙ (P* ⊙ P) ⊙ ((U_A ⊗ F) ⊙ R)` by `d.splitRightIso`, `bigSqZigSplit` and associators (the frame of
`dualTriangleCompare` holds `P* ⊙ P` literally); the counit `ε_P` of `adj_P` (`C*₇ ; C₁` with the through-strand) is applied, and the rest is
the scalar box (`bigSqFrameScalar`). -/
def bigSqMergeFrame (F : d.dual ⊗ A ⟶ unitObj B) :
    d.TStar ≫ MonoidalBicategory.triangleOneCell d.coev F ⟶ Cattrace.ScalarBox.scalarBox (X := A) (d.evDual ≫ F) :=
  (whiskerRightIso d.splitRightIso.symm (MonoidalBicategory.triangleOneCell d.coev F) ≪≫
      whiskerLeftIso (d.splitQStar ≫ d.splitPStar) (bigSqZigSplit d F) ≪≫
      α_ d.splitQStar d.splitPStar (d.splitP ≫ sinkFrame d F) ≪≫
      whiskerLeftIso d.splitQStar (α_ d.splitPStar d.splitP (sinkFrame d F)).symm).hom ≫
    d.splitQStar ◁ (d.adjP.counit ▷ sinkFrame d F) ≫ d.splitQStar ◁ (λ_ (sinkFrame d F)).hom ≫
    (bigSqFrameScalar d F).hom

/-- **THE LEFT NORMAL FORM** (the left side of the proposition `NormalFormsAgree`), a 2-cell
`⟨⟨(M ⊙ T ⊙ N ⊙ T*) ⊙ P⟩ ⟶ ⟨P ⊙ (N ⊙ M)⟩⟩` out of the nine-event loop `C₁ M [C₅ E₆] N [E*₈ C*₇] P C*₂`:
`pre` (the first two cells of `κ_csh`: the tensorator and `ν⁻¹` at the gap `N T* | P`, into the
word `sh_{(C₁, F)}(M ⊙ T ⊙ N ⊙ T*)`, `F = b′ ⊙ X_P ⊙ C*₂`);
the raw rotation `Γ(C₁, F; C₁, E; M, N ⊙ T*)`; the merger `ε[C*₇ C₁]` in the frame `T* ⊙ Z(C₁, F)` (`bigSqMergeFrame`); the extraction of
the scalar box of `⟨⟨P⟩⟩` (`Cattrace.ScalarBox.scBox`); the symmetry `γ_T` of `T = B(I, I)`; `λ_esh(P, N ⊙ M)` (which merges `C*₂ ; C₅` and closes the seam). -/
def leftNormalForm : d.csh.obj ((M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) ≫ P) ⟶ d.esh.obj (P ≫ (N ≫ M)) :=
  kappaCshHead d (M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar))) P ≫
    (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M (N ≫ d.TStar)).hom ≫
    d.sh.map ((α_ N d.TStar ((genSinkEvents d P).T ≫ M)).hom ≫
      N ◁ ((α_ d.TStar ((genSinkEvents d P).T) M).inv ≫ bigSqMergeFrame d (genSink d P) ▷ M)) ≫
    (Cattrace.ScalarBox.scBox d.coev d.ev (d.evDual ≫ genSink d P) N M).hom ≫
    (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M)

/-- The insertion of the two triangles of the nine-event loop: `M ⊙ N ⟹ M ⊙ T ⊙ N ⊙ T*`, `△_A` at the gap `M | N` and `△*_A` after `N`
(at the gap `N | P` of `(M ⊙ N) ⊙ P`). -/
def bigSqIns : M ≫ N ⟶ M ≫ ((lowerEvents d).T ≫ (N ≫ d.TStar)) :=
  M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N ≫ (lowerEvents d).T ◁ ((ρ_ N).inv ≫ N ◁ d.triangleStar))

/-- **The left bridge** (a proposition; NOT proved here): the left column of
`big_square_weak` is the insertion of the two triangles followed by the left normal form,
`κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) = ⟨⟨ins(△, △*) ▷ P⟩ ; leftNormalForm`.
Proof in words, from `leftColumn_eq_mergerFirst` (the scalar-tail square and `LeftMergerSquare`):
(1) `bigSqMerge = (△* in front of the box) ; bigSqMergeFrame`
by the associators and unitors of `B` (both are `△*`, `ε_P` and `bigSqFrameScalar` in the same order); (2) the insertion `N ⟹ N ⊙ T*` of
`△*`, a 2-cell of the second box, passes the raw rotation `Γ(C₁, F; C₁, E; M, −)` (its naturality in the second box,
`ShadowEvents.gammaLower_natural_right`) and then (3) `pre`
(the naturality of the tensorator `tensorRightComp` and the interchange law, as in `kappaCsh_natural_left`). -/
def LeftBridge : Prop :=
  d.kappaCsh (M ≫ N) P ≫
      (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
      (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
    d.csh.map (bigSqIns d M N ▷ P) ≫ leftNormalForm d M N P

end

end TwoDualizableData

end Cattrace
