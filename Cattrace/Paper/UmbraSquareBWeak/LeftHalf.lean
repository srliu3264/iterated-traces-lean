import Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare
import Cattrace.Paper.PenumbraMapsBNatural
import Cattrace.Paper.UmbraSquareBWeak.Theta
import Cattrace.Bicategory.Monoidal.Dualizable
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TwoDualizable
import Cattrace.Bicategory.Monoidal.TwoDualizableWeak
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Paper.LeftCompositeEqThreeFoldTwistingWeak.Words
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Paper.ShadowEitherSide

/-!
# The left column of `big_square_weak` as a rotation at the generalized sink

One definition and six theorems, all proved, no `sorry` (typed and proved by SHEAF G4 hand IN, 2026-12-02). A 0-cell `A` of a weak
symmetric monoidal bicategory with data `d : TwoDualizableData A` and three 1-cells `M N P : A ⟶ A`; the module is typed over
`[SymmetricMonoidalBicategoryWeak B]`, the class its theorems bind (two formal lemmas apart: `comp₃_whiskerRight` holds in any
bicategory, `leftColumn_chase` in any category). The last theorem is stated in the words of the target
`Cattrace.UmbraOfSymmetricMonoidal.big_square_weak`: its left side is the left side of that theorem, letter for letter, with
`Cattrace.UmbraOfSymmetricMonoidal.theta_weak`; the target itself is not described here.

## The cells

`⟨⟨−⟩`, `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨−⟩⟩` are `d.csh`, `d.sh`, `d.dsh`, `d.esh`; `κ_csh`, `λ_esh` are `d.kappaCsh`, `d.lambdaEsh`; `γ_T` is the
symmetry `β_` of the scalars `I ⟶ I`; `△ = d.triangle : U_A ≅ T` with `T` the zigzag 1-cell; `C = d.coev`, `E = d.ev`, `E* = d.evDual`.
From `Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink`:

* `F = genSink d P : A* ⊗ A ⟶ I` — the generalized sink, `b_{A*,A} ⊙ (P ⊗ U_{A*}) ⊙ d.coevDual`; the scalar `s = E* ⊙ F` is `⟨⟨P⟩⟩`;
* `genSinkEvents d P`, `lowerEvents d : ShadowEvents A` — the raw events `(A*, C, F)` and `(A*, C, E)`; for raw events `dR`, `dR.sh X` is the
  closed word of a box `X`, `dR.T` the zigzag 1-cell and `dR.withSink e'` the events with another sink
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`, `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink`);
* `C_E = genSinkUnit d P : F ⟹ E ⊙ s` — the unit `d.evUnit` in front of `F`;
* `pre = kappaCshHead d f P : ⟨⟨f ⊙ P⟩ ⟶ (genSinkEvents d P).sh f` — a tensorator and an inverse syllepsis, the first two cells of
  `κ_csh(f, P)`.

`ShadowEvents.shSinkMapSrc`, `ShadowEvents.shSinkMapTgt` (`Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`) whisker a
2-cell of sinks at the sink of the source word `sh(M ⊙ T ⊙ N)` and at the sink inside the zigzag box of the target word
`sh(N ⊙ T ⊙ M)`.

## Contents

* `ShadowEvents.shTailIso dR s X : (dR.withSink (dR.ev ≫ s)).sh X ≅ dR.sh X ≫ s` — a sink with a scalar tail `s : I ⟶ I`,
  re-bracketed: three associators.
* `comp₃_whiskerRight`, `leftColumn_chase` — formal: whiskering a composite of three 2-cells; the chase of the left column in any
  category, from five equations, by the associativity of `≫` only.
* `kappaCsh_eq_sinkMap : κ_csh(M ⊙ T ⊙ N, P) = pre ≫ shSinkMapSrc … C_E … ≫ (shTailIso …).hom` — `kappaCsh_eq_sink` of
  `Cattrace.Paper.UmbraSquareBWeak.GeneralizedSink` with its last coherence cell named.
* `leftColumn_eq_of_sinkRotation` — for ANY 2-cells `rotF : (genSinkEvents d P).sh (M ⊙ T ⊙ N) ⟶ (lowerEvents d).sh (N ⊙ T_F ⊙ M)`
  (`T_F = (genSinkEvents d P).T`, the zigzag 1-cell with the sink `F`), `rotTail` (the same at the sink `E ⊙ s`) and `sc` (from the
  target of `rotTail` to `(lowerEvents d).sh (N ⊙ T ⊙ M) ⊙ s`) with
  `hNat : shSinkMapSrc … C_E … ≫ rotTail = rotF ≫ shSinkMapTgt … C_E …` and
  `hN3 : rotTail ≫ sc = (shTailIso …).hom ≫ γ_{M,N} ▷ s` (`γ_{M,N}` the rearrangement `ShadowDatum.gammaLower` at the lower datum
  `lcwLowerDatum d`), the left column
  `κ_csh(M ⊙ N, P) ≫ θ_{M,N} ▷ ⟨⟨P⟩⟩ ≫ γ_T ≫ λ_esh(P, N ⊙ M)` (`θ = ShadowDatum.thetaLower` at the same datum) equals
  `⟨⟨(M ◁ (l_N⁻¹ ≫ △ ▷ N)) ▷ P⟩ ≫ pre ≫ rotF ≫ shSinkMapTgt … C_E … ≫ sc ≫ ⟨N ◁ (△⁻¹ ▷ M ≫ l_M)⟩ ▷ ⟨⟨P⟩⟩ ≫ γ_T ≫ λ_esh(P, N ⊙ M)`.
  Proof: `leftColumn_chase` at `comp₃_whiskerRight` (`θ_{M,N}` is by definition the insertion of `△`, then `γ_{M,N}`, then the
  removal of `△`: `ShadowDatum.thetaLower_hom` of `Cattrace.Bicategory.Monoidal.ShadowIsomorphism`, a `rfl`),
  `kappaCsh_natural_left` (`Cattrace.Paper.PenumbraMapsBNatural`), `kappaCsh_eq_sinkMap` and the two hypotheses.
* `leftColumn_eq_rawRotation` — the instance at the raw rearrangement `ShadowEvents.gammaLower`
  (`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`): `rotF = (gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom`, `rotTail` the same
  at the sink `E ⊙ s`. The 2-cell `sc` stays a variable; `hNat` is replaced by the hypothesis
  `hN2 : ShadowEvents.KappaInvInnerSinkSquare (genSinkEvents d P) (lowerEvents d) C_E M N` through
  `ShadowEvents.gammaLower_natural_sink_of` (both of `Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSquare`); `hN3` is kept, at
  these two rotations.
* `UmbraOfSymmetricMonoidal.bigSquare_left_eq_rawRotation` — for `data : ∀ A : B, TwoDualizableDataWeak A`, the same at `d = data A`
  with the left side written as in the target: the term of `leftColumn_eq_rawRotation` is accepted for it without a rewriting step.

No statement of the module mentions the field `triangleDual`.

**Source.** No document states it. It is a step of the direct route for the weak big square: the left side of the target is rewritten
into a word whose rotation is the raw rearrangement on event 1-cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace ShadowEvents

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R : B}

/-- A sink with a SCALAR TAIL, re-bracketed: `sh_{(C', E' ⊙ s)}(X) ≅ sh_{(C', E')}(X) ⊙ s` for `s : I ⟶ I` — the closed word with the sink
`E' ⊙ s` is the closed word with the sink `E'`, followed by the scalar. Three associators of `B`, no other cell. -/
def shTailIso (dR : ShadowEvents R) (s : unitObj B ⟶ unitObj B) (X : R ⟶ R) :
    (dR.withSink (dR.ev ≫ s)).sh X ≅ dR.sh X ≫ s :=
  whiskerLeftIso dR.coev
      (whiskerLeftIso (X ⊗ₘ 𝟙 dR.dual) (α_ (braid R dR.dual) dR.ev s).symm ≪≫
        (α_ (X ⊗ₘ 𝟙 dR.dual) (braid R dR.dual ≫ dR.ev) s).symm) ≪≫
    (α_ dR.coev ((X ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev)) s).symm

end ShadowEvents

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

omit [SymmetricMonoidalBicategoryWeak B] in
/-- Whiskering on the right by a 1-cell is compatible with a composite of three 2-cells (`Bicategory.comp_whiskerRight` twice). -/
theorem comp₃_whiskerRight {a b c : B} {f₀ f₁ f₂ f₃ : a ⟶ b} (η₁ : f₀ ⟶ f₁) (η₂ : f₁ ⟶ f₂) (η₃ : f₂ ⟶ f₃) (s : b ⟶ c) :
    (η₁ ≫ η₂ ≫ η₃) ▷ s = η₁ ▷ s ≫ η₂ ▷ s ≫ η₃ ▷ s := by
  rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]

/-- The chase of the left half, in any category: with `θ' = i' ≫ g ≫ r` (`hθ`), the square `κ₀ ≫ i' = c ≫ κ₁` (`hκ`), the factorization
`κ₁ = pre ≫ src ≫ br` (`hs`), the square `src ≫ rotTail = rotF ≫ tgt` (`hNat`) and `rotTail ≫ sc = br ≫ g` (`hN3`):
`κ₀ ≫ θ' ≫ t = c ≫ pre ≫ rotF ≫ tgt ≫ sc ≫ r ≫ t`. Only the associativity of `≫` is used. -/
theorem leftColumn_chase {C : Type*} [Category C] {a a₁ x x' y y' b₀ b₁ b₂ b₃ z : C}
    {κ₀ : a ⟶ b₀} {θ' : b₀ ⟶ b₃} {t : b₃ ⟶ z} {i' : b₀ ⟶ b₁} {g : b₁ ⟶ b₂} {r : b₂ ⟶ b₃}
    {c : a ⟶ a₁} {κ₁ : a₁ ⟶ b₁} {pre : a₁ ⟶ x} {src : x ⟶ x'} {br : x' ⟶ b₁}
    {rotF : x ⟶ y} {tgt : y ⟶ y'} {rotTail : x' ⟶ y'} {sc : y' ⟶ b₂}
    (hθ : θ' = i' ≫ g ≫ r) (hκ : κ₀ ≫ i' = c ≫ κ₁) (hs : κ₁ = pre ≫ src ≫ br)
    (hNat : src ≫ rotTail = rotF ≫ tgt) (hN3 : rotTail ≫ sc = br ≫ g) :
    κ₀ ≫ θ' ≫ t = c ≫ pre ≫ rotF ≫ tgt ≫ sc ≫ r ≫ t := by
  subst hθ hs
  simp only [Category.assoc]
  rw [reassoc_of% hκ, ← reassoc_of% hN3, reassoc_of% hNat]

/-- `κ_csh(M ⊙ T ⊙ N, P)` in the sink form: `pre` (`kappaCshHead`) into the generalized shadow word `sh_{(C₁, F)}(M ⊙ T ⊙ N)`, then `C_E`
whiskered at the place of the sink (`ShadowEvents.shSinkMapSrc` at `φ = genSinkUnit d P : F ⟹ E ⊙ ⟨⟨P⟩⟩`), then the re-bracketing
`sh_{(C₁, E ⊙ ⟨⟨P⟩⟩)}(X) ≅ ⟨X⟩ ⊙ ⟨⟨P⟩⟩` (`ShadowEvents.shTailIso`). The theorem `kappaCsh_eq_sink` with its last coherence cell named. -/
theorem kappaCsh_eq_sinkMap :
    d.kappaCsh (M ≫ ((lowerEvents d).T ≫ N)) P =
      kappaCshHead d (M ≫ ((lowerEvents d).T ≫ N)) P ≫
        ShadowEvents.shSinkMapSrc (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N ≫
        ((lowerEvents d).shTailIso (d.evDual ≫ genSink d P) (M ≫ ((lowerEvents d).T ≫ N))).hom := by
  rw [kappaCsh_eq_sink]
  congr 1
  simp only [ShadowEvents.shSinkMapSrc, ShadowEvents.shTailIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

/-- **The left column of `big_square_weak`, for a rotation with two properties** (the chase of the left half of the direct
route). Let `F := b′ ⊙ X_P ⊙ C*₂` (`genSink d P`), `s := ⟨⟨P⟩⟩ = E* ⊙ F` and `C_E : F ⟹ E ⊙ s` (`genSinkUnit d P`).
Given

* `rotF : sh_{(C₁, F)}(M ⊙ T ⊙ N) ⟶ sh(N ⊙ Z(C₁, F) ⊙ M)` and `rotTail : sh_{(C₁, E ⊙ s)}(M ⊙ T ⊙ N) ⟶ sh(N ⊙ Z(C₁, E ⊙ s) ⊙ M)`, two 2-cells
  ("the rotation at the sink `F`" and "at the sink `E ⊙ s`"),
* `sc : sh(N ⊙ Z(C₁, E ⊙ s) ⊙ M) ⟶ sh(N ⊙ T ⊙ M) ⊙ s`, a 2-cell ("the scalar `s` extracted from the zigzag while the zigzag is intact"),
* `hNat`: the rotation is natural in its sink slot along `C_E` — `C_E` whiskered at the sink of the source word, followed by `rotTail`,
  equals `rotF` followed by `C_E` whiskered at the sink INSIDE the zigzag box of the target word;
* `hN3`: `rotTail` followed by `sc` equals the re-bracketing `sh_{(C₁, E ⊙ s)}(M ⊙ T ⊙ N) ≅ sh(M ⊙ T ⊙ N) ⊙ s` followed by the column's own
  rearrangement `γ_{M,N} ▷ s` (the library's `gammaLower` at the lower datum of `d`),

the left column `κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M)` equals
`⟨⟨ins △ ▷ P⟩ ; pre ; rotF ; ⟨N ◁ Z(C₁, C_E) ▷ M⟩ ; sc ; (⟨rem △⟩ ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M)`.

Proof: `θ = ⟨ins △⟩ ; γ ; ⟨rem △⟩` (`thetaLower_hom`, by `rfl`); `⟨ins △⟩ ▷ ⟨⟨P⟩⟩` passes `κ_csh` (`kappaCsh_natural_left`);
`κ_csh(M ⊙ T ⊙ N, P) = pre ; (C_E at the sink) ; (re-bracketing)` (`kappaCsh_eq_sinkMap`); `hN3` read from right to left; `hNat`. -/
theorem leftColumn_eq_of_sinkRotation
    (rotF : (genSinkEvents d P).sh (M ≫ ((lowerEvents d).T ≫ N)) ⟶ (lowerEvents d).sh (N ≫ ((genSinkEvents d P).T ≫ M)))
    (rotTail : ((genSinkEvents d P).withSink (d.ev ≫ (d.evDual ≫ genSink d P))).sh (M ≫ ((lowerEvents d).T ≫ N)) ⟶
      (lowerEvents d).sh (N ≫ (((genSinkEvents d P).withSink (d.ev ≫ (d.evDual ≫ genSink d P))).T ≫ M)))
    (sc : (lowerEvents d).sh (N ≫ (((genSinkEvents d P).withSink (d.ev ≫ (d.evDual ≫ genSink d P))).T ≫ M)) ⟶
      (lowerEvents d).sh (N ≫ ((lowerEvents d).T ≫ M)) ≫ (d.evDual ≫ genSink d P))
    (hNat : ShadowEvents.shSinkMapSrc (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N ≫ rotTail =
      rotF ≫ ShadowEvents.shSinkMapTgt (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N)
    (hN3 : rotTail ≫ sc =
      ((lowerEvents d).shTailIso (d.evDual ≫ genSink d P) (M ≫ ((lowerEvents d).T ≫ N))).hom ≫
        (ShadowDatum.gammaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ (d.evDual ≫ genSink d P)) :
    d.kappaCsh (M ≫ N) P ≫
        (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.csh.map ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead d (M ≫ ((lowerEvents d).T ≫ N)) P ≫
        rotF ≫ ShadowEvents.shSinkMapTgt (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N ≫ sc ≫
        d.sh.map (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) := by
  exact leftColumn_chase
    (hθ := comp₃_whiskerRight (d.sh.map (M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)))
      (ShadowDatum.gammaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom
      (d.sh.map (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom))) (d.dsh.obj P))
    (hκ := d.kappaCsh_natural_left (M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) P)
    (hs := d.kappaCsh_eq_sinkMap M N P)
    (hNat := hNat) (hN3 := hN3)
    (t := (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M))

/-- **The left column of `big_square_weak` with the RAW rotation at the generalized sink** (the parametric left-half theorem of the
direct route). With `F := b′ ⊙ X_P ⊙ C*₂`, `s := ⟨⟨P⟩⟩ = E* ⊙ F`, `C_E : F ⟹ E ⊙ s`, and `Γ(c_R, e_R; c_S, e_S; M, N) =
ShadowEvents.gammaLower` the rearrangement `κ ; σ ; κ⁻¹` on raw event 1-cells (the library's `gammaLower` at the data, by `rfl`):

* `sc` — a 2-cell `sh(N ⊙ Z(C₁, E ⊙ s) ⊙ M) ⟶ sh(N ⊙ T ⊙ M) ⊙ s` (the scalar extraction; a VARIABLE);
* `hN2` — `κ_{S,R}(N, M)⁻¹` is natural in the sink of the pair `R`, which is the INNER sink of the zigzag box of its target word, along
  `C_E : F ⟹ E ⊙ s`: `((1 ⊗ C_E) on the swapped necklace) ; κ_{(C₁,E),(C₁,E ⊙ s)}(N, M)⁻¹ = κ_{(C₁,E),(C₁,F)}(N, M)⁻¹ ; ⟨N ◁ Z(C₁, C_E) ▷ M⟩`
  (the proposition `ShadowEvents.KappaInvInnerSinkSquare`; the squares of `κ_{R,S}(M, N)` and `σ` in the same slot are proved);
* `hN3` — the rotation at the sink with the scalar tail, followed by the extraction, is the column's own rotation whiskered by the
  scalar: `Γ(C₁, E ⊙ s; C₁, E; M, N) ; sc = (re-bracketing) ; (γ_{M,N} ▷ s)`,

then `κ_csh(M ⊙ N, P) ; (θ_{M,N} ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M) =
⟨⟨ins △ ▷ P⟩ ; pre ; Γ(C₁, F; C₁, E; M, N) ; ⟨N ◁ Z(C₁, C_E) ▷ M⟩ ; sc ; (⟨rem △⟩ ▷ ⟨⟨P⟩⟩) ; γ_T ; λ_esh(P, N ⊙ M)`. -/
theorem leftColumn_eq_rawRotation
    (sc : (lowerEvents d).sh (N ≫ (((genSinkEvents d P).withSink (d.ev ≫ (d.evDual ≫ genSink d P))).T ≫ M)) ⟶
      (lowerEvents d).sh (N ≫ ((lowerEvents d).T ≫ M)) ≫ (d.evDual ≫ genSink d P))
    (hN2 : ShadowEvents.KappaInvInnerSinkSquare (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N)
    (hN3 : (ShadowEvents.gammaLower ((genSinkEvents d P).withSink (d.ev ≫ (d.evDual ≫ genSink d P))) (lowerEvents d) M N).hom ≫ sc =
      ((lowerEvents d).shTailIso (d.evDual ≫ genSink d P) (M ≫ ((lowerEvents d).T ≫ N))).hom ≫
        (ShadowDatum.gammaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ (d.evDual ≫ genSink d P)) :
    d.kappaCsh (M ≫ N) P ≫
        (ShadowDatum.thetaLower (lcwLowerDatum d) (lcwLowerDatum d) M N).hom ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) =
      d.csh.map ((M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead d (M ≫ ((lowerEvents d).T ≫ N)) P ≫
        (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom ≫
        ShadowEvents.shSinkMapTgt (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N ≫ sc ≫
        d.sh.map (N ◁ (d.triangle.inv ▷ M ≫ (λ_ M).hom)) ▷ d.dsh.obj P ≫
        (β_ (d.sh.obj (N ≫ M)) (d.dsh.obj P)).hom ≫ d.lambdaEsh P (N ≫ M) :=
  d.leftColumn_eq_of_sinkRotation M N P
    (ShadowEvents.gammaLower (genSinkEvents d P) (lowerEvents d) M N).hom
    (ShadowEvents.gammaLower ((genSinkEvents d P).withSink (d.ev ≫ (d.evDual ≫ genSink d P))) (lowerEvents d) M N).hom
    sc
    (ShadowEvents.gammaLower_natural_sink_of (genSinkEvents d P) (lowerEvents d) (genSinkUnit d P) M N hN2)
    hN3

end TwoDualizableData

namespace UmbraOfSymmetricMonoidal

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableDataWeak A)

/-- **The left column of `big_square_weak`, in the text of that theorem, with the raw rotation at the generalized sink**
(`TwoDualizableData.leftColumn_eq_rawRotation` at `d = data A`; the hypotheses are those of that theorem, word for word). -/
theorem bigSquare_left_eq_rawRotation {A : B} (M N P : A ⟶ A)
    (sc : (lowerEvents (data A)).sh
        (N ≫ (((genSinkEvents (data A) P).withSink ((data A).ev ≫ ((data A).evDual ≫ genSink (data A) P))).T ≫ M)) ⟶
      (lowerEvents (data A)).sh (N ≫ ((lowerEvents (data A)).T ≫ M)) ≫ ((data A).evDual ≫ genSink (data A) P))
    (hN2 : ShadowEvents.KappaInvInnerSinkSquare (genSinkEvents (data A) P) (lowerEvents (data A)) (genSinkUnit (data A) P) M N)
    (hN3 : (ShadowEvents.gammaLower ((genSinkEvents (data A) P).withSink ((data A).ev ≫ ((data A).evDual ≫ genSink (data A) P)))
          (lowerEvents (data A)) M N).hom ≫ sc =
      ((lowerEvents (data A)).shTailIso ((data A).evDual ≫ genSink (data A) P) (M ≫ ((lowerEvents (data A)).T ≫ N))).hom ≫
        (ShadowDatum.gammaLower (lcwLowerDatum (data A)) (lcwLowerDatum (data A)) M N).hom ▷
          ((data A).evDual ≫ genSink (data A) P)) :
    PenumbraMapsB.kappa_csh data (M ≫ N) P ≫
        MonoidalCategoryStruct.whiskerRight (theta_weak data M N).hom ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) =
      (PenumbraFunctorsB.csh data A).map ((M ◁ ((λ_ N).inv ≫ (data A).triangle.hom ▷ N)) ▷ P) ≫
        kappaCshHead (data A) (M ≫ ((lowerEvents (data A)).T ≫ N)) P ≫
        (ShadowEvents.gammaLower (genSinkEvents (data A) P) (lowerEvents (data A)) M N).hom ≫
        ShadowEvents.shSinkMapTgt (genSinkEvents (data A) P) (lowerEvents (data A)) (genSinkUnit (data A) P) M N ≫ sc ≫
        MonoidalCategoryStruct.whiskerRight
          ((PenumbraFunctorsB.sh data A).map (N ◁ ((data A).triangle.inv ▷ M ≫ (λ_ M).hom)))
          ((PenumbraFunctorsB.dsh data A).obj P) ≫
        (β_ ((PenumbraFunctorsB.sh data A).obj (N ≫ M)) ((PenumbraFunctorsB.dsh data A).obj P)).hom ≫
        PenumbraMapsB.lambda_esh data P (N ≫ M) :=
  (data A).leftColumn_eq_rawRotation M N P sc hN2 hN3

end UmbraOfSymmetricMonoidal

end Cattrace
