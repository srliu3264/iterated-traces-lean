import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma
import Cattrace.Bicategory.Monoidal.ShadowEvents.Lower
import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSink
import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# The scalar-tail square of the raw rearrangement from its third square

For events `dR : ShadowEvents R`, `dS : ShadowEvents S`, 1-cells `M : R ⟶ S`, `N : S ⟶ R` and a scalar `s : I ⟶ I`, the raw
rearrangement `Γ = gammaLower dR dS M N = κ_{R,S}(M, N) ; σ_{R,S}(M, N) ; κ_{S,R}(N, M)⁻¹`
(`Cattrace.Bicategory.Monoidal.ShadowEvents.Lower`) at the sink `dR.ev ≫ s`, followed by an extraction of the
scalar from its target word, is the re-bracketing of its source word followed by `Γ` at `dR.ev`, whiskered by `s`. The docstrings of
this family of modules call this statement N3. It is the pasting of three squares between four carriers of the scalar: (A)
`kappaLower_scalarTail` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.KappaOuter`) for `κ_{R,S}(M, N)` at its outer sink, (B)
`sigmaLower_scalarTail` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Sigma`) for the swap `σ`, and (C), the square of
`κ_{S,R}(N, M)` at its INNER sink `dR.ev ≫ s` against the extraction. This module states (C) as a proposition and proves the
pasting; it does not prove (C) for the extraction `sc`. Typed over `[SymmetricMonoidalBicategoryWeak B]`, in the namespace
`Cattrace.ShadowEvents` (typed and proved by SHEAF G4 hand N3, 2026-12-02).

* `KappaInnerScalarTailSquare dR dS s M N : Prop` — the square (C): `κ_{S,R}(N, M)` at its inner sink `dR.ev ≫ s`, followed by the
  extraction `neckTailSwap dR dS s M N` of the scalar from the swapped necklace, equals the extraction
  `sc dS.coev dS.ev dR.coev dR.ev s N M` of the scalar from the zigzag box of the word (the cell `sc` of
  `Cattrace.Bicategory.Monoidal.ScalarBox`), followed by `κ_{S,R}(N, M)`, whiskered by `s`. A proposition about defined cells;
  no proof of it here.
* `scalarTail_of_innerSquare` — the pasting: for ANY 2-cell `X` in the place of the extraction that satisfies the equation of (C),
  `Γ` at `dR.ev ≫ s` followed by `X` is the re-bracketing (a coherence isomorphism) followed by `Γ` at `dR.ev`, whiskered by `s`.
  Proof: the squares (A) and (B) and the hypothesis.
* `scZero dR dS s M N` — the extraction that goes through the necklace (the docstrings call it the stage extraction): `κ_{S,R}(N, M)` at the sink `dR.ev ≫ s`, then
  `neckTailSwap`, then `κ_{S,R}(N, M)⁻¹`, whiskered by `s`. `kappaLower_neckTailSwap_eq_scZero` — the equation of (C) holds for it
  by definition; `scalarTail_scZero` — the statement N3 with `scZero` in the place of `sc`, with no hypothesis.
* `scalarTail_of_inner` — the statement N3 at the extraction `sc`, from `KappaInnerScalarTailSquare dR dS s M N`.
* `kappaInnerScalarTailSquare_iff` — (C) holds if and only if `scZero` and `sc` are the same 2-cell.

The re-bracketing is written here as the coherence isomorphism between the two words; a later module
identifies it with the re-bracketing cell of the shadow word and restates the results as one named proposition.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S) (s : unitObj B ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ R)

/-- **Square (C) of N3** (a proposition): `κ_{S,R}(N, M)` at its inner sink `E'_R ≫ s`, followed by the extraction `neckTailSwap` of the
scalar from the swapped necklace, is the scalar extraction `Cattrace.ScalarBox.sc` from the zigzag `Z(C'_R, E'_R ≫ s)` of the word
`sh_S(N ⊙ Z ⊙ M)`, followed by `κ_{S,R}(N, M) ▷ s`. -/
def KappaInnerScalarTailSquare : Prop :=
  (kappaLower dS (dR.withSink (dR.ev ≫ s)) N M).hom ≫ (neckTailSwap dR dS s M N).hom =
    (Cattrace.ScalarBox.sc dS.coev dS.ev dR.coev dR.ev s N M).hom ≫ (kappaLower dS dR N M).hom ▷ s

/-- **The chase of N3**: if a 2-cell `X` in the place of the scalar extraction satisfies square (C), then the raw rearrangement at the
sink `E'_R ≫ s`, followed by `X`, is the re-bracketing `sh_{(C'_R, E'_R ≫ s)}(M ⊙ T_S ⊙ N) ≅ sh_R(M ⊙ T_S ⊙ N) ≫ s` followed by the
rearrangement at `E'_R`, whiskered by `s`. Squares (A) and (B) are `kappaLower_scalarTail`, `sigmaLower_scalarTail`. -/
theorem scalarTail_of_innerSquare
    {X : dS.sh (N ≫ ((dR.withSink (dR.ev ≫ s)).T ≫ M)) ⟶ dS.sh (N ≫ (dR.T ≫ M)) ≫ s}
    (hC : (kappaLower dS (dR.withSink (dR.ev ≫ s)) N M).hom ≫ (neckTailSwap dR dS s M N).hom =
      X ≫ (kappaLower dS dR N M).hom ▷ s) :
    (gammaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ X =
      (bicategoricalIso (dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫
        (gammaLower dR dS M N).hom ▷ s := by
  have hA := kappaLower_scalarTail dR dS s M N
  have hB := sigmaLower_scalarTail dR dS s M N
  have hC' : (kappaLower dS (dR.withSink (dR.ev ≫ s)) N M).inv ≫ X =
      (neckTailSwap dR dS s M N).hom ≫ (kappaLower dS dR N M).inv ▷ s := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hC, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight]
  rw [hC', reassoc_of% hB, reassoc_of% hA]

/-- **The stage extraction `sc₀`**: the scalar tail of the inner sink carried out of the word `sh_S(N ⊙ Z(C'_R, E'_R ≫ s) ⊙ M)` THROUGH
the necklace — `κ_{S,R}(N, M)` at the sink `E'_R ≫ s`, the extraction `neckTailSwap`, and `κ_{S,R}(N, M)⁻¹ ▷ s`. -/
def scZero : dS.sh (N ≫ ((dR.withSink (dR.ev ≫ s)).T ≫ M)) ≅ dS.sh (N ≫ (dR.T ≫ M)) ≫ s :=
  kappaLower dS (dR.withSink (dR.ev ≫ s)) N M ≪≫ neckTailSwap dR dS s M N ≪≫
    whiskerRightIso (kappaLower dS dR N M).symm s

/-- Square (C) holds for the stage extraction, by definition. -/
theorem kappaLower_neckTailSwap_eq_scZero :
    (kappaLower dS (dR.withSink (dR.ev ≫ s)) N M).hom ≫ (neckTailSwap dR dS s M N).hom =
      (scZero dR dS s M N).hom ≫ (kappaLower dS dR N M).hom ▷ s := by
  simp only [scZero, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- **N3 for the stage extraction, unconditional**: the raw rearrangement at the sink `E'_R ≫ s`, followed by `scZero`, is the
re-bracketing followed by the rearrangement at `E'_R`, whiskered by `s`. -/
theorem scalarTail_scZero :
    (gammaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (scZero dR dS s M N).hom =
      (bicategoricalIso (dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫
        (gammaLower dR dS M N).hom ▷ s :=
  scalarTail_of_innerSquare dR dS s M N (kappaLower_neckTailSwap_eq_scZero dR dS s M N)

/-- **N3 at the extraction `Cattrace.ScalarBox.sc`, from square (C).** -/
theorem scalarTail_of_inner (hC : KappaInnerScalarTailSquare dR dS s M N) :
    (gammaLower (dR.withSink (dR.ev ≫ s)) dS M N).hom ≫ (Cattrace.ScalarBox.sc dS.coev dS.ev dR.coev dR.ev s N M).hom =
      (bicategoricalIso (dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ (dR.ev ≫ s))))
        ((dR.coev ≫ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ≫ (braid R dR.dual ≫ dR.ev))) ≫ s)).hom ≫
        (gammaLower dR dS M N).hom ▷ s :=
  scalarTail_of_innerSquare dR dS s M N hC

/-- Square (C) is the comparison of the two extractions: `scZero = Cattrace.ScalarBox.sc`. -/
theorem kappaInnerScalarTailSquare_iff :
    KappaInnerScalarTailSquare dR dS s M N ↔
      (scZero dR dS s M N).hom = (Cattrace.ScalarBox.sc dS.coev dS.ev dR.coev dR.ev s N M).hom := by
  unfold KappaInnerScalarTailSquare
  rw [kappaLower_neckTailSwap_eq_scZero]
  constructor
  · intro h
    have h' := congrArg (fun t => t ≫ (kappaLower dS dR N M).inv ▷ s) h
    simpa only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id] using h'
  · intro h
    rw [h]

end Cattrace.ShadowEvents
