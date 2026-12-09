import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak
import Cattrace.Bicategory.AdjunctionTransport
import Cattrace.Bicategory.AdjunctionTriangle
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.ScalarBox
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.TriangleAdjunction
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells

/-!
# (SWAP-src): the two unit-braiding swaps of a strand at a source agree through the syllepsis

Four theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (SWAP-src) is the proposition
`Cattrace.TwoDualizableData.SXSwapSrc c` of the statement module `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, for a
source `c : I ⟶ Y` out of the unit object and a strand `A`. `sxSwapSrc c` proves it, from the unit lemma in mate form `sxUnitMates A`;
`sx_swap_src` and `sx_unit_mates` are the forms of the two in an arbitrary bicategory.

## The cells

`I = unitObj B`, `U_X = 𝟙 X`, `b_{X,Y} = braid X Y`, `b_{(f,g)} = braidNat f g`, `L_A = lunit A`, `R_A = runit A`, with their adjoint
inverses `L•_A = lunitInv A : A ⟶ I ⊗ A`, `R•_A = runitInv A : A ⟶ A ⊗ I`; `ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ 𝟙`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`); `ζ_A = braidUnitZetaIso A : b_{A,I} ⊙ L_A ≅ R_A`
(`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`), `u_A = braidUnitUIso A : b_{I,A} ⊙ R_A ≅ L_A` (`Cattrace.Bicategory.Monoidal.BraidingUnit`).

* The mate of `u_A`: `runitInv_iso_lunitInv_braidUnit A : R•_A ≅ L•_A ⊙ b_{I,A}` (`Cattrace.Bicategory.Monoidal.BraidingUnit`).
* The mate of `ζ_A`: `bigSqRunitInvBraid A : R•_A ⊙ b_{A,I} ≅ L•_A` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`) — the unit of
  `L`, then `ζ_A`, then the counit of `R`.
* The pass through `ζ_A`: `sxSrcPassZeta c : (R•_A ⊙ (U_A ⊗ c)) ⊙ b_{A,Y} ≅ L•_A ⊙ (c ⊗ U_A)` (the statement module) — `b_{(U_A, c)}`, then
  `bigSqRunitInvBraid A`; only `b_{A,−}` occurs in it.
* The pass through `u_A`: `Cattrace.ZigzagBraided.zbSrcGen A c : R•_A ⊙ (U_A ⊗ c) ≅ L•_A ⊙ ((c ⊗ U_A) ⊙ b_{Y,A})`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`) — the mate of `u_A`, then `b_{(c, U_A)}` inverted.

## The theorems

* `sxSwapSrc c : SXSwapSrc c` — `sxSrcPassZeta c` equals `zbSrcGen A c ▷ b_{A,Y}` followed by `(L•_A ⊙ (c ⊗ U_A)) ◁ ν_{Y,A}`, with the
  associator and the unitor between them.
* `sxUnitMates A` — the mate of `ζ_A` is the mate of `u_A` whiskered by `b_{A,I}`, followed by `ν_{I,A}`:
  `bigSqRunitInvBraid A = runitInv_iso_lunitInv_braidUnit A ▷ b_{A,I} ; L•_A ◁ ν_{I,A}`, an equation of 2-cells with the associator and
  the unitor of `L•_A`.
* `sx_unit_mates` (any bicategory): for isomorphisms `η_L : 𝟙 ≅ L ⊙ L•`, `ε_L : L• ⊙ L ≅ 𝟙`, `η_R : 𝟙 ≅ R ⊙ R•`, `ε_R : R• ⊙ R ≅ 𝟙` with one
  zigzag identity each (`triL`, at `L•`; `triR`, at `R`), isomorphisms `u : b ⊙ R ≅ L`, `ζ : b′ ⊙ L ≅ R`, a cancellation
  `ν_I : b ⊙ b′ ≅ 𝟙` and the hypothesis `hU`: `b ◁ ζ ; u = ν_I ▷ L` up to the associator and the unitor of `L` — the composite
  `R• ⊙ b′ ≅ L•` of `η_L`, `ζ`, `ε_R` equals `varSrcFirst ε_L (varTgtLast η_R u⁻¹) : R• ≅ L• ⊙ b` whiskered by `b′`, followed by
  `L• ◁ ν_I` (`varSrcFirst`, `varTgtLast`: `Cattrace.Bicategory.Monoidal.Struct`).
* `sx_swap_src` (any bicategory): for squares `n₁ : E ⊙ c ≅ b ⊙ E′`, `n₂ : E′ ⊙ c′ ≅ b′ ⊙ E`, cancellations `ν_I : b ⊙ b′ ≅ 𝟙`,
  `ν_Y : c ⊙ c′ ≅ 𝟙`, isomorphisms `m : R• ≅ L• ⊙ b`, `k : R• ⊙ b′ ≅ L•`, and two hypotheses — `hν`: the modification axiom of the
  cancellations at `E`, `E ◁ ν_Y = (n₁ pasted with n₂) ; ν_I ▷ E` up to the unitors of `E`; `hK`: `k = m ▷ b′ ; L• ◁ ν_I` up to the
  associator and the unitor of `L•` — the pass `(R• ⊙ E′) ⊙ c′ ≅ L• ⊙ E` through `n₂` and `k` equals the pass `R• ⊙ E′ ≅ L• ⊙ (E ⊙ c)`
  through `m` and `n₁⁻¹`, whiskered by `c′`, followed by `(L• ⊙ E) ◁ ν_Y`.

**The class.** `sx_unit_mates` and `sx_swap_src` bind a bicategory, nothing else. `sxUnitMates` and `sxSwapSrc` are typed over and bind
`SymmetricMonoidalBicategoryWeak` (the class of the statement module); of its structure the proofs use the two unit equivalences, the
braiding, its two unit cells and the syllepsis.

**Proof.** `sx_unit_mates`: `ν_I` is written through `ν_I ▷ L` by the unit of `L` (one use of the interchange law, `whisker_exchange` of
Mathlib) and `hU` is substituted; the inserted `η_L`, `ζ` pass the mate of `u` (one interchange); `η_R⁻¹ ▷ R` is `R ◁ ε_R` by `triR`;
`ε_R` passes `ε_L⁻¹`, `u⁻¹` (one interchange); `u⁻¹ ; u` cancels; `triL` inverted removes `ε_L⁻¹`, `η_L⁻¹`. `sx_swap_src`: `hK` is
substituted, `m` passes `n₂` (one interchange), `hν` is solved for `ν_I ▷ E`, and `n₂ ; n₂⁻¹` cancels. `sxUnitMates`: `sx_unit_mates` at
`η_L = bigSqLUnit A` (`Cattrace.Paper.UmbraSquareBWeak.NormalFormsAgreeCells`), `ε_R = Cattrace.ScalarBox.rCounit A`
(`Cattrace.Bicategory.Monoidal.ScalarBox`), the counit of `lunitEquiv` and the unit of `runitEquiv` at `A`, `u = u_A`, `ζ = ζ_A`,
`ν_I = ν_{I,A}`; the zigzag identities are `right_triangle_explicit` at `lunitAdj A` and `left_triangle_explicit` at `runitAdj A`
(`Cattrace.Bicategory.AdjunctionTriangle`; `lunitAdj`, `runitAdj`: `Cattrace.Bicategory.Monoidal.TriangleAdjunction`), and `hU` is the
landed `syllepsis_unit_left_weak A` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`). `sxSwapSrc`: `sx_swap_src` at
`n₁ = b_{(c, U_A)}`, `n₂ = b_{(U_A, c)}`, `ν_I = ν_{I,A}`, `ν_Y = ν_{Y,A}`, `m = runitInv_iso_lunitInv_braidUnit A`,
`k = bigSqRunitInvBraid A`; its `hν` is the modification axiom of the syllepsis at the pair `(c, U_A)`, the field `syllepsis_naturality`
of `SyllepticMonoidalBicategoryStructWeak` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`), and its `hK` is `sxUnitMates A`.

**Source.** No document states it; (SWAP-src) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Abstract

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The unit lemma in mate form, in any bicategory.** For `η_L : 1 ≅ L ⊙ L•`, `ε_L : L• ⊙ L ≅ 1`, `η_R : 1 ≅ R ⊙ R•`, `ε_R : R• ⊙ R ≅ 1`
with the zigzags `triL` (of `L•`) and `triR` (of `R`), `u : b ⊙ R ≅ L`, `ζ : b′ ⊙ L ≅ R`, `ν_I : b ⊙ b′ ≅ 1` and
`hU : α ; b ◁ ζ ; u = ν_I ▷ L ; l`: the mate of `ζ` (`R• ⊙ b′ ≅ L•`: unit of `L`, `ζ`, counit of `R`) is the mate of `u`
(`R• ≅ L• ⊙ b`, `varSrcFirst ε_L (varTgtLast η_R u⁻¹)`) whiskered by `b′`, followed by `L• ◁ ν_I`. -/
theorem sx_unit_mates {T Q Q' : C} {L : Q ⟶ T} {Linv : T ⟶ Q} {R : Q' ⟶ T} {Rinv : T ⟶ Q'} {b : Q ⟶ Q'} {b' : Q' ⟶ Q}
    (ηL : 𝟙 Q ≅ L ≫ Linv) (εL : Linv ≫ L ≅ 𝟙 T) (ηR : 𝟙 Q' ≅ R ≫ Rinv) (εR : Rinv ≫ R ≅ 𝟙 T)
    (triL : Linv ◁ ηL.hom ≫ (α_ Linv L Linv).inv ≫ εL.hom ▷ Linv = (ρ_ Linv).hom ≫ (λ_ Linv).inv)
    (triR : ηR.hom ▷ R ≫ (α_ R Rinv R).hom ≫ R ◁ εR.hom = (λ_ R).hom ≫ (ρ_ R).inv)
    (u : b ≫ R ≅ L) (ζ : b' ≫ L ≅ R) (νI : b ≫ b' ≅ 𝟙 Q)
    (hU : (α_ b b' L).hom ≫ b ◁ ζ.hom ≫ u.hom = νI.hom ▷ L ≫ (λ_ L).hom) :
    (Iso.refl (Rinv ≫ b') ≪⊗≫ whiskerLeftIso (Rinv ≫ b') ηL ≪⊗≫ whiskerLeftIso Rinv (whiskerRightIso ζ Linv) ≪⊗≫
        whiskerRightIso εR Linv ≪⊗≫ Iso.refl Linv).hom =
      (varSrcFirst εL (varTgtLast ηR u.symm)).hom ▷ b' ≫ (α_ Linv b b').hom ≫ Linv ◁ νI.hom ≫ (ρ_ Linv).hom := by
  -- the zigzag of `L`, inverted
  have triL' : εL.inv ▷ Linv ≫ (α_ Linv L Linv).hom ≫ Linv ◁ ηL.inv = (λ_ Linv).hom ≫ (ρ_ Linv).inv := by
    have h := congrArg Iso.inv (Iso.ext triL :
      whiskerLeftIso Linv ηL ≪≫ (α_ Linv L Linv).symm ≪≫ whiskerRightIso εL Linv = ρ_ Linv ≪≫ (λ_ Linv).symm)
    simpa only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc] using h
  -- the zigzag of `R`, solved for `η_R⁻¹ ▷ R`
  have hηR : ηR.inv ▷ R = (α_ R Rinv R).hom ≫ R ◁ εR.hom ≫ (ρ_ R).hom ≫ (λ_ R).inv := by
    have h : (α_ R Rinv R).hom ≫ R ◁ εR.hom = ηR.inv ▷ R ≫ (λ_ R).hom ≫ (ρ_ R).inv :=
      ((whiskerRightIso ηR R).eq_inv_comp).mpr triR
    rw [reassoc_of% h]
    simp
  -- `hU` solved for `ν_I ▷ L`
  have hνL : νI.hom ▷ L = (α_ b b' L).hom ≫ b ◁ ζ.hom ≫ u.hom ≫ (λ_ L).inv := by
    rw [reassoc_of% hU]
    simp
  -- the 2-cell `b′ ⟹ R ⊙ L•`: the unit of `L`, then `ζ`
  obtain ⟨Z, hZ⟩ : ∃ Z : b' ⟶ R ≫ Linv, Z = (ρ_ b').inv ≫ b' ◁ ηL.hom ≫ (α_ b' L Linv).inv ≫ ζ.hom ▷ Linv := ⟨_, rfl⟩
  -- `ν_I` through `ν_I ▷ L`
  have hνI : νI.hom = 𝟙 _ ⊗≫ b ◁ Z ⊗≫ u.hom ▷ Linv ⊗≫ ηL.inv ⊗≫ 𝟙 _ := by
    calc νI.hom = 𝟙 _ ⊗≫ νI.hom ⊗≫ (ηL.hom ≫ ηL.inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = 𝟙 _ ⊗≫ ((b ≫ b') ◁ ηL.hom ≫ νI.hom ▷ (L ≫ Linv)) ⊗≫ ηL.inv ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          bicategory
      _ = 𝟙 _ ⊗≫ (b ≫ b') ◁ ηL.hom ⊗≫ (νI.hom ▷ L) ▷ Linv ⊗≫ ηL.inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
          rw [hνL, hZ]
          bicategory
  -- the mate of `u`, as an atom and written out
  obtain ⟨m, hm⟩ : ∃ m : Rinv ≅ Linv ≫ b, m = varSrcFirst εL (varTgtLast ηR u.symm) := ⟨_, rfl⟩
  have hmhom : m.hom = 𝟙 _ ⊗≫ εL.inv ▷ Rinv ⊗≫ Linv ◁ (u.inv ▷ Rinv) ⊗≫ (Linv ≫ b) ◁ ηR.inv ⊗≫ 𝟙 _ := by
    rw [hm]
    simp only [varSrcFirst, varTgtLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [← hm]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  symm
  calc _ = 𝟙 _ ⊗≫ (m.hom ▷ b' ≫ (Linv ≫ b) ◁ Z) ⊗≫ Linv ◁ (u.hom ▷ Linv) ⊗≫ Linv ◁ ηL.inv ⊗≫ 𝟙 _ := by
        rw [hνI]
        bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ◁ Z ≫ m.hom ▷ (R ≫ Linv)) ⊗≫ Linv ◁ (u.hom ▷ Linv) ⊗≫ Linv ◁ ηL.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Rinv ◁ Z ⊗≫ (εL.inv ≫ Linv ◁ u.inv) ▷ ((Rinv ≫ R) ≫ Linv) ⊗≫
          (Linv ≫ b) ◁ ((ηR.inv ▷ R) ▷ Linv) ⊗≫ Linv ◁ (u.hom ▷ Linv) ⊗≫ Linv ◁ ηL.inv ⊗≫ 𝟙 _ := by
        rw [hmhom]
        bicategory
    _ = 𝟙 _ ⊗≫ Rinv ◁ Z ⊗≫
          ((εL.inv ≫ Linv ◁ u.inv) ▷ ((Rinv ≫ R) ≫ Linv) ≫ (Linv ≫ b ≫ R) ◁ (εR.hom ▷ Linv)) ⊗≫
          Linv ◁ (u.hom ▷ Linv) ⊗≫ Linv ◁ ηL.inv ⊗≫ 𝟙 _ := by
        rw [hηR]
        bicategory
    _ = 𝟙 _ ⊗≫ Rinv ◁ Z ⊗≫
          (𝟙 T ◁ (εR.hom ▷ Linv) ≫ (εL.inv ≫ Linv ◁ u.inv) ▷ (𝟙 T ≫ Linv)) ⊗≫
          Linv ◁ (u.hom ▷ Linv) ⊗≫ Linv ◁ ηL.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ Rinv ◁ Z ⊗≫ εR.hom ▷ Linv ⊗≫ εL.inv ▷ Linv ⊗≫ Linv ◁ ((u.inv ≫ u.hom) ▷ Linv) ⊗≫
          Linv ◁ ηL.inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ Rinv ◁ Z ⊗≫ εR.hom ▷ Linv ⊗≫ (εL.inv ▷ Linv ≫ (α_ Linv L Linv).hom ≫ Linv ◁ ηL.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        bicategory
    _ = _ := by
        rw [triL', hZ]
        bicategory

/-- **The two swaps at a source, in any bicategory.** For squares `n₁ : E ⊙ c ≅ b ⊙ E′`, `n₂ : E′ ⊙ c′ ≅ b′ ⊙ E`, cancellations
`ν_I : b ⊙ b′ ≅ 1`, `ν_Y : c ⊙ c′ ≅ 1` with the modification axiom at `E` (`hν`), and `m : R• ≅ L• ⊙ b`, `k : R• ⊙ b′ ≅ L•` with
`k = m ▷ b′ ; L• ◁ ν_I` (`hK`): the pass `(R• ⊙ E′) ⊙ c′ ≅ L• ⊙ E` through `n₂` and `k` is the pass through `m` and `n₁⁻¹`, followed by
`ν_Y`. -/
theorem sx_swap_src {T P P' Q Q' : C} {E : Q ⟶ P} {E' : Q' ⟶ P'} {b : Q ⟶ Q'} {b' : Q' ⟶ Q} {c : P ⟶ P'} {c' : P' ⟶ P}
    {Linv : T ⟶ Q} {Rinv : T ⟶ Q'}
    (n₁ : E ≫ c ≅ b ≫ E') (n₂ : E' ≫ c' ≅ b' ≫ E) (νI : b ≫ b' ≅ 𝟙 Q) (νY : c ≫ c' ≅ 𝟙 P)
    (m : Rinv ≅ Linv ≫ b) (k : Rinv ≫ b' ≅ Linv)
    (hν : E ◁ νY.hom ≫ (ρ_ E).hom ≫ (λ_ E).inv =
      ((α_ E c c').inv ≫ n₁.hom ▷ c' ≫ (α_ b E' c').hom ≫ b ◁ n₂.hom ≫ (α_ b b' E).inv) ≫ νI.hom ▷ E)
    (hK : k.hom = m.hom ▷ b' ≫ (α_ Linv b b').hom ≫ Linv ◁ νI.hom ≫ (ρ_ Linv).hom) :
    α_ Rinv E' c' ≪≫ whiskerLeftIso Rinv n₂ ≪≫ (α_ Rinv b' E).symm ≪≫ whiskerRightIso k E =
      whiskerRightIso (whiskerRightIso m E' ≪≫ α_ Linv b E' ≪≫ whiskerLeftIso Linv n₁.symm) c' ≪⊗≫
        whiskerLeftIso (Linv ≫ E) νY ≪⊗≫ Iso.refl (Linv ≫ E) := by
  have hn : νI.hom ▷ E = (α_ b b' E).hom ≫ b ◁ n₂.inv ≫ (α_ b E' c').inv ≫ n₁.inv ▷ c' ≫ (α_ E c c').hom ≫
      E ◁ νY.hom ≫ (ρ_ E).hom ≫ (λ_ E).inv := by
    rw [hν]
    simp
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ Rinv ◁ n₂.hom ⊗≫ k.hom ▷ E ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (Rinv ◁ n₂.hom ≫ m.hom ▷ (b' ≫ E)) ⊗≫ Linv ◁ (νI.hom ▷ E) ⊗≫ 𝟙 _ := by
        rw [hK]
        bicategory
    _ = 𝟙 _ ⊗≫ (m.hom ▷ (E' ≫ c') ≫ (Linv ≫ b) ◁ n₂.hom) ⊗≫ Linv ◁ (νI.hom ▷ E) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ m.hom ▷ (E' ≫ c') ⊗≫ (Linv ≫ b) ◁ (n₂.hom ≫ n₂.inv) ⊗≫ Linv ◁ (n₁.inv ▷ c') ⊗≫
          (Linv ≫ E) ◁ νY.hom ⊗≫ 𝟙 _ := by
        rw [hn]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory

end Abstract

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- The unit lemma in mate form at the strand `A`: the cell `bigSqRunitInvBraid A : R•_A ⊙ b_{A,I} ≅ L•_A` (the mate of `ζ_A`) is the
landed `runitInv_iso_lunitInv_braidUnit A : R•_A ≅ L•_A ⊙ b_{I,A}` (the mate of `u_A`) whiskered by `b_{A,I}`, followed by `ν_{I,A}`
(`sx_unit_mates` at the landed `syllepsis_unit_left_weak A` and the zigzags of `L ⊣ L•`, `R ⊣ R•`). -/
theorem sxUnitMates (A : B) :
    (bigSqRunitInvBraid A).hom =
      (runitInv_iso_lunitInv_braidUnit A).hom ▷ braid A (unitObj B) ≫
        (α_ (lunitInv A) (braid (unitObj B) A) (braid A (unitObj B))).hom ≫
        lunitInv A ◁ (syllepsis (unitObj B) A).hom ≫ (ρ_ (lunitInv A)).hom :=
  sx_unit_mates (bigSqLUnit A) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) A)
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) A) (Cattrace.ScalarBox.rCounit A)
    (lunitAdj A).right_triangle_explicit (runitAdj A).left_triangle_explicit
    (braidUnitUIso A) (braidUnitZetaIso A) (syllepsis (unitObj B) A) (syllepsis_unit_left_weak A)

/-- **(SWAP-src)**: the strand `A` past a source `c : I ⟶ Y` through `ζ_A` is the strand past it through `u_A` (the cell
`Cattrace.ZigzagBraided.zbSrcGen A c`) followed by the syllepsis `ν_{Y,A}`: `sx_swap_src` at the pseudonaturality squares of `b` at `(c, U_A)`,
`(U_A, c)`, with the modification axiom of `ν` at `(c, U_A)` and the unit lemma in mate form `sxUnitMates A`. -/
theorem sxSwapSrc {Y : B} (c : unitObj B ⟶ Y) : SXSwapSrc (A := A) c :=
  sx_swap_src (braidNat c (𝟙 A)) (braidNat (𝟙 A) c) (syllepsis (unitObj B) A) (syllepsis Y A)
    (runitInv_iso_lunitInv_braidUnit A) (bigSqRunitInvBraid A)
    (SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality c (𝟙 A)) (sxUnitMates A)

end TwoDualizableData

end Cattrace
