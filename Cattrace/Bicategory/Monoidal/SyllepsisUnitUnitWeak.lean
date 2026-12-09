import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.PseudonaturalAdjointEquivalence
import Cattrace.Bicategory.VariationOfModification
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak

/-!
# The syllepsis at the unit, `ν_{I,I}` against the unit cells `ζ_I`, `u_I` — the WEAK twin

DAG node `lem_syllepsis_unit_unit_weak` (the `_weak` rule of `dag/README.md`; the lead's ruling of 2026-11-12: a node whose
quasistrict proof is a cast erasure gets a twin): the statement of the PARKED quasistrict module
`Cattrace.Bicategory.Monoidal.SyllepsisUnitUnit` (`syllepsis_unit_unit`, DAG node `lem_syllepsis_unit_unit`, G3's landing
20261030T211108-G3-2867574, now under `lean/Archive/`, `coord/parked.txt`) over a symmetric monoidal bicategory in the FULLY WEAK
sense of Stay's Definitions 6.3 and 6.10 as the paper recalls them (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`Cattrace.Bicategory.Monoidal.Weak.Symmetric`; the human's decision of 2026-11-11, `SETUP.md`), where every constraint is a
genuine cell: `b`, `ν`, `a`, `L`, `R`, the 2-unitors `λ, μ, ρ`, the hexagon modifications `R, S`, the compositors `χ, ι` and
the unit cells `u_I`, `ζ_I`, `υ_I` are none of them casts. The statement is byte for byte the original's with the binder
`[SymmetricMonoidalBicategory B]` replaced by `[SymmetricMonoidalBicategoryWeak B]`; the quasistrict class extends the weak
one (`Cattrace.Bicategory.Monoidal.Symmetric`), so this theorem specializes to the parked one by the instance path.

## The statement

Let `I := unitObj B`, `b := b_{I,I} = braid I I : I ⊗ I → I ⊗ I`, `L_I = lunit I`, `R_I = runit I : I ⊗ I → I`. The braiding
at the unit carries two canonical invertible 2-cells, `ζ_I : b ⊙ L_I ⇒ R_I` (`braidUnitZeta I`, the component at `X = I` of
`lem_braiding_unit_modifications` (D1), `Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`, built from the hexagon
modification `R`) and `u_I : b ⊙ R_I ⇒ L_I` (`braidUnitU I`, the component at `X = I` of `lem_braiding_unit` (1),
`Cattrace.Bicategory.Monoidal.BraidingUnit`, built from the hexagon modification `S`), both generalized in place to the weak
class by S14's set (`coord/changes/weak_generalization.md`). The syllepsis at `(I, I)` is
`ν_{I,I} = syllepsis I I : b ⊙ b ≅ U_{I⊗I}` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`, node
`def_sylleptic_monoidal_bicategory_weak` (1)). CLAIM (`syllepsis_unit_unit_weak`):

  `a°_{b,b,L_I} ; (b ◁ ζ_I) ; u_I = (ν_{I,I} ▷ L_I) ; l°_{L_I}`

as 2-cells `(b ⊙ b) ⊙ L_I ⇒ L_I` of `B(I ⊗ I, I)`; both sides are invertible. In words: the syllepsis of the unit with itself is
the composite of the two unit cells of the braiding, `ζ_I` then `u_I`. By `braidUnitZeta_agree_weak`
(`lem_braiding_unit_2cells_agree_weak`, `Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak`) `u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I`, so
the claim is equivalently `ν_{I,I}` expressed through `ζ_I` twice and `υ_I = unitorsAgree : L_I ⇒ R_I`.

## Why the quasistrict proof does not carry over

The original proves the claim by `IsCast.ext` after `have := MonoidalBicategory.strict; have := MonoidalBicategory.isGrayMonoid`:
under the quasistrict fields `ν`, `ζ_I`, `u_I`, the associator and the left unitor are all casts, and two casts between the same
1-cells agree. Over the weak class no field makes any of them a cast, and `SETUP.md` direction 3 bars the cast calculus. Stay's
sylleptic axioms (the syllepsis against `R` and against `S`, `ccb.tex` l. 1956-2085) and symmetry axiom (l. 2088-2126) have no
unit axiom for `ν`: the claim is the unit behaviour of `ν` DERIVED from them, a genuine equation between two composites of
constraint cells at the unit (the node's `source`).

## Edge checks

* In a strict symmetric monoidal 2-category (every constraint an identity) both sides are identities: consistent.
* In the quasistrict class both sides are casts and the statement is the parked theorem: consistent.
* Degenerate shadow model of the node (one 0-cell, one 1-cell, 2-cells `ℤ`; `r := R_{I,I,I}`, `s := S_{I,I,I}`, `v := v_{I,I}`,
  every other constraint `0`): the sylleptic axiom (3) reads `v = −(r + s)`, and the claim's shadow is exactly `v = −(r + s)`,
  so the claim is consistent with the model and needs no braided axiom (5) — unlike `lem_braiding_unit_2cells_agree_weak`,
  whose shadow is `r − s` (the node's step 8; the two are different statements).
* The statement is at `Z = I` only. The general form `syllepsis_unit_left Z` (G1's `syllepsis_unit_left_weak`) follows from
  this instance for a pair `Z = z₁ ⊗ z₂` created by its source `S : I → Z` by the modification axioms of `ν`, `ζ`, `u`
  (`syllepsis_naturality (𝟙 I) S`, `braidUnitZeta_naturality S`, `braidUnitU_naturality S`) and the compositor of `b` at
  `(S, U_I)`, `(U_I, S)`, all cast-free; it is a separate node.

## Consumers

`lem_necklace_swap_involutive_lower_weak` steps 3 and 7 (`Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`: the two
unit cells of (s1), (s1') inserting `b_{I,I}` twice compose to `L•_I ◁ ν⁻¹_{I,I}`, and those of (s4), (s4') to `ν_{I,I} ▷ L_I`;
the form at `L•_I` follows through the adjoint-equivalence data of `L_I`, the unit cell of (s1) being `braidUnitLunitInvIso`,
built from `β_I = braidUnitBeta`, the right cancellation of `u_I ; υ_I ; l°⁻¹` along `R_I`), through it
`lem_shadow_isomorphism_involutive_lower_weak` and the right unit axiom of `prop_shadow_weak`; G1's
`lem_necklace_swap_involutive_upper_weak` (the mirror); `lem_pair_swap_word_equation_weak` step 7 through the general-`Z`
sibling; G3's unit-endomorphism nodes.

Conventions as in `Cattrace.Bicategory.Monoidal.BraidingUnit`: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`,
`α ≫ β` is `α ; β`), `α_`, `λ_` the associator and left unitor of `B` for `⊙`, `◁`, `▷` the whiskerings.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- `ν_{X,Y} = (v_{X,Y} ▷ b_{Y,X}) ; ε^b_{Y,X}`: the syllepsis recovered from Stay's mate `v_{X,Y} = syllepsisMate X Y :
b_{X,Y} ≅ b•_{Y,X}` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`; `v = (b_{X,Y} ◁ η^b_{Y,X}) ; (ν_{X,Y} ▷ b•_{Y,X})` up to the
unitors) by the left triangle identity `(η^b ▷ b) ; a° ; (b ◁ ε^b) = l° ; r°⁻¹` of the adjoint equivalence `b_{Y,X}`
(`Pseudofunctor.AdjEquiv.app (braidEquiv B) (Y, X)`, `Bicategory.Equivalence.left_triangle_hom`) and the interchange law.
Generic in `(X, Y)` over the sylleptic structure (no axiom beyond the mate's definition); step 1 of DAG node
`lem_syllepsis_unit_unit_weak` ("ν_{I,I} = (v_{I,I} ▷ b) ; ε^b_{I,I}") and of `lem_syllepsis_unit_left_weak`. -/
theorem syllepsisMate_whiskerRight_braid_comp_counit {B : Type u} [Bicategory.{w, v} B]
    [SyllepticMonoidalBicategoryStructWeak B] (X Y : B) :
    (syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom = (syllepsis X Y).hom := by
  have hLT : leftZigzag (braidUnit Y X).hom (braidCounit Y X).hom =
      (λ_ (braid Y X)).hom ≫ (ρ_ (braid Y X)).inv :=
    (Pseudofunctor.AdjEquiv.app (braidEquiv B) (Y, X)).left_triangle_hom
  calc (syllepsisMate X Y).hom ▷ braid Y X ≫ (braidCounit Y X).hom
      = 𝟙 _ ⊗≫ braid X Y ◁ ((braidUnit Y X).hom ▷ braid Y X) ⊗≫
          ((syllepsis X Y).hom ▷ (braidInv Y X ≫ braid Y X) ≫ 𝟙 (X ⊗ Y) ◁ (braidCounit Y X).hom) ⊗≫ 𝟙 _ := by
        simp only [syllepsisMate, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ braid X Y ◁ leftZigzag (braidUnit Y X).hom (braidCounit Y X).hom ⊗≫ (syllepsis X Y).hom := by
        rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
    _ = (syllepsis X Y).hom := by
        rw [hLT]; bicategory

/-- `ν_{X,Y} = (b_{X,Y} ◁ v_{Y,X}) ; (η^b_{X,Y})⁻¹`: the syllepsis recovered from the mate `v_{Y,X} = syllepsisMate Y X :
b_{Y,X} ≅ b•_{X,Y}` on its SECOND factor. Unlike `syllepsisMate_whiskerRight_braid_comp_counit` this needs the symmetry axiom
`syllepsis_symmetry X Y` (`Cattrace.Bicategory.Monoidal.Weak.Symmetric`; Stay `ccb.tex` l. 2088-2126), which exchanges
`ν_{X,Y} ▷ b_{X,Y}` and `b_{X,Y} ◁ ν_{Y,X}`: `v_{Y,X} = (b_{Y,X} ◁ η^b_{X,Y}) ; (ν_{Y,X} ▷ b•_{X,Y})` is built from `ν_{Y,X}`, and
after the exchange the whiskered `η^b ; (η^b)⁻¹` cancels by the interchange law. In a sylleptic (non-symmetric) monoidal bicategory
the two mate forms of `ν` differ exactly by the symmetry axiom. Step 1 of DAG node `lem_syllepsis_unit_unit_weak`, the form in
which the claim's `ν_{I,I} ▷ L_I` is cancelled along the first braiding. -/
theorem braid_whiskerLeft_syllepsisMate_comp_unit_inv (X Y : B) :
    braid X Y ◁ (syllepsisMate Y X).hom ≫ (braidUnit X Y).inv = (syllepsis X Y).hom := by
  have hsym : braid X Y ◁ (syllepsis Y X).hom =
      (α_ (braid X Y) (braid Y X) (braid X Y)).inv ≫ (syllepsis X Y).hom ▷ braid X Y ≫
        (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
    have h := SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X Y
    calc braid X Y ◁ (syllepsis Y X).hom
        = (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫ (ρ_ (braid X Y)).hom) ≫
            (ρ_ (braid X Y)).inv := by simp
      _ = (α_ _ _ _).inv ≫ ((syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom) ≫
            (ρ_ (braid X Y)).inv := by rw [← h]
      _ = _ := by simp only [Category.assoc]
  calc braid X Y ◁ (syllepsisMate Y X).hom ≫ (braidUnit X Y).inv
      = 𝟙 _ ⊗≫ (braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ⊗≫
          (braid X Y ◁ (syllepsis Y X).hom) ▷ braidInv X Y ⊗≫ (braidUnit X Y).inv ⊗≫ 𝟙 _ := by
        simp only [syllepsisMate, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ ((braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ≫
          (syllepsis X Y).hom ▷ (braid X Y ≫ braidInv X Y)) ⊗≫ (braidUnit X Y).inv ⊗≫ 𝟙 _ := by
        rw [hsym]; bicategory
    _ = 𝟙 _ ⊗≫ (syllepsis X Y).hom ▷ 𝟙 (X ⊗ Y) ⊗≫
          ((braidUnit X Y).hom ≫ (braidUnit X Y).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = (syllepsis X Y).hom := by
        rw [Iso.hom_inv_id]; bicategory

/-- Step 1 of DAG node `lem_syllepsis_unit_unit_weak`, the direction "v-form ⟹ claim": from `ζ_I = (v ▷ L_I) ; ũ_I`,
`a°_{b,b,L_I} ; (b ◁ ζ_I) ; u_I = (ν_{I,I} ▷ L_I) ; l°_{L_I}`.

**Proof.** Substitute the v-form and `ũ_I = (b• ◁ u_I⁻¹) ; a°⁻¹ ; (ε^b ▷ R_I) ; l°` (`varSrcFirst` unfolded), and write
`ν_{I,I} = (b ◁ v_{I,I}) ; (η^b)⁻¹` (`braid_whiskerLeft_syllepsisMate_comp_unit_inv`). The left side is then `((b ◁ v) ▷ L_I) ;
((b ⊙ b•) ◁ u_I⁻¹) ; ((b ◁ ε^b) ▷ R_I) ; u_I` up to the structure cells of `B`; the left triangle identity of `b` gives
`b ◁ ε^b = a°⁻¹ ; ((η^b)⁻¹ ▷ b) ; l° ; r°⁻¹`, the interchange law moves `(η^b)⁻¹ ▷ L_I` in front of `u_I⁻¹`, and `u_I⁻¹ ; u_I = 𝟙`
leaves `((b ◁ v) ; (η^b)⁻¹) ▷ L_I ; l°`, the right side. Each step is a `calc` step closed by Mathlib's `bicategory` after the
one non-structural rewrite. ∎ -/
theorem syllepsis_unit_unit_weak_of_vform
    (hv : braidUnitZeta (unitObj B) =
      (syllepsisMate (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ≫
        (varSrcFirst (braidCounit (unitObj B) (unitObj B)) (braidUnitUIso (unitObj B))).inv) :
    (α_ (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom ≫
        braid (unitObj B) (unitObj B) ◁ braidUnitZeta (unitObj B) ≫ braidUnitU (unitObj B) =
      (syllepsis (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom := by
  have hLT : leftZigzag (braidUnit (unitObj B) (unitObj B)).hom (braidCounit (unitObj B) (unitObj B)).hom =
      (λ_ (braid (unitObj B) (unitObj B))).hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).inv :=
    (Pseudofunctor.AdjEquiv.app (braidEquiv B) (unitObj B, unitObj B)).left_triangle_hom
  -- the left triangle identity solved for `b ◁ ε^b`
  have hε : braid (unitObj B) (unitObj B) ◁ (braidCounit (unitObj B) (unitObj B)).hom =
      (α_ (braid (unitObj B) (unitObj B)) (braidInv (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).inv ≫
        (braidUnit (unitObj B) (unitObj B)).inv ▷ braid (unitObj B) (unitObj B) ≫
        (λ_ (braid (unitObj B) (unitObj B))).hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).inv := by
    rw [← cancel_epi ((braidUnit (unitObj B) (unitObj B)).hom ▷ braid (unitObj B) (unitObj B) ≫
      (α_ (braid (unitObj B) (unitObj B)) (braidInv (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).hom)]
    calc _ = leftZigzag (braidUnit (unitObj B) (unitObj B)).hom (braidCounit (unitObj B) (unitObj B)).hom := by
            simp only [leftZigzag]; bicategory
      _ = (λ_ (braid (unitObj B) (unitObj B))).hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).inv := hLT
      _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
  -- `ũ_I` written out
  have hinv : (varSrcFirst (braidCounit (unitObj B) (unitObj B)) (braidUnitUIso (unitObj B))).inv =
      braidInv (unitObj B) (unitObj B) ◁ (braidUnitUIso (unitObj B)).inv ≫
        (α_ (braidInv (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).inv ≫
        (braidCounit (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom := by
    simp only [varSrcFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
  rw [hv, hinv, ← braid_whiskerLeft_syllepsisMate_comp_unit_inv (unitObj B) (unitObj B)]
  calc (α_ (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom ≫
        braid (unitObj B) (unitObj B) ◁
          ((syllepsisMate (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ≫
            braidInv (unitObj B) (unitObj B) ◁ (braidUnitUIso (unitObj B)).inv ≫
            (α_ (braidInv (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).inv ≫
            (braidCounit (unitObj B) (unitObj B)).hom ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom) ≫
        braidUnitU (unitObj B)
      = 𝟙 _ ⊗≫ (braid (unitObj B) (unitObj B) ◁ (syllepsisMate (unitObj B) (unitObj B)).hom) ▷ lunit (unitObj B) ⊗≫
          (braid (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B)) ◁ (braidUnitUIso (unitObj B)).inv ⊗≫
          (braid (unitObj B) (unitObj B) ◁ (braidCounit (unitObj B) (unitObj B)).hom) ▷ runit (unitObj B) ⊗≫
          (braidUnitUIso (unitObj B)).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (braid (unitObj B) (unitObj B) ◁ (syllepsisMate (unitObj B) (unitObj B)).hom) ▷ lunit (unitObj B) ⊗≫
          ((braid (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B)) ◁ (braidUnitUIso (unitObj B)).inv ≫
            (braidUnit (unitObj B) (unitObj B)).inv ▷ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ⊗≫
          (braidUnitUIso (unitObj B)).hom := by
        rw [hε]; bicategory
    _ = 𝟙 _ ⊗≫ (braid (unitObj B) (unitObj B) ◁ (syllepsisMate (unitObj B) (unitObj B)).hom) ▷ lunit (unitObj B) ⊗≫
          (braidUnit (unitObj B) (unitObj B)).inv ▷ lunit (unitObj B) ⊗≫
          ((braidUnitUIso (unitObj B)).inv ≫ (braidUnitUIso (unitObj B)).hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = (braid (unitObj B) (unitObj B) ◁ (syllepsisMate (unitObj B) (unitObj B)).hom ≫
          (braidUnit (unitObj B) (unitObj B)).inv) ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom := by
        rw [Iso.inv_hom_id]; bicategory

/-- **The syllepsis at the unit, weak twin** (DAG node `lem_syllepsis_unit_unit_weak`; the statement of the parked quasistrict
`syllepsis_unit_unit`, `lem_syllepsis_unit_unit`, over `[SymmetricMonoidalBicategoryWeak B]`):
`a°_{b,b,L_I} ; (b_{I,I} ◁ ζ_I) ; u_I = (ν_{I,I} ▷ L_I) ; l°_{L_I}` as 2-cells `(b_{I,I} ⊙ b_{I,I}) ⊙ L_I ⇒ L_I` of `B(I ⊗ I, I)`,
with `ζ_I = braidUnitZeta I : b ⊙ L_I ⇒ R_I`, `u_I = braidUnitU I : b ⊙ R_I ⇒ L_I`, `ν_{I,I} = syllepsis I I : b ⊙ b ≅ U_{I⊗I}`.
Both sides are invertible. In words: the syllepsis of the unit with itself is the composite of the two unit cells of the braiding.

**Source.** No document states it (the node's `source`: Stay's sylleptic axioms `ccb.tex` l. 1956-2085 and symmetry axiom
l. 2088-2126 have no unit axiom for `ν`; the quasistrict module's docstring says the same); the statement is the agent's, as the
quasistrict node's, whose cast proof (`IsCast.ext`, `SyllepsisUnitUnit.lean` l. 56-61, parked) does not apply here.

**Proof (the node's steps 1-9; `proof_source` by agent, 2026-11-12).**

*Step 1, the claim in two forms.* With Stay's `v_{I,I} = syllepsisMate I I : b ⇒ b•` (`ν_{I,I} = (v_{I,I} ▷ b) ; ε^b_{I,I}` up to the
unitor, `def_sylleptic_monoidal_bicategory_weak` (1)), the right side is `(v_{I,I} ▷ b ▷ L_I) ; (ε^b ▷ L_I) ; l°`, and by the mate
bijection along the adjoint equivalence `b` (`lem_whisker_cancel_equivalence`, `Bicategory.leftCancelIso`;
`lem_whisker_cancel_equivalence_section`) the claim is equivalent to the v-FORM `ζ_I = (v_{I,I} ▷ L_I) ; ũ_I`, where
`ũ_I : b• ⊙ L_I ⇒ R_I` is the mate of `u_I` along `b`: `ζ_I` is `u_I` with its braiding edge reversed, corrected by `v`.

*Route (A), the coherence result (the quasistrict module's own reduction).* Both sides are 2-cells between the parallel 1-cells
`(b ⊙ b) ⊙ L_I` and `L_I` of `B(I ⊗ I, I)` built from structure cells only (`ν`, `η^b, ε^b, η^a, ε^a, η^L, ε^L, η^R, ε^R`,
`R_{I,I,I}`, `S_{I,I,I}`, `λ_{I,I}, μ_{I,I}, ρ_{I,I}`, the pseudonaturality 2-cells of `L, R, b` at `b, b•, L_I, R_I`, the
compositors `χ^I`, `ι`, the associators and unitors of `B`, the cancellations along `L_{I⊗I}`, `R_{I⊗I}`) at tensor words in `I`
alone: they are the images of two parallel 2-cells of the free symmetric monoidal bicategory on no generators under the unique
strict symmetric monoidal homomorphism into `B`, equal by Gurski–Osorno's coherence theorem (`gurski_osorno_cor_coherenceset`,
Corollary coherenceset at `X = ∅`; the SYMMETRIC theorem, since `ν` occurs). That node is BLOCKED ("never stated", ruling of
2026-10-30; `coord/HUMAN.md` decision (2)): route (A) is complete and not executable until the human decides; about one hand-day
once the theorem is stated.

*Route (B), direct from Stay's axioms, region by region (SETUP.md direction 4).*
(B1) Linearity in the hexagon cell: in `lem_braiding_unit` steps 3-7 the hexagon `S_{I,I,I}` enters exactly once (Φ3, whiskered),
so `u_I = u[S_{I,I,I}]` for a fixed whiskering context `u[−]` on 2-cells of the boundary of `S_{I,I,I}` with `u[H ; Γ] = u[H] ;
(Γ carried through Φ4..Φ11, Ψ and the cancellation along L_{I⊗I})`; likewise `ζ_I = ζ[R_{I,I,I}]` (functoriality of vertical
composition and whiskering, `mathlib_whiskering_functor`).
(B2) The sylleptic axiom at `(I, I, I)`: `SyllepticMonoidalBicategoryWeak.syllepsis_hexS I I I` (Stay l. 2021-2085, the syllepsis
against `S`) writes `S_{I,I,I} = (a• ◁ v_{I⊗I,I} ▷ a•) ; R•_{I,I,I} ; ((I ⊗ v⁻¹_{I,I}) ▷ a• ▷ (v⁻¹_{I,I} ⊗ I))` with
`R•_{I,I,I} = hexRRev I I I` the full reversal of `R_{I,I,I}`; by (B1) `u_I` is the `R•`-construction dressed by three syllepsis
cells. (Axiom (2), `syllepsis_hexR I I I`, substituted into `ζ_I = ζ[R_{I,I,I}]` gives the mirror form; one suffices.)
(B3) The reversal: `R•_{I,I,I}` is the mate of `R⁻¹_{I,I,I}` along its six edges (`def_braided_monoidal_bicategory_weak` (0),
`fullMate`; `lem_variation_of_modification`, `varSrcFirst`…, one edge at a time, with the adjoint-equivalence data `η^a, ε^a,
η^b, ε^b` and their images under `− ⊗ I`, `I ⊗ −` through `ι`, `χ`, `def_tensor_with_0_cell`), so `u[R•-part]` is, by the calculus
of mates, the mate along the braiding edge of a `ζ`-type construction from `R_{I,I,I}` whose `λ`-dressing (`λ_{I,I}` twice,
`μ_{I,I}`, `L_{b•}`, `b_{(U_I,L_I)}`, `R_{b⊙L_I}`, `R_{R_I}`, `η^a`, `ε^a`) is replaced by the reversal of `u`'s `ρ`-dressing
(`ρ•_{I,I}` twice, `μ•_{I,I}`, the reversed `R_{b•}`, `b_{(R_I,U_I)}`, `L_{b⊙R_I}`, `L_{L_I}`, `ε^a`). After (B2) the v-form of
step 1 becomes: `ζ[R_{I,I,I}]` with the `λ`-dressing equals the `ρ`-reversed construction, corrected by the three `v`'s of (B2)
against the one `v_{I,I}` of step 1.
(B4) The dressing match, `λ` against `ρ` at `I` — the region that is not elementary: the two constructions of (B3) differ by
`λ_{I,I}` against `ρ•_{I,I}`, the pseudonaturality cells of `L` against those of `R` at `b, b•, L_I, R_I`, and `η^a` against
`ε^a` at `(I,I,I)`. Inputs: `lem_unit_equivalences_agree` (`υ_I = unitorsAgree`, built from `λ_{I,I}`, `μ_{I,I}`, `L_{L_I}`,
`R_{L_I}`, `R_{R_I}`, `Cattrace.Bicategory.Monoidal.UnitorsAgree`) and `lem_unit_identity_rho_mu_upsilon_weak` at `Z = I`
(`ρ_{I,I}` solved along `a` against `μ_{I,I}` solved along `a•` equals `U_I ⊗ υ_I⁻¹` whiskered by `R_I`; OPEN, its quasistrict
proof a cast erasure), which together express `ρ_{I,I}` through `λ_{I,I}`, `μ_{I,I}` and `υ_I`; the pseudonaturality axioms of `L`
and `R` (`mathlib_pseudonatural_transformation`) to move `υ_I` through `L_{b•}`, `R_{b•}`; and the triangle identities of `a`, `L`,
`R`. G3's finding (the node's note, 2026-11-12 20:2xZ): the residual equation of that input at `Z = I` is an instance of Gurski's
Coherence II for monoidal bicategories, STATED by G1 as `Cattrace.FreeMonoidalBicategoryOne.coherence_II_unique`
(`Cattrace.Bicategory.Monoidal.Weak.CoherenceII`, node `gurski_thm_coherence_monoidal_bicategories_II`, a named `sorry`): write
both sides of the residual unit equation as raw `Hom₂` terms over `[MonoidalBicategoryWeak B]` and apply it. So (B4) closes from
`unitorsAgree`, the unit identity and Coherence II.
(B5) The three syllepsis cells of (B2) against the one of step 1: `v_{I⊗I,I}` is carried to `v_{I,I}` by the modification axiom of
`v` (`syllepsis_naturality` at `(L_I, U_I)`, through `b_{(L_I,U_I)}` and `(b•)_{(U_I,L_I)}`); `I ⊗ v_{I,I}` and `v_{I,I} ⊗ I`
(`tensorLeftIso₁₁`, `tensorRightIso₁₁`) are carried to `v_{I,I}` by the pseudonaturality of `L_{I⊗I}` and `R_{I⊗I}` at `b`, `b•`
and the cancellations along `L_{I⊗I}`, `R_{I⊗I}` (`lem_whisker_cancel_equivalence`); each one region, each an axiom instance;
the cells `b_{(L_I,U_I)}`, `b_{(R_I,U_I)}` are among `u`'s and `ζ`'s own dressing (Φ8 in both).
(B6) Assembly: substituting (B2)-(B5) into step 1's v-form gives `ζ_I = (v_{I,I} ▷ L_I) ; ũ_I`, hence the claim. Route (B) uses
the sylleptic axiom (3) at `(I,I,I)`, the modification axiom of `v`, the reversal calculus, the pseudonaturality axioms of `L, R,
b`, the triangle identities, `unitorsAgree`, the unit identity `lem_unit_identity_rho_mu_upsilon_weak` and, through it,
Coherence II; it does not use `braidUnitZeta_agree_weak` (the (S)-gap node). Estimate (node): 5-12 hand-days, risk medium-high at
(B4); route (A) one hand-day once its theorem is stated. ∎

**Proof (2026-11-18, G4 hand SY2; proofs-only re-land).** The instance at `Z = I` of G1's `syllepsis_unit_left_weak`
(`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`, proved on the standard axioms by the direct route (B1)-(B6) and verified
2026-11-18 04:04Z): its statement at `Z = unitObj B` is this theorem's text term for term (`α_`/`λ_` are `Bicategory.associator`/
`Bicategory.leftUnitor`), so the proof is `exact syllepsis_unit_left_weak (unitObj B)`; no cast, no coherence theorem, nothing weakened. -/
theorem syllepsis_unit_unit_weak :
    (α_ (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom ≫
        braid (unitObj B) (unitObj B) ◁ braidUnitZeta (unitObj B) ≫ braidUnitU (unitObj B) =
      (syllepsis (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom := by
  exact syllepsis_unit_left_weak (unitObj B)

end Cattrace.BraidedMonoidalBicategory
