import Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects
import Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorComp
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The `ζ`-defect at a tensor is a modification in its second variable — the proof

Three definitions and six theorems, proved, no `sorry` (proved by SHEAF G2 hand pb for G4, 2026-12-02). The last theorem is

`unitZetaTensorDefect_natural (Z : B) {T T' : B} (f : T ⟶ T') : UnitZetaTensorDefectNatural Z f`,

the proposition of its statement module, unchanged (`Cattrace.Bicategory.Monoidal.Weak.UnitZetaTensorDefectNatural`).

## In words

`I` is the unit 0-cell, `U_W` the identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `L_W : I ⊗ W ⟶ W` and
`R_W : W ⊗ I ⟶ W` the unitors, `ζ_W : b_{W,I} ⊙ L_W ≅ R_W` the unit cell `braidUnitZetaIso W`, `R̂ = hexRVar₁`, `Ŝ = hexSVar₁` the variations
of the two hexagon modifications.

* `unitZetaTensorCandidate Z T : (b_{Z⊗T,I} ⊙ L_{Z⊗T}) ⊙ b_{Z,T} ≅ R_{Z⊗T} ⊙ b_{Z,T}` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct`)
  is the candidate for `ζ_{Z⊗T} ▷ b_{Z,T}` built from `ζ_T`: `unitZetaTensorPost Z T` (four cells: `Ŝ(Z,T,I)`, the inverse of the square of
  `L` at the crossing `b_{Z,T}`, `λ'_{T,Z}⁻¹`, `R̂(Z,I,T)⁻¹`), then the inverse of the square of `b` at `(U_Z, L_T)`, then
  `unitZetaTensorPre Z T` (two cells: `U_Z ⊗ ζ_T`, `ρ_{Z,T}⁻¹`).
* The defect `unitZetaTensorDefect Z T` (`Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisDefects`) is the 2-automorphism
  `(ζ_{Z⊗T} ▷ b_{Z,T})⁻¹ ; unitZetaTensorCandidate Z T` of `R_{Z⊗T} ⊙ b_{Z,T}`.
* `UnitZetaTensorDefectNatural Z f`: the defects at `T'` and at `T` satisfy the modification axiom at the 1-cell `f : T ⟶ T'`
  (`IsModif`, `Cattrace.Bicategory.ComponentModification`) from the square
  `N_f = compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f)` to itself — `N_f` is the pasting of the pseudonaturality squares of `R` at
  `U_Z ⊗ f` and of `b` at `(U_Z, f)`, the naturality square at `f` of the transformation `T ↦ R_{Z⊗T} ⊙ b_{Z,T}`. In words: the defect is
  natural in `T`.

## The declarations

Definitions — the naturality squares at `f` of three words: `unitZetaSrcNat Z f` of the source word `(b_{Z⊗T,I} ⊙ L_{Z⊗T}) ⊙ b_{Z,T}` of the
candidate and of the true cell; `unitZetaMidNat₁ Z f` of the target word `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ (b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z))` of
`unitZetaTensorPost`; `unitZetaMidNat₂ Z f` of the source word `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ ((U_Z ⊗ L_T) ⊙ b_{Z,T})` of `unitZetaTensorPre`.
Each is a pasting (`compNat`) of the pseudonaturality squares of the letters of its word.

Theorems — each says that the cells at `T'` and at `T` satisfy the modification axiom at `f` between two of these squares:

* `unitZetaTensorPost_isModif` (from `unitZetaSrcNat` to `unitZetaMidNat₁`), letter by letter: `Ŝ(Z,T,I)` by `hexSVar₁_isModif`; the
  inverse of the square of `L` at the crossing by `lunitNat_interchange` at the square `braidNat (𝟙 Z) f`; `λ'_{T,Z}⁻¹` by
  `leftTwoUnitorAssocInv_isModif_strand_weak f (𝟙 Z)`; `R̂(Z,I,T)⁻¹` by `hexRVar₁_isModif`;
* `unitZetaBraidLunit_isModif`: the square `braidNat (𝟙 Z) (lunit T)` of `b` at `(U_Z, L_T)`, by `braidNat_interchange` at the unit square
  of `U_Z` and `lunitNat f`;
* `unitZetaTensorLeftZeta_isModif`: `U_Z ⊗ ζ_T` in the form of the candidate, `tensorLeftIso₁₂ Z (ζ_T)⁻¹` — `braidUnitZeta_naturality f`
  carried under `U_Z ⊗ −` (the pair of the unit square of `U_Z` and the fact, through `IsModif.map₂` of `⊗`), then the inverse tensorator
  (`tensorLeftComp_whiskerNatLeft_isModif_weak`);
* `unitZetaTensorPre_isModif` (from `unitZetaMidNat₂` to `N_f`): the previous theorem and `ρ_{Z,T}⁻¹` by `rightTwoUnitor_isModif (𝟙 Z) f`;
* `unitZetaTensorCandidate_isModif` (from `unitZetaSrcNat` to `N_f`): the three above, composed;
* `unitZetaTensorDefect_natural`: the true cell `ζ_{Z⊗T} ▷ b_{Z,T}` satisfies the axiom between the same two squares
  (`braidUnitZeta_naturality (𝟙 Z ⊗ₘ f)`, whiskered by the square of `b`), so its inverse followed by the candidate satisfies it from
  `N_f` to `N_f`.

The declaration docstrings call `unitZetaTensorPost` "the last four cells" and `unitZetaTensorPre` "the first two cells" of the
candidate, as the docstrings of `Cattrace.Bicategory.Monoidal.Weak.UnitSyllepsisProduct` do; in the order of composition
`unitZetaTensorPost` comes first.

## The class

Everything binds `BraidedMonoidalBicategoryHexStructWeak`, the class over which the statement module is typed. No unit axiom, no
shuffle axiom, no syllepsis, no datum, no event is used.

## Proof

The calculus of `Cattrace.Bicategory.ComponentModification`: the letters of a chain are glued by `IsModif.bicategoricalIsoComp`,
`IsModif.whiskerLeft`, `IsModif.whiskerRight`, `IsModif.trans`, `IsModif.symm`; the glue goals are coherence of `⊙`
(`compNat_hom`, the tactic `bicategory`). The landed facts, by module: `hexSVar₁_isModif`, `hexRVar₁_isModif`
(`Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor`); `lunitNat_interchange`, `braidNat_interchange`,
`rightTwoUnitor_isModif` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`); `leftTwoUnitorAssocInv_isModif_strand_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.EvalGenMirrorComp`); `tensorLeftComp_whiskerNatLeft_isModif_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevLambdaMirror`); `braidUnitZeta_naturality`
(`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`). Nothing is proved about any cell beyond these facts.

**Source.** No document states it (see the statement module).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]
variable (Z : B) {T T' : B} (f : T ⟶ T')

/-- The pseudonaturality 2-cell at `f` of the source word `(b_{Z⊗T,I} ⊙ L_{Z⊗T}) ⊙ b_{Z,T}` of the candidate and of the true cell. -/
def unitZetaSrcNat :
    ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 (unitObj B)) ≫ ((braid (Z ⊗ T') (unitObj B) ≫ lunit (Z ⊗ T')) ≫ braid Z T') ≅
      ((braid (Z ⊗ T) (unitObj B) ≫ lunit (Z ⊗ T)) ≫ braid Z T) ≫ (f ⊗ₘ 𝟙 Z) :=
  compNat (compNat (braidNat (𝟙 Z ⊗ₘ f) (𝟙 (unitObj B))) (lunitNat (𝟙 Z ⊗ₘ f))) (braidNat (𝟙 Z) f)

/-- The pseudonaturality 2-cell at `f` of the word `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ (b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z))` (the target of
`unitZetaTensorPost`). -/
def unitZetaMidNat₁ :
    ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((assoc Z T' (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T' (unitObj B))) ≫ (braid Z (unitObj B ⊗ T') ≫ (lunit T' ⊗ₘ 𝟙 Z))) ≅
      ((assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ (braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z))) ≫ (f ⊗ₘ 𝟙 Z) :=
  compNat (compNat (assocNat (𝟙 Z) f (𝟙 (unitObj B))) (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B)))))
    (compNat (braidNat (𝟙 Z) (𝟙 (unitObj B) ⊗ₘ f)) (whiskerNatRight (lunitNat f) (𝟙 Z)))

/-- The pseudonaturality 2-cell at `f` of the word `(a_{Z,T,I} ⊙ (U_Z ⊗ b_{T,I})) ⊙ ((U_Z ⊗ L_T) ⊙ b_{Z,T})` (the source of
`unitZetaTensorPre`). -/
def unitZetaMidNat₂ :
    ((𝟙 Z ⊗ₘ f) ⊗ₘ 𝟙 (unitObj B)) ≫
        ((assoc Z T' (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T' (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T') ≫ braid Z T')) ≅
      ((assoc Z T (unitObj B) ≫ (𝟙 Z ⊗ₘ braid T (unitObj B))) ≫ ((𝟙 Z ⊗ₘ lunit T) ≫ braid Z T)) ≫ (f ⊗ₘ 𝟙 Z) :=
  compNat (compNat (assocNat (𝟙 Z) f (𝟙 (unitObj B))) (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B)))))
    (compNat (whiskerNatLeft (𝟙 Z) (lunitNat f)) (braidNat (𝟙 Z) f))

/-- The last four cells of the candidate (`unitZetaTensorPost`) satisfy the modification axiom at `f`. -/
theorem unitZetaTensorPost_isModif :
    IsModif (unitZetaSrcNat Z f) (unitZetaMidNat₁ Z f) (unitZetaTensorPost Z T').hom (unitZetaTensorPost Z T).hom := by
  have hS := hexSVar₁_isModif (𝟙 Z) f (𝟙 (unitObj B))
  have hR := hexRVar₁_isModif (𝟙 Z) (𝟙 (unitObj B)) f
  have hL := lunitNat_interchange (braidNat (𝟙 Z) f)
  have hLam := leftTwoUnitorAssocInv_isModif_strand_weak f (𝟙 Z)
  unfold unitZetaTensorPost unitZetaSrcNat unitZetaMidNat₁
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- `Ŝ(Z,T,I)`
    (hS.whiskerRight (compNat (lunitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f))) ?_
    (IsModif.bicategoricalIsoComp
    -- `(L_{b_{Z,T}})⁻¹`
    (hL.symm.whiskerLeft
      (compNat (assocNat (𝟙 Z) f (𝟙 (unitObj B))) (compNat (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B))))
        (compNat (assocInvNat (𝟙 Z) (𝟙 (unitObj B)) f) (compNat (whiskerNatRight (braidNat (𝟙 Z) (𝟙 (unitObj B))) f)
          (assocNat (𝟙 (unitObj B)) (𝟙 Z) f)))))) ?_
    (IsModif.bicategoricalIsoComp
    -- `λ'_{T,Z}⁻¹`
    (hLam.symm.whiskerLeft
      (compNat (assocNat (𝟙 Z) f (𝟙 (unitObj B))) (compNat (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B))))
        (compNat (assocInvNat (𝟙 Z) (𝟙 (unitObj B)) f) (compNat (whiskerNatRight (braidNat (𝟙 Z) (𝟙 (unitObj B))) f)
          (compNat (assocNat (𝟙 (unitObj B)) (𝟙 Z) f) (whiskerNatLeft (𝟙 (unitObj B)) (braidNat (𝟙 Z) f)))))))) ?_
    (IsModif.bicategoricalIsoComp
    -- `R̂(Z,I,T)⁻¹`
    ((hR.symm.whiskerRight (whiskerNatRight (lunitNat f) (𝟙 Z))).whiskerLeft
      (compNat (assocNat (𝟙 Z) f (𝟙 (unitObj B))) (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B)))))) ?_
    (IsModif.id _)))))
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

/-- The square `b_{(U_Z, L_T)}` satisfies the modification axiom at `f` (`braidNat_interchange` at the unit square of `U_Z` and
`lunitNat f`). -/
theorem unitZetaBraidLunit_isModif :
    IsModif (compNat (whiskerNatLeft (𝟙 Z) (lunitNat f)) (braidNat (𝟙 Z) f))
      (compNat (braidNat (𝟙 Z) (𝟙 (unitObj B) ⊗ₘ f)) (whiskerNatRight (lunitNat f) (𝟙 Z)))
      (braidNat (𝟙 Z) (lunit T')).hom (braidNat (𝟙 Z) (lunit T)).hom :=
  braidNat_interchange (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (lunitNat f)

/-- `U_Z ⊗ ζ_T` in the form of the candidate, `tensorLeftIso₁₂ Z (ζ_T)⁻¹`, satisfies the modification axiom at `f`:
`braidUnitZeta_naturality f` under `U_Z ⊗ −`, then the inverse tensorator. -/
theorem unitZetaTensorLeftZeta_isModif :
    IsModif (whiskerNatLeft (𝟙 Z) (runitNat f))
      (compNat (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B)))) (whiskerNatLeft (𝟙 Z) (lunitNat f)))
      (tensorLeftIso₁₂ Z (braidUnitZetaIso T').symm).hom (tensorLeftIso₁₂ Z (braidUnitZetaIso T).symm).hom := by
  have hζ : IsModif (compNat (braidNat f (𝟙 (unitObj B))) (lunitNat f)) (runitNat f)
      (braidUnitZetaIso T').hom (braidUnitZetaIso T).hom := braidUnitZeta_naturality f
  have hζ' := hζ.symm
  -- under `U_Z ⊗ −`: the pair of the unit square of `U_Z` and the fact, through `⊗`
  have h2 : IsModif (x := 𝟙 Z ×ₘ (f ⊗ₘ 𝟙 (unitObj B))) (s := 𝟙 Z ×ₘ runit T')
      (s' := 𝟙 Z ×ₘ (braid T' (unitObj B) ≫ lunit T')) (t := 𝟙 Z ×ₘ runit T) (t' := 𝟙 Z ×ₘ (braid T (unitObj B) ≫ lunit T))
      (y := 𝟙 Z ×ₘ f)
      (Iso.prod (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (runitNat f))
      (Iso.prod (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm) (compNat (braidNat f (𝟙 (unitObj B))) (lunitNat f)))
      (𝟙 (𝟙 Z) ×ₘ (braidUnitZetaIso T').inv) (𝟙 (𝟙 Z) ×ₘ (braidUnitZetaIso T).inv) := by
    unfold IsModif
    refine Prod.ext ?_ ?_
    · exact (IsModif.id (ρ_ (𝟙 Z) ≪≫ (λ_ (𝟙 Z)).symm)).eq
    · exact hζ'.eq
  have h3 := IsModif.map₂ (tensorFun B) h2
  have h4 := (tensorLeftComp_whiskerNatLeft_isModif_weak (braidNat f (𝟙 (unitObj B))) (lunitNat f) (𝟙 Z)).symm
  exact h3.comp h4

/-- The first two cells of the candidate (`unitZetaTensorPre`) satisfy the modification axiom at `f`. -/
theorem unitZetaTensorPre_isModif :
    IsModif (unitZetaMidNat₂ Z f) (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f))
      (unitZetaTensorPre Z T').hom (unitZetaTensorPre Z T).hom := by
  have hρ := rightTwoUnitor_isModif (𝟙 Z) f
  have hζ := unitZetaTensorLeftZeta_isModif Z f
  unfold unitZetaTensorPre unitZetaMidNat₂
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    -- `U_Z ⊗ ζ_T`
    ((hζ.symm.whiskerRight (braidNat (𝟙 Z) f)).whiskerLeft (assocNat (𝟙 Z) f (𝟙 (unitObj B)))) ?_
    -- `ρ_{Z,T}⁻¹`
    (hρ.symm.whiskerRight (braidNat (𝟙 Z) f)))
  all_goals
    unfold IsModif
    simp only [compNat_hom, rightTwoUnitorTgtNat]
    bicategory

/-- The candidate `unitZetaTensorCandidate Z T` satisfies the modification axiom at `f`. -/
theorem unitZetaTensorCandidate_isModif :
    IsModif (unitZetaSrcNat Z f) (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f))
      (unitZetaTensorCandidate Z T').hom (unitZetaTensorCandidate Z T).hom := by
  unfold unitZetaTensorCandidate
  refine IsModif.trans (unitZetaTensorPost_isModif Z f) (IsModif.trans ?_ (unitZetaTensorPre_isModif Z f))
  exact (unitZetaBraidLunit_isModif Z f).symm.whiskerLeft
    (compNat (assocNat (𝟙 Z) f (𝟙 (unitObj B))) (whiskerNatLeft (𝟙 Z) (braidNat f (𝟙 (unitObj B)))))

/-- **The `ζ`-defect at a tensor is a modification in its second variable**: `UnitZetaTensorDefectNatural Z f` for every 0-cell `Z`
and every 1-cell `f : T ⟶ T'`. The defect is the inverse of the true cell followed by the candidate; both are modifications from
`unitZetaSrcNat Z f` to `N_f`. -/
theorem unitZetaTensorDefect_natural : UnitZetaTensorDefectNatural Z f := by
  unfold UnitZetaTensorDefectNatural unitZetaTensorDefect
  have hζ : IsModif (compNat (braidNat (𝟙 Z ⊗ₘ f) (𝟙 (unitObj B))) (lunitNat (𝟙 Z ⊗ₘ f))) (runitNat (𝟙 Z ⊗ₘ f))
      (braidUnitZetaIso (Z ⊗ T')).hom (braidUnitZetaIso (Z ⊗ T)).hom := braidUnitZeta_naturality (𝟙 Z ⊗ₘ f)
  have hζb : IsModif (unitZetaSrcNat Z f) (compNat (runitNat (𝟙 Z ⊗ₘ f)) (braidNat (𝟙 Z) f))
      (whiskerRightIso (braidUnitZetaIso (Z ⊗ T')) (braid Z T')).hom (whiskerRightIso (braidUnitZetaIso (Z ⊗ T)) (braid Z T)).hom :=
    hζ.whiskerRight (braidNat (𝟙 Z) f)
  exact IsModif.trans hζb.symm (unitZetaTensorCandidate_isModif Z f)

end BraidedMonoidalBicategory

end Cattrace
