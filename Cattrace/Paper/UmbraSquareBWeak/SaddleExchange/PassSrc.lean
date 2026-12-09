import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.Monoidal.BraidingUnitNaturality
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (PASS-src): the pass of a strand at a source is natural in a box on the strand

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (PASS-src) is the proposition
`Cattrace.TwoDualizableData.SXPassSrc f c` of the statement module `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, for
a source `c : I ⟶ Y` out of the unit object and a box `f : A ⟶ A` on the strand `A`. `sxPassSrc f c` proves it; `sx_pass_src` is its form
in an arbitrary bicategory. The module is the source-side twin of
`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.PassSnk`.

## The cells

`I = unitObj B`, `U_X = 𝟙 X`, `b_{X,Y} = braid X Y`, `b_{(f,g)} = braidNat f g`, `L•_A = lunitInv A : A ⟶ I ⊗ A`,
`R•_A = runitInv A : A ⟶ A ⊗ I`.

* `m_A = runitInv_iso_lunitInv_braidUnit A : R•_A ≅ L•_A ⊙ b_{I,A}` (`Cattrace.Bicategory.Monoidal.BraidingUnit`).
* The source pass `Cattrace.ZigzagBraided.zbSrcGen A c : R•_A ⊙ (U_A ⊗ c) ≅ L•_A ⊙ ((c ⊗ U_A) ⊙ b_{Y,A})`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`): the strand `A` passes the source `c` — `m_A`, then `b_{(c, U_A)}`
  inverted.
* The box through the upper head `sxBoxHeadUp f c : f ⊙ (R•_A ⊙ (U_A ⊗ c)) ≅ (R•_A ⊙ (U_A ⊗ c)) ⊙ (f ⊗ U_Y)`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`): `runitInvNaturality f`, then `blockInterchange f c` inverted.

## The theorems

* `sxPassSrc f c : SXPassSrc f c` — "the box through the head, then the strand past the source" is "the strand past the source,
  then the box through `L•_A`, past `c` and through `b_{Y,A}`": `sxBoxHeadUp f c ; zbSrcGen A c ▷ (f ⊗ U_Y)` equals
  `f ◁ zbSrcGen A c` followed by `lunitInvNaturality f`, `blockInterchange c f` and `braidNat (𝟙 Y) f`, each whiskered into its
  place, with the associators between them.
* `sx_pass_src` (any bicategory): for isomorphisms `m : R• ≅ L• ⊙ b_I` and `n₁ : E ⊙ b_Y ≅ b_I ⊙ E′` (the square of the source), box
  squares `r_I : f ⊙ R• ≅ R• ⊙ f_I`, `l_I : f ⊙ L• ≅ L• ⊙ I_f`, `j₁ : E′ ⊙ f_Y ≅ f_I ⊙ E′`, `j₂ : I_f ⊙ E ≅ E ⊙ Y_f`,
  `k_Y : Y_f ⊙ b_Y ≅ b_Y ⊙ f_Y`, `k_I : I_f ⊙ b_I ≅ b_I ⊙ f_I`, and two hypotheses — `hm`: `m` satisfies the modification axiom at
  the box, `f ◁ m ; (l_I pasted with k_I) = r_I ; m ▷ f_I`; `hb`: the box squares on the two sides of `n₁` agree,
  `I_f ◁ n₁ ; (k_I pasted with j₁⁻¹) = (j₂ pasted with k_Y) ; n₁ ▷ f_Y` — the box through `R•` and `E′` (`r_I`, `j₁⁻¹`) followed by
  the source pass `R• ⊙ E′ ≅ L• ⊙ (E ⊙ b_Y)` (`m`, then `n₁⁻¹`) whiskered by `f_Y` equals the source pass whiskered by `f` followed
  by `l_I`, `j₂`, `k_Y`.

**The class.** `sx_pass_src` binds a bicategory, nothing else. `sxPassSrc` is typed over and binds `SymmetricMonoidalBicategoryWeak`
(the class of the statement module).

**Proof.** `sx_pass_src`: `hb` solved for the inverse square of `n₁`, `hm`, two uses of the interchange law (`whisker_exchange`,
Mathlib), and the tactic `bicategory` between these steps. `sxPassSrc`: `sx_pass_src` at `m = m_A`, `n₁ = b_{(c, U_A)}`,
`r_I = runitInvNaturality f`, `l_I = lunitInvNaturality f`, `j₁ = blockInterchange f c`, `j₂ = blockInterchange c f`,
`k_Y = braidNat (𝟙 Y) f`, `k_I = braidNat (𝟙 I) f`. Its `hm` is the landed `runitInv_iso_lunitInv_braidUnit_natural f`
(`Cattrace.Bicategory.Monoidal.BraidingUnitNaturality`). Its `hb` is the landed `braidNat_interchange`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`) at the squares `(idNat c).symm`, `idNat f`, read through the landed
`blockInterchange_eq_postNat_idNat_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges`) and
`postNat_symm'` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).

**Source.** No document states it; (PASS-src) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **A box past a source pass, in any bicategory.** `m : R• ≅ L• ⊙ b_I` with its modification axiom `hm` at the box (squares `r_I`, `l_I`,
`k_I`), a square `n₁ : E ⊙ b_Y ≅ b_I ⊙ E′`, box squares `j₁ : E′ ⊙ f_Y ≅ f_I ⊙ E′`, `j₂ : I_f ⊙ E ≅ E ⊙ Y_f`, `k_Y : Y_f ⊙ b_Y ≅ b_Y ⊙ f_Y` with the
interchanger identity `hb` (the box squares on the two sides of `n₁` agree): the box through `R•` and `E′` followed by the source
pass `R• ⊙ E′ ≅ L• ⊙ (E ⊙ b_Y)` is the source pass followed by the box through `L•`, `E`, `b_Y`. -/
theorem sx_pass_src {C : Type u} [Bicategory.{w, v} C] {T P P' Q Q' : C}
    {f : T ⟶ T} {fY : P' ⟶ P'} {fI : Q' ⟶ Q'} {If : Q ⟶ Q} {Yf : P ⟶ P}
    {E : Q ⟶ P} {E' : Q' ⟶ P'} {bY : P ⟶ P'} {bI : Q ⟶ Q'} {Linv : T ⟶ Q} {Rinv : T ⟶ Q'}
    (m : Rinv ≅ Linv ≫ bI) (n₁ : E ≫ bY ≅ bI ≫ E') (rI : f ≫ Rinv ≅ Rinv ≫ fI) (lI : f ≫ Linv ≅ Linv ≫ If)
    (j₁ : E' ≫ fY ≅ fI ≫ E') (j₂ : If ≫ E ≅ E ≫ Yf) (kY : Yf ≫ bY ≅ bY ≫ fY) (kI : If ≫ bI ≅ bI ≫ fI)
    (hm : f ◁ m.hom ≫ ((α_ f Linv bI).inv ≫ lI.hom ▷ bI ≫ (α_ Linv If bI).hom ≫ Linv ◁ kI.hom ≫ (α_ Linv bI fI).inv) =
      rI.hom ≫ m.hom ▷ fI)
    (hb : If ◁ n₁.hom ≫ ((α_ If bI E').inv ≫ kI.hom ▷ E' ≫ (α_ bI fI E').hom ≫ bI ◁ j₁.inv ≫ (α_ bI E' fY).inv) =
      ((α_ If E bY).inv ≫ j₂.hom ▷ bY ≫ (α_ E Yf bY).hom ≫ E ◁ kY.hom ≫ (α_ E bY fY).inv) ≫ n₁.hom ▷ fY) :
    (Iso.refl (f ≫ (Rinv ≫ E')) ≪⊗≫ whiskerRightIso rI E' ≪⊗≫ whiskerLeftIso Rinv j₁.symm ≪⊗≫
          Iso.refl ((Rinv ≫ E') ≫ fY)) ≪≫
        whiskerRightIso (whiskerRightIso m E' ≪≫ α_ Linv bI E' ≪≫ whiskerLeftIso Linv n₁.symm) fY =
      whiskerLeftIso f (whiskerRightIso m E' ≪≫ α_ Linv bI E' ≪≫ whiskerLeftIso Linv n₁.symm) ≪⊗≫
        whiskerRightIso lI (E ≫ bY) ≪⊗≫ whiskerLeftIso Linv (whiskerRightIso j₂ bY) ≪⊗≫
        whiskerLeftIso (Linv ≫ E) kY ≪⊗≫ Iso.refl ((Linv ≫ (E ≫ bY)) ≫ fY) := by
  -- `hb` solved for the inverse square of `n₁`
  have hb' : (α_ If bI E').inv ≫ kI.hom ▷ E' ≫ (α_ bI fI E').hom ≫ bI ◁ j₁.inv ≫ (α_ bI E' fY).inv ≫ n₁.inv ▷ fY =
      If ◁ n₁.inv ≫ (α_ If E bY).inv ≫ j₂.hom ▷ bY ≫ (α_ E Yf bY).hom ≫ E ◁ kY.hom ≫ (α_ E bY fY).inv := by
    have h := congrArg (fun t => If ◁ n₁.inv ≫ t ≫ n₁.inv ▷ fY) hb
    simp only [Category.assoc, whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight, Category.comp_id] at h
    exact h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ rI.hom ▷ E' ⊗≫ (Rinv ◁ j₁.inv ≫ m.hom ▷ (E' ≫ fY)) ⊗≫ (Linv ◁ n₁.inv) ▷ fY ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ rI.hom ▷ E' ⊗≫ (m.hom ▷ (fI ≫ E') ≫ (Linv ≫ bI) ◁ j₁.inv) ⊗≫ (Linv ◁ n₁.inv) ▷ fY ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (rI.hom ≫ m.hom ▷ fI) ▷ E' ⊗≫ (Linv ≫ bI) ◁ j₁.inv ⊗≫ (Linv ◁ n₁.inv) ▷ fY ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (f ◁ m.hom ≫ ((α_ f Linv bI).inv ≫ lI.hom ▷ bI ≫ (α_ Linv If bI).hom ≫ Linv ◁ kI.hom ≫
            (α_ Linv bI fI).inv)) ▷ E' ⊗≫
          (Linv ≫ bI) ◁ j₁.inv ⊗≫ (Linv ◁ n₁.inv) ▷ fY ⊗≫ 𝟙 _ := by
        rw [hm]
    _ = 𝟙 _ ⊗≫ (f ◁ m.hom) ▷ E' ⊗≫ lI.hom ▷ (bI ≫ E') ⊗≫
          Linv ◁ ((α_ If bI E').inv ≫ kI.hom ▷ E' ≫ (α_ bI fI E').hom ≫ bI ◁ j₁.inv ≫ (α_ bI E' fY).inv ≫
            n₁.inv ▷ fY) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (f ◁ m.hom) ▷ E' ⊗≫ lI.hom ▷ (bI ≫ E') ⊗≫
          Linv ◁ (If ◁ n₁.inv ≫ (α_ If E bY).inv ≫ j₂.hom ▷ bY ≫ (α_ E Yf bY).hom ≫ E ◁ kY.hom ≫
            (α_ E bY fY).inv) ⊗≫ 𝟙 _ := by
        rw [hb']
    _ = 𝟙 _ ⊗≫ (f ◁ m.hom) ▷ E' ⊗≫ (lI.hom ▷ (bI ≫ E') ≫ (Linv ≫ If) ◁ n₁.inv) ⊗≫ Linv ◁ (j₂.hom ▷ bY) ⊗≫
          (Linv ≫ E) ◁ kY.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (f ◁ m.hom) ▷ E' ⊗≫ ((f ≫ Linv) ◁ n₁.inv ≫ lI.hom ▷ (E ≫ bY)) ⊗≫ Linv ◁ (j₂.hom ▷ bY) ⊗≫
          (Linv ≫ E) ◁ kY.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **(PASS-src)** (the source half): a box `f` through the upper head (`sxBoxHeadUp f c`) and then the strand `A` past the source
`c` (through `u_A`, `Cattrace.ZigzagBraided.zbSrcGen A c`) is the strand past `c`, then `f` through `L•` (`lunitInvNaturality f`), past `c`
(`blockInterchange c f`) and through `b_{Y,A}` (`braidNat (𝟙 Y) f`): `sx_pass_src` at the landed
`runitInv_iso_lunitInv_braidUnit_natural f` and the landed `braidNat_interchange` at the squares
`(idNat c).symm`, `idNat f`. -/
theorem sxPassSrc {Y : B} (f : A ⟶ A) (c : unitObj B ⟶ Y) : SXPassSrc f c := by
  have hb : IsModif (compNat (blockInterchange c f) (braidNat (𝟙 Y) f))
      (compNat (braidNat (𝟙 (unitObj B)) f) (blockInterchange f c).symm)
      (braidNat c (𝟙 A)).hom (braidNat c (𝟙 A)).hom := by
    have h := braidNat_interchange (idNat c).symm (idNat f)
    rw [blockInterchange_eq_postNat_idNat_weak c f, blockInterchange_eq_postNat_idNat_weak f c, postNat_symm']
    exact h
  exact sx_pass_src (runitInv_iso_lunitInv_braidUnit A) (braidNat c (𝟙 A)) (runitInvNaturality f) (lunitInvNaturality f)
    (blockInterchange f c) (blockInterchange c f) (braidNat (𝟙 Y) f) (braidNat (𝟙 (unitObj B)) f)
    (runitInv_iso_lunitInv_braidUnit_natural f) hb

end TwoDualizableData

end Cattrace
