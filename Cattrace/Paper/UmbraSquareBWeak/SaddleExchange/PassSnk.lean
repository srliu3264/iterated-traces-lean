import Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.ModificationAxioms
import Cattrace.Bicategory.Monoidal.WhiskerNatLean
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges
import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.Weak.Symmetric

/-!
# (PASS-snk): the pass of a strand at a sink is natural in a box on the strand

Two theorems, proved, no `sorry` (typed and proved by SHEAF G4 hand SXB, 2026-12-02). (PASS-snk) is the proposition
`Cattrace.TwoDualizableData.SXPassSnk e f` of the statement module `Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Lemmas`, for
a sink `e : Y ⟶ I` into the unit object and a box `f : A ⟶ A` on the strand `A`. `sxPassSnk e f` proves it; `sx_pass_snk` is its form
in an arbitrary bicategory.

## The cells

`I = unitObj B`, `U_X = 𝟙 X`, `b_{X,Y} = braid X Y`, `b_{(f,g)} = braidNat f g`, `L_A = lunit A : I ⊗ A ⟶ A`, `R_A = runit A : A ⊗ I ⟶ A`.

* `ζ_A = braidUnitZetaIso A : b_{A,I} ⊙ L_A ≅ R_A` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`).
* The sink pass `Cattrace.ZigzagBraided.zbSnkGen A e : b_{A,Y} ⊙ ((e ⊗ U_A) ⊙ L_A) ≅ (U_A ⊗ e) ⊙ R_A`
  (`Cattrace.Bicategory.Monoidal.ZigzagBraided.Gen`): the strand `A` passes the sink `e` — `b_{(U_A, e)}` inverted, then `ζ_A`.
* The box through the lower tail `sxBoxTail e f : ((U_A ⊗ e) ⊙ R_A) ⊙ f ≅ (f ⊗ U_Y) ⊙ ((U_A ⊗ e) ⊙ R_A)`
  (`Cattrace.Paper.UmbraSquareBWeak.SaddleExchange.Parts`): `runitNat f` inverted, then `blockInterchange f e`.

## The theorems

* `sxPassSnk e f : SXPassSnk e f` — "the strand past the sink, then the box through the tail" is "the box through `L_A`, past `e`
  and through `b_{A,Y}`, then the strand past the sink": `zbSnkGen A e ▷ f ; sxBoxTail e f` equals the composite of `lunitNat f`
  inverted, `blockInterchange e f` inverted and `braidNat f (𝟙 Y)` inverted, each whiskered into its place, followed by
  `(f ⊗ U_Y) ◁ zbSnkGen A e`, with the associators between them.
* `sx_pass_snk` (any bicategory): for isomorphisms `n₂ : E′ ⊙ b_I ≅ b_Y ⊙ E` (the square of the sink) and `ζ : b_I ⊙ L ≅ R`, box squares
  `r_N : f_I ⊙ R ≅ R ⊙ f`, `l_N : I_f ⊙ L ≅ L ⊙ f`, `i₁ : E′ ⊙ f_I ≅ f_Y ⊙ E′`, `i₂ : Y_f ⊙ E ≅ E ⊙ I_f`, `k_Y : f_Y ⊙ b_Y ≅ b_Y ⊙ Y_f`,
  `k_I : f_I ⊙ b_I ≅ b_I ⊙ I_f`, and two hypotheses — `hζ`: `ζ` satisfies the modification axiom at the box,
  `f_I ◁ ζ ; r_N = (k_I pasted with l_N) ; ζ ▷ f`; `hb`: the box squares on the two sides of `n₂` agree,
  `f_Y ◁ n₂ ; (k_Y pasted with i₂) = (i₁⁻¹ pasted with k_I) ; n₂ ▷ I_f` — the sink pass `b_Y ⊙ (E ⊙ L) ≅ E′ ⊙ R` (`n₂⁻¹`, then `ζ`)
  whiskered by `f` and followed by `r_N⁻¹`, `i₁` equals `l_N⁻¹`, `i₂⁻¹`, `k_Y⁻¹` followed by the sink pass whiskered by `f_Y`.

**The class.** `sx_pass_snk` binds a bicategory, nothing else. `sxPassSnk` is typed over and binds `SymmetricMonoidalBicategoryWeak`
(the class of the statement module).

**Proof.** `sx_pass_snk`: `hζ` solved for `ζ ▷ f ; r_N⁻¹`, two uses of the interchange law (`whisker_exchange`, Mathlib), `hb` solved for
the inverse squares, and the tactic `bicategory` between these steps. `sxPassSnk`: `sx_pass_snk` at `n₂ = b_{(U_A, e)}`, `ζ = ζ_A`,
`r_N = runitNat f`, `l_N = lunitNat f`, `i₁ = blockInterchange f e`, `i₂ = blockInterchange e f`, `k_Y = braidNat f (𝟙 Y)`,
`k_I = braidNat f (𝟙 I)`. Its `hζ` is the landed `braidUnitZeta_naturality f` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`). Its `hb`
is the landed `braidNat_interchange` (`Cattrace.Bicategory.Monoidal.ModificationAxioms`) at the squares `idNat f`, `(idNat e).symm`, read
through the landed `blockInterchange_eq_postNat_idNat_weak` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsBoxesBridges`)
and `postNat_symm'` (`Cattrace.Bicategory.Monoidal.WhiskerNatLean`).

**Source.** No document states it; (PASS-snk) is a proposition of the statement module, and this module is its proof.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.EndMonoidal

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

/-- **A box past a sink pass, in any bicategory.** `ζ : b_I ⊙ L ≅ R` with its modification axiom `hζ` at the box (squares `r_N`, `l_N`,
`k_I`), a square `n₂ : E′ ⊙ b_I ≅ b_Y ⊙ E`, box squares `i₁ : E′ ⊙ f_I ≅ f_Y ⊙ E′`, `i₂ : Y_f ⊙ E ≅ E ⊙ I_f`, `k_Y : f_Y ⊙ b_Y ≅ b_Y ⊙ Y_f` with the
interchanger identity `hb` (the box squares on the two sides of `n₂` agree): the sink pass `b_Y ⊙ (E ⊙ L) ≅ E′ ⊙ R` followed by the box
through `R` and `E′` is the box through `L`, `E`, `b_Y` followed by the sink pass. -/
theorem sx_pass_snk {C : Type u} [Bicategory.{w, v} C] {P P' Q Q' T : C}
    {f : T ⟶ T} {fY : P' ⟶ P'} {fI : Q' ⟶ Q'} {If : Q ⟶ Q} {Yf : P ⟶ P}
    {E : P ⟶ Q} {E' : P' ⟶ Q'} {bY : P' ⟶ P} {bI : Q' ⟶ Q} {L : Q ⟶ T} {R : Q' ⟶ T}
    (n₂ : E' ≫ bI ≅ bY ≫ E) (ζ : bI ≫ L ≅ R) (rN : fI ≫ R ≅ R ≫ f) (lN : If ≫ L ≅ L ≫ f)
    (i₁ : E' ≫ fI ≅ fY ≫ E') (i₂ : Yf ≫ E ≅ E ≫ If) (kY : fY ≫ bY ≅ bY ≫ Yf) (kI : fI ≫ bI ≅ bI ≫ If)
    (hζ : fI ◁ ζ.hom ≫ rN.hom =
      ((α_ fI bI L).inv ≫ kI.hom ▷ L ≫ (α_ bI If L).hom ≫ bI ◁ lN.hom ≫ (α_ bI L f).inv) ≫ ζ.hom ▷ f)
    (hb : fY ◁ n₂.hom ≫ ((α_ fY bY E).inv ≫ kY.hom ▷ E ≫ (α_ bY Yf E).hom ≫ bY ◁ i₂.hom ≫ (α_ bY E If).inv) =
      ((α_ fY E' bI).inv ≫ i₁.inv ▷ bI ≫ (α_ E' fI bI).hom ≫ E' ◁ kI.hom ≫ (α_ E' bI If).inv) ≫ n₂.hom ▷ If) :
    whiskerRightIso ((α_ bY E L).symm ≪≫ whiskerRightIso n₂.symm L ≪≫ α_ E' bI L ≪≫ whiskerLeftIso E' ζ) f ≪≫
        (Iso.refl ((E' ≫ R) ≫ f) ≪⊗≫ whiskerLeftIso E' rN.symm ≪⊗≫ whiskerRightIso i₁ R ≪⊗≫
          Iso.refl (fY ≫ (E' ≫ R))) =
      Iso.refl ((bY ≫ (E ≫ L)) ≫ f) ≪⊗≫ whiskerLeftIso (bY ≫ E) lN.symm ≪⊗≫
        whiskerLeftIso bY (whiskerRightIso i₂.symm L) ≪⊗≫ whiskerRightIso kY.symm (E ≫ L) ≪⊗≫
        whiskerLeftIso fY ((α_ bY E L).symm ≪≫ whiskerRightIso n₂.symm L ≪≫ α_ E' bI L ≪≫ whiskerLeftIso E' ζ) ≪⊗≫
        Iso.refl (fY ≫ (E' ≫ R)) := by
  -- `hζ` solved for `ζ ▷ f ; r_N⁻¹`
  have hζ' : ζ.hom ▷ f ≫ rN.inv =
      (α_ bI L f).hom ≫ bI ◁ lN.inv ≫ (α_ bI If L).inv ≫ kI.inv ▷ L ≫ (α_ fI bI L).hom ≫ fI ◁ ζ.hom := by
    have h := congrArg (fun t => (α_ bI L f).hom ≫ bI ◁ lN.inv ≫ (α_ bI If L).inv ≫ kI.inv ▷ L ≫
      (α_ fI bI L).hom ≫ t ≫ rN.inv) hζ
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc] at h
    exact h.symm
  -- `hb` for the inverse squares
  have hb' : n₂.inv ▷ If ≫ (α_ E' bI If).hom ≫ E' ◁ kI.inv ≫ (α_ E' fI bI).inv ≫ i₁.hom ▷ bI ≫ (α_ fY E' bI).hom =
      (α_ bY E If).hom ≫ bY ◁ i₂.inv ≫ (α_ bY Yf E).inv ≫ kY.inv ▷ E ≫ (α_ fY bY E).hom ≫ fY ◁ n₂.inv := by
    have h := congrArg (fun t => n₂.inv ▷ If ≫ ((α_ E' bI If).hom ≫ E' ◁ kI.inv ≫ (α_ E' fI bI).inv ≫ i₁.hom ▷ bI ≫
      (α_ fY E' bI).hom) ≫ t ≫ ((α_ bY E If).hom ≫ bY ◁ i₂.inv ≫ (α_ bY Yf E).inv ≫ kY.inv ▷ E ≫
      (α_ fY bY E).hom) ≫ fY ◁ n₂.inv) hb
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      inv_hom_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv,
      Category.comp_id] at h
    exact h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp, Iso.refl_hom,
    BicategoricalCoherence.iso]
  calc _ = 𝟙 _ ⊗≫ (n₂.inv ▷ L) ▷ f ⊗≫ E' ◁ (ζ.hom ▷ f ≫ rN.inv) ⊗≫ i₁.hom ▷ R ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (n₂.inv ▷ L) ▷ f ⊗≫ (E' ≫ bI) ◁ lN.inv ⊗≫ (E' ◁ kI.inv) ▷ L ⊗≫
          ((E' ≫ fI) ◁ ζ.hom ≫ i₁.hom ▷ R) ⊗≫ 𝟙 _ := by
        rw [hζ']
        bicategory
    _ = 𝟙 _ ⊗≫ (n₂.inv ▷ L) ▷ f ⊗≫ (E' ≫ bI) ◁ lN.inv ⊗≫ (E' ◁ kI.inv) ▷ L ⊗≫
          (i₁.hom ▷ (bI ≫ L) ≫ (fY ≫ E') ◁ ζ.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (n₂.inv ▷ (L ≫ f) ≫ (E' ≫ bI) ◁ lN.inv) ⊗≫ (E' ◁ kI.inv) ▷ L ⊗≫ (i₁.hom ▷ bI) ▷ L ⊗≫
          (fY ≫ E') ◁ ζ.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((bY ≫ E) ◁ lN.inv ≫ n₂.inv ▷ (If ≫ L)) ⊗≫ (E' ◁ kI.inv) ▷ L ⊗≫ (i₁.hom ▷ bI) ▷ L ⊗≫
          (fY ≫ E') ◁ ζ.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (bY ≫ E) ◁ lN.inv ⊗≫
          (n₂.inv ▷ If ≫ (α_ E' bI If).hom ≫ E' ◁ kI.inv ≫ (α_ E' fI bI).inv ≫ i₁.hom ▷ bI ≫ (α_ fY E' bI).hom) ▷ L ⊗≫
          (fY ≫ E') ◁ ζ.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (bY ≫ E) ◁ lN.inv ⊗≫
          ((α_ bY E If).hom ≫ bY ◁ i₂.inv ≫ (α_ bY Yf E).inv ≫ kY.inv ▷ E ≫ (α_ fY bY E).hom ≫ fY ◁ n₂.inv) ▷ L ⊗≫
          (fY ≫ E') ◁ ζ.hom ⊗≫ 𝟙 _ := by
        rw [hb']
    _ = _ := by
        bicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}

/-- **(PASS-snk)** (the sink half): the strand `A` past the sink `e` (through `ζ_A`, `Cattrace.ZigzagBraided.zbSnkGen A e`) and then a box `f`
through the lower tail (`sxBoxTail e f`) is `f` through `L` (`lunitNat f`), past `e` (`blockInterchange e f`) and through `b_{A,Y}`
(`braidNat f (𝟙 Y)`), then the strand past `e`: `sx_pass_snk` at the landed `braidUnitZeta_naturality f` and the landed
`braidNat_interchange` at the squares `idNat f`, `(idNat e).symm`. -/
theorem sxPassSnk {Y : B} (e : Y ⟶ unitObj B) (f : A ⟶ A) : SXPassSnk e f := by
  have hb : IsModif (compNat (blockInterchange f e).symm (braidNat f (𝟙 (unitObj B))))
      (compNat (braidNat f (𝟙 Y)) (blockInterchange e f))
      (braidNat (𝟙 A) e).hom (braidNat (𝟙 A) e).hom := by
    have h := braidNat_interchange (idNat f) (idNat e).symm
    rw [blockInterchange_eq_postNat_idNat_weak f e, blockInterchange_eq_postNat_idNat_weak e f, postNat_symm']
    exact h
  exact sx_pass_snk (braidNat (𝟙 A) e) (braidUnitZetaIso A) (runitNat f) (lunitNat f) (blockInterchange f e)
    (blockInterchange e f) (braidNat f (𝟙 Y)) (braidNat f (𝟙 (unitObj B))) (braidUnitZeta_naturality f) hb

end TwoDualizableData

end Cattrace
