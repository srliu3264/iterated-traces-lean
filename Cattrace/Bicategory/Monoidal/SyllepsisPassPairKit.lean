import Cattrace.Bicategory.PassPairKit
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak
import Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The pass-pair kit at the braiding: the syllepsis through a level pair, and the two unit cells `β_I`

DAG node `lem_syllepsis_pass_pair_kit` (G1, 2026-11-14; the class-level half of the kit extracted from the proof of
`lem_necklace_swap_involutive_lower_weak`, `Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`, over a symmetric monoidal
bicategory in the FULLY WEAK sense, `Cattrace.SymmetricMonoidalBicategoryWeak`; the bare-bicategory half is
`Cattrace.Bicategory.PassPairKit`, `lem_pass_pair_kit`). Four lemmas, none mentioning a side of the shadow:

* `pairPass_braidNat_inv`: at a 1-cell `(f, g)` of `B × B` the level pair of the two inverse pseudonaturality cells `b_{(g,f)}⁻¹`,
  `b_{(f,g)}⁻¹` of the braiding is the conjugate `(ν_{X,Y} ▷ (f ⊗ g)) ; l° ; r°⁻¹ ; ((f ⊗ g) ◁ ν⁻¹_{X',Y'})` of `f ⊗ g` by the
  syllepsis — the modification axiom of `ν` (`SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality`,
  `def_sylleptic_monoidal_bicategory_weak` (1); Stay, `ccb.tex` lines 1942-1954) read for the naturality cell
  `syllepsisSrcNat f g = compNat (braidNat f g) (braidNat g f)` of the composite transformation `b ⊙ b^{sw}`. It is the C-level,
  box-level and E-level region of the involutivity of the necklace swap on either side.
* `braidUnitBetaPair_eq_syllepsis`: `(b_{I,I} ◁ β_I) ; r° ; β_I = ν_{I,I}` as 2-cells `b_{I,I} ⊙ b_{I,I} ⇒ U_{I⊗I}`, with
  `β_I : b_{I,I} ⇒ U_{I⊗I}` the unit cell of `lem_braiding_unit` (2a) (`braidUnitBetaIso`): the two unit cells of the braiding compose
  to the syllepsis at the unit. Whiskered by `L_I` it is `syllepsis_unit_unit_weak` (`lem_syllepsis_unit_unit_weak`, a named `sorry`)
  read through `braidUnitBeta_whiskerRight_runit_weak` and `braidUnitZeta_agree_weak` (`lem_braiding_unit_2cells_agree_weak`, a named
  `sorry`) and `υ_I` (`lem_unit_equivalences_agree`); then `− ▷ L_I` is cancelled along the adjoint equivalence `L_I`
  (`lem_whisker_cancel_equivalence_section`, `Equivalence.whiskerRightHomEquiv`).
* `braidUnitBeta_insPair`, `braidUnitBeta_remPair`: the two ends of two swaps for any prefix `l : A → I ⊗ I` and suffix `r : I ⊗ I → A`
  — the insertions `r°⁻¹ ; (l ◁ β_I⁻¹)` twice compose to `r°⁻¹ ; (l ◁ ν⁻¹_{I,I})`, the removals `(β_I ▷ r) ; l°` twice to
  `(ν_{I,I} ▷ r) ; l°`; at `l, r = L•_I, L_I` these are the unit cells of (s1), (s4) of the lower swap (`braidUnitLunitInvIso`,
  `braidUnitLunitIso`), at `R•_I, R_I` those of the upper swap (`braidUnitRunitInvIso`, `braidUnitRunitIso`).

Composition diagrammatic (`f ≫ g` is `f ⊙ g`, `α ≫ β` is "`α` then `β`"); `α_`, `λ_`, `ρ_` the coherence isomorphisms of `B` for `⊙`.
Users: `Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`, `…NecklaceSwapInvolutiveUpperWeak`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory PassPair

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Steps 4, 5 and 7 at once: at a 1-cell `(f, g)` of `B × B` the pasting of the two inverse pseudonaturality cells
`b_{(g,f)}⁻¹`, `b_{(f,g)}⁻¹` is the inverse of the naturality cell `syllepsisSrcNat f g = compNat (braidNat f g) (braidNat g f)`
of `b ⊙ b^{sw}`, which the modification axiom of `ν` (`SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality`) writes as
`(ν_{X,Y} ▷ (f ⊗ g)) ; l° ; r°⁻¹ ; ((f ⊗ g) ◁ ν⁻¹_{X',Y'})`. -/
theorem pairPass_braidNat_inv {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    pairPass (braidNat g f).inv (braidNat f g).inv =
      nuConj (syllepsis X Y) (syllepsis X' Y') (f ⊗ₘ g) := by
  have h : (syllepsisSrcNat f g).inv = nuConj (syllepsis X Y) (syllepsis X' Y') (f ⊗ₘ g) := by
    rw [← cancel_epi (syllepsisSrcNat f g).hom, Iso.hom_inv_id]
    dsimp only [nuConj]
    rw [← Category.assoc, ← SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f g]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv]
  rw [← h]
  simp only [syllepsisSrcNat, compNat, pairPass, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]

/-- Step 3, the two `β_I`'s compose to `ν_{I,I}`: `(b ◁ β_I) ; r° ; β_I = ν_{I,I}` as 2-cells `b_{I,I} ⊙ b_{I,I} ⇒ U_{I⊗I}`.
Whiskered by `L_I` this is `syllepsis_unit_unit_weak` read through `braidUnitBeta_whiskerRight_runit_weak` and
`braidUnitZeta_agree_weak` (`(β_I ▷ L_I) ; l° = ζ_I ; υ_I⁻¹` and `u_I = (b ◁ υ_I⁻¹) ; ζ_I ; υ_I⁻¹`); then cancel along the
adjoint equivalence `L_I` (`lem_whisker_cancel_equivalence_section`). -/
theorem braidUnitBetaPair_eq_syllepsis :
    braid (unitObj B) (unitObj B) ◁ braidUnitBetaIso.hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).hom ≫
        braidUnitBetaIso.hom = (syllepsis (unitObj B) (unitObj B)).hom := by
  -- `(β_I ▷ L_I) ; l° ; υ_I = ζ_I`: the naturality of `l°`, the interchange, and `braidUnitBeta_whiskerRight_runit_weak`
  have hβL : braidUnitBetaIso.hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom ≫ unitorsAgree =
      braidUnitZeta (unitObj B) := by
    rw [← leftUnitor_naturality, ← Category.assoc, ← whisker_exchange, Category.assoc,
      braidUnitBeta_whiskerRight_runit_weak, ← Category.assoc, ← whiskerLeft_comp, unitorsAgree_comp_inv,
      whiskerLeft_id, Category.id_comp]
  have hβL' : braidUnitBetaIso.hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom =
      braidUnitZeta (unitObj B) ≫ unitorsAgreeInv := by
    rw [← hβL, Category.assoc, Category.assoc, unitorsAgree_comp_inv, Category.comp_id]
  -- `u_I = (b ◁ υ_I⁻¹) ; ζ_I ; υ_I⁻¹`: `braidUnitZeta_agree_weak`
  have hu : braidUnitU (unitObj B) =
      braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) ≫ unitorsAgreeInv := by
    rw [← Category.assoc, ← braidUnitZeta_agree_weak, Category.assoc, unitorsAgree_comp_inv, Category.comp_id]
  -- the claim whiskered by `L_I`, through `syllepsis_unit_unit_weak`
  have hL : (braid (unitObj B) (unitObj B) ◁ braidUnitBetaIso.hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).hom ≫
        braidUnitBetaIso.hom) ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom =
      (syllepsis (unitObj B) (unitObj B)).hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom := by
    rw [← syllepsis_unit_unit_weak]
    calc (braid (unitObj B) (unitObj B) ◁ braidUnitBetaIso.hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).hom ≫
            braidUnitBetaIso.hom) ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom
        = (α_ _ _ _).hom ≫
            braid (unitObj B) (unitObj B) ◁ (braidUnitBetaIso.hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom) ≫
            (braidUnitBetaIso.hom ▷ lunit (unitObj B) ≫ (λ_ (lunit (unitObj B))).hom) := by
          bicategory
      _ = (α_ _ _ _).hom ≫ braid (unitObj B) (unitObj B) ◁ braidUnitZeta (unitObj B) ≫ braidUnitU (unitObj B) := by
          rw [hβL', hu, whiskerLeft_comp]; simp only [Category.assoc]
  -- cancel along the adjoint equivalence `L_I` (`− ▷ L_I` is injective, `whiskerRightHomEquiv`)
  exact (CategoryTheory.Bicategory.Equivalence.whiskerRightHomEquiv
    (Pseudofunctor.AdjEquiv.app (lunitEquiv B) (unitObj B)) _ _).injective
    ((cancel_mono (λ_ (lunit (unitObj B))).hom).1 hL)

/-- The left end of two swaps, for any prefix `l : A ⟶ I ⊗ I`: two insertions of `b_{I,I}` by `β_I⁻¹`, `r°⁻¹ ; (l ◁ β_I⁻¹)` twice
(the shape of `braidUnitLunitInvIso⁻¹` at `l = L•_I` and of `braidUnitRunitInvIso⁻¹` at `l = R•_I`), compose to
`r°⁻¹ ; (l ◁ ν⁻¹_{I,I})`: the two `β_I⁻¹` form `((β_I ▷ b) ; l° ; β_I)⁻¹`, which is `ν⁻¹_{I,I}` by `braidUnitBetaPair_eq_syllepsis`
and Eckmann–Hilton (`whiskerRight_comp_eq_whiskerLeft_comp`). -/
theorem braidUnitBeta_insPair {A : B} (l : A ⟶ unitObj B ⊗ unitObj B) :
    ((ρ_ l).inv ≫ l ◁ braidUnitBetaIso.inv) ≫
        ((ρ_ l).inv ≫ l ◁ braidUnitBetaIso.inv) ▷ braid (unitObj B) (unitObj B) ≫
        (α_ l (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).hom =
      (ρ_ l).inv ≫ l ◁ (syllepsis (unitObj B) (unitObj B)).inv := by
  have hμ : braidUnitBetaIso.inv ≫ (λ_ (braid (unitObj B) (unitObj B))).inv ≫
      braidUnitBetaIso.inv ▷ braid (unitObj B) (unitObj B) = (syllepsis (unitObj B) (unitObj B)).inv := by
    have h : whiskerRightIso braidUnitBetaIso (braid (unitObj B) (unitObj B)) ≪≫
        λ_ (braid (unitObj B) (unitObj B)) ≪≫ braidUnitBetaIso = syllepsis (unitObj B) (unitObj B) := by
      ext
      simp only [Iso.trans_hom, whiskerRightIso_hom]
      exact (whiskerRight_comp_eq_whiskerLeft_comp braidUnitBetaIso.hom).trans braidUnitBetaPair_eq_syllepsis
    have h' := congrArg Iso.inv h
    simpa only [Iso.trans_inv, whiskerRightIso_inv, Category.assoc] using h'
  calc ((ρ_ l).inv ≫ l ◁ braidUnitBetaIso.inv) ≫
          ((ρ_ l).inv ≫ l ◁ braidUnitBetaIso.inv) ▷ braid (unitObj B) (unitObj B) ≫
          (α_ l (braid (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).hom
      = (ρ_ l).inv ≫ l ◁ (braidUnitBetaIso.inv ≫ (λ_ (braid (unitObj B) (unitObj B))).inv ≫
          braidUnitBetaIso.inv ▷ braid (unitObj B) (unitObj B)) := by
        bicategory
    _ = (ρ_ l).inv ≫ l ◁ (syllepsis (unitObj B) (unitObj B)).inv := by rw [hμ]

/-- The right end of two swaps, for any suffix `r : I ⊗ I ⟶ A`: two removals of `b_{I,I}` by `β_I`, `(β_I ▷ r) ; l°` twice (the shape
of `braidUnitLunitIso` at `r = L_I` and of `braidUnitRunitIso` at `r = R_I`), pasted as `pairEnd`, compose to `(ν_{I,I} ▷ r) ; l°`
(`nuConjEnd`), by `braidUnitBetaPair_eq_syllepsis`. -/
theorem braidUnitBeta_remPair {A : B} (r : unitObj B ⊗ unitObj B ⟶ A) :
    pairEnd (braidUnitBetaIso.hom ▷ r ≫ (λ_ r).hom) (braidUnitBetaIso.hom ▷ r ≫ (λ_ r).hom) =
      nuConjEnd (syllepsis (unitObj B) (unitObj B)) r := by
  calc pairEnd (braidUnitBetaIso.hom ▷ r ≫ (λ_ r).hom) (braidUnitBetaIso.hom ▷ r ≫ (λ_ r).hom)
      = (braid (unitObj B) (unitObj B) ◁ braidUnitBetaIso.hom ≫ (ρ_ (braid (unitObj B) (unitObj B))).hom ≫
          braidUnitBetaIso.hom) ▷ r ≫ (λ_ r).hom := by
        dsimp only [pairEnd]; bicategory
    _ = nuConjEnd (syllepsis (unitObj B) (unitObj B)) r := by
        rw [braidUnitBetaPair_eq_syllepsis]; rfl

end Cattrace.BraidedMonoidalBicategory
