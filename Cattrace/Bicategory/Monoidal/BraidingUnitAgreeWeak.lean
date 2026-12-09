import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Assembly

/-!
# The two unit 2-cells of the braiding agree at the unit — the weak twin: `u_I ; υ_I = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I`

DAG node `lem_braiding_unit_2cells_agree_weak` (G3's; the weak twin, `dag/README.md`'s `_weak` rule, of
`lem_braiding_unit_2cells_agree` = `Cattrace.Bicategory.Monoidal.BraidingUnitAgree`): the same three statements,
word for word, over a braided monoidal bicategory in the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10
(`Cattrace.BraidedMonoidalBicategoryWeak`, `def_braided_monoidal_bicategory_weak`; the human's direction of
2026-11-11, `SETUP.md`), the level of the original's binder `[BraidedMonoidalBicategory B]` (BraidingUnitAgree.lean
l. 87; the quasistrict class extends the weak one, `Cattrace.Bicategory.Monoidal.Braided` l. 192, so each weak theorem
specializes to the quasistrict library by the instance path). At the unit `I` the braiding `b := b_{I,I}` carries the
two canonical invertible 2-cells `u_I : b ⊙ R_I ⇒ L_I` (`braidUnitU`, from the hexagon modification `S`,
`lem_braiding_unit` (1)) and `ζ_I : b ⊙ L_I ⇒ R_I` (`braidUnitZeta`, from the hexagon modification `R`,
`lem_braiding_unit_modifications` (D1)), and the unit 1-cells are related by `υ_I : L_I ⇒ R_I` (`unitorsAgree`,
`lem_unit_equivalences_agree`). The claim: `u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I` (`braidUnitZeta_agree_weak`), equivalently
`ζ_I = (b ◁ υ_I) ; u_I ; υ_I` (`braidUnitZeta_eq_conj_weak`), and in terms of `β_I : b ⇒ U_{I⊗I}` (`braidUnitBeta`,
`lem_braiding_unit` (2a)) `(β_I ▷ R_I) ; l°_{R_I} = (b ◁ υ_I⁻¹) ; ζ_I` (`braidUnitBeta_whiskerRight_runit_weak`), the form
`lem_unit_endomorphism_braiding_comparison_weak` (C3) consumes.

What the statements bind is weak-ready in S14's generalization set (`lean/.sandbox/G1/weakbinders/`, frozen
2026-11-13T19:02Z; `coord/changes/weak_generalization.md`): `braidUnitU`, `braidUnitBeta`, `braidUnitThetaIso`
(`Cattrace.Bicategory.Monoidal.BraidingUnit`, bound `[BraidedMonoidalBicategoryHexStructWeak B]` there), `braidUnitZeta`
(`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`, the same binder), `unitorsAgree`, `unitorsAgreeInv`
(`Cattrace.Bicategory.Monoidal.UnitorsAgree`, `[MonoidalBicategoryWeak B]`); `braid` (`Cattrace.Bicategory.Monoidal.Weak.Braided`,
`[BraidedMonoidalBicategoryStructWeak B]`), `unitObj`, `runit`, `runitEquiv` (`Cattrace.Bicategory.Monoidal.Struct`,
`[MonoidalBicategoryStruct B]`), Mathlib's `λ_`. The statements would already type-check over
`[BraidedMonoidalBicategoryHexStructWeak B]`; they are stated at the original's level, as the node does ("Let B be a
braided monoidal bicategory", `def_braided_monoidal_bicategory_weak`), which the proof route needs (the braided axioms
enter through the coherence theorem, step 4 below) and which every consumer binds.

## Why the quasistrict proof does not carry over

Under the quasistrict fields every ingredient of the three 2-cells is a cast (`IsCast`, GM1-GM3, CSS.2(a), QS.1-QS.3), so
the original proves each claim by `IsCast.ext` after `have := MonoidalBicategory.strict (B := B);
have := MonoidalBicategory.isGrayMonoid (B := B)` (BraidingUnitAgree.lean l. 139 and l. 167; G4's W0 compile check
of 2026-11-13, `lean/.sandbox/G4/weak_wave/PLAN.md` §7: with the binder swapped for the weak class the module fails
exactly there, `failed to synthesize MonoidalBicategory B`). In the weak class no field makes `u_I`, `ζ_I`, `υ_I` or
`β_I` a cast: `R_{I,I,I}`, `S_{I,I,I}`, `λ_{I,I}`, `μ_{I,I}`, `ρ_{I,I}`, the pseudonaturality 2-cells of `L`, `R`, `b` and the
compositors of `I ⊗ −`, `− ⊗ I` are genuine cells, and `SETUP.md` direction 3 bars the cast calculus. So the first claim is a
genuine equation between two composites of constraint cells at the unit — the (D3) content of
`lem_unit_endomorphism_symmetric_monoidal_weak`, the one irreducible weak obligation of its four pieces (PLAN.md §7).

## What is proved here

* `braidUnitZeta_agree_weak`: the claim, PROVED by the direct route (a) from Stay's axioms (the human's direction of 2026-11-17;
  BU's `lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md`): region A (`BraidingUnitAgreeWeak/Bridge`: the claim is the equation (W) of two
  words `R_{I⊗I} ⊙ b ⊙ R_I ⇒ R_{I⊗I} ⊙ R_I` through `Ω_I`), region B (BL, `Shuffle22*`: the (2,2)-shuffle axiom at `(I,I,I,I)` dressed to the
  hexagon faces, the identity `H_W` for `r̂ − tr_a ŝ`, its junction classes and the four unit letters), regions C1/C2 (NL,
  `BraidPseudonatAtUnit*`, `UnitResidual*`: the additive ledger in `Aut(𝟙 ((I⊗I)⊗I))` reading (W) as a sum of letter classes at the stock
  references, every letter evaluated, the mismatch class `m = 0`), and the assembly D (`BraidingUnitAgreeWeak/Assembly`:
  `braidUnitAgreeW_holds`, then `braidUnitZeta_agree_weak_of_W`). No coherence theorem is used.
* `braidUnitZeta_eq_conj_weak`: PROVED from `braidUnitZeta_agree_weak` by the original's proof, which is generic
  (`whiskerLeft_comp`, `unitorsAgree_comp_inv`, `whiskerLeft_id`).
* `braidUnitBeta_whiskerRight_runit_weak`: PROVED from `braidUnitZeta_agree_weak` and the section identity
  `(θ / R_I) ▷ R_I = θ` of `lem_whisker_cancel_equivalence_section` (a)
  (`CategoryTheory.Bicategory.Equivalence.whiskerRight_rightCancel`, over a bare bicategory), in place of the
  original's cast argument (`isCast_rightCancelIso`), which does not carry over.

Nothing is defined here: the three ingredients are the landed terms, and the statements are equations between them.
Conventions as in `Cattrace.Bicategory.Monoidal.BraidingUnitAgree` (`I := unitObj B`, composition diagrammatic).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- **The claim of DAG node `lem_braiding_unit_2cells_agree_weak`**: `u_I ; υ_I = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I` in `B(I ⊗ I, I)`, over the
fully weak braided class. PROVED by the direct route (a) from Stay's axioms (`BraidingUnitAgreeWeak/Assembly`,
`braidUnitAgreeW_holds`, then `braidUnitZeta_agree_weak_of_W`): (W) — the equation of the two words `R_{I⊗I} ⊙ b ⊙ R_I ⇒ R_{I⊗I} ⊙ R_I` obtained by moving `υ_I`
along `Ω_I : R_{I⊗I} ≅ a ⊙ L_{I⊗I}` (`braidUnitZeta_agree_weak_of_W`) — is read in the abelian group `Aut(𝟙 ((I⊗I)⊗I))` as a sum of
letter classes at the stock references (`braidUnitAgreeW_iff_M`, the parametric ledger of C1); at BL's canonical trivialisations of the braiding
letters every monoidal letter has class `0`, the two braiding-naturality letters vanish (C2 (c)), the stock's mismatch class vanishes
(C2 (d): the forced references of both sides are the direct reading, through the two triangles of `a ⊣ a•`, the mate of `β` and the
⊗-pseudofunctor axioms), and the hexagon content `r̂ − tr_a ŝ` is, by the (2,2)-shuffle axiom at `(I,I,I,I)` (region B, `H_W`), the sum of
the four unit letters of `R`, `S` at the unit 1-cells, which BL evaluates to `0`. The axiom (5) is indispensable (the node's counter-model);
the unit identities T1, T3 do not enter, T2 at `I` (`θ₂ = υ_I ⊗ U_I`) only through the identification of the braiding letters.
Consumer: `lem_unit_endomorphism_braiding_comparison_weak` step 2 ((β-L), G4's `UnitEndomorphismComparison` l. 195), hence (S) of
`lem_unit_endomorphism_symmetric_monoidal_weak`. -/
theorem braidUnitZeta_agree_weak :
    braidUnitU (unitObj B) ≫ unitorsAgree =
      braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) :=
  braidUnitZeta_agree_weak_of_W braidUnitAgreeW_holds

/-- The equivalent form of DAG node `lem_braiding_unit_2cells_agree_weak` (its step 6, first half; the weak twin of
`braidUnitZeta_eq_conj`): `ζ_I = (b_{I,I} ◁ υ_I) ; u_I ; υ_I`. Proof: compose `braidUnitZeta_agree_weak` on the left with
the invertible `b ◁ υ_I`: `(b ◁ υ_I) ; (u_I ; υ_I) = (b ◁ υ_I) ; (b ◁ υ_I⁻¹) ; ζ_I = (b ◁ (υ_I ; υ_I⁻¹)) ; ζ_I = ζ_I`
(`whiskerLeft_comp`, `unitorsAgree_comp_inv`, `whiskerLeft_id`) — the original's proof, which is generic. -/
theorem braidUnitZeta_eq_conj_weak :
    braidUnitZeta (unitObj B) =
      braid (unitObj B) (unitObj B) ◁ unitorsAgree ≫ braidUnitU (unitObj B) ≫ unitorsAgree := by
  rw [braidUnitZeta_agree_weak, ← Category.assoc, ← Bicategory.whiskerLeft_comp, unitorsAgree_comp_inv,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- The `β_I` form of DAG node `lem_braiding_unit_2cells_agree_weak` (its step 6, second half; the weak twin of
`braidUnitBeta_whiskerRight_runit`; the form `lem_unit_endomorphism_braiding_comparison_weak` (C3) needs):
`(β_I ▷ R_I) ; l°_{R_I} = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I` as 2-cells `b_{I,I} ⊙ R_I ⇒ R_I`, where
`β_I = braidUnitBeta : b_{I,I} ⇒ U_{I⊗I}` is the right cancellation `(u_I ; υ_I ; l°⁻¹_{R_I}) / R_I` along the adjoint
equivalence `R_I` (`lem_braiding_unit_weak` (2a); `braidUnitBetaIso = rightCancelIso η^R_I braidUnitThetaIso`,
`braidUnitThetaIso = braidUnitUIso I ≪≫ unitorsAgreeIso ≪≫ (λ_ (runit I)).symm`).

**Proof.** By the section identity `(θ / e) ▷ e = θ` of right cancellation along an adjoint equivalence `e`
(`lem_whisker_cancel_equivalence_section` (a), `CategoryTheory.Bicategory.Equivalence.whiskerRight_rightCancel`, proved over a
bare bicategory from the left triangle identity), for `e = R_I` as the component adjoint equivalence
`Pseudofunctor.AdjEquiv.app (runitEquiv B) I` (whose unit is `η^R_I = unitApp (runitEquiv B) I`, the one `braidUnitBetaIso`
cancels with) and `θ = u_I ; υ_I ; l°⁻¹_{R_I}`: `β_I ▷ R_I = u_I ; υ_I ; l°⁻¹_{R_I}`, so `(β_I ▷ R_I) ; l°_{R_I} = u_I ; υ_I`, and
`braidUnitZeta_agree_weak` finishes. (The original proved it as a cast, `isCast_rightCancelIso`, which does not carry
over; this route does.) -/
theorem braidUnitBeta_whiskerRight_runit_weak :
    braidUnitBeta ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom =
      braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) := by
  have h : braidUnitBeta (B := B) ▷ runit (unitObj B) = braidUnitThetaIso.hom :=
    Bicategory.Equivalence.whiskerRight_rightCancel (Pseudofunctor.AdjEquiv.app (runitEquiv B) (unitObj B))
      braidUnitThetaIso.hom
  rw [h]
  show (braidUnitU (unitObj B) ≫ unitorsAgree ≫ (λ_ (runit (unitObj B))).inv) ≫
      (λ_ (runit (unitObj B))).hom = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, braidUnitZeta_agree_weak]

end Cattrace.BraidedMonoidalBicategory
