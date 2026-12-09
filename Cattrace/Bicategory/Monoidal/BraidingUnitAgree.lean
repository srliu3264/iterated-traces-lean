import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.Monoidal.StrictBraidedFunctor
import Cattrace.Bicategory.Monoidal.FreeBraided
import Cattrace.Bicategory.EquivalenceCancelSection
import Cattrace.Bicategory.Monoidal.QuasistrictCasts
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools

/-!
# The two unit 2-cells of the braiding agree at the unit: `u_I ; υ_I = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I`

DAG node `lem_braiding_unit_2cells_agree`. Let `B` be a braided monoidal bicategory
(`Cattrace.BraidedMonoidalBicategory`; quasistrict by the fields of its classes, `coord/changes/quasistrict.md`:
the proof is a cast computation). At the unit `I` the braiding `b := b_{I,I} : I ⊗ I → I ⊗ I` carries two
canonical invertible 2-cells, one from each hexagon modification:

* `u_I : b ⊙ R_I ⇒ L_I`, the component at `X = I` of the modification `u : (b ∘ (I, 1_B)) ⊙ R ⇛ L` built
  from `S` (`Cattrace.Bicategory.Monoidal.BraidingUnit`, `braidUnitU`, DAG node `lem_braiding_unit` (1));
* `ζ_I : b ⊙ L_I ⇒ R_I`, the component at `X = I` of the modification `ζ : (b ∘ (1_B, I)) ⊙ L ⇛ R` built
  from `R` (`Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`, `braidUnitZeta`, DAG node
  `lem_braiding_unit_modifications` (D1));

and the two unit 1-cells are related by `υ_I : L_I ⇒ R_I` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`,
`unitorsAgree`, DAG node `lem_unit_equivalences_agree`). The claim is that the two invertible 2-cells
`b ⊙ R_I ⇒ R_I` they give agree:
`u_I ; υ_I = (b ◁ υ_I⁻¹) ; ζ_I` (`braidUnitZeta_agree`), equivalently `ζ_I = (b ◁ υ_I) ; u_I ; υ_I`
(`braidUnitZeta_eq_conj`, proved from the first). In terms of `β_I : b ⇒ U_{I⊗I}` (`braidUnitBeta`, DAG node
`lem_braiding_unit` (2a), the right cancellation of `u_I ; υ_I ; l°⁻¹` along `R_I`), the claim reads
`(β_I ▷ R_I) ; l°_{R_I} = (b ◁ υ_I⁻¹) ; ζ_I` (`braidUnitBeta_whiskerRight_runit`): one and the same `β_I`
trivializes `b_{I,I}` against both unit 2-cells, which is the form `lem_unit_endomorphism_braiding_comparison`
(C3) needs.

Typing (checked against the landed terms): `u_I : b ⊙ R_I ⇒ L_I` then `υ_I : L_I ⇒ R_I`; `b ◁ υ_I⁻¹ : b ⊙ R_I ⇒
b ⊙ L_I` then `ζ_I : b ⊙ L_I ⇒ R_I`; both sides are 2-cells `b ⊙ R_I ⇒ R_I` of `B(I ⊗ I, I)`, and both are
invertible. The first form needs no unitor; the `β_I` form needs `l°_{R_I} : U_{I⊗I} ⊙ R_I ⇒ R_I`.

## Why the statement is not empty, and why it is true

In a braided monoidal category the analogues `c_{1,1} ; ρ_1 = λ_1`, `c_{1,1} ; λ_1 = ρ_1`, `λ_1 = ρ_1` are
equalities of morphisms and the claim is empty (Mathlib `braiding_tensorUnit_left`,
`braiding_tensorUnit_right`). Here the two sides are canonical invertible 2-cells `b ⊙ R_I ⇒ R_I` which a
priori differ by an automorphism of `U_{I⊗I}` (the 2-cells `U_X ⇒ U_X` of a bicategory need not be
trivial), so it is a genuine condition on the braided structure. In the fully weak model it holds by Gurski's
coherence theorem (Gurski, *Loop spaces, and coherence for monoidal and braided monoidal bicategories*,
Proposition 20 and Corollaries 24, 26); the record of that route (the free braided monoidal bicategory `F_br(*)`
and the strict braided monoidal functor `E : F_br(*) → B`) is kept in the DAG node's note, and no coherence
theorem is formalized.

**Proof under the quasistrict fields (2026-10-30, the ruling (B) of `coord/HUMAN.md` question 1).** Every
ingredient of the three 2-cells is a CAST (`IsCast`, `Cattrace.Bicategory.Monoidal.Quasistrict`): `b_{I,I}` is a
cast 1-cell with cast adjoint-equivalence data (CSS.2(a)), the hexagon modifications `R`, `S` at `(I, I, I)` are casts
(QS.1), the pseudonaturality 2-cells of `b` at a pair with an identity are casts (QS.2), the unit and associativity
equivalences `L`, `R`, `a` are the identity adjoint equivalences transported along the strict equations, so their
naturality cells, units, counits and the 2-unitors `λ, μ, ρ` are casts (GM2), the compositors of `I ⊗ −`, `− ⊗ I` are
the tensorator at identities (GM3), and the left/right cancellations along the unit equivalences preserve casts
(`xqs_isCast_leftCancelIso`, `isCast_rightCancelIso`). Hence `u_I`, `ζ_I`, `υ_I`, `υ_I⁻¹` and `β_I` are casts
(`isCast_braidUnitUIso`, `isCast_braidUnitZetaIso` of `SlotUnitForms.XiUnitCastTools`; `isCast_unitorsAgree`,
`isCast_unitorsAgreeInv`, `isCast_unitorsAgreeIso`, `isCast_rightCancelIso` of `QuasistrictCasts`), both sides of each
claim are casts between the same two 1-cells, and two such casts are equal (`IsCast.ext`). Strictness enters only
through the local instances `MonoidalBicategory.strict`, `MonoidalBicategory.isGrayMonoid` inside the proofs.

## Main declarations (namespace `Cattrace.BraidedMonoidalBicategory`; `I := unitObj B`)

* `braidUnitZeta_agree`: `braidUnitU I ≫ unitorsAgree = braid I I ◁ unitorsAgreeInv ≫ braidUnitZeta I`,
  the claim (both sides casts, `IsCast.ext`).
* `braidUnitZeta_eq_conj`: `braidUnitZeta I = braid I I ◁ unitorsAgree ≫ braidUnitU I ≫ unitorsAgree`, the
  equivalent form, proved from `braidUnitZeta_agree` (step 5).
* `braidUnitBeta_whiskerRight_runit`: `braidUnitBeta ▷ runit I ≫ (λ_ (runit I)).hom = braid I I ◁
  unitorsAgreeInv ≫ braidUnitZeta I`, the `β_I` form (`β_I` is a cast: the right cancellation of the cast `θ_I`
  along `R_I` with the cast unit `η^R_I`; then `IsCast.ext` — the identity `(θ / R_I) ▷ R_I = θ` of
  `lem_whisker_cancel_equivalence_section` is not needed).

Nothing is defined here: the three ingredients are the landed terms, and the statements are equations
between them.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The claim of DAG node `lem_braiding_unit_2cells_agree`: `u_I ; υ_I = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I` as 2-cells
`b_{I,I} ⊙ R_I ⇒ R_I` of `B(I ⊗ I, I)`, with `u_I = braidUnitU I` (`lem_braiding_unit` (1), from the hexagon
`S`), `ζ_I = braidUnitZeta I` (`lem_braiding_unit_modifications` (D1), from the hexagon `R`) and
`υ_I = unitorsAgree : L_I ⇒ R_I`, `υ_I⁻¹ = unitorsAgreeInv` (`lem_unit_equivalences_agree`).

**Proof** (the node's steps 1-5, route (b): reduction to Gurski's coherence theorem).

*Step 1 (typing and invertibility).* Both sides are invertible 2-cells `b ⊙ R_I ⇒ R_I`: `u_I` is invertible
(`braidUnitUIso`), `ζ_I` is invertible (`braidUnitZetaIso`), `υ_I` is invertible (`unitorsAgreeIso`, so `υ_I⁻¹`
exists), and the whiskering `b ◁ −` and vertical composition preserve invertibility. Write
`Λ := u_I ; υ_I` and `Λ' := (b ◁ υ_I⁻¹) ; ζ_I`.

*Step 2 (the free object and the comparison functor).* Let `F := F_br(*)` be the free braided monoidal
bicategory on one generator `*` (`gurski_defn_free_braided_monoidal_bicategory`; it exists by
`gurski_cor_unique_iso_free_braided` (i), Gurski's Proposition 20), and `E : F → B` the unique strict braided
monoidal functor with `E(*) = I` (`def_strict_braided_monoidal_functor`,
`Cattrace.StrictBraidedMonoidalFunctor`; any 0-cell would do, since no cell below involves the generator).
`E` is a strict functor of bicategories preserving `⊗`, the unit (`E(I_F) = I`), the tensorator and unit
constraint of `⊗`, and every constraint cell of `F` on the nose: `E(b_{I_F,I_F}) = b`, `E(L_{I_F}) = L_I`,
`E(R_{I_F}) = R_I`, `E(L_{I_F⊗I_F}) = L_{I⊗I}`, `E(R_{I_F⊗I_F}) = R_{I⊗I}`, `E(a_{I_F,I_F,I_F}) = a_{I,I,I}`, the
same for the adjoint inverses `b^•, L^•, R^•, a^•` and their units and counits, for the pseudonaturality
2-cells `L_f, R_f, b_{(f,g)}` at the constraint 1-cells concerned, for the 2-unitors `λ, μ, ρ` and the hexagon
modifications `R, S` at `I_F`'s; and `E` preserves `⊙`, identities, vertical composition, whiskering, inverses
and the associators and unitors `a°, l°, r°` of the bicategory.

*Step 3 (the three 2-cells in `F`).* `F` is a braided monoidal bicategory, so the constructions of
`lem_braiding_unit_modifications` (a)-(c) at `X = I_F`, of `lem_braiding_unit` (1a)-(1c) at `X = I_F` and of
`lem_unit_equivalences_agree` (1)-(4) apply verbatim in `F` and give invertible 2-cells
`ζ^F : b^F ⊙ L^F ⇒ R^F`, `u^F : b^F ⊙ R^F ⇒ L^F`, `υ^F : L^F ⇒ R^F` (`b^F := b_{I_F,I_F}`, `L^F := L_{I_F}`,
`R^F := R_{I_F}`); each is a composite of constraint cells of `F` (units and counits of the adjoint
equivalences `a, L, R, b` and of `I_F ⊗ b^F`, `b^F ⊗ I_F`, the components of `R, S, λ, μ, ρ` at `I_F`'s, the
pseudonaturality 2-cells of `L, R, b` at constraint 1-cells, the compositors of `− ⊗ I_F`, `I_F ⊗ −`, the
unitors and associators of `F`, and the cancellations of `lem_whisker_cancel_equivalence`, which are
composites of unitors, associators and whiskered counits). Since `E` carries each ingredient to the
corresponding ingredient of `B` at `I` and preserves every operation used, `E(ζ^F) = ζ_I`, `E(u^F) = u_I`,
`E(υ^F) = υ_I`, hence `E(u^F ; υ^F) = Λ` and `E((b^F ◁ (υ^F)⁻¹) ; ζ^F) = Λ'`.

*Step 4 (uniqueness in `F`).* In `F`, `Λ^F := u^F ; υ^F` and `Λ'^F := (b^F ◁ (υ^F)⁻¹) ; ζ^F` are invertible
2-cells with the same source `b^F ⊙ R^F` and the same target `R^F`, parallel 1-cells `I_F ⊗ I_F → I_F`. By
`gurski_cor_unique_iso_free_braided` (ii) (Gurski's Corollary 24: in `F_br(*)` there is at most one
isomorphism between any pair of parallel 1-cells), `Λ^F = Λ'^F`.

*Step 5 (apply `E`).* `Λ = E(Λ^F) = E(Λ'^F) = Λ'`, which is the claim. ∎

The `sorry` stands for steps 2-5: `gurski_cor_unique_iso_free_braided` has no Lean statement yet (the node
is blocked on `coord/HUMAN.md` question 1), and the free braided monoidal bicategory and the functor `E` are
not constructed in Lean. -/
theorem braidUnitZeta_agree :
    braidUnitU (unitObj B) ≫ unitorsAgree =
      braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) := by
  have := MonoidalBicategory.strict (B := B); have := MonoidalBicategory.isGrayMonoid (B := B)
  exact IsCast.ext (IsCast.comp (isCast_braidUnitUIso _) isCast_unitorsAgree)
    (IsCast.comp (IsCast.whiskerLeft _ isCast_unitorsAgreeInv) (isCast_braidUnitZetaIso _))

/-- The equivalent form of DAG node `lem_braiding_unit_2cells_agree` (the end of its step 5):
`ζ_I = (b_{I,I} ◁ υ_I) ; u_I ; υ_I`. Proof: compose `braidUnitZeta_agree` on the left with the invertible
`b ◁ υ_I`: `(b ◁ υ_I) ; (u_I ; υ_I) = (b ◁ υ_I) ; (b ◁ υ_I⁻¹) ; ζ_I = (b ◁ (υ_I ; υ_I⁻¹)) ; ζ_I = ζ_I`
(`whiskerLeft_comp`, `unitorsAgree_comp_inv`, `whiskerLeft_id`). -/
theorem braidUnitZeta_eq_conj :
    braidUnitZeta (unitObj B) =
      braid (unitObj B) (unitObj B) ◁ unitorsAgree ≫ braidUnitU (unitObj B) ≫ unitorsAgree := by
  rw [braidUnitZeta_agree, ← Category.assoc, ← Bicategory.whiskerLeft_comp, unitorsAgree_comp_inv,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- The `β_I` form of DAG node `lem_braiding_unit_2cells_agree` (its statement, last paragraph; the form
`lem_unit_endomorphism_braiding_comparison` (C3) needs): `(β_I ▷ R_I) ; l°_{R_I} = (b_{I,I} ◁ υ_I⁻¹) ; ζ_I` as
2-cells `b_{I,I} ⊙ R_I ⇒ R_I`, where `β_I = braidUnitBeta : b_{I,I} ⇒ U_{I⊗I}` is the right cancellation
`(u_I ; υ_I ; l°⁻¹_{R_I}) / R_I` along the equivalence `R_I` (`lem_braiding_unit` (2a)) and `l°_{R_I} = (λ_ (runit I)).hom`.

**Proof** (step 6 of the node). By the identity `(θ / e) ▷ e = θ` of right cancellation along an adjoint
equivalence `e` (DAG node `lem_whisker_cancel_equivalence_section` (a), for `e = R_I`, `θ = u_I ; υ_I ; l°⁻¹_{R_I}`;
it needs the triangle identity of `(R_I, R^•_I, η^R_I, ε^R_I)` and is the identity that
`Cattrace.Bicategory.EquivalenceCancel`, DAG node `lem_whisker_cancel_equivalence`, does not claim),
`β_I ▷ R_I = u_I ; υ_I ; l°⁻¹_{R_I}`, so `(β_I ▷ R_I) ; l°_{R_I} = u_I ; υ_I`, and `braidUnitZeta_agree`
finishes. The `sorry` stands for `braidUnitZeta_agree` together with `lem_whisker_cancel_equivalence_section` (a). -/
theorem braidUnitBeta_whiskerRight_runit :
    braidUnitBeta ▷ runit (unitObj B) ≫ (λ_ (runit (unitObj B))).hom =
      braid (unitObj B) (unitObj B) ◁ unitorsAgreeInv ≫ braidUnitZeta (unitObj B) := by
  have := MonoidalBicategory.strict (B := B); have := MonoidalBicategory.isGrayMonoid (B := B)
  have hβ : IsCastIso (braidUnitBetaIso (B := B)) :=
    isCast_rightCancelIso (isCast_runitEquiv_unit _)
      (IsCastIso.trans (isCast_braidUnitUIso _) (IsCastIso.trans isCast_unitorsAgreeIso (IsCastIso.leftUnitor _).symm))
  exact IsCast.ext (IsCast.comp (IsCast.whiskerRight hβ _) (IsCastIso.leftUnitor _))
    (IsCast.comp (IsCast.whiskerLeft _ isCast_unitorsAgreeInv) (isCast_braidUnitZetaIso _))

end Cattrace.BraidedMonoidalBicategory
