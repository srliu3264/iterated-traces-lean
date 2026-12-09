import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.CyclicShiftBraiding
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate

/-!
# The two cyclic-shift compatibility cells against the syllepsis

DAG node `lem_cyclic_shift_braiding_syllepsis_compat` (stage 2, statement; the lower side, `P_{R,S}` of
`def_shadow_rearrangement_either_side_lower`; the upper side's mirror is `lem_cyclic_shift_braiding_syllepsis_compat_mirror`).
Over a symmetric monoidal bicategory in the FULLY WEAK sense, `Cattrace.SymmetricMonoidalBicategoryWeak`
(`def_symmetric_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`: braiding
1119-1121, hexagon modifications `R`, `S` 1122-1180, pentagonator 703-720, syllepsis `ν` 1942-1954 with its two axioms
1956-2085, symmetry axiom 2088-2126), with the cyclic-shift coherence 1-cells `P_{R,S} = cyclicShift R R' S S'`,
`P_{S,R} = cyclicShift S S' R R'` and the compatibility cells `Θ_{R,S} = cyclicShiftBraid R R' S S'`,
`Θ_{S,R} = cyclicShiftBraid S S' R R'` of `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`
(`lem_cyclic_shift_braiding_compat`; generalized in place to the weak Struct classes under `coord/changes/weak_classes.md`
§4.2, the cells being Stay's data only), and the syllepsis `ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X ⊗ Y}`
(`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`).

The claim (the node's CLAIM, "`Θ_{R,S} ; Θ_{S,R}` is `ν`-compatible"): the two compatibility cells, one for each braiding of
the pair `b ⊙ b^{sw}`, paste to the same 2-cell as transporting the syllepsis across `P_{R,S}`:

  `(b_{R⊗S',S⊗R'} ◁ Θ_{R,S}) ; (Θ_{S,R} ▷ b_{S'⊗S,R'⊗R}) = (ν_{R⊗S',S⊗R'} ▷ P_{R,S}) ; l°_{P} ; r°_{P}⁻¹ ; (P_{R,S} ◁ ν⁻¹_{R'⊗R,S'⊗S})`

as 2-cells `b_{R⊗S',S⊗R'} ⊙ b_{S⊗R',R⊗S'} ⊙ P_{R,S} ⇒ P_{R,S} ⊙ b_{R'⊗R,S'⊗S} ⊙ b_{S'⊗S,R'⊗R}` of
`B((R ⊗ S') ⊗ (S ⊗ R'), (R' ⊗ R) ⊗ (S' ⊗ S))`, the associators of `⊙` inserted where the bracketing requires
(`mathlib_bicategory_coherence`). It is the P-level region of the involutivity of the necklace swap
(`lem_necklace_swap_involutive_lower_weak`), implicit in the paper's "all regions commute by the naturality of the monoidal
symmetry map" (`literature/iterated_traces-src/iterated_traces.tex` line 1111) for Figure 6.15: `Θ` behaves at the
coherence 1-cell `P` as the naturality cells of `b ⊙ b^{sw}` do at a 1-cell `f ⊗ g` (the modification axiom of `ν`),
although `P` is not of that form.

## Conventions

As in `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding`: composition diagrammatic (`f ≫ g` is the node's `f ⊙ g`,
`α ≫ β` is "`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g`; `a•` is `assocInv`; the coherence isomorphisms of `B` for `⊙` are
written by name (`Bicategory.associator`, `Bicategory.leftUnitor`, `Bicategory.rightUnitor`, the leads' convention).
In the quasistrict class every cell of both sides is a cast (`Θ`, `ν` casts under QS.1 and the σ block), so the
identity is a cast identity there; over the weak class it is a genuine coherence identity among braidings, with the
syllepsis entering six times (two components inside each `Θ`, two on the right side).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- DAG node `lem_cyclic_shift_braiding_syllepsis_compat`, the CLAIM: for 0-cells `R, R', S, S'` of a fully weak
symmetric monoidal bicategory, with `P_{R,S} = cyclicShift R R' S S'`, `Θ_{R,S} = cyclicShiftBraid R R' S S' :
b_{S⊗R',R⊗S'} ⊙ P_{R,S} ≅ P_{S,R} ⊙ b_{S'⊗S,R'⊗R}`, `Θ_{S,R} = cyclicShiftBraid S S' R R' : b_{R⊗S',S⊗R'} ⊙ P_{S,R} ≅
P_{R,S} ⊙ b_{R'⊗R,S'⊗S}` and the syllepsis `ν_{X,Y} = syllepsis X Y`,

  `(b_{R⊗S',S⊗R'} ◁ Θ_{R,S}) ; a⁻¹ ; (Θ_{S,R} ▷ b_{S'⊗S,R'⊗R}) ; a = a⁻¹ ; (ν_{R⊗S',S⊗R'} ▷ P_{R,S}) ; l° ; r°⁻¹ ; (P_{R,S} ◁ ν⁻¹_{R'⊗R,S'⊗S})`

as 2-cells `b_{R⊗S',S⊗R'} ⊙ (b_{S⊗R',R⊗S'} ⊙ P_{R,S}) ⇒ P_{R,S} ⊙ (b_{R'⊗R,S'⊗S} ⊙ b_{S'⊗S,R'⊗R})` (the node's statement
with the associators and unitors of `⊙` written out; both sides are invertible).

**Proof (the node's steps; carried out by route (B) through the mate identity `cyclicShiftBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate`).**
1. *Both sides are structure 2-cells between coherence 1-cells.* The left side is built from `Θ_{R,S}`, `Θ_{S,R}` — hence
   from `S`, `R`, `π`, the pseudonaturality 2-cells of `b` at `a`, `a•`, `η_a`, `ε_a`, and `ν` at the two full twists inside
   each `Θ` (`ν_{R',R⊗S'}` in L5 and `ν_{R'⊗R,S'}` in R7 of `cyclicShiftBraidL`/`cyclicShiftBraidR`, and the same with `R, S`
   exchanged) — and the associators of `⊙`; the right side from `ν_{R⊗S',S⊗R'}`, `ν_{R'⊗R,S'⊗S}` and the unitors and
   associators of `⊙`; both are 2-cells between the same two 1-cells, composites of `b`, `a`, `a•` and tensor products with
   identities on the 0-cells `R, R', S, S'`. No generating 1-cell occurs.
2. *Route (A), the coherence result (the proof as written in the node).* Both sides are the images, under the strict
   symmetric monoidal homomorphism `S X → B` sending the generators to `R, R', S, S'` (`X := {R, R', S, S'}`, `S X` the free
   symmetric monoidal bicategory on the set `X`), of two parallel 2-cells of `S X` built from the same structure cells; by
   Gurski–Osorno's coherence theorem (`gurski_osorno_cor_coherenceset`: in `S X` every diagram of 2-cells commutes;
   `literature/gurski-osorno-coherence-symmetric-monoidal-bicategories/src/coherence.tex` lines 383-389) they are equal, hence
   so are their images. That node is BLOCKED "never stated" under the ruling of 2026-10-30; stating it is the human's decision
   (`coord/HUMAN.md` 18:30Z decision (2)) — one decision for this node, `lem_three_block_cyclic_shift_compat_weak` and
   `lem_syllepsis_unit_unit_weak`.
3. *Route (B), the direct computation (the alternative; SETUP.md direction 4, region by region).* Unfold `Θ_{R,S} = Θ_L ; Θ_R⁻¹`
   and `Θ_{S,R}` as `CyclicShiftBraiding` builds them (steps L1-L5, R0-R8); the left side then contains four syllepsis components
   (two per `Θ`) and the right side two; the identity is to be checked from the sylleptic axioms (`ν` against `R` and against
   `S`: `SyllepticMonoidalBicategoryWeak.syllepsis_hexR`, `syllepsis_hexS`), the braided axioms ((1,3), (3,1), (2,2), Breen:
   `BraidedMonoidalBicategoryWeak.shuffle_1_3`, `shuffle_3_1`, `shuffle_2_2`, `breen`), the modification axioms of `R`, `S`
   (`hexagonR_naturality`, `hexagonS_naturality`) and of `ν` (`syllepsis_naturality`, at the 1-cells `a`, `a•` and `b` of `P`),
   the symmetry axiom (`SymmetricMonoidalBicategoryWeak.syllepsis_symmetry`), the pentagonator's axioms and the coherence of
   `⊙` (`bicategory`). Not carried out; estimate 5-15 hand-days; its 1-categorical shadow is `c_{X,Y} ; c_{Y,X} = id`
   transported along the associators, which is why the symmetry axiom is expected to be needed.

Edge check: for `R = S`, `R' = S'` both sides are still 2-cells between two different coherence 1-cells and the claim is
not trivial; in the one-object case (a symmetric monoidal category as a bicategory with one 0-cell) every 1-cell here is
`𝟙` and both sides reduce to identities. The statement typechecks under `SyllepticMonoidalBicategoryStructWeak`; the
symmetric class is the node's hypothesis because route (B) needs the symmetry axiom. -/
theorem cyclicShiftBraid_syllepsis_compat (R R' S S' : B) :
    braid (R ⊗ S') (S ⊗ R') ◁ (cyclicShiftBraid R R' S S').hom ≫
      (Bicategory.associator (braid (R ⊗ S') (S ⊗ R')) (cyclicShift S S' R R')
        (braid (S' ⊗ S) (R' ⊗ R))).inv ≫
      (cyclicShiftBraid S S' R R').hom ▷ braid (S' ⊗ S) (R' ⊗ R) ≫
      (Bicategory.associator (cyclicShift R R' S S') (braid (R' ⊗ R) (S' ⊗ S))
        (braid (S' ⊗ S) (R' ⊗ R))).hom =
    (Bicategory.associator (braid (R ⊗ S') (S ⊗ R')) (braid (S ⊗ R') (R ⊗ S'))
        (cyclicShift R R' S S')).inv ≫
      (syllepsis (R ⊗ S') (S ⊗ R')).hom ▷ cyclicShift R R' S S' ≫
      (Bicategory.leftUnitor (cyclicShift R R' S S')).hom ≫
      (Bicategory.rightUnitor (cyclicShift R R' S S')).inv ≫
      cyclicShift R R' S S' ◁ (syllepsis (R' ⊗ R) (S' ⊗ S)).inv :=
  syllepsis_compat_of_vmate _ _ (cyclicShiftBraid_swap_eq_vmate R R' S S')

end BraidedMonoidalBicategory

end Cattrace
