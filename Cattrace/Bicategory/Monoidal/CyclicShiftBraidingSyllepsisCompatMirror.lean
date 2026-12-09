import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisCompatVmate
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate

/-!
# The two mirrored cyclic-shift compatibility cells against the syllepsis

DAG node `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (stage 2, statement): the MIRROR (upper side) of
`lem_cyclic_shift_braiding_syllepsis_compat` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingSyllepsisCompat`), stated as a
node and a module of its own because a node read on either side through the mirror dictionary is stated one side at a
time (`dag/README.md` § Ids): with `R ↔ R'`, `S ↔ S'` relabelled the two cyclic shifts share their source `(R' ⊗ S) ⊗ (S' ⊗ R)`
but not their targets (`(S ⊗ S') ⊗ (R ⊗ R')` here, `(R ⊗ R') ⊗ (S ⊗ S')` on the lower side), so the lower statement does not
type for the upper words. Over a symmetric monoidal bicategory in the FULLY WEAK sense, `Cattrace.SymmetricMonoidalBicategoryWeak`
(`def_symmetric_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`: braiding 1119-1121,
hexagon modifications `R`, `S` 1122-1180, pentagonator 703-720, syllepsis `ν` 1942-1954 with its two axioms 1956-2085, symmetry
axiom 2088-2126), with the mirrored cyclic-shift coherence 1-cells `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'` (the first tensor
factor carried to the back), `P^{mir}_{S,R} = cyclicShiftMirror S S' R R'` and the mirrored compatibility cells
`Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S'`, `Θ^{mir}_{S,R} = cyclicShiftMirrorBraid S S' R R'` of
`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror` (`lem_cyclic_shift_braiding_compat_mirror`; generalized in place to the
weak Struct classes under `coord/changes/weak_classes.md` §4.2, the cells being Stay's data only), and the syllepsis
`ν_{X,Y} = syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X ⊗ Y}` (`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`).

The claim (the node's CLAIM, "`Θ^{mir}_{R,S} ; Θ^{mir}_{S,R}` is `ν`-compatible"):

  `(b_{R'⊗S,S'⊗R} ◁ Θ^{mir}_{R,S}) ; (Θ^{mir}_{S,R} ▷ b_{R⊗R',S⊗S'}) = (ν_{R'⊗S,S'⊗R} ▷ P^{mir}_{R,S}) ; l° ; r°⁻¹ ; (P^{mir}_{R,S} ◁ ν⁻¹_{S⊗S',R⊗R'})`

as 2-cells `b_{R'⊗S,S'⊗R} ⊙ b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ⇒ P^{mir}_{R,S} ⊙ b_{S⊗S',R⊗R'} ⊙ b_{R⊗R',S⊗S'}` of
`B((R' ⊗ S) ⊗ (S' ⊗ R), (S ⊗ S') ⊗ (R ⊗ R'))`, the associators of `⊙` inserted where the bracketing requires
(`mathlib_bicategory_coherence`). It is the P-level region of the involutivity of the mirrored necklace swap
(`lem_necklace_swap_involutive_upper_weak`), implicit in the paper's "all regions commute by the naturality of the monoidal
symmetry map" (`literature/iterated_traces-src/iterated_traces.tex` line 1111) read for the second shadow of Theorem 6.18
(lines 1244-1257), which the paper does not draw: `Θ^{mir}` behaves at the coherence 1-cell `P^{mir}` as the naturality cells of
`b ⊙ b^{sw}` do at a 1-cell `f ⊗ g` (the modification axiom of `ν`), although `P^{mir}` is not of that form. The lower module's
statement and this one are the same structure-only identity in the two mutually reversed tensor structures of `B`; a derivation
of either reads as a derivation of the other through the mirror dictionary of `def_shadow_functor_either_side`.

## Conventions

As in `Cattrace.Bicategory.Monoidal.CyclicShiftBraidingMirror`: composition diagrammatic (`f ≫ g` is the node's `f ⊙ g`,
`α ≫ β` is "`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g`; `a•` is `assocInv`; the coherence isomorphisms of `B` for `⊙` are written by
name (`Bicategory.associator`, `Bicategory.leftUnitor`, `Bicategory.rightUnitor`, the leads' convention). In the quasistrict
class every cell of both sides is a cast (`Θ^{mir}`, `ν` casts under QS.1 and the σ block); over the weak class it is a genuine
coherence identity among braidings, the syllepsis entering six times (two components inside each `Θ^{mir}`, two on the right).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- DAG node `lem_cyclic_shift_braiding_syllepsis_compat_mirror`, the CLAIM: for 0-cells `R, R', S, S'` of a fully weak
symmetric monoidal bicategory, with `P^{mir}_{R,S} = cyclicShiftMirror R R' S S'`, `Θ^{mir}_{R,S} = cyclicShiftMirrorBraid R R' S S' :
b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S} ≅ P^{mir}_{S,R} ⊙ b_{R⊗R',S⊗S'}`, `Θ^{mir}_{S,R} = cyclicShiftMirrorBraid S S' R R' : b_{R'⊗S,S'⊗R} ⊙
P^{mir}_{S,R} ≅ P^{mir}_{R,S} ⊙ b_{S⊗S',R⊗R'}` and the syllepsis `ν_{X,Y} = syllepsis X Y`,

  `(b_{R'⊗S,S'⊗R} ◁ Θ^{mir}_{R,S}) ; a⁻¹ ; (Θ^{mir}_{S,R} ▷ b_{R⊗R',S⊗S'}) ; a = a⁻¹ ; (ν_{R'⊗S,S'⊗R} ▷ P^{mir}_{R,S}) ; l° ; r°⁻¹ ; (P^{mir}_{R,S} ◁ ν⁻¹_{S⊗S',R⊗R'})`

as 2-cells `b_{R'⊗S,S'⊗R} ⊙ (b_{S'⊗R,R'⊗S} ⊙ P^{mir}_{R,S}) ⇒ P^{mir}_{R,S} ⊙ (b_{S⊗S',R⊗R'} ⊙ b_{R⊗R',S⊗S'})` (the node's statement with
the associators and unitors of `⊙` written out; both sides are invertible). The exact mirror of
`cyclicShiftBraid_syllepsis_compat` (`Cattrace.Bicategory.Monoidal.CyclicShiftBraidingSyllepsisCompat`) under the dictionary
`cyclicShift ↔ cyclicShiftMirror`, `cyclicShiftBraid ↔ cyclicShiftMirrorBraid`, every 0-cell word reversed, `ν_{X,Y} ↔ ν_{Y,X}`.

**Proof (the node's steps; carried out by route (B) through the mate identity `cyclicShiftMirrorBraid_swap_eq_vmate`,
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate`).**
1. *Both sides are structure 2-cells between coherence 1-cells.* The left side is built from `Θ^{mir}_{R,S}`, `Θ^{mir}_{S,R}` — hence
   from `R`, `S` at the mirrored arguments, the reversed pentagonators `π•`, the pseudonaturality 2-cells of `b` at `a`, `a•`,
   `η_a`, `ε_a`, and `ν` at the two full twists inside each `Θ^{mir}` (`ν_{S'⊗R,R'}` in L5 and `ν_{S',R⊗R'}` in R7 of
   `cyclicShiftMirrorBraidL`/`cyclicShiftMirrorBraidR`; in `Θ^{mir}_{S,R}` the components `ν_{R'⊗S,S'}`, `ν_{R',S⊗S'}`) — and the
   associators of `⊙`; the right side from `ν_{R'⊗S,S'⊗R}`, `ν_{S⊗S',R⊗R'}` and the unitors and associators of `⊙`; both are
   2-cells between the same two 1-cells, composites of `b`, `a`, `a•` and tensor products with identities on the 0-cells
   `R, R', S, S'`. No generating 1-cell occurs.
2. *Route (A), the coherence result (the proof as written in the node).* Both sides are the images, under the strict symmetric
   monoidal homomorphism `S X → B` sending the generators to `R, R', S, S'` (`X := {R, R', S, S'}`, `S X` the free symmetric
   monoidal bicategory on the set `X`), of two parallel 2-cells of `S X` built from the same structure cells; by Gurski–Osorno's
   coherence theorem (`gurski_osorno_cor_coherenceset`: in `S X` every diagram of 2-cells commutes;
   `literature/gurski-osorno-coherence-symmetric-monoidal-bicategories/src/coherence.tex` lines 383-389) they are equal, hence so
   are their images. That node is BLOCKED "never stated" under the ruling of 2026-10-30, named here in the text only; stating it
   is the human's decision (`coord/HUMAN.md` 18:30Z decision (2)) — one decision for this node, its lower twin,
   `lem_three_block_cyclic_shift_compat_weak` and `lem_syllepsis_unit_unit_weak`.
3. *Route (B), the direct computation (the alternative; SETUP.md direction 4, region by region).* Unfold `Θ^{mir}_{R,S} = Θ^m_L ;
   (Θ^m_R)⁻¹` and `Θ^{mir}_{S,R}` as `CyclicShiftBraidingMirror` builds them (steps L1-L5 with the hexagons `R_{Z^m,R',S}`,
   `R_{R',S,Z^m}`, `S_{R',Z^m,S}`, R0-R8 with `R_{S',W^m,S}`, `R_{W^m,S,S'}`, `S_{W^m,S',S}` and the reversed pentagonators
   `π•_{R,R',S,S'}`, `π•_{S',R,R',S}`); the left side then contains four syllepsis components (two per `Θ^{mir}`) and the right
   side two; the identity is to be checked from the sylleptic axioms (`ν` against `R` and against `S`:
   `SyllepticMonoidalBicategoryWeak.syllepsis_hexR`, `syllepsis_hexS`, in the forms the mirror dictionary assigns them, `R ↔ S`),
   the braided axioms ((1,3), (3,1), (2,2), Breen: `BraidedMonoidalBicategoryWeak.shuffle_1_3`, `shuffle_3_1`, `shuffle_2_2`,
   `breen`, likewise mirrored), the modification axioms of `R`, `S` (`hexagonR_naturality`, `hexagonS_naturality`) and of `ν`
   (`syllepsis_naturality`, at the 1-cells `a`, `a•` and `b` of `P^{mir}`), the symmetry axiom
   (`SymmetricMonoidalBicategoryWeak.syllepsis_symmetry`), the pentagonator's axioms and the coherence of `⊙` (`bicategory`).
   Not carried out; estimate 5-15 hand-days if first, about half as the transcription of the lower derivation through the
   mirror dictionary; its 1-categorical shadow is `c_{X,Y} ; c_{Y,X} = id` transported along the associators, which is why the
   symmetry axiom is expected to be needed.

Edge check: for `R = S`, `R' = S'` both sides are still 2-cells between two different coherence 1-cells and the claim is
not trivial; in the one-object case every 1-cell here is `𝟙` and both sides reduce to identities. The statement typechecks
under `SyllepticMonoidalBicategoryStructWeak`; the symmetric class is the node's hypothesis because route (B) needs the
symmetry axiom. -/
theorem cyclicShiftMirrorBraid_syllepsis_compat (R R' S S' : B) :
    braid (R' ⊗ S) (S' ⊗ R) ◁ (cyclicShiftMirrorBraid R R' S S').hom ≫
      (Bicategory.associator (braid (R' ⊗ S) (S' ⊗ R)) (cyclicShiftMirror S S' R R')
        (braid (R ⊗ R') (S ⊗ S'))).inv ≫
      (cyclicShiftMirrorBraid S S' R R').hom ▷ braid (R ⊗ R') (S ⊗ S') ≫
      (Bicategory.associator (cyclicShiftMirror R R' S S') (braid (S ⊗ S') (R ⊗ R'))
        (braid (R ⊗ R') (S ⊗ S'))).hom =
    (Bicategory.associator (braid (R' ⊗ S) (S' ⊗ R)) (braid (S' ⊗ R) (R' ⊗ S))
        (cyclicShiftMirror R R' S S')).inv ≫
      (syllepsis (R' ⊗ S) (S' ⊗ R)).hom ▷ cyclicShiftMirror R R' S S' ≫
      (Bicategory.leftUnitor (cyclicShiftMirror R R' S S')).hom ≫
      (Bicategory.rightUnitor (cyclicShiftMirror R R' S S')).inv ≫
      cyclicShiftMirror R R' S S' ◁ (syllepsis (S ⊗ S') (R ⊗ R')).inv :=
  syllepsis_compat_of_vmate _ _ (cyclicShiftMirrorBraid_swap_eq_vmate R R' S S')

end BraidedMonoidalBicategory

end Cattrace
