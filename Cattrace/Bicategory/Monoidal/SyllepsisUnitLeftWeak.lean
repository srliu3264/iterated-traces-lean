import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.W

/-!
# The syllepsis at the unit, general strand: `ν_{I,Z}` against the unit cells `ζ_Z`, `u_Z` — WEAK TWIN

DAG node `lem_syllepsis_unit_left_weak` (the `_weak` rule of `dag/README.md`; the lead's ruling of 2026-11-12: a node whose
quasistrict proof is a cast erasure gets a twin): the statement of `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeft`
(`syllepsis_unit_left`, DAG node `lem_syllepsis_unit_left`, G2's module, landing 20261030T214706-G2-3122487) over a symmetric
monoidal bicategory in the FULLY WEAK sense of Campbell–Ponto, Definitions 6.3 and 6.10
(`literature/iterated_traces-src/iterated_traces.tex` lines 961-983 and 1052-1083; Stay's definitions as the paper recalls them,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, no strictness): `Cattrace.SymmetricMonoidalBicategoryWeak`
(`Cattrace.Bicategory.Monoidal.Weak.Symmetric`, node `def_symmetric_monoidal_bicategory_weak`; `coord/changes/weak_classes.md`).

Only the sylleptic structure enters the statement: the braiding `b` (`braid`, `Cattrace.Bicategory.Monoidal.Weak.Braided`,
node `def_braided_monoidal_bicategory_weak`) and its syllepsis `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X⊗Y}` (`syllepsis X Y`,
`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`, node `def_sylleptic_monoidal_bicategory_weak` (1)), together with the two unit
cells of the braiding at a 0-cell `Z`: `ζ_Z = braidUnitZeta Z : b_{Z,I} ⊙ L_Z ⇒ R_Z` (node `lem_braiding_unit_modifications`
(D1), `Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`) and `u_Z = braidUnitU Z : b_{I,Z} ⊙ R_Z ⇒ L_Z` (node
`lem_braiding_unit` (1), `Cattrace.Bicategory.Monoidal.BraidingUnit`), both bound over the weak braided data
`[BraidedMonoidalBicategoryHexStructWeak B]` since S14's in-place generalization (`coord/changes/weak_generalization.md`). So
every cell named below — `b`, `ν`, `a`, `L`, `R`, the hexagon modifications `R`, `S` and the 2-unitors `λ`, `μ`, `ρ` inside `ζ_Z`
and `u_Z`, the tensorator `χ`, the unit cells `u`, `ζ`, `υ_I` — is a genuine cell of Stay's definition, none a cast.

The statement is the original's with the binder `[SymmetricMonoidalBicategory B]` replaced by
`[SymmetricMonoidalBicategoryWeak B]` and the coherence isomorphisms of `B` for `⊙` written by name
(`Bicategory.associator`, `Bicategory.leftUnitor`: the leads' convention); the argument `Z`, the two sides and their
orientation are the original's (the elaborated 2-cells are the same terms at a quasistrict instance). The sibling instance
`Z = I` is `lem_syllepsis_unit_unit_weak` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak`, `syllepsis_unit_unit_weak`,
G4, the same binder and shape; its quasistrict original `SyllepsisUnitUnit` is parked).

## The claim

For every 0-cell `Z`, with `b := b_{I,Z} = braid I Z : I ⊗ Z → Z ⊗ I`, `b' := b_{Z,I} = braid Z I : Z ⊗ I → I ⊗ Z`,
`L_Z = lunit Z : I ⊗ Z → Z`, `R_Z = runit Z : Z ⊗ I → Z`,

  `a°_{b,b',L_Z} ; (b ◁ ζ_Z) ; u_Z = (ν_{I,Z} ▷ L_Z) ; l°_{L_Z}`

as 2-cells `(b ⊙ b') ⊙ L_Z ⇒ L_Z` of `B(I ⊗ Z, Z)`. TYPING: `a°_{b,b',L_Z} : (b ⊙ b') ⊙ L_Z ⇒ b ⊙ (b' ⊙ L_Z)`;
`b ◁ ζ_Z : b ⊙ (b' ⊙ L_Z) ⇒ b ⊙ R_Z`; `u_Z : b ⊙ R_Z ⇒ L_Z`; `ν_{I,Z} ▷ L_Z : (b ⊙ b') ⊙ L_Z ⇒ U_{I⊗Z} ⊙ L_Z`;
`l°_{L_Z} : U_{I⊗Z} ⊙ L_Z ⇒ L_Z`. Both sides are invertible. In words: the syllepsis of the unit with a 0-cell `Z`, whiskered
by `L_Z`, is the composite of the two unit cells of the braiding at `Z`, `ζ_Z` then `u_Z`.

## Why this is a twin and not the quasistrict theorem

In the quasistrict class `ν_{I,Z}`, `ζ_Z` and `u_Z` are casts (the σ block's `syllepsis_eqToIso`, `isCast_syllepsis`,
`isCast_braidUnitZetaIso`, `isCast_braidUnitUIso`) and `syllepsis_unit_left` is one `IsCast.ext`. Here they are genuine cells,
and the claim is a coherence statement that no axiom of Stay's definition states: his sylleptic axioms (`ccb.tex` l. 1956-2085,
`syllepsis_hexR`, `syllepsis_hexS`) and symmetry axiom (l. 2088-2126, `syllepsis_symmetry`) have no unit axiom for `ν`, and
`braidUnitZeta_agree_weak`, `braidUnitU_naturality`, `braidUnitZeta_naturality` do not mention `ν`. It does NOT follow from the
instance `Z = I` for an arbitrary `Z` (the theorem's docstring, step 2). Under the parent design (P) of
`coord/changes/weak_classes.md` the statement specializes to the landed `syllepsis_unit_left` at a quasistrict `B` through
`SymmetricMonoidalBicategory.toSymmetricMonoidalBicategoryWeak`; in a strict symmetric monoidal 2-category both sides are
identities.

## Conventions

As in `Cattrace.Bicategory.Monoidal.BraidingUnit` and `BraidingLeftUnitor`: composition is diagrammatic (`f ≫ g` is the
node's `f ⊙ g`, `α ≫ β` is "`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g` (`Cattrace.Bicategory.Monoidal.Struct`), `I = unitObj B`,
`b_{X,Y} = braid X Y`, `b^•_{X,Y} = braidInv X Y`, `η^b = braidUnit`, `ε^b = braidCounit`, `R_{X,Y,Z} = hexR X Y Z`,
`S_{X,Y,Z} = hexS X Y Z`, `R^• = hexRRev`, `S^• = hexSRev`, Stay's `v_{X,Y} = syllepsisMate X Y : b_{X,Y} ≅ b^•_{Y,X}`
(the mate of `ν_{X,Y}` along `b_{Y,X}`), `υ_I = unitorsAgreeIso : L_I ≅ R_I` (`lem_unit_equivalences_agree`); the coherence
isomorphisms of `B` for `⊙` by name. Nothing identifies `b ⊙ b'` with `U_{I⊗Z}`: in the weak class they are distinct 1-cells,
related only by `ν_{I,Z}`.

## The bricks of the direct route (regions B0, B1, B1b, B2) — RE-CUT 2026-11-17 into `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks`

The lemmas described below now live in the Bricks module (imported here; names unchanged), so that the part modules of regions B3–B6 can
import them without importing this statement module (`coord/changes/syllepsis_unit_left_bricks.md`). Region B0 (stage 3, hand S15, 2026-11-14):

The proof is open; the lemmas before the theorem are region B0 of its direct route (the node's steps 4-9, (B1)-(B6), as
`STATUS.md` of the sandbox records them), all generic in `Z` and over the weakest class that states them, so that the sibling
`syllepsis_unit_unit_weak` can cite them: `L_f`, `R_f` are natural in the 2-cell (`lunitNat_natural₂`, `runitNat_natural₂`);
`I ⊗ −` and `− ⊗ I` are injective on 2-cells (`eq_of_tensorLeftHom₁₁_eq`, `eq_of_tensorRightHom₁₁_eq`, since `L`, `R` are
pseudonatural equivalences and `lem_whisker_cancel_equivalence_section` makes the cancellation a retraction of whiskering);
`L_{I⊗Z} ◁ u_Z = Ψ_Z` and `R_{Z⊗I} ◁ ζ_Z = Ψ'_Z` (`lunit_whiskerLeft_braidUnitU`, `runit_whiskerLeft_braidUnitZeta`); hence the two
unit cells are given on the nose through the tensor with `I`: `I ⊗ u_Z = χ^{I,left}_{b,R_Z} ; Φ_Z` and `ζ_Z ⊗ I = χ^I_{b',L_Z} ; Φ'_Z`
(`tensorLeftHom₁₁_braidUnitU`, `tensorRightHom₁₁_braidUnitZeta`), with `Φ_Z`, `Φ'_Z` the eleven- and ten-cell composites of
`BraidingUnit` and `BraidingLeftUnitor`. Finally the claim follows from its image under `I ⊗ −`
(`syllepsis_unit_left_weak_of_tensorLeft`): `(χ_{b,b'} ▷ (I ⊗ L_Z)) ; a° ; ((I ⊗ b) ◁ (χ⁻¹_{b',L_Z} ; (I ⊗ ζ_Z))) ; Φ_Z =
((I ⊗ ν_{I,Z}) ; ι) ▷ (I ⊗ L_Z) ; l°`, an equation of `B(I ⊗ (I ⊗ Z), I ⊗ Z)` in which `u_Z` no longer occurs; this reduction uses
no symmetry axiom. The pseudofunctor laws of `I ⊗ −` are restated with their types through `⊗ₘ` (`tensorLeftHom₁₁`,
`tensorLeftChi`, `tensorLeftIota`, `tensorLeftHom₁₁_comp`, …): Mathlib's `(tensorLeft I).map₂` forms carry the hom-category of
`(tensorLeft I).obj X`, which `simp` and `rw` do not identify with that of `I ⊗ X`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section SyllepsisUnitWeak

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **The syllepsis at the unit, general strand, over the fully weak class** (DAG node `lem_syllepsis_unit_left_weak`, the
`_weak` twin of `lem_syllepsis_unit_left`): for every 0-cell `Z`, with `b = b_{I,Z}`, `b' = b_{Z,I}`,
`a°_{b,b',L_Z} ; (b ◁ ζ_Z) ; u_Z = (ν_{I,Z} ▷ L_Z) ; l°_{L_Z}` as 2-cells `(b ⊙ b') ⊙ L_Z ⇒ L_Z` of `B(I ⊗ Z, Z)`, where
`ν_{I,Z} = syllepsis I Z : b ⊙ b' ≅ U_{I⊗Z}` is the syllepsis (`def_sylleptic_monoidal_bicategory_weak` (1)),
`ζ_Z = braidUnitZeta Z : b' ⊙ L_Z ⇒ R_Z` the unit cell of `lem_braiding_unit_modifications` (D1) and `u_Z = braidUnitU Z :
b ⊙ R_Z ⇒ L_Z` the unit cell of `lem_braiding_unit` (1), all genuine cells of Stay's fully weak definition. Both sides are
invertible. Source: no document states it (the agent's statement, as the quasistrict node; Stay's sylleptic axioms `ccb.tex`
l. 1956-2085 and symmetry axiom l. 2088-2126 have no unit axiom for `ν`, so the claim is the unit behaviour of `ν` derived from
them). PROVED 2026-11-18 by the direct derivation of regions B1–B6 (`Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.W` and its parts):
`syllepsis_unit_left_weak_of_whiskered Z (syllepsis_unit_left_weak_W Z)`.

**Proof (the node's ten steps).**

*Step 1 (setting, general `Z`; the `v`-form).* `b'^• = b^•_{Z,I} = braidInv Z I` is the adjoint inverse of `b'` with
`ε^b_{Z,I} = braidCounit Z I : b'^• ⊙ b' ⇒ U_{I⊗Z}`. `ζ_Z` is the component at `X = Z` of the modification `ζ : (b ∘ (1, I)) ⊙ L ⇛ R`
(`lem_braiding_unit_modifications` steps 2-7 with `X = Z`: `ζ_Z = R_{Z⊗I} \ Ψ'_Z`, `braidUnitZetaPsi Z` from `Φ1..Φ10` with the
hexagon `R_{Z,I,I} = hexR Z I I`, `λ_{Z,I}`, `λ_{I,Z}`, `μ_{Z,I}`, `L_{b^•_{Z,I}}`, `b_{(U_Z,L_I)}`, `R_{b'⊙L_Z}`, `R_{R_Z}`, `η^a_{I,Z,I}`,
`ε^a_{I,Z,I}`, `η^b_{Z,I}`, `η^{I⊗b}`, `χ^I`); `u_Z` the component at `X = Z` of `u : (b ∘ (I, 1)) ⊙ R ⇛ L` (`lem_braiding_unit`
steps 2-7 with `X = Z`: `u_Z = L_{I⊗Z} \ Ψ_Z`, `braidUnitUPsi Z` from `Φ1..Φ11` with the hexagon `S_{I,I,Z} = hexS I I Z`,
`ρ_{I,Z}`, `ρ_{Z,I}`, `μ_{I,Z}`, `R_{b^•_{I,Z}}`, `b_{(R_I,U_Z)}`, `L_{b⊙R_Z}`, `L_{L_Z}`, `ε^a` at `(I,Z,I)`, `(Z,I,I)`, `(I,I,Z)`,
`η^b_{I,Z}`, `η^{b⊗I}`, `χ^{I,left}`). With Stay's `v_{I,Z} = syllepsisMate I Z : b ≅ b'^•` (`ν_{I,Z} = (v_{I,Z} ▷ b') ; ε^b_{Z,I}`
up to the associator, `syllepsisMate` being the mate of `ν` along `b'`), the right side is `(v_{I,Z} ▷ b' ▷ L_Z) ; (ε^b_{Z,I} ▷ L_Z) ;
l°`, and by the mate bijection along the adjoint equivalence `b` (`lem_whisker_cancel_equivalence`,
`lem_whisker_cancel_equivalence_section`: `Bicategory.Equivalence.whiskerLeftHomEquiv`, `leftCancel`) the claim is equivalent to
`ζ_Z = (v_{I,Z} ▷ L_Z) ; ũ_Z`, with `ũ_Z : b'^• ⊙ L_Z ⇒ R_Z` the mate of `u_Z` along `b`.

*Step 2 (relation to the instance `Z = I`: independent as stated; the whiskered form follows).* The two sides are the components
at `Z` of two modifications `Λ, Λ' : (b ∘ (I, 1_B)) ⊙ (b ∘ (1_B, I)) ⊙ L ⇛ L` between pseudonatural transformations `I ⊗ − ⇒ 1_B`
(`ζ`, `u` are modifications by `braidUnitZeta_naturality`, `braidUnitU_naturality`; `ν` by `syllepsis_naturality`; vertical
composites and whiskerings of modifications are modifications). A modification is not determined by one component: for a 1-cell
`S : I → Z` the modification axiom of `Λ`, `Λ'` at `S` gives the claim at `Z` whiskered on the left by `U_I ⊗ S` from the claim
at `I` (the sibling `syllepsis_unit_unit_weak`), through `syllepsis_naturality (𝟙 I) S`, `braidUnitZeta_naturality S`,
`braidUnitU_naturality S` and the compositor of `b` at `(S, U_I)`, `(U_I, S)` — all modification and pseudofunctor axioms,
cast-free here. For an arbitrary `Z` there is no 1-cell `I → Z`, and a whiskering by a non-invertible `S` cannot be cancelled: the
unwhiskered general-`Z` claim is a separate coherence input, not derived from the sibling.

*Step 3 (route (A), the coherence result — the proof as written).* The exact instance of `gurski_osorno_cor_coherenceset` at the
ONE-ELEMENT set `X = {z}` (Gurski–Osorno, Corollary `coherenceset`, equivalently Theorem `coherencesmb` for `S = S*`,
`literature/gurski-osorno-coherence-symmetric-monoidal-bicategories/src/coherence.tex` l. 383-389): `S{z}` the free symmetric
monoidal bicategory on one generating 0-cell and NO generating 1-cells, `F : S{z} → B` the strict symmetric monoidal homomorphism
with `F(z) = Z` (`gurski_osorno_defn_free_symmetric_monoidal_bicategory`). Every cell of both sides is a structure cell at tensor
words in `I` and `Z` — `ν_{I,Z}`, `η^b`, `ε^b` at `(I,Z)`, `(Z,I)`, `η^a`, `ε^a` at `(I,Z,I)`, `(Z,I,I)`, `(I,I,Z)`, `η^L`, `ε^L`,
`η^R`, `ε^R`, the hexagon components `R_{Z,I,I}`, `S_{I,I,Z}`, the 2-unitors `λ_{Z,I}`, `λ_{I,Z}`, `μ_{Z,I}`, `μ_{I,Z}`, `ρ_{I,Z}`,
`ρ_{Z,I}`, the pseudonaturality 2-cells of `L`, `R`, `b` at the structure 1-cells `b`, `b'`, `b^•`, `L_I`, `R_I`, `L_Z`, `R_Z`,
the compositors `χ^I`, `χ^{I,left}`, `ι`, the associators and unitors of `B`, the cancellations along `L_{I⊗Z}`, `R_{Z⊗I}` — so
both sides are `F`-images of two parallel 2-cells of `S{z}` between `(b^F_{I,z} ⊙ b^F_{z,I}) ⊙ L^F_z` and `L^F_z`, built by the
same recipes in `S{z}`; in `S{z}` every diagram of 2-cells commutes, so they are equal, and so are their images. The hypothesis
"free on a set, no generating 1-cells" holds because `Z` is a 0-cell: exactly the case Gurski–Osorno prove. The SYMMETRIC
theorem is required (`ν` occurs), not Gurski's braided Corollary 26. The cited node is BLOCKED ("never stated", ruling of
2026-10-30; `coord/HUMAN.md` 18:30Z decision (2)): stating the instance once the theorem exists is about 1 hand-day.

*Step 4 (route (B), direct; region (B1): linearity in the hexagon cell).* `u[H]` := the composite of `lem_braiding_unit` steps
3-7 at `X = Z` with any invertible `H` of the boundary of `S_{I,I,Z}` in place of `S_{I,I,Z}` (`Φ3` of `braidUnitUPsi`, once,
whiskered); `ζ[K]` likewise from `lem_braiding_unit_modifications` steps 3-7 at `X = Z` with `K` of the boundary of `R_{Z,I,I}`;
`u_Z = u[S_{I,I,Z}]`, `ζ_Z = ζ[R_{Z,I,I}]`, and `u[H ; Γ] = u[H] ; (Γ carried through the fixed invertible cells)`. Elementary
(functoriality of whiskering).

*Step 5 ((B2): the sylleptic axiom (3) at `(I, I, Z)`).* `syllepsis_hexS I I Z` (`def_sylleptic_monoidal_bicategory_weak` (3),
Stay l. 2021-2085): `S_{I,I,Z} = (a^•_{I,I,Z} ◁ v_{I⊗I,Z} ▷ a^•_{Z,I,I}) ; R^•_{Z,I,I} ; ((I ⊗ v⁻¹_{I,Z}) ▷ a^•_{I,Z,I} ▷ (v⁻¹_{I,Z} ⊗ I))`,
with `R^•_{Z,I,I} = hexRRev Z I I` the full reversal of `R_{Z,I,I}` and `I ⊗ v⁻¹`, `v⁻¹ ⊗ I` the cells `tensorLeftIso₁₁ I
(syllepsisMate I Z).symm`, `tensorRightIso₁₁ (syllepsisMate I Z).symm I` — EXACTLY the hexagon component of `ζ_Z`, reversed. This
is the one axiom that ties `u_Z`'s hexagon `S_{I,I,Z}` to `ζ_Z`'s hexagon `R_{Z,I,I}`; by (B1), `u_Z = u[(a^• ◁ v_{I⊗I,Z} ▷ a^•) ;
R^•_{Z,I,I} ; ((I ⊗ v⁻¹_{I,Z}) ▷ a^• ▷ (v⁻¹_{I,Z} ⊗ I))]`. (Axiom (2) at `(Z, I, I)`, `syllepsis_hexR Z I I`, substituted into `ζ_Z`,
is the mirror form; one suffices, the other is a consistency check — it produces `v_{Z,I}`, the OTHER syllepsis of the pair, so
the two forms are consistent only through the symmetry axiom `syllepsis_symmetry I Z` relating `ν_{I,Z}` and `ν_{Z,I}`, which
route (B) also uses if both forms are compared.)

*Step 6 ((B3): the reversal).* `R^•_{Z,I,I}` is the mate of `R⁻¹_{Z,I,I}` along its six edges `a_{Z,I,I}`, `b_{Z,I⊗I}`,
`a_{I,I,Z}`, `b' ⊗ I`, `a_{I,Z,I}`, `I ⊗ b'` (`def_braided_monoidal_bicategory_weak` (0), full reversal; `fullMate`,
`lem_variation_of_modification`), so `u[R^•-part]` is, by the calculus of mates, the mate along `b` of a `ζ`-type construction
from `R_{Z,I,I}` whose dressing is the REVERSED `ρ`-dressing of `u_Z` (`ρ^•_{I,Z}`, `ρ^•_{Z,I}`, `μ^•_{I,Z}`, the reversed
`R_{b^•_{I,Z}}`, `b_{(R_I,U_Z)}`, `L_{b⊙R_Z}`, `L_{L_Z}`, `ε^a`), while `ζ_Z = ζ[R_{Z,I,I}]` carries the `λ`-dressing (`λ_{Z,I}`,
`λ_{I,Z}`, `μ_{Z,I}`, `L_{b^•_{Z,I}}`, `b_{(U_Z,L_I)}`, `R_{b'⊙L_Z}`, `R_{R_Z}`, `η^a`, `ε^a`). The claim `ζ_Z = (v_{I,Z} ▷ L_Z) ; ũ_Z`
of step 1 thus becomes: the `λ`-dressed and the reversed-`ρ`-dressed constructions from `R_{Z,I,I}` agree, corrected by the three
`v`'s of (B2) against the one `v_{I,Z}` of step 1.

*Step 7 ((B4): the dressing match at `(Z, I)` and `(I, Z)` — THE UNCERTAIN REGION, larger than at `Z = I`).* The two dressings
differ in: `λ_{Z,I}` against `ρ^•_{I,Z}` (both at `(I,Z,I)` with `a_{I,Z,I}` in common), `λ_{I,Z}` against `μ^•_{I,Z}`, `μ_{Z,I}`
against `ρ^•_{Z,I}`, the pseudonaturality cells of `L` against those of `R` at `b`, `b'`, `b^•`, `L_I`, `R_I`, and `η^a` against
`ε^a`. Identified inputs: `lem_unit_identity_rho_mu_upsilon_weak` at `Z` (`ρ_{Z,I}` solved against `μ_{Z,I}` solved equals
`U_Z ⊗ υ_I⁻¹`: the right-hand comparison; G4, `Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonWeak`) and
`lem_unit_identity_lambda_mu_upsilon` at `Z` (`λ_{I,Z} ; (a ◁ (θ₁^Z)⁻¹) ; μ⁻¹_{I,Z} = υ_I ⊗ U_Z`: the left-hand comparison; G1,
`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilon`), both through `υ_I` of `lem_unit_equivalences_agree`
(`unitorsAgreeIso`); the pseudonaturality axioms of `L` and `R` (`naturality_naturality`, `naturality_comp`, `naturality_id`) to
carry `υ_I ⊗ U_Z` and `U_Z ⊗ υ_I` through `L_{b^•}`, `R_{b^•}`, `L_{L_Z}`, `R_{R_Z}`; the triangle identities of `a`, `L`, `R`. The
pair `λ_{Z,I} / ρ_{I,Z}` at `(I,Z,I)` has no identified lemma: in a monoidal category it is the triangle `a_{I,Z,I} ; (I ⊗ ρ_Z) =
λ_Z ⊗ I` read with `L_{Z⊗I}` and `R_{I⊗Z}`, i.e. a unit equation ((U2) or (U3) at `(I, Z, I, ·)`) — NOT settled by this reading;
this is where route (B) may fall back to route (A).

*Step 8 ((B5): the three syllepsis cells of (B2) against the one of step 1).* `v_{I⊗I,Z}` is carried to `v_{I,Z}` by the
modification axiom of `v` (`syllepsis_naturality`) at the 1-cell `(R_I, U_Z) : (I ⊗ I, Z) → (I, Z)` of `B × B` through
`b_{(R_I,U_Z)}` and `(b^•)_{(U_Z,R_I)}` — `b_{(R_I,U_Z)}` is `Φ8` of `u_Z`'s own dressing — (or at `(L_I, U_Z)`, through
`b_{(L_I,U_Z)}`, `b_{(U_Z,L_I)} = Φ8` of `ζ_Z`); `I ⊗ v_{I,Z}` and `v_{I,Z} ⊗ I` (images under `I ⊗ −`, `− ⊗ I`,
`def_tensor_with_0_cell`) are carried to `v_{I,Z}` by the pseudonaturality of `L_{I⊗Z}` resp. `R_{Z⊗I}` at `b`, `b^•` and the
cancellations along `L_{I⊗Z}`, `R_{Z⊗I}` (`lem_whisker_cancel_equivalence`): each one region, an axiom instance.

*Step 9 ((B6): assembly, estimate, the (S)-gap).* Substituting (B2)-(B5) into step 1's `v`-form gives `ζ_Z = (v_{I,Z} ▷ L_Z) ; ũ_Z`,
hence the claim. Route (B) uses the sylleptic axiom (3) (and `syllepsis_symmetry` if both forms are compared), the modification
axiom of `v`, the reversal calculus, the pseudonaturality axioms of `L`, `R`, `b`, the triangle identities,
`lem_unit_equivalences_agree`, `lem_unit_identity_rho_mu_upsilon_weak` and `lem_unit_identity_lambda_mu_upsilon`; it does NOT use
`lem_braiding_unit_2cells_agree_weak` (the (S)-gap node, a statement at `Z = I` only), so no step of either route rests on the
(S)-gap. Estimate of (B): 6-15 hand-days of Lean (two open unit identities as inputs, 2-6 hd each, plus the unlemma'd
`λ_{Z,I}/ρ_{I,Z}` region), risk medium-high. Estimate of (A): 1 hand-day as an instance once `gurski_osorno_cor_coherenceset` is
stated (40-80 hand-days, shared). CONSISTENCY: in the quasistrict class both sides are casts (the twin's proof, `IsCast.ext`
under CSS.2(a) and the σ block) and the statement specializes to the twin; in a strict symmetric monoidal 2-category both sides
are identities; at `Z = I` the statement is the sibling's.

*Step 10 (users, in prose).* `lem_pair_swap_word_equation_weak` step 7, region (D2) of its direct route (the unit syllepses
`ν_{I,a}`, `ν_{a,I}` against the unit crossings) — it needs this node at `Z = a` UNWHISKERED, since the strand `a` is created only
together with `A` by `C' : I → A ⊗ a`; the right-unit involutivity re-plan (`lem_necklace_swap_involutive_lower_weak` steps 3, 7)
uses only the instance `Z = I`, the sibling; G3's unit-endomorphism (UE) nodes and the (S) axiom of `B(I, I)`. ∎ -/
theorem syllepsis_unit_left_weak (Z : B) :
    (Bicategory.associator (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        braid (unitObj B) Z ◁ braidUnitZeta Z ≫ braidUnitU Z =
      (syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (Bicategory.leftUnitor (lunit Z)).hom :=
  syllepsis_unit_left_weak_of_whiskered Z (syllepsis_unit_left_weak_W Z)

end SyllepsisUnitWeak

end BraidedMonoidalBicategory
end Cattrace
