import Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.ShadowUnitIffInvolutive

/-!
# The shadow isomorphism is involutive (lower side, WEAK): `θ_{M,N} ; θ_{N,M} = id`

DAG node `lem_shadow_isomorphism_involutive_lower_weak` (G4; created 2026-11-12 on the re-plan of the lower unit chain of
Proposition 6.11; the human's decision of 2026-11-11, `SETUP.md`). A lower-side node with no quasistrict node of its own. WHY IT
EXISTS: the first unit triangle `θ_{X,U} ; Sh(l°_X) = Sh(r°_X)` of Proposition 6.11 (Definition 2.12 (ii), the field
`θ_leftUnitor`) does not follow from the hexagon and the other unit axiom (the `ℤ/2` counterexample recorded in
`lem_shadow_either_side_unit_lower_weak`, step 1) but is EQUIVALENT, given the hexagon (i) and the naturality of `θ`, to this
involutivity (`lem_shadow_unit_right_iff_involutive`, `Cattrace.Bicategory.ShadowUnitIffInvolutive`:
`ShadowPreStructure.involutive_iff_θ_leftUnitor_comp`, `θ_leftUnitor_iff_involutive_unit`, `θ_leftUnitor_iff_involutive`); and the
involutivity needs no cusp, so the quasistrict route through the triangle rotation, the zigzag transport, the pair-swap core and
a strictification theorem is bypassed. It reduces, by cancelling the two cusp cells, to the involutivity of the necklace swap
(`lem_necklace_swap_involutive_lower_weak`, `sigmaLower_involutive_weak`, `Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`),
a statement with no cusp. The module name follows the lead's convention of 2026-11-14 (`<Name>Weak` beside the originals; G1's
upper mirror is `ShadowIsomorphismInvolutiveUpperWeak`).

## Setting (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`, over the weak class)

`B` a symmetric monoidal bicategory in the FULLY WEAK sense of Stay's Definitions 6.3 and 6.10
(`Cattrace.SymmetricMonoidalBicategoryWeak`, every constraint a genuine cell); lower data `dR : ShadowDatum .lower R`,
`dS : ShadowDatum .lower S` (`def_1_dualizable_weak`, `def_shadow_functor_either_side`: duals, coevaluations `C'`, evaluations
`E'`, triangle 1-cells `T_R = dR.T`, triangle 2-cells `△_R = dR.triangle : U_R ≅ T_R`, shadow functors `Sh_R = shadowFunctor dR`);
`M : R → S`, `N : S → R`. The shadow isomorphism (`def_shadow_isomorphism_either_side_lower`)
`θ_{M,N} = thetaLower dR dS M N : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)`,
`θ_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))` (`thetaLower_hom`; `thetaInsert`,
`gammaLower`, `thetaRemove`), with the rearrangement `γ_{M,N} = gammaLower dR dS M N = κ_{R,S}(M,N) ; σ_{R,S}(M,N) ; κ_{S,R}(N,M)⁻¹`
(`def_shadow_rearrangement_either_side_lower`, `kappaLower`, `sigmaLower`, `gammaLower_eq`).

## The claim

`θ_{M,N} ; θ_{N,M} = id_{Sh_R(M ⊙ N)}` as 2-cells of `B(I, I)`, equivalently `θ_{N,M} = θ_{M,N}⁻¹` (`thetaLower_involutive_weak`).
It is the analogue, for the shadow isomorphism, of the symmetry axiom `c_{X,Y} ; c_{Y,X} = id` of a symmetric monoidal category;
it is NOT an axiom of `def_shadow`.

## Edge checks

* `R = S`, `N = U_R`: the instance the unit axiom uses, `θ_{M,U} ; θ_{U,M} = id`, which
  `ShadowPreStructure.θ_leftUnitor_iff_involutive_unit` turns into the first unit triangle at `M`
  (`Cattrace.Paper.ShadowEitherSideUnitWeak`, `thetaLower_leftUnitor_weak`, its plan:
  `(S.θ_leftUnitor_iff_involutive_unit M).mpr (thetaLower_involutive_weak d d M (𝟙 A))`).
* Natural in `M`, `N` (`thetaLower_naturality_left/right`, `Cattrace.Paper.ShadowEitherSideNatural`).
* One-object strict case: every 1-cell `𝟙`, every cell an identity, both sides `𝟙`.
* The claim does not follow from the hexagon and the other unit triangle alone (the `ℤ/2` counterexample of
  `lem_shadow_either_side_unit_lower_weak` step 1): it is a genuine input, equivalent to the first unit triangle.

Conventions as in `ShadowIsomorphism`: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is `α ; β`); `α_`,
`λ_`, `ρ_` the associator and unitors of `B` for `⊙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- **Involutivity of the shadow isomorphism, lower side, weak** (DAG node `lem_shadow_isomorphism_involutive_lower_weak`): for
lower data `dR`, `dS` at `R`, `S` and `M : R → S`, `N : S → R`,
`θ_{M,N} ; θ_{N,M} = id_{Sh_R(M ⊙ N)}` as 2-cells of `B(I, I)`, with `θ = thetaLower`
(`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`); equivalently `θ_{N,M} = θ_{M,N}⁻¹`. The analogue, for the shadow isomorphism,
of the symmetry axiom `c_{X,Y} ; c_{Y,X} = id`; given the hexagon and the naturality of `θ` it is equivalent to the first unit
triangle of Definition 2.12 (ii) (`lem_shadow_unit_right_iff_involutive`), whose weak statement
`thetaLower_leftUnitor_weak` consumes it at `(d, d, M, 𝟙 A)`.

**Source.** No document states it: Campbell–Ponto, proof of Proposition 6.11, `iterated_traces.tex` lines 1090-1111 and Figure
`fig:shadow_isomorphism_unit` (PDF Figure 6.15, p. 21), whose region `A2 → A3` (the double loop rearranged and contracted) this
statement replaces on the re-planned route; read with the fully weak Definitions 6.3 (line 963) and 6.10 (line 1052). The
statement and the reduction to the necklace swap are the agent's (2026-11-12, the finding of the G4 worker of
`lem_pair_swap_word_equation_weak`, step 8, verified by the G4 worker of `prop_shadow_weak`); 1-categorical pattern:
`c_{X,Y} ; c_{Y,X} = id`, Joyal–Street 1986, Proposition 1.

**Proof (the node's four steps; `proof_source` by agent, 2026-11-12).**

1. *Unfold `θ` at `(M, N)` and at `(N, M)`* (`thetaLower_hom`, the data of `R` and `S` exchanged in the second):
   `θ_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) : Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M)` and
   `θ_{N,M} = Sh_S(N ◁ (l°_M⁻¹ ; (△_R ▷ M))) ; γ_{N,M} ; Sh_R(M ◁ ((△_S⁻¹ ▷ N) ; l°_N)) : Sh_S(N ⊙ M) ⇒ Sh_R(M ⊙ N)`, with
   `γ_{M,N} : Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N ⊙ (T_R ⊙ M))` and `γ_{N,M} : Sh_S(N ⊙ (T_R ⊙ M)) ⇒ Sh_R(M ⊙ (T_S ⊙ N))`
   (`gammaLower dR dS M N`, `gammaLower dS dR N M`). In Lean: `thetaLower_eq`/`thetaLower_hom` and `Iso.trans_hom`; or directly
   `thetaRemove_eq : thetaRemove dR dS M N = (thetaInsert dS dR N M).symm` (rfl).
2. *The cusps cancel.* The middle factor
   `Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) ; Sh_S(N ◁ (l°_M⁻¹ ; (△_R ▷ M))) = Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M ; l°_M⁻¹ ; (△_R ▷ M)))
   = Sh_S(N ◁ ((△_R⁻¹ ; △_R) ▷ M)) = Sh_S(id) = id` (`Functor.map_comp`, `Bicategory.whiskerLeft_comp`, `comp_whiskerRight`,
   `Iso.hom_inv_id`, `Iso.inv_hom_id`; in the `Iso` form: `thetaRemove dR dS M N ≪≫ thetaInsert dS dR N M = Iso.refl _` by
   `thetaRemove_eq` and `Iso.symm_self_id`). Hence `θ_{M,N} ; θ_{N,M} = Sh_R(ins) ; γ_{M,N} ; γ_{N,M} ; Sh_R(ins)⁻¹` with
   `ins := M ◁ (l°_N⁻¹ ; (△_S ▷ N))` (`thetaInsert dR dS M N`; the removal `M ◁ ((△_S⁻¹ ▷ N) ; l°_N)` is its inverse), so
   `θ_{M,N} ; θ_{N,M} = id` iff `γ_{M,N} ; γ_{N,M} = id_{Sh_R(M ⊙ (T_S ⊙ N))}` (conjugation by the isomorphism `Sh_R(ins)`,
   `Iso.hom_inv_id`, `cancel_epi`/`cancel_mono`). No cusp `△` remains; `△'` is not even mentioned.
3. *`γ`-involutivity is `σ`-involutivity.* `γ_{M,N} = κ_{R,S}(M,N) ; σ_{R,S}(M,N) ; κ_{S,R}(N,M)⁻¹` and
   `γ_{N,M} = κ_{S,R}(N,M) ; σ_{S,R}(N,M) ; κ_{R,S}(M,N)⁻¹` (`gammaLower_eq`), so
   `γ_{M,N} ; γ_{N,M} = κ_{R,S}(M,N) ; σ_{R,S}(M,N) ; σ_{S,R}(N,M) ; κ_{R,S}(M,N)⁻¹` (`Iso.inv_hom_id_assoc` on
   `κ_{S,R}(N,M)`), which is the identity iff `σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id_{Φ_{R,S}(M,N)}` (conjugation by the isomorphism
   `κ_{R,S}(M,N)`, `Iso.hom_inv_id`).
4. *`σ_{R,S}(M,N) ; σ_{S,R}(N,M) = id`* by `sigmaLower_involutive_weak dR dS M N` (`lem_necklace_swap_involutive_lower_weak`:
   region by region from the modification axiom of the syllepsis `ν` at the coevaluations, the boxes and the evaluations, the
   structure-only identity `cyclicShiftBraid_syllepsis_compat` at the cyclic shift, and `syllepsis_unit_unit_weak` at the two
   ends). Hence `γ_{M,N} ; γ_{N,M} = id` and `θ_{M,N} ; θ_{N,M} = id`. In Lean: `simp only [thetaLower, gammaLower, Iso.trans_hom,
   Category.assoc]`, `thetaRemove_eq`, `Iso.symm_hom`, `Iso.inv_hom_id_assoc` twice, `rw [sigmaLower_involutive_weak]`,
   `Category.id_comp`, `Iso.hom_inv_id` twice: about 20 lines. ∎

**Estimate (node).** 0.5-1 hand-day given the necklace theorem (Iso calculus on `thetaLower`/`gammaLower`).

**Proof in Lean (stage 3, 2026-11-14).** Exactly the four steps: `thetaLower`, `gammaLower` and `thetaRemove_eq` unfold by
`rfl`, the cancellations are `Iso.inv_hom_id_assoc`/`Iso.hom_inv_id_assoc`/`Iso.hom_inv_id`, and step 4 cites
`sigmaLower_involutive_weak dR dS M N` (`Cattrace.Bicategory.Monoidal.NecklaceSwapInvolutiveWeak`), which is proved under its own
node; until it is, `#print axioms` of this theorem shows `sorryAx` through it alone. Nothing is weakened. -/
theorem thetaLower_involutive_weak :
    (thetaLower dR dS M N).hom ≫ (thetaLower dS dR N M).hom = 𝟙 _ := by
  -- (1) unfold `θ` and `γ`; (θ3) at `(R, S)` is the inverse of (θ1) at `(S, R)` (`thetaRemove_eq`, rfl).
  simp only [thetaLower, gammaLower, thetaRemove_eq, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  -- (2) the cusps cancel, (3) `κ_{S,R}(N,M)⁻¹ ; κ_{S,R}(N,M)` cancels, (4) the necklace swap is involutive,
  -- then `κ_{R,S}(M,N)` and the insertion `Sh_R(ins)` cancel against their inverses.
  simp only [Iso.inv_hom_id_assoc, reassoc_of% sigmaLower_involutive_weak dR dS M N, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id]

end ShadowDatum

end Cattrace
