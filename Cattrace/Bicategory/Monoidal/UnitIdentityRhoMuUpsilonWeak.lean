import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift

/-!
# The right 2-unitor and the middle 2-unitor at the unit agree through `υ_I`, at a strand `Z` — WEAK TWIN

DAG node `lem_unit_identity_rho_mu_upsilon_weak`: the weak twin (the `_weak` rule of `dag/README.md`; the lead's
ruling of 2026-11-12, a node whose quasistrict proof is a cast erasure gets a twin) of `lem_unit_identity_rho_mu_upsilon`
(`Cattrace.TwoDualizableData.ssn_rho_mu_upsilon`, module `Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideSinkNatU`,
PARKED in `lean/Archive/` on 2026-11-13: a fold-engine-era module whose proof is `IsCast.ext` under the quasistrict
fields). The same statement over a monoidal bicategory in the FULLY WEAK sense of Stay (`Cattrace.MonoidalBicategoryWeak`,
DAG node `def_monoidal_bicategory_weak`; Campbell–Ponto, Definition 6.3, `literature/iterated_traces-src/iterated_traces.tex`
lines 961-983, as it recalls Stay, *Compact closed bicategories*, `literature/stay-compact-closed-bicategories/src/ccb.tex`
lines 690-1103; the human's direction of 2026-11-11, `SETUP.md`), where the associator `a`, the unitors `L`, `R` with
their adjoint inverses, units, counits and pseudonaturality 2-cells, the 2-unitors `λ`, `μ`, `ρ` and the pentagonator `π`
are GENUINE cells, none a cast. No document states the lemma (the agent's statement, as for the quasistrict node);
its ingredients are Stay's 2-unitors `λ, μ, ρ` (ccb.tex lines 841-875) and his unit equations (U1)-(U4) (lines 876-1103),
and its 1-categorical shadow is Kelly's `λ_1 = ρ_1` (Kelly, *On MacLane's conditions for coherence of natural
associativities, commutativities, etc.*, J. Algebra 1 (1964); Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`)
read at the strand `Z`.

The statement binds `[MonoidalBicategoryWeak B]` only: it mentions no braiding, so the symmetric context the quasistrict
module carried for its consumer (`[SymmetricMonoidalBicategory B]`) is not needed, and every weak symmetric monoidal
bicategory (`Cattrace.SymmetricMonoidalBicategoryWeak`) inherits the theorem by the instance path; so does every
quasistrict one (`Cattrace.MonoidalBicategory` extends the weak class, `coord/changes/weak_classes.md`).

## The statement (`unit_identity_rho_mu_upsilon_weak`)

Let `I := unitObj B`, and let `υ_I : L_I ≅ R_I` be the invertible 2-cell `unitorsAgreeIso` of DAG node
`lem_unit_equivalences_agree` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`, stated over the weak class; the twin
`lem_unit_equivalences_agree_weak` is merged into it), with `unitorsAgreeInv = υ_I⁻¹ : R_I ⟶ L_I`. For every 0-cell `Z`
the two invertible 2-cells `(U_Z ⊗ R_I) ⊙ R_Z ⟹ (U_Z ⊗ L_I) ⊙ R_Z` agree:

1. (the left-hand side) `ρ̂⁻¹ ▷ R_Z ; a° ; (a•_{Z,I,I} ◁ R_{R_Z}⁻¹) ; a°⁻¹ ; μ̂⁻¹ ▷ R_Z`, where
   * `ρ̂ := varTgtFirst (assocCounit Z I I) (rightTwoUnitor Z I) : a•_{Z,I,I} ⊙ R_{Z⊗I} ≅ U_Z ⊗ R_I` is Stay's
     `ρ_{Z,I} : R_{Z⊗I} ≅ a_{Z,I,I} ⊙ (U_Z ⊗ R_I)` solved along `a` with the counit `ε^a_{Z,I,I}` ((V2) of
     `Cattrace.Bicategory.Monoidal.Struct`; the cell the parked `NecklaceSinkMoves.rightTwoUnitorAssocInv Z I` names
     over the quasistrict class, here written out because that module binds `[MonoidalBicategory B]`),
   * `R_{R_Z} = runitNat (runit Z) : (R_Z ⊗ U_I) ⊙ R_Z ≅ R_{Z⊗I} ⊙ R_Z` is the pseudonaturality 2-cell of the right
     unitor at its own component, read backwards,
   * `μ̂ := varSrcFirst (assocCounit Z I I) (middleTwoUnitor Z I).symm : U_Z ⊗ L_I ≅ a•_{Z,I,I} ⊙ (R_Z ⊗ U_I)` is Stay's
     `μ_{Z,I} : R_Z ⊗ U_I ≅ a_{Z,I,I} ⊙ (U_Z ⊗ L_I)` read backwards and solved along `a` ((V1); the cell the parked
     `SlotUnitForms.UnitStrandErase.Word.eraseTriM Z I` names),
   * `a°` is the associator of `B` between them;
2. (the right-hand side) `(U_Z ⊗ υ_I⁻¹) ▷ R_Z`, with `U_Z ⊗ υ_I⁻¹ := (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv)`
   the image of `υ_I⁻¹` under the pseudofunctor `U_Z ⊗ −`.

In words: the self-naturality cell of `R` at `R_Z`, read down one strand through `ρ_{Z,I}` and `μ_{Z,I}`, is `υ_I⁻¹`
tensored with `U_Z`. In a monoidal category: the triangle gives `(U_Z ⊗ λ_I) ∘ α = ρ_Z ⊗ U_I`, the naturality of `ρ`
at `ρ_Z` gives `(ρ_Z ⊗ U_I) ∘ ρ_Z = ρ_{Z⊗I} ∘ ρ_Z`, and `ρ_{Z⊗I} = α ∘ (U_Z ⊗ ρ_I)`, so the identity is `λ_I = ρ_I`
whiskered by `U_Z ⊗ −` and `ρ_Z`. The orientation (left-hand side the `ρ̂/R_{R_Z}/μ̂` composite, right-hand side the
tensored `υ_I⁻¹`, both from `(U_Z ⊗ R_I) ⊙ R_Z` to `(U_Z ⊗ L_I) ⊙ R_Z`) is the quasistrict statement's, term for term,
with `unitorsAgreeInv` for the engine's `lunitIsoRunitUnit.inv` (equal to it by `hsAf_lunitIsoRunitUnit_eq`, parked)
and the two solved forms written through the `Struct` combinators. The mirror at the strand on the left is DAG node
`lem_unit_identity_lambda_mu_upsilon` (`Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilon`, G1).

## Why the quasistrict proof does not carry over

Under the quasistrict fields every cell of both sides is a cast (`isCast_varTgtFirst`, `isCast_assocCounit`,
`isCast_rightTwoUnitor`, `isCast_runitNat`, `isCast_middleTwoUnitor`, the cancellation closure for `υ_I`,
`IsCastIso.tensor_map₂_prod`) and two parallel casts agree (`IsCast.ext`). Over the weak class none of these cells is a
cast, and nothing of that method is used here (`SETUP.md`, direction 3).

## The proof: direct, from Stay's axioms (the node's steps B0-B7, by agent)

The Lean proof is B0 followed by the Kelly lift of B6 (G4 hand SY2, 2026-11-17); its named steps are the theorems of the part
module `Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift`, and the docstring of the theorem describes it. B1-B5
are the plan of 2026-11-12 (G3 hand LB) as it was written: of the axiom instances they list, the part module uses (U2) and
(U3) at `(Z, I, I)`, the modification axiom of `μ` at `(R_Z, U_I)` and `(U_Z, L_I)`, the 2-cell naturality of `a`, `L`, `R` and
the laws of the pseudofunctors `U_Z ⊗ −`, `− ⊗ U_I`; it does not use (U1), (U4) or the modification axiom of `ρ`. History: until
2026-11-17 the proof cited Gurski's Coherence for monoidal bicategories II for the residual (★) of B6; since then it is direct.

* B0 (reduction). `− ▷ R_Z` is injective on 2-cells, `R_Z` being an adjoint equivalence (its inverse map is the right
  cancellation `θ ↦ θ / R_Z` of `Cattrace.Bicategory.EquivalenceCancel`, DAG node `lem_whisker_cancel_equivalence`).
  With `θ_Z := R_{R_Z}⁻¹ / R_Z : R_{Z⊗I} ⟹ R_Z ⊗ U_I` (`Bicategory.rightCancel` along `R_Z` with the unit `η^R_Z`), the
  left-hand side is `[ρ̂⁻¹ ; (a•_{Z,I,I} ◁ θ_Z) ; μ̂⁻¹] ▷ R_Z` and the claim is equivalent to
  (★) `ρ̂⁻¹ ; (a•_{Z,I,I} ◁ θ_Z) ; μ̂⁻¹ = U_Z ⊗ υ_I⁻¹` as 2-cells `U_Z ⊗ R_I ⟹ U_Z ⊗ L_I`.
* B1 (`υ_I` unfolded). `υ_I⁻¹ = R_{I⊗I} \ θ₃⁻¹` with `θ₃⁻¹ = R_{R_I}⁻¹ ; (θ₂⁻¹ ▷ R_I) ; R_{L_I}`,
  `θ₂⁻¹ = μ_{I,I} ; (a_{I,I,I} ◁ θ₁) ; λ_{I,I}⁻¹`, `θ₁ = L_{L_I} / L_I` (`unitorsAgreeInv_eq`, `unitorsAgreeStep₃_inv`,
  `unitorsAgreeStep₂_inv`, `unitorsAgreeStep₁_hom`): every factor is a constraint cell at the 0-cell `I`.
* B2 (`U_Z ⊗ −`). `U_Z ⊗ −` is the pseudofunctor `tensorLeft Z`: functorial on 2-cells, with the tensorator
  `χ = (tensorFun B).mapComp` and the unit constraint `ι = (tensorFun B).mapId` (genuine cells here), so
  `U_Z ⊗ (θ ▷ g)`, `U_Z ⊗ (e \ θ)` and `U_Z ⊗ (θ / e)` are the `χ`-, `ι`-conjugates of the whiskerings and cancellations of
  `U_Z ⊗ θ` along the equivalence `U_Z ⊗ e`.
* B3 (Stay's unit equations at `(Z, I, I)`). `unit_XYIW Z I I` ((U3)), `unit_XIZW Z I I` ((U2)) and `unit_XYZI Z I I` ((U4)):
  eliminating the pentagonator `π_{Z,I,I,I}` between (U2) and (U3) expresses `U_Z ⊗ (μ_{I,I} ; … ; λ_{I,I}⁻¹)` through
  `ρ_{Z,I} ⊗ U_I`, `μ_{Z,I} ⊗ U_I`, `μ_{Z⊗I,I}`, `μ_{Z,I⊗I}` and the naturality cells of `a`; (U4) relates
  `ρ_{Z,I⊗I}` and `U_Z ⊗ ρ_{I,I}` to `ρ_{Z⊗I,I}` and `R_{a_{Z,I,I}}`.
* B4 (modification and unit axioms). `rightTwoUnitor_naturality` at `(U_Z, R_I)` and `(U_Z, L_I)`,
  `middleTwoUnitor_naturality` at `(U_Z, L_I)` and `(R_Z, U_I)`, and the unit axioms of the transformations `L`, `R`
  express `U_Z ⊗ R_{R_I}`, `U_Z ⊗ R_{L_I}`, `U_Z ⊗ L_{L_I}` and `R_{R_Z} ⊗ U_I` through `ρ`, `μ`, the naturality cells of
  `R` at `U_Z ⊗ R_I`, `U_Z ⊗ L_I` and the constraints of `⊗`.
* B5 (`R` at its own component). `naturality_comp` of `R` at `(R_Z ⊗ U_I) ⊙ R_Z` and `R_{Z⊗I} ⊙ R_Z` and
  `naturality_naturality` of `R` at the 2-cell `R_{R_Z}` relate `R_{R_Z}` to `R_{R_Z} ⊗ U_I` and `R_{R_Z ⊗ U_I}`; these
  constrain `θ_Z` but, by the manipulations of B3-B5 alone, do not determine it.
* B6 (the residual, and how it is closed). After B0-B5 what remains is (★) itself: an equation between two composites of
  constraint cells of `B` at the 0-cells `Z` and `I` only (components of `a`, `L`, `R`, their adjoint inverses with units and
  counits, the pseudonaturality 2-cells `R_{R_Z}`, `R_{R_I}`, `R_{L_I}`, `L_{L_I}`, the modification components
  `ρ_{Z,I}`, `μ_{Z,I}`, `λ_{I,I}`, `μ_{I,I}`, the constraints `χ`, `ι` of `⊗`, the structure cells of `B`), no generic 1-cell.
  THE KELLY LIFT (the Lean proof). (★) follows from `θ_Z = K_Z` with `K_Z := ρ_{Z,I} ; (a_{Z,I,I} ◁ (U_Z ⊗ υ_I⁻¹)) ; μ_{Z,I}⁻¹ :
  R_{Z⊗I} ⟹ R_Z ⊗ U_I` (`kellyK_g4`): under `a•_{Z,I,I} ◁ −` between `ρ̂⁻¹` and `μ̂⁻¹` the cells `ρ_{Z,I}`, `μ_{Z,I}` cancel and
  `U_Z ⊗ υ_I⁻¹` passes the counit `ε^a_{Z,I,I}` by a whisker exchange (the tactic block of the theorem). And `θ_Z = K_Z`
  (`kellyTheta_eq_K_g4`) is proved after applying `− ⊗ U_I`, which is injective on 2-cells (`eq_of_tensorRightHom₁₁_eq`): there
  the self-naturality cell appears as `R_{R_Z} ⊗ U_I`, the form in which the axioms reach it — it is the cell of the
  modification axiom of `μ` at `(R_Z, U_I)` — while (U2) and (U3) at `(Z, I, I)`, which share `π_{Z,I,I,I}`, the 2-cell
  naturality of `a` and the elementary `Z = I` case of the mirror identity (`unitorsAgreeStep₂_hom_eq`: `θ₂ = υ_I ⊗ U_I`)
  determine `K_Z ⊗ U_I`. In 1-categorical terms: the cell cancelled in B0 is reintroduced by tensoring with the unit, where
  the axioms speak.
  HISTORY. Until 2026-11-17 the Lean proof cited, for (★), Gurski's **Coherence for monoidal bicategories II**: both sides
  are the images, under the strict monoidal functor `F{x} → B`, `x ↦ Z`, of two parallel 2-cells of the free monoidal
  bicategory on one object, whose hom-categories are contractible (`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex`
  lines 1342-1364; DAG node `gurski_thm_coherence_monoidal_bicategories_II`, in the library a named `sorry`: its proof rests
  on Coherence I, `gurski_thm_coherence_gray_monoid`, whose sources are not available). The module then held the two sides as
  raw terms of `F{x}` (a namespace `UnitIdentityRhoMuUpsilon.Raw`) and imported the module stating the cited theorem, and
  `#print axioms` showed the `sorryAx` of that theorem beside the standard three. Since 2026-11-17 the proof is direct and
  shows the standard three only; the raw terms and the import, used by nothing since, were deleted on 2026-12-02 (they are in
  the git history of this file, landings 20261114T053730-G4-849016 and 20261117T203610-G4-978742).
* B7 (bookkeeping). The associators and unitors of `B` between the cells, the inverse laws of the cancellations and of the
  adjoint equivalences' units and counits: Mathlib's `bicategory` coherence tactic (`mathlib_bicategory_coherence`), in the
  tactic block of the theorem and in the part module.

## Conventions

As in `Cattrace.Bicategory.Monoidal.UnitorsAgree`: `X ⊗ Y`, `f ⊗ₘ g` for the tensor product of 0-cells and 1-cells
(`tensorFun B`), `f ×ₘ g` for a 1-cell of `B × B` and `α ×ₘ β` for a 2-cell of it; `assoc X Y Z = a_{X,Y,Z}`,
`assocInv X Y Z = a•_{X,Y,Z}`, `assocCounit X Y Z : a• ⊙ a ≅ 𝟙`; `runit X = R_X`, `runitNat f : (f ⊗ₘ 𝟙 I) ≫ runit X' ≅
runit X ≫ f` is `R_f`; `rightTwoUnitor X Y : runit (X ⊗ Y) ≅ assoc X Y I ≫ (𝟙 X ⊗ₘ runit Y)` is `ρ_{X,Y}` and
`middleTwoUnitor X Y : runit X ⊗ₘ 𝟙 Y ≅ assoc X I Y ≫ (𝟙 X ⊗ₘ lunit Y)` is `μ_{X,Y}`. Composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`), `◁`, `▷` are the whiskerings, `α_` the associator of `B`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.BraidedMonoidalBicategory (tensorLeftHom₁₁)

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The unit identity `ρ/μ/υ` at a strand `Z`, over the fully weak class** (DAG node
`lem_unit_identity_rho_mu_upsilon_weak`, the weak twin of `lem_unit_identity_rho_mu_upsilon` =
`Cattrace.TwoDualizableData.ssn_rho_mu_upsilon`, parked): for every 0-cell `Z` of a monoidal bicategory `B` in Stay's fully
weak sense, the two 2-cells `(U_Z ⊗ R_I) ⊙ R_Z ⟹ (U_Z ⊗ L_I) ⊙ R_Z`

* `ρ̂⁻¹ ▷ R_Z ; a° ; (a•_{Z,I,I} ◁ R_{R_Z}⁻¹) ; a°⁻¹ ; μ̂⁻¹ ▷ R_Z` — the right 2-unitor `ρ_{Z,I}` solved along `a`
  (`ρ̂ = varTgtFirst (assocCounit Z I I) (rightTwoUnitor Z I) : a•_{Z,I,I} ⊙ R_{Z⊗I} ≅ U_Z ⊗ R_I`) read backwards and
  whiskered by `R_Z`, the pseudonaturality of `R` at `R_Z` read backwards (`(runitNat (runit Z)).inv : R_{Z⊗I} ⊙ R_Z ⟹
  (R_Z ⊗ U_I) ⊙ R_Z`) under `a•_{Z,I,I}`, and the middle 2-unitor `μ_{Z,I}` read backwards and solved along `a`
  (`μ̂ = varSrcFirst (assocCounit Z I I) (middleTwoUnitor Z I).symm : U_Z ⊗ L_I ≅ a•_{Z,I,I} ⊙ (R_Z ⊗ U_I)`) read backwards
  and whiskered by `R_Z`, with the associators of `B` between them, and
* `(U_Z ⊗ υ_I⁻¹) ▷ R_Z`, with `υ_I = unitorsAgreeIso : L_I ≅ R_I` the invertible 2-cell of `lem_unit_equivalences_agree`
  and `U_Z ⊗ υ_I⁻¹ = (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv)` its image under `U_Z ⊗ −`,

agree. Kelly's `λ_I = ρ_I` (Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`) read at the strand `Z`, one
dimension up; no document states it (Stay's 2-unitors `ccb.tex` lines 841-875 and unit equations (U1)-(U4) lines 876-1103
are its ingredients).

**Proof** (direct, from Stay's axioms: the Kelly lift; G4 hand SY2, 2026-11-17; the node's B0 and B6, which the module header
spells out; the named steps are the theorems of the part module
`Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonKellyLift`). Let `θ_Z := R_{R_Z}⁻¹ / R_Z : R_{Z⊗I} ⟹ R_Z ⊗ U_I` be the right
cancellation of the inverse self-naturality cell along the adjoint equivalence `R_Z` (`kellyTheta_g4`). The section identity
`θ_Z ▷ R_Z = R_{R_Z}⁻¹` (`kellyTheta_g4_whiskerRight`, `lem_whisker_cancel_equivalence_section`) makes the left-hand side
`[ρ̂⁻¹ ; (a•_{Z,I,I} ◁ θ_Z) ; μ̂⁻¹] ▷ R_Z` (the final `bicategory` step), so the claim follows from
(★) `ρ̂⁻¹ ; (a•_{Z,I,I} ◁ θ_Z) ; μ̂⁻¹ = U_Z ⊗ υ_I⁻¹`. By `kellyTheta_eq_K_g4`, `θ_Z = K_Z` with
`K_Z = ρ_{Z,I} ; (a ◁ (U_Z ⊗ υ_I⁻¹)) ; μ_{Z,I}⁻¹` (`kellyK_g4`), and (★) with `K_Z` for `θ_Z` is the tactic block below (`h`): with
`ρ̂⁻¹` and `μ̂⁻¹` unfolded (`hρ`, `hμ`) the pairs `ρ_{Z,I}⁻¹ ; ρ_{Z,I}` and `μ_{Z,I}⁻¹ ; μ_{Z,I}` cancel under `a• ◁ −`, the cell
`U_Z ⊗ υ_I⁻¹` passes the counit `ε^a_{Z,I,I}` by a whisker exchange, and `ε^a⁻¹ ; ε^a` cancels. The identity `θ_Z = K_Z` is
proved after `− ⊗ U_I` (injective, G1's `eq_of_tensorRightHom₁₁_eq`) and `▷ a ▷ (U_Z ⊗ L_I)`: on the `θ` side the
self-naturality cell returns as `R_{R_Z} ⊗ U_I`, the cell of the μ-modification axiom at `(R_Z, U_I)` (`kelly_M1_g4`,
`kelly_Theta_g4`); on the `K` side Stay's (U2) `unit_XIZW Z I I` and (U3) `unit_XYIW Z I I`, which share `π_{Z,I,I,I}`, the
2-cell naturality of `a` at `(𝟙, υ⁻¹, 𝟙)` and the elementary `Z = I` case of the λ-identity `θ₂ = υ_I ⊗ U_I` (G1's
`unitorsAgreeStep₂_hom_eq`) determine `(K_Z ⊗ U_I) ▷ a` (`kelly_K_g4`); the two sides meet through the μ-axiom at
`(U_Z, L_I)`, `θ₁ ▷ L_I = L_{L_I}` and a square of the constraint cells `ι`, `χ` of `⊗` with the identity-1-cell cells
`R_{U_Z}`, `L_{U_I}` (`kelly_J_g4`, from Mathlib's pseudofunctor laws). No coherence theorem is used; `#print axioms` shows
`propext`, `Classical.choice`, `Quot.sound`. Paper derivation: `lean/.sandbox/G4/sy2_plan/probe/DERIVATION.md`.

History: until 2026-11-17 the proof cited Gurski's Coherence for monoidal bicategories II (DAG node
`gurski_thm_coherence_monoidal_bicategories_II`, in the library a named `sorry`: the sources of the proof it rests on are not
available) through raw terms of the free monoidal bicategory on one object; since then it is direct (the human's ruling of
2026-11-17, `SETUP.md`: the coherence nodes stay blocked, the weak side is proved directly). The raw terms and the import of
the module stating that theorem were removed on 2026-12-02. ∎ -/
theorem unit_identity_rho_mu_upsilon_weak (Z : B) :
    (varTgtFirst (assocCounit Z (unitObj B) (unitObj B)) (rightTwoUnitor Z (unitObj B))).inv ▷ runit Z ≫
        (α_ _ _ _).hom ≫
      assocInv Z (unitObj B) (unitObj B) ◁ (runitNat (runit Z)).inv ≫ (α_ _ _ _).inv ≫
      (varSrcFirst (assocCounit Z (unitObj B) (unitObj B)) (middleTwoUnitor Z (unitObj B)).symm).inv ▷
        runit Z =
    (tensorFun B).map₂ ((𝟙 (𝟙 Z) ×ₘ unitorsAgreeInv :
      (𝟙 Z ×ₘ runit (unitObj B)) ⟶ (𝟙 Z ×ₘ lunit (unitObj B)))) ▷ runit Z := by
  rw [← kellyTheta_g4_whiskerRight, kellyTheta_eq_K_g4]
  have hρ : (varTgtFirst (assocCounit Z (unitObj B) (unitObj B)) (rightTwoUnitor Z (unitObj B))).inv =
      (λ_ _).inv ≫ (assocCounit Z (unitObj B) (unitObj B)).inv ▷ (𝟙 Z ⊗ₘ runit (unitObj B)) ≫ (α_ _ _ _).hom ≫
        assocInv Z (unitObj B) (unitObj B) ◁ (rightTwoUnitor Z (unitObj B)).inv := by
    simp only [varTgtFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  have hμ : (varSrcFirst (assocCounit Z (unitObj B) (unitObj B)) (middleTwoUnitor Z (unitObj B)).symm).inv =
      assocInv Z (unitObj B) (unitObj B) ◁ (middleTwoUnitor Z (unitObj B)).hom ≫ (α_ _ _ _).inv ≫
        (assocCounit Z (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ (λ_ _).hom := by
    simp only [varSrcFirst, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
  -- the un-whiskered identity: `ρ̂⁻¹ ; (a• ◁ K_Z) ; μ̂⁻¹ = U_Z ⊗ υ_I⁻¹`
  have h : (varTgtFirst (assocCounit Z (unitObj B) (unitObj B)) (rightTwoUnitor Z (unitObj B))).inv ≫
      assocInv Z (unitObj B) (unitObj B) ◁ kellyK_g4 Z ≫
      (varSrcFirst (assocCounit Z (unitObj B) (unitObj B)) (middleTwoUnitor Z (unitObj B)).symm).inv =
      tensorLeftHom₁₁ Z unitorsAgreeInv := by
    rw [hρ, hμ]
    simp only [kellyK_g4, Category.assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc]
    calc _ = (λ_ _).inv ≫ (assocCounit Z (unitObj B) (unitObj B)).inv ▷ (𝟙 Z ⊗ₘ runit (unitObj B)) ≫
          (assocInv Z (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B)) ◁ tensorLeftHom₁₁ Z unitorsAgreeInv ≫
          (assocCounit Z (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ lunit (unitObj B)) ≫ (λ_ _).hom := by
          simp only [comp_whiskerLeft, Category.assoc]
      _ = (λ_ _).inv ≫ (assocCounit Z (unitObj B) (unitObj B)).inv ▷ (𝟙 Z ⊗ₘ runit (unitObj B)) ≫
          (assocCounit Z (unitObj B) (unitObj B)).hom ▷ (𝟙 Z ⊗ₘ runit (unitObj B)) ≫
          𝟙 (Z ⊗ (unitObj B ⊗ unitObj B)) ◁ tensorLeftHom₁₁ Z unitorsAgreeInv ≫ (λ_ _).hom := by
          rw [whisker_exchange_assoc]
      _ = tensorLeftHom₁₁ Z unitorsAgreeInv := by rw [inv_hom_whiskerRight_assoc]; simp
  calc _ = ((varTgtFirst (assocCounit Z (unitObj B) (unitObj B)) (rightTwoUnitor Z (unitObj B))).inv ≫
        assocInv Z (unitObj B) (unitObj B) ◁ kellyK_g4 Z ≫
        (varSrcFirst (assocCounit Z (unitObj B) (unitObj B)) (middleTwoUnitor Z (unitObj B)).symm).inv) ▷
          runit Z := by
        bicategory
    _ = _ := by rw [h]

end Cattrace.MonoidalBicategory
