import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.UnitorsAgree
import Cattrace.Bicategory.EquivalenceCancel
import Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonDirect

/-!
# The left 2-unitor and the middle 2-unitor at the unit agree through `υ_I`, at a strand `Z`

DAG node `lem_unit_identity_lambda_mu_upsilon`: the mirror, at the strand on the LEFT, of
`lem_unit_identity_rho_mu_upsilon` (and of its weak twin `lem_unit_identity_rho_mu_upsilon_weak`,
`Cattrace.Bicategory.Monoidal.UnitIdentityRhoMuUpsilonWeak`, `unit_identity_rho_mu_upsilon_weak`, G4). It is a weak-class
result, not a `_weak` twin: no quasistrict node states it, because in the quasistrict class it is a cast triviality (the
theorem's docstring, step 9). Stated over a monoidal bicategory in the FULLY WEAK sense of Stay (`Cattrace.MonoidalBicategoryWeak`,
DAG node `def_monoidal_bicategory_weak`; Campbell–Ponto, Definition 6.3, `literature/iterated_traces-src/iterated_traces.tex`
lines 961-983, as it recalls Stay, *Compact closed bicategories*, `literature/stay-compact-closed-bicategories/src/ccb.tex`
lines 690-1103; the human's direction of 2026-11-11, `SETUP.md`), where the associator `a`, the unitors `L`, `R` with their
adjoint inverses, units, counits and pseudonaturality 2-cells, the 2-unitors `λ`, `μ`, `ρ` and the pentagonator `π` are GENUINE
cells, none a cast. No document states the lemma (the agent's statement): its ingredients are Stay's 2-unitors `λ, μ, ρ`
(`ccb.tex` lines 841-875) and his unit equations (U1)-(U4) (lines 876-1103), and its 1-categorical shadow is Kelly's
`λ_1 = ρ_1` (Kelly, *On MacLane's conditions for coherence of natural associativities, commutativities, etc.*, J. Algebra 1
(1964); Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`) read at the strand `Z` on the left.

The statement binds `[MonoidalBicategoryWeak B]` only, as the node says: no braiding is mentioned; every weak symmetric
monoidal bicategory (`Cattrace.SymmetricMonoidalBicategoryWeak`) and every quasistrict one (`Cattrace.MonoidalBicategory`
extends the weak class, `coord/changes/weak_classes.md`) inherits the theorem by the instance path.

## The statement (`unit_identity_lambda_mu_upsilon`)

Let `I := unitObj B`, and let `υ_I : L_I ≅ R_I` be the invertible 2-cell `unitorsAgreeIso` of DAG node
`lem_unit_equivalences_agree` (`Cattrace.Bicategory.Monoidal.UnitorsAgree`, stated over the weak class; the twin
`lem_unit_equivalences_agree_weak` is merged into it), with `unitorsAgree = υ_I : L_I ⟶ R_I`. For every 0-cell `Z` let
`θ₁^Z := L_{L_Z} / L_Z : U_I ⊗ L_Z ⟹ L_{I⊗Z}` be the right cancellation along the adjoint equivalence `L_Z : I ⊗ Z → Z`
(adjoint inverse `L^•_Z = lunitInv Z`, unit `η^L_Z = unitApp (lunitEquiv B) Z`; `Bicategory.rightCancelIso`,
`Cattrace.Bicategory.EquivalenceCancel`, DAG node `lem_whisker_cancel_equivalence` (b)) of the pseudonaturality 2-cell
`L_{L_Z} = lunitNat (lunit Z) : (U_I ⊗ L_Z) ⊙ L_Z ≅ L_{I⊗Z} ⊙ L_Z` of the left unitor at its own component; at `Z = I` this is
`θ₁ = unitorsAgreeStep₁` of `lem_unit_equivalences_agree`. CLAIM: for every 0-cell `Z`,

  `λ_{I,Z} ; (a_{I,I,Z} ◁ (θ₁^Z)⁻¹) ; μ_{I,Z}⁻¹ = υ_I ⊗ U_Z`

as 2-cells `L_I ⊗ U_Z ⟹ R_I ⊗ U_Z` of `B((I ⊗ I) ⊗ Z, I ⊗ Z)`, where
* `λ_{I,Z} = leftTwoUnitor I Z : L_I ⊗ U_Z ≅ a_{I,I,Z} ⊙ L_{I⊗Z}` is Stay's left 2-unitor (`def_monoidal_bicategory_weak` (D8)),
* `μ_{I,Z} = middleTwoUnitor I Z : R_I ⊗ U_Z ≅ a_{I,I,Z} ⊙ (U_I ⊗ L_Z)` is his middle 2-unitor, read backwards,
* `υ_I ⊗ U_Z := (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Z))` is the image of `υ_I` under the pseudofunctor `− ⊗ Z`
  (`def_tensor_with_0_cell`: `(tensorRight Z).map₂ unitorsAgree`, the same term by `tensorRight_map₂`, `rfl`).

Both sides are invertible. In words: the 2-cell `θ₂^Z := λ_{I,Z} ; (a ◁ (θ₁^Z)⁻¹) ; μ_{I,Z}⁻¹`, through which
`lem_unit_equivalences_agree` DEFINES `υ_I` at `Z = I` (`θ₂ = unitorsAgreeStep₂`, then `υ_I` by cancellation along `R_{I⊗I}`),
agrees with `υ_I ⊗ U_Z` at every strand `Z`. In a monoidal category: `λ_1 ⊗ 1_Z = λ_{1⊗Z} ∘ α = (1 ⊗ λ_Z) ∘ α = ρ_1 ⊗ 1_Z`, the
three equalities being `λ_{I,Z}`, `θ₁^Z` and `μ_{I,Z}` — Kelly's `λ_1 = ρ_1` read at the strand `Z` on the left, as
`lem_unit_identity_rho_mu_upsilon(_weak)` is the same identity read at `Z` on the right (`ρ_{Z,I}`, `μ_{Z,I}`, `U_Z ⊗ υ_I⁻¹`).

## The mirror dictionary (ρ-side, G4's `unit_identity_rho_mu_upsilon_weak` ↔ λ-side, here)

`ρ̂ = varTgtFirst (assocCounit Z I I) (rightTwoUnitor Z I) : a•_{Z,I,I} ⊙ R_{Z⊗I} ≅ U_Z ⊗ R_I` ↔ `λ_{I,Z} = leftTwoUnitor I Z :
L_I ⊗ U_Z ≅ a_{I,I,Z} ⊙ L_{I⊗Z}` (unsolved: the node's statement writes `λ_{I,Z}` itself); `θ_Z = R_{R_Z}⁻¹ / R_Z` (the
un-whiskered `(runitNat (runit Z)).inv` of G4's (★)) ↔ `(θ₁^Z)⁻¹ = (L_{L_Z} / L_Z)⁻¹`; `μ̂ = varSrcFirst (assocCounit Z I I)
(middleTwoUnitor Z I).symm` ↔ `μ_{I,Z}⁻¹ = (middleTwoUnitor I Z).inv` (unsolved); `U_Z ⊗ υ_I⁻¹ = (tensorFun B).map₂ (𝟙 (𝟙 Z) ×ₘ
unitorsAgreeInv)` ↔ `υ_I ⊗ U_Z = (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Z))`; G4's whiskering `▷ R_Z` (inherited from the
quasistrict statement; its B0 removes it) ↔ none here (the node's statement is unwhiskered); G4's direction `R_I → L_I` (`υ_I⁻¹`)
↔ `L_I → R_I` (`υ_I`) here, because Stay's `ρ_{X,Y} : R_{X⊗Y} ⟹ a ⊙ (X ⊗ R_Y)` and `λ_{X,Y} : L_X ⊗ Y ⟹ a ⊙ L_{X⊗Y}` point
the opposite ways relative to the unit strand. The two statements do not transfer into each other as text (different shapes by
their nodes); they are the two sides of the same Kelly identity.

## Conventions

As in `Cattrace.Bicategory.Monoidal.UnitorsAgree`: `X ⊗ Y`, `f ⊗ₘ g` for the tensor product of 0-cells and 1-cells
(`tensorFun B`), `f ×ₘ g` for a 1-cell of `B × B` and `α ×ₘ β` for a 2-cell of it; `assoc X Y Z = a_{X,Y,Z}`; `lunit X = L_X`,
`lunitInv X = L^•_X`, `lunitNat f : (𝟙 I ⊗ₘ f) ≫ lunit X' ≅ lunit X ≫ f` is `L_f`; `leftTwoUnitor X Y : lunit X ⊗ₘ 𝟙 Y ≅
assoc I X Y ≫ lunit (X ⊗ Y)` is `λ_{X,Y}` and `middleTwoUnitor X Y : runit X ⊗ₘ 𝟙 Y ≅ assoc X I Y ≫ (𝟙 X ⊗ₘ lunit Y)` is
`μ_{X,Y}`. Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`), `◁`, `▷` are the whiskerings.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The unit identity `λ/μ/υ` at a strand `Z`, over the fully weak class** (DAG node `lem_unit_identity_lambda_mu_upsilon`,
the left-hand mirror of `lem_unit_identity_rho_mu_upsilon_weak`): for every 0-cell `Z` of a monoidal bicategory `B` in Stay's
fully weak sense, with `θ₁^Z = L_{L_Z} / L_Z : U_I ⊗ L_Z ⟹ L_{I⊗Z}` the right cancellation along the adjoint equivalence `L_Z`
(`Bicategory.rightCancelIso` with the unit `η^L_Z`) of the pseudonaturality 2-cell `L_{L_Z} = lunitNat (lunit Z)`,

  `λ_{I,Z} ; (a_{I,I,Z} ◁ (θ₁^Z)⁻¹) ; μ_{I,Z}⁻¹ = υ_I ⊗ U_Z`

as 2-cells `L_I ⊗ U_Z ⟹ R_I ⊗ U_Z`, where `λ_{I,Z} = leftTwoUnitor I Z`, `μ_{I,Z} = middleTwoUnitor I Z`
(`def_monoidal_bicategory_weak` (D8)), `υ_I = unitorsAgree : L_I ⟶ R_I` is the invertible 2-cell of
`lem_unit_equivalences_agree` and `υ_I ⊗ U_Z = (tensorFun B).map₂ (unitorsAgree ×ₘ 𝟙 (𝟙 Z))` its image under `− ⊗ Z`. Both
sides are invertible. Kelly's `λ_1 = ρ_1` (Mathlib `CategoryTheory.MonoidalCategory.unitors_equal`) read at the strand `Z`
on the left, one dimension up; no document states it (Stay's 2-unitors `ccb.tex` lines 841-875 and unit equations (U1)-(U4)
lines 876-1103 are its ingredients; the right-hand mirror is `lem_unit_identity_rho_mu_upsilon`). PROVED below DIRECTLY (G1 hand CR,
2026-11-17; the region lemmas in `Cattrace.Bicategory.Monoidal.UnitIdentityLambdaMuUpsilonDirect`, derivation in its header): the
identity at the strand `I ⊗ Z` from (U1) and (U2) at `(I,I,I,Z)` (`unit_identity_lambda_mu_upsilon_tensorUnit`; steps 3-7 below, in
the order the Lean found them — every cell at the strand `Z` cancels and the result is at `I ⊗ Z`), transported along `L_Z` by the
modification laws of `θ₂` and of `υ_I ⊗ −` (`theta2_natural`, `unitorsAgree_tensor_natural`; the node's (R2), (R3), (R5)), the
whiskering by the equivalence `(U_I ⊗ U_I) ⊗ L_Z` cancelled (`Bicategory.leftCancel_whiskerLeft`). `#print axioms` shows the standard
three only; the coherence instance of step 8 is no longer used.

**Proof (the node's nine steps, by agent).**

*Step 1 (setting, and the case `Z = I`, complete).* Write `θ₂^Z := λ_{I,Z} ; (a_{I,I,Z} ◁ (θ₁^Z)⁻¹) ; μ_{I,Z}⁻¹ : L_I ⊗ U_Z ⟹
R_I ⊗ U_Z`; the claim is `θ₂^Z = υ_I ⊗ U_Z`. At `Z = I`, `θ₁^I = θ₁ = unitorsAgreeStep₁` and `θ₂^I = θ₂ = unitorsAgreeStep₂`
(steps 2-3 of `lem_unit_equivalences_agree`), and `υ_I := R_{I⊗I} \ θ₃` with `θ₃ := R_{L_I}⁻¹ ; (θ₂ ▷ R_I) ; R_{R_I}`
(`unitorsAgreeStep₃`, `unitorsAgreeIso`, `unitorsAgree_eq`). PROOF AT `Z = I`: (i) the section identity of the left cancellation
(`lem_whisker_cancel_equivalence_section`, `Bicategory.Equivalence.whiskerLeft_leftCancel`: `e ◁ (e \ θ) = θ` for an adjoint
equivalence `e`) gives `R_{I⊗I} ◁ υ_I = θ₃`, i.e. `R_{L_I} ; (R_{I⊗I} ◁ υ_I) = (θ₂ ▷ R_I) ; R_{R_I}`; (ii) the pseudonaturality
axiom of `R` in 2-cells at `υ_I : L_I ⟹ R_I` (Mathlib `StrongTrans.naturality_naturality`: for `φ : f ⟹ g`,
`((φ ⊗ U_I) ▷ R_Y) ; R_g = R_f ; (R_X ◁ φ)`) gives `((υ_I ⊗ U_I) ▷ R_I) ; R_{R_I} = R_{L_I} ; (R_{I⊗I} ◁ υ_I)`; (iii) hence
`(θ₂ ▷ R_I) ; R_{R_I} = ((υ_I ⊗ U_I) ▷ R_I) ; R_{R_I}`, and cancelling the invertible `R_{R_I}` and then the right whiskering by
the equivalence `R_I` (`Bicategory.Equivalence.rightCancel_whiskerRight`: `θ ↦ θ ▷ R_I` is injective), `θ₂ = υ_I ⊗ U_I`. So at
`Z = I` the claim is `υ_I`'s defining property read back; the content of the node is the general `Z`, which no naturality in
`Z` reduces to `Z = I` (there is no 1-cell `Z → I` or `I → Z` in general; the modification axioms of `λ`, `μ` in the second
variable relate `θ₂^Z` to `θ₂^{Z'}` only along 1-cells `Z → Z'`).

*Step 2 (the 1-categorical guide).* In a monoidal category `λ_1 ⊗ 1_Z = λ_{1⊗Z} ∘ α_{1,1,Z}` (Mathlib
`leftUnitor_whiskerRight`), `λ_{1⊗Z} = 1 ⊗ λ_Z` (naturality of `λ` at `λ_Z`, cancelling `λ_Z`) and `ρ_1 ⊗ 1_Z = α ∘ (1 ⊗ λ_Z)`
(the triangle), whence `λ_1 ⊗ 1_Z = ρ_1 ⊗ 1_Z` — Kelly's argument for `λ_1 = ρ_1`, read at the strand `Z`. Kelly derives the
left triangle from the pentagon and the middle triangle by applying `1 ⊗ −` and cancelling; in Stay's monoidal bicategory the
three triangles are the DATA `λ`, `μ`, `ρ` and Kelly's derivation is the content of the unit equations (U1) (`λ` against `π`)
and (U2) (`μ` against `λ` and `π`): so the 2-dimensional identity is obtained from (U1) and (U2) at the quadruple `(I, I, I, Z)`,
eliminating the pentagonator between them, then removing the doubled units by the modification axioms of `λ` and `μ` and the
pseudonaturality of `L` and `a` — steps 3-7.

*Step 3 ((U2) at `(I, I, I, Z)`: `unit_XIZW I I Z`, Stay l. 949-1001).* Both sides are 2-cells from
`(a_{I,I,I} ⊗ Z) ⊙ a_{I,I⊗I,Z} ⊙ (I ⊗ (L_I ⊗ Z))` to `a_{I⊗I,I,Z} ⊙ (R_I ⊗ (I ⊗ Z))`. Left side: `[(a_{I,I,I} ⊗ Z) ⊙ a_{I,I⊗I,Z}
⊙ (I ⊗ λ_{I,Z})] ; [π_{I,I,I,Z} ⊙ (I ⊗ L_{I⊗Z})] ; [a_{I⊗I,I,Z} ⊙ μ_{I,I⊗Z}⁻¹]`. Right side: `[(a_{I,I,I} ⊗ Z) ⊙ a_{(U_I,L_I,U_Z)}⁻¹]
; [(μ_{I,I}⁻¹ ⊗ Z) ⊙ a_{I,I,Z}] ; [a_{(R_I,U_I,U_Z)}]`. It contains `μ_{I,I} ⊗ Z` (one half of `θ₂ ⊗ Z`), `I ⊗ λ_{I,Z}` and
`μ_{I,I⊗Z}` (the doubled-unit forms of the cells of `θ₂^Z`) and `π_{I,I,I,Z}`.

*Step 4 ((U1) at `(I, I, I, Z)`: `unit_IYZW I I Z`, Stay l. 879-947).* Both sides are 2-cells from
`(a_{I,I,I} ⊗ Z) ⊙ a_{I,I⊗I,Z} ⊙ (I ⊗ a_{I,I,Z}) ⊙ L_{I⊗(I⊗Z)}` to `a_{I⊗I,I,Z} ⊙ (L_I ⊗ (I ⊗ Z))`. Left side: `[π_{I,I,I,Z} ⊙
L_{I⊗(I⊗Z)}] ; [a_{I⊗I,I,Z} ⊙ λ_{I,I⊗Z}⁻¹]`. Right side: `[(a_{I,I,I} ⊗ Z) ⊙ a_{I,I⊗I,Z} ⊙ L_{a_{I,I,Z}}] ; [(a_{I,I,I} ⊗ Z) ⊙
λ_{I⊗I,Z}⁻¹ ⊙ a_{I,I,Z}] ; [(λ_{I,I}⁻¹ ⊗ Z) ⊙ a_{I,I,Z}] ; [a_{(L_I,U_I,U_Z)}]`. It contains `λ_{I,I} ⊗ Z` (the other half of
`θ₂ ⊗ Z`), `λ_{I,I⊗Z}` and `λ_{I⊗I,Z}` (doubled-unit forms of `λ_{I,Z}`) and the same `π_{I,I,I,Z}`.

*Step 5 (eliminating the pentagonator).* From (U1), `π_{I,I,I,Z} ⊙ L_{I⊗(I⊗Z)} = [right side of (U1)] ; [a_{I⊗I,I,Z} ⊙
λ_{I,I⊗Z}]`; from (U2), `π_{I,I,I,Z} ⊙ (I ⊗ L_{I⊗Z}) = [(a ⊗ Z) ⊙ a ⊙ (I ⊗ λ_{I,Z})]⁻¹ ; [right side of (U2)] ; [a_{I⊗I,I,Z} ⊙
μ_{I,I⊗Z}]`. The two whiskerings of `π` differ by the 1-cells `L_{I⊗(I⊗Z)}` and `I ⊗ L_{I⊗Z}`, which `θ₁^{I⊗Z} = L_{L_{I⊗Z}} /
L_{I⊗Z}` identifies (step 1's `θ₁` at the strand `I ⊗ Z`); whiskering (U2)'s form by `θ₁^{I⊗Z}` (interchange law: `π` acts on
the `a`-factors, `θ₁` on the last factor) and equating with (U1)'s form gives the identity (K): after rearrangement
`((λ_{I,I} ; … ; μ_{I,I}⁻¹) ⊗ Z) ▷ a_{I,I,Z} = [cells in I ⊗ λ_{I,Z}, λ_{I,I⊗Z}, λ_{I⊗I,Z}, μ_{I,I⊗Z}, θ₁^{I⊗Z}, L_{a_{I,I,Z}},
a_{(U_I,L_I,U_Z)}, a_{(R_I,U_I,U_Z)}, a_{(L_I,U_I,U_Z)}]` — the left side is `(θ₂ ⊗ U_Z) ▷ a_{I,I,Z}` up to the `a`-cell
`a_{(U_I, θ₁⁻¹, U_Z)}` (the pseudonaturality of `a` in 2-cells, `naturality_naturality`). Every cell of (K) is an axiom
instance or a named structure cell; (K) is Kelly's "apply `1 ⊗ −` to the pentagon" one dimension up.

*Step 6 (removing the doubled units, one region each).* (R1) `λ_{I⊗I,Z} ⇝ λ_{I,Z}`: the modification axiom of `λ`
(`leftTwoUnitor_naturality`, with `leftTwoUnitorSrcNat`, `leftTwoUnitorTgtNat`) at the 1-cell `(L_I, U_Z) : (I ⊗ I, Z) → (I, Z)`
of `B × B`: the source's naturality cell is `L_{L_I} ⊗ U_Z` through the compositor of `⊗`, the target's is `a_{(L_I,U_I,U_Z)}`
and `L_{L_I ⊗ U_Z}`. (R2) `λ_{I,I⊗Z} ⇝ λ_{I,Z}`: the same axiom at `(U_I, L_Z) : (I, I ⊗ Z) → (I, Z)`, with the cells
`a_{(U_I,U_I,L_Z)}`, `L_{U_I ⊗ L_Z}`. (R3) `μ_{I,I⊗Z} ⇝ μ_{I,Z}`: the modification axiom of `μ` (`middleTwoUnitor_naturality`) at
`(U_I, L_Z)`, with `a_{(U_I,U_I,L_Z)}` and `U_I ⊗ L_{L_Z}`. (R4) `I ⊗ λ_{I,Z} ⇝ λ_{I,Z}`: the pseudonaturality of `L` in 2-cells
at `λ_{I,Z}` (`naturality_naturality`: `((I ⊗ λ_{I,Z}) ▷ L_{I⊗Z}) ; L_{a ⊙ L_{I⊗Z}} = L_{L_I ⊗ Z} ; (L_{(I⊗I)⊗Z} ◁ λ_{I,Z})`)
with `naturality_comp` of `L` at `a_{I,I,Z} ⊙ L_{I⊗Z}` (`L_{a_{I,I,Z}}` is one of its two factors, the cell (U1) carries).
(R5) `θ₁^{I⊗Z}` and `θ₁^Z`: both right cancellations of `L`'s naturality cells (`Bicategory.rightCancel`), related by
`naturality_comp` of `L` and the modification axioms (R2)-(R3) (the cell `U_I ⊗ L_{L_Z}` of (R3) is `θ₁^Z ▷ …` before
cancellation). (R6) the `a`-cells `a_{(U_I,L_I,U_Z)}`, `a_{(R_I,U_I,U_Z)}`, `a_{(L_I,U_I,U_Z)}`, `a_{(U_I,U_I,L_Z)}`,
`a_{(υ_I,1,1)}`: the pseudonaturality of `a` (`naturality_comp`, `naturality_naturality`) and the compositor of `⊗`. After
(R1)-(R6), (K) reads `[(θ₂ ⊗ U_Z) ▷ a_{I,I,Z}] ; (a-cells) = (a-cells) ; [(I ⊗ θ₂^Z)-type cell]`.

*Step 7 (assembly and cancellation).* (a) By step 1, `θ₂ = υ_I ⊗ U_I`, so the left side of the reduced (K) is
`((υ_I ⊗ U_I) ⊗ U_Z) ▷ a_{I,I,Z}`; the pseudonaturality of `a` at the 2-cell `(υ_I, 1_{U_I}, 1_{U_Z})` and the unit constraints
`ι` turn it into `a_{I,I,Z} ◁ (υ_I ⊗ U_{I⊗Z})` up to the compositor of `⊗` (guide: `(λ_1 ⊗ 1) ⊗ 1 = α⁻¹ ∘ (λ_1 ⊗ (1 ⊗ 1)) ∘ α`).
(b) The right side, after (R1)-(R6), is `I ⊗ θ₂^Z` conjugated by `L`'s naturality cells, i.e. (by `naturality_naturality` of `L`
at `θ₂^Z`) `L_{L_I ⊗ U_Z} ; (L_{(I⊗I)⊗Z} ◁ θ₂^Z) ; L_{R_I ⊗ U_Z}⁻¹` whiskered. (c) Hence `L_{(I⊗I)⊗Z} ◁ θ₂^Z = L_{(I⊗I)⊗Z} ◁
(υ_I ⊗ U_Z)` after moving the common `a`- and `L`-cells across (invertible, on disjoint factors or the same on both sides), and
cancelling the left whiskering by the equivalence `L_{(I⊗I)⊗Z}` (`lem_whisker_cancel_equivalence` (a), a bijection) gives
`θ₂^Z = υ_I ⊗ U_Z`, the claim. STATUS: every step an instance of a named axiom or lemma, the bookkeeping Kelly's one
dimension up; the symbolic assembly (the whiskering frames of (K), the order of (R1)-(R6)) has not been carried out on paper and
is the risk; estimate 6-15 hand-days of Lean, risk medium. G3's finding on the mirror (`lem_unit_identity_rho_mu_upsilon_weak`
B6): there the same manipulations leave ONE residual equation that the axioms constrain but do not determine; the assembly here
is expected to meet the mirror residual, and then step 8 is the proof.

*Step 8 (the alternative, coherence for monoidal bicategories — the fallback, and the proof as the mirror writes it).* Both
sides are constraint 2-cells (`λ`, `μ`, the pseudonaturality cells of `L`, the adjoint-equivalence data of `L_Z`, `υ_I`'s
cells, the compositor of `⊗`) between the parallel 1-cells `L_I ⊗ U_Z` and `R_I ⊗ U_Z` at words in `I` and `Z`, so they are
images of parallel 2-cells of the free MONOIDAL bicategory `F{x}` on one generating 0-cell under the strict monoidal
homomorphism `x ↦ Z`, and agree by Gurski's Coherence for monoidal bicategories II (`gurski_thm_coherence_monoidal_bicategories_II`,
`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex` l. 1332-1364: the hom-categories of `F{x}` are contractible;
stated in `Cattrace.Bicategory.Monoidal.Weak.CoherenceII` as `Cattrace.FreeMonoidalBicategoryOne.coherence_II_unique`, a named
`sorry` resting on Coherence I = `gurski_thm_coherence_gray_monoid`, blocked, Gurski's book not in `literature/`). In Lean:
write each side as `eval₂ Z t` for a raw term `t : Hom₂ f g` of `F{x}` at the words `x`, `I` — the generators are typed at the
class fields' literal shapes and `eval₂ Z` unfolds by `rfl` through the class accessors and the plain definitions
`Bicategory.rightCancel`, `Iso.inv`, `whiskerLeftIso`: the left side is `eval₂ Z` of the vcomp of `leftTwoUnitor` (at `I, x`),
`whiskerLeft (assoc I I x)` of the raw `(θ₁^x)⁻¹` (`rightUnitorInv`, `lunitUnit`, `associatorInv`, `lunitNatInv` at `lunit x`,
`associator`, `lunitUnitInv`, `rightUnitor`) and `middleTwoUnitorInv` (at `I, x`); the right side `eval₂ Z` of `tensor₂ (raw υ_I)
(id (id x))` with the raw `υ_I` of `unitorsAgree_eq` (`leftUnitorInv`, `runitCounitInv`, `associator`, `whiskerLeft` of
`runitNatInv`, `leftTwoUnitor`, `whiskerLeft` of the raw `θ₁⁻¹`, `middleTwoUnitorInv`, `runitNat`, `associatorInv`,
`runitCounit`, `leftUnitor`); the nesting of `vcomp` follows the bracketing of `≫` and every inverse is a structure inverse
(`.inv`, `.symm`), as the CoherenceII node's caution says; then `exact coherence_II_unique Z rawLHS rawRHS`. Estimate: 1 hand-day
as an instance.

*Step 9 (the quasistrict check; no twin exists).* Under GM1-GM3 (`coord/changes/quasistrict.md`) `λ_{I,Z}` is the cast
`isCast_leftTwoUnitor`, `μ_{I,Z}` the cast `isCast_middleTwoUnitor`, `L_{L_Z}` the cast `isCast_lunitNat` and its right
cancellation `θ₁^Z` a cast (cancellation of casts along an equivalence with cast unit/counit), whiskering and vertical
composition of casts are casts, so `θ₂^Z` is a cast; `υ_I` is the cast `isCast_unitorsAgreeIso` and `υ_I ⊗ U_Z` a cast by
`IsCastIso.tensor_map₂_prod`; two casts between the same 1-cells are equal (`IsCast.ext`, `lem_quasistrict_cast_calculus`) —
the recipe of the parked `ssn_rho_mu_upsilon`. So the quasistrict class carries the statement for free and no twin is needed:
this node is weak-class only. Mathlib: the 1-categorical analogues are `MonoidalCategory.leftUnitor_whiskerRight`,
`triangle_assoc_comp_right`, `unitors_equal` (equalities, empty here); `Bicategory.unitors_equal` concerns the bicategory's own
unit 1-cell; no monoidal bicategory in Mathlib. USERS (prose): `lem_syllepsis_unit_left_weak`, region (B4) (the left-hand
`λ/μ` comparison at `(I, Z)` of the dressing match), with the mirror as the sibling input of the same region. ∎ -/
theorem unit_identity_lambda_mu_upsilon (Z : B) :
    (leftTwoUnitor (unitObj B) Z).hom ≫
        assoc (unitObj B) (unitObj B) Z ◁
          (Bicategory.rightCancelIso (e := lunit Z) (e' := lunitInv Z)
            (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Z) (lunitNat (lunit Z))).inv ≫
        (middleTwoUnitor (unitObj B) Z).inv =
      (tensorFun B).map₂ ((unitorsAgree ×ₘ 𝟙 (𝟙 Z) :
        (lunit (unitObj B) ×ₘ 𝟙 Z) ⟶ (runit (unitObj B) ×ₘ 𝟙 Z))) := by
  have h1 := theta2_natural (lunit Z)
  rw [unit_identity_lambda_mu_upsilon_tensorUnit] at h1
  have h2 := unitorsAgree_tensor_natural (lunit Z)
  have h3 := (cancel_mono (whiskerNatRight (runitNat (𝟙 (unitObj B))) (lunit Z)).hom).mp (h1.trans h2.symm)
  exact (Bicategory.leftCancel_whiskerLeft (unitUnitLunitCounit Z) _).symm.trans
    ((congrArg (Bicategory.leftCancel (unitUnitLunitCounit Z)) h3).trans
      (Bicategory.leftCancel_whiskerLeft _ _))

end Cattrace.MonoidalBicategory
