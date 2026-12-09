import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop

/-!
# The unit identity `λ_{Z,I} / ρ_{I,Z}` at the triple `(I, Z, I)`: the naturality cell `R_{L_Z}` is a pasting of the two 2-unitors

DAG node `lem_unit_identity_lambda_rho_naturality` (created 2026-11-17 by the G1 stage-1 hand SU2 as the third unit identity of the
direct route of `lem_syllepsis_unit_left_weak`, region B4b; the lead wrote the node). Stated over a monoidal bicategory in the FULLY
WEAK sense of Stay (`Cattrace.MonoidalBicategoryWeak`, DAG node `def_monoidal_bicategory_weak`; Campbell–Ponto, Definition 6.3,
`literature/iterated_traces-src/iterated_traces.tex` lines 961-983, as it recalls Stay, *Compact closed bicategories*,
`literature/stay-compact-closed-bicategories/src/ccb.tex` lines 690-1103; the human's direction of 2026-11-11, `SETUP.md`), where the
associator `a`, the unitors `L`, `R` with their pseudonaturality 2-cells and the 2-unitors `λ`, `μ`, `ρ` are GENUINE cells. No
document states it (the agent's statement; Stay's 2-unitors `ccb.tex` lines 841-875 and unit equations (U1)-(U4) lines 876-1103 are
its ingredients); its 1-categorical shadow is the naturality of `ρ` at `λ_Z`, `ρ_Z ∘ (λ_Z ⊗ 1) = λ_Z ∘ ρ_{1⊗Z}` (Mathlib
`MonoidalCategory.rightUnitor_naturality`). The siblings on the other two 1-cell shapes are `lem_unit_identity_rho_mu_upsilon_weak`
(`ρ_{Z,I} / μ_{Z,I}` through `υ_I`) and `lem_unit_identity_lambda_mu_upsilon` (`λ_{I,Z} / μ_{I,Z}` through `υ_I`); this one needs no `υ_I`.
Weak-class only: in the quasistrict class every cell is a cast and the identity is `IsCast.ext`, so no `_weak` twin exists.

## The statement (`unit_identity_lambda_rho_naturality`)

Let `I := unitObj B` and `Z` any 0-cell. CLAIM:

  `(λ_{Z,I} ▷ R_Z) ; a° ; (a_{I,Z,I} ◁ L_{R_Z}⁻¹) ; a°⁻¹ ; (ρ_{I,Z}⁻¹ ▷ L_Z) = R_{L_Z}`

as 2-cells `(L_Z ⊗ U_I) ⊙ R_Z ⟹ R_{I⊗Z} ⊙ L_Z` of `B((I ⊗ Z) ⊗ I, Z)`, where `λ_{Z,I} = leftTwoUnitor Z I : L_Z ⊗ U_I ≅ a_{I,Z,I} ⊙ L_{Z⊗I}`,
`ρ_{I,Z} = rightTwoUnitor I Z : R_{I⊗Z} ≅ a_{I,Z,I} ⊙ (U_I ⊗ R_Z)` (`def_monoidal_bicategory_weak` (D8)), `L_{R_Z} = lunitNat (runit Z) :
(U_I ⊗ R_Z) ⊙ L_Z ≅ L_{Z⊗I} ⊙ R_Z` and `R_{L_Z} = runitNat (lunit Z) : (L_Z ⊗ U_I) ⊙ R_Z ≅ R_{I⊗Z} ⊙ L_Z` are the pseudonaturality 2-cells of
`L` at `R_Z` and of `R` at `L_Z`, and `a°` is the associator of `B`. Both sides are invertible. In words: the pseudonaturality cell of `R` at
`L_Z` is the pasting, across `a_{I,Z,I}`, of the left 2-unitor at `(Z, I)`, the pseudonaturality cell of `L` at `R_Z`, and the right 2-unitor
at `(I, Z)` read backwards. CONSUMER: `lem_syllepsis_unit_left_weak` region B4b (the pair `ρ_{I,Z}` at `Φ4` of `braidUnitUPhiIso` against
`λ_{Z,I}` at `Φ4'` of `braidUnitZetaPhiIso`, with `L_{R_Z}` the second factor of `L_{b⊙R_Z}` in `braidUnitUPsi` and `R_{L_Z}` the second factor
of `R_{b'⊙L_Z}` in `braidUnitZetaPsi`); through it `lem_syllepsis_unit_unit_weak` at `Z = I`.

## Proof — PROVED (2026-11-17 19:27Z) from G3's landed unit loop (L0)

`leftTwoUnitor_rightTwoUnitor_loop (r : B)` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop`, G3 worker a450e, 2026-10-26, item (β);
weak-bound since the in-place set of 2026-11-15; standard axioms) is this identity solved for the identity 2-cell:
`(λ_{r,I}⁻¹ ▷ R_r) ; R_{L_r} ; (ρ_{I,r} ▷ L_r) ; a° ; (a ◁ L_{R_r}) ; a°⁻¹ = 𝟙`. Its proof there is the Kelly lift on the LEFT: `U_I ⊗ −` is faithful on
2-cells (`tensorLeft_unit_map₂_injective`), the `U_I ⊗ −`-whiskered loop `WL0_setup r` follows from (U2) `unit_XIZW I r I` and (U4) `unit_XYZI I I r`
sharing the pentagonator `π_{I,I,r,I}`, the modification axioms of `ρ` at `(U_I, L_r)`, `(R_I, U_r)` and of `μ` at `(U_I, R_r)`, and the naturality
of `R` at `μ_{I,r}`, under a prefix cancelled along the counits of `a` (`L0_composite r`). The theorem below is the loop solved for `R_{L_Z}`
(the pattern of `runitNat_runit_eq_middleTwoUnitor`'s `h2`, G2 hand et, at `Z = I`). The steps below (G1 hand SU2, 2026-11-17) are the MIRROR
derivation, the Kelly lift on the RIGHT from (U1) and (U3) at `(I, Z, I, I)`; its first region is proved in
`lean/.sandbox/G1/direct_plans/SU2/Cattrace/Bicategory/Monoidal/KellyLiftT3Probe.lean` (`kelly_K`) and the rest is on paper (`PAPER_T3.md`); kept as the
node's record of the method, not needed for the proof.

*Step 1 (setting and the guide).* Write `Θ_Z` for the left side. In a monoidal category the right triangle gives `ρ_{1⊗Z} = α ∘ (1 ⊗ ρ_Z)`,
the left triangle `λ_Z ⊗ 1 = λ_{Z⊗1} ∘ α`, and the naturality of `λ` at `ρ_Z` gives `ρ_Z ∘ λ_{Z⊗1} = λ_Z ∘ (1 ⊗ ρ_Z)`, whence
`ρ_Z ∘ (λ_Z ⊗ 1) = λ_Z ∘ ρ_{1⊗Z}`, the naturality of `ρ` at `λ_Z`. One dimension up the two triangles and the two naturalities are data,
tied to each other only through `μ` and the pentagonator by Stay's unit equations, so the derivation goes through the quadruple `(I, Z, I, I)`.

*Step 2 (apply `− ⊗ U_I`).* `− ⊗ U_I` is injective on 2-cells (`eq_of_tensorRightHom₁₁_eq` of `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak`,
region B0 of `lem_syllepsis_unit_left_weak`; equivalently the cancellation along the equivalence `R_Z` after `runitNat_natural₂`,
`lem_whisker_cancel_equivalence_section`), so it suffices to prove `Θ_Z ⊗ U_I = R_{L_Z} ⊗ U_I` up to the tensorator `χ` of `− ⊗ I`
(`def_tensor_with_0_cell`, `tensorRightIso₁₂`); the tensored 2-unitors `λ_{Z,I} ⊗ U_I`, `ρ_{I,Z} ⊗ U_I` are the cells Stay's unit equations
carry at `(I, Z, I, I)`.

*Step 3 ((U1) at `(I, Z, I, I)`: `unit_IYZW Z I I`, Stay l. 879-947).* Both sides are 2-cells `(a_{I,Z,I} ⊗ I) ⊙ a_{I,Z⊗I,I} ⊙ (I ⊗ a_{Z,I,I}) ⊙
L_{Z⊗(I⊗I)} ⟹ a_{I⊗Z,I,I} ⊙ (L_Z ⊗ (I ⊗ I))`; left `π_{I,Z,I,I} ▷ L ; a ◁ λ_{Z,I⊗I}⁻¹`; right `L_{a_{Z,I,I}}`, `λ_{Z⊗I,I}⁻¹ ▷ a`, `(λ_{Z,I}⁻¹ ⊗ I) ▷ a`,
`a_{(L_Z,U_I,U_I)} ; tensorIdRight`. It carries `λ_{Z,I} ⊗ U_I`, the doubled-unit forms `λ_{Z⊗I,I}`, `λ_{Z,I⊗I}`, `L_{a_{Z,I,I}}` and `π_{I,Z,I,I}`.

*Step 4 ((U3) at `(I, Z, I, I)`: `unit_XYIW I Z I`, Stay l. 1003-1055).* Both sides `(a_{I,Z,I} ⊗ I) ⊙ a_{I,Z⊗I,I} ⊙ (I ⊗ (R_Z ⊗ I)) ⟹
a_{I⊗Z,I,I} ⊙ a_{I,Z,I⊗I} ⊙ (I ⊗ (Z ⊗ L_I))`; left `I ⊗ μ_{Z,I}`, `π_{I,Z,I,I} ▷ (I ⊗ (Z ⊗ L_I))`; right `a_{(U_I,R_Z,U_I)}⁻¹`, `(ρ_{I,Z}⁻¹ ⊗ I) ▷ a`,
`μ_{I⊗Z,I} ▷ a`, `tensorIdLeft⁻¹ ▷ a ; a_{(U_I,U_Z,L_I)}`. It carries `ρ_{I,Z} ⊗ U_I`, `I ⊗ μ_{Z,I}`, `μ_{I⊗Z,I}` and the SAME `π_{I,Z,I,I}`.

*Step 5 (eliminate the pentagonator).* The two whiskerings of `π_{I,Z,I,I}`, by `L_{Z⊗(I⊗I)}` and by `I ⊗ (Z ⊗ L_I)`, are related by the
pseudonaturality cell `L_{Z⊗L_I} : (I ⊗ (Z ⊗ L_I)) ⊙ L_{Z⊗I} ≅ L_{Z⊗(I⊗I)} ⊙ (Z ⊗ L_I)`: whisker (U1) by `Z ⊗ L_I` and (U3) by `L_{Z⊗I}` on the right,
exchange `π` with `L_{Z⊗L_I}` (the interchange law: `π` acts on the `a`-factors, `L_{Z⊗L_I}` on the last) and equate: the identity (K), among
`λ_{Z,I} ⊗ U_I`, `ρ_{I,Z} ⊗ U_I`, `λ_{Z⊗I,I}`, `λ_{Z,I⊗I}`, `L_{a_{Z,I,I}}`, `I ⊗ μ_{Z,I}`, `μ_{I⊗Z,I}`, `L_{Z⊗L_I}`, the naturality cells of `a` and the
constraints of `⊗`, with no pentagonator — Kelly's "apply `− ⊗ 1` to the pentagon" one dimension up.

*Step 6 (remove the doubled units).* (R1) `λ_{Z⊗I,I} ⇝ λ_{Z,I}` by `leftTwoUnitor_naturality` at `(R_Z, U_I) : (Z⊗I, I) → (Z, I)`, whose source cell is
`L_{R_Z} ⊗ U_I` (where `L_{R_Z}` enters) and target `a_{(U_I,R_Z,U_I)} ; L_{R_Z ⊗ U_I}`. (R2) `μ_{I⊗Z,I} ⇝ μ_{Z,I}` by `middleTwoUnitor_naturality` at
`(L_Z, U_I) : (I⊗Z, I) → (Z, I)`, source `R_{L_Z} ⊗ U_I` (where `R_{L_Z}` enters), target `a_{(L_Z,U_I,U_I)} ; (L_Z ⊗ L_{U_I})`. (R3) `λ_{Z,I⊗I} ⇝ λ_{Z,I}`
by `leftTwoUnitor_naturality` at `(U_Z, L_I)`. (R4) `I ⊗ μ_{Z,I} ⇝ μ_{Z,I}` by the pseudonaturality of `L` in 2-cells at `μ_{Z,I}`
(`lunitNat_natural₂`) with `naturality_comp` of `L` at `a_{Z,I,I} ⊙ (Z ⊗ L_I)`, whose first factor `L_{a_{Z,I,I}}` is the cell (U1) carries.
(R5) the `a`-cells and `L_{Z⊗L_I}`: `naturality_comp`, `naturality_naturality`, `naturality_id` of `a`, `L`, `R` and the constraints `χ`, `ι` of `⊗`.
After (R1)-(R5), (K) reads `Θ_Z ⊗ U_I = R_{L_Z} ⊗ U_I` up to common invertible cells, PROVIDED the two occurrences of `μ_{Z,I}` (from (U3)'s
`I ⊗ μ_{Z,I}` via (R4) and from (R2)'s target) cancel — not verified by reading.

*Step 7 (cancel `− ⊗ U_I`).* Step 2 gives `Θ_Z = R_{L_Z}`. STATUS: every step an instance of a named axiom or landed lemma; the assembly is the
risk (estimate 4-10 hand-days, risk high: G3's by-hand attempt on the ρ-side sibling left a residual). A paper derivation comes first.

*Step 8 (fallback).* Both sides are `eval₂ Z` of raw `Hom₂` terms of the free monoidal bicategory `F{x}` (`Cattrace.Bicategory.Monoidal.Weak.CoherenceII`),
so `coherence_II_unique Z side1 side2` closes it in one line, resting on the named `sorry` of `gurski_thm_coherence_monoidal_bicategories_II`
(blocked class) — NOT sorry-free; the two siblings are proved this way.

Conventions as in `Cattrace.Bicategory.Monoidal.UnitorsAgree`: `assoc X Y Z = a_{X,Y,Z}`, `lunit X = L_X`, `runit X = R_X`, `lunitNat f = L_f`,
`runitNat f = R_f` (Mathlib's direction `F f ⊙ σ ≅ σ ⊙ G f`), `leftTwoUnitor X Y = λ_{X,Y}`, `rightTwoUnitor X Y = ρ_{X,Y}`; composition
diagrammatic, `◁`, `▷` the whiskerings, `α_` the associator of `B`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The unit identity `λ_{Z,I} / ρ_{I,Z}` at `(I, Z, I)`, over the fully weak class** (DAG node `lem_unit_identity_lambda_rho_naturality`):
for every 0-cell `Z` of a monoidal bicategory `B` in Stay's fully weak sense,

  `(λ_{Z,I} ▷ R_Z) ; a° ; (a_{I,Z,I} ◁ L_{R_Z}⁻¹) ; a°⁻¹ ; (ρ_{I,Z}⁻¹ ▷ L_Z) = R_{L_Z}`

as 2-cells `(L_Z ⊗ U_I) ⊙ R_Z ⟹ R_{I⊗Z} ⊙ L_Z`, where `λ_{Z,I} = leftTwoUnitor Z I`, `ρ_{I,Z} = rightTwoUnitor I Z`
(`def_monoidal_bicategory_weak` (D8)), `L_{R_Z} = lunitNat (runit Z)` and `R_{L_Z} = runitNat (lunit Z)` are the pseudonaturality 2-cells of the
unitors. Both sides are invertible. The naturality of `ρ` at `λ_Z` one dimension up; no document states it (the agent's statement; Stay's
2-unitors `ccb.tex` lines 841-875 and unit equations (U1)-(U4) lines 876-1103 are its ingredients). PROOF: the module docstring, steps 1-7
(the direct Kelly-type derivation from (U1) and (U3) at `(I, Z, I, I)` with the pentagonator eliminated, the modification axioms of `λ`, `μ` at
`(R_Z, U_I)`, `(L_Z, U_I)`, `(U_Z, L_I)`, the pseudonaturality of `L`, `R`, `a`, and the cancellation of `− ⊗ U_I` by `eq_of_tensorRightHom₁₁_eq`);
step 8 was the Coherence-II fallback. PROVED from G3's landed unit loop `leftTwoUnitor_rightTwoUnitor_loop Z` (SlotUnitForms.UnitLoop), which is
this identity solved for `𝟙`; standard axioms. -/
theorem unit_identity_lambda_rho_naturality (Z : B) :
    (leftTwoUnitor Z (unitObj B)).hom ▷ runit Z ≫
        (α_ (assoc (unitObj B) Z (unitObj B)) (lunit (Z ⊗ unitObj B)) (runit Z)).hom ≫
        assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).inv ≫
        (α_ (assoc (unitObj B) Z (unitObj B)) (𝟙 (unitObj B) ⊗ₘ runit Z) (lunit Z)).inv ≫
        (rightTwoUnitor (unitObj B) Z).inv ▷ lunit Z =
      (runitNat (lunit Z)).hom := by
  -- G3's unit loop (L0), `leftTwoUnitor_rightTwoUnitor_loop Z` (SlotUnitForms.UnitLoop, weak-bound, proved from (U2), (U4) at
  -- (I, I, Z, I) by the Kelly lift on the left): `λ⁻¹ ▷ R_Z ; R_{L_Z} ; ρ ▷ L_Z ; a° ; a ◁ L_{R_Z} ; a°⁻¹ = 𝟙`, solved for `R_{L_Z}`.
  have h := leftTwoUnitor_rightTwoUnitor_loop (B := B) Z
  rw [← cancel_epi ((leftTwoUnitor Z (unitObj B)).inv ▷ runit Z), inv_hom_whiskerRight_assoc,
    ← cancel_mono ((rightTwoUnitor (unitObj B) Z).hom ▷ lunit Z ≫ (α_ _ _ _).hom ≫
      assoc (unitObj B) Z (unitObj B) ◁ (lunitNat (runit Z)).hom ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc]
  rw [h]
  simp

end Cattrace.MonoidalBicategory
