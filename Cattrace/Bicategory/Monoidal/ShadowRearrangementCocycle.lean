import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockComposites
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningsAgree
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose

/-!
# The cocycle of the lower rearrangement (the triangle of `γ`'s in Figure 6.14)

DAG node `lem_shadow_rearrangement_cocycle_lower` (lower side of `lem_shadow_rearrangement_cocycle`):
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of Proposition 6.11,
Figure `fig:shadow_isomorphism_assoc` (`literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`;
PDF Figure 6.14, p. 21), the three unlabeled arrows `γ` between the nodes `C1 → B1 → B2` and `C1 → B2`,
of which the paper says only "All regions in these diagram commute by the naturality of the monoidal
symmetry map and the unit maps" (line 1111); this region is not a naturality.

For lower shadow data `dR, dS, dP` (`Cattrace.ShadowDatum .lower`, `Cattrace.Paper.ShadowEitherSide`) of the
0-cells `R, S, P` and 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R`, with `Sh = shadowFunctor`, `T = ShadowDatum.T`
and the lower rearrangement `γ = gammaLower` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`,
`κ ≪≫ σ ≪≫ κ⁻¹`), the claim is

  `γ_{M⊙(T_S⊙N), Q} = Sh_R(a°₁) ; γ_{M, N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ_{N, Q⊙(T_R⊙M)} ; Sh_P(a°₃)`

as 2-cells `Sh_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)) ⇒ Sh_P(Q ⊙ (T_R ⊙ (M ⊙ (T_S ⊙ N))))`, where `Sh_{A_j}(a°_j)` is the
fixed composite of associators of `⊙` inside `Sh` rebracketing `Cl_j = Sh((f_j ⊙ (T ⊙ f_{j+1})) ⊙ (T ⊙ f_{j+2}))`
to `Cl'_j = Sh(f_j ⊙ (T ⊙ (f_{j+1} ⊙ (T ⊙ f_{j+2}))))`: `a°_{f_j, T⊙f_{j+1}, T⊙f_{j+2}} ; (f_j ◁ a°_{T, f_{j+1}, T⊙f_{j+2}})`,
the `closedAssoc` of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace` (any two agree,
`mathlib_bicategory_coherence`). The sources and targets are that module's `closedForm`, `closedForm'`:
`Cl_1 = closedForm dR dS dP M N Q`, `Cl'_3 = closedForm' dP dR dS Q M N`. Composition is diagrammatic
(`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is "`α` then `β`"). The proof is `sorry` (stage 2); the node's seven
steps are in the docstring of `gammaLower_cocycle`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- **The cocycle of `γ`** (DAG node `lem_shadow_rearrangement_cocycle_lower`):
`γ_{M⊙(T_S⊙N),Q} = Sh_R(a°₁) ; γ_{M,N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ_{N,Q⊙(T_R⊙M)} ; Sh_P(a°₃)` as 2-cells
`Cl_1 ⇒ Cl'_3`. **Proof (the node's seven steps; `sorry`, stage 2).** Indices modulo 3, `(A₁,A₂,A₃) = (R,S,P)`,
`(f₁,f₂,f₃) = (M,N,Q)`.
1. *Unfolding* (`gammaLower_eq`, `κ ; σ ; κ⁻¹`): `LHS = κ^{(a)}_1 ; σ^{top}_1 ; (κ^{(b)}_3)⁻¹` with
   `κ^{(a)}_1 = kappaTop dR dS dP M N Q`, `σ^{top}_1 = sigmaTop dR dS dP M N Q`, `κ^{(b)}_3 = kappaBot dP dR dS Q M N`;
   `RHS = Sh_R(a°₁) ; κ^{(b)}_1 ; σ^{bot}_1 ; (κ^{(a)}_2)⁻¹ ; Sh_S(a°₂) ; κ^{(b)}_2 ; σ^{bot}_2 ; (κ^{(a)}_3)⁻¹ ; Sh_P(a°₃)`
   (`kappaBot dR dS dP M N Q`, `sigmaBot dR dS dP M N Q`, `kappaTop dS dP dR N Q M`, `kappaBot dS dP dR N Q M`,
   `sigmaBot dS dP dR N Q M`, `kappaTop dP dR dS Q M N`; the `Sh(a°)` are the three `closedAssoc`).
2. *The fully opened form*: the three-block necklaces `Φ_3^{[j]} = necklaceThree` (at the three cyclic
   arguments), the partial openings `ω^{top}_j : Ψ^{top}_j ⇒ Φ_3^{[j]}`, `ω^{bot}_j : Ψ^{bot}_j ⇒ Φ_3^{[j]}` (cells
   (w1)-(w5) of `def_shadow_three_block_necklace_lower`; `Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening`,
   being written by the necklace worker), the full openings `κ3^{(a)}_j := κ^{(a)}_j ; ω^{top}_j`,
   `κ3^{(b)}_j := Sh(a°_j) ; κ^{(b)}_j ; ω^{bot}_j : Cl_j ⇒ Φ_3^{[j]}` and the transported swaps
   `Σ^{top}_j := (ω^{top}_j)⁻¹ ; σ^{top}_j ; ω^{bot}_{j+2}`, `Σ^{bot}_j := (ω^{bot}_j)⁻¹ ; σ^{bot}_j ; ω^{top}_{j+1}`; all invertible.
3. *(O)* `κ3^{(a)}_j = κ3^{(b)}_j =: κ3_j` for `j = 1, 2, 3` (`lem_shadow_three_block_openings_agree_lower`).
4. *(Σ)* `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2` (`lem_shadow_three_block_swaps_compose_lower`; the one place where
   the syllepsis enters beyond `lem_cyclic_shift_braiding_compat`).
5. `LHS = κ3^{(a)}_1 ; Σ^{top}_1 ; (κ3^{(b)}_3)⁻¹ ; Sh_P(a°₃)` (insert `ω ; ω⁻¹`, use `κ3^{(b)}_3 = Sh_P(a°₃) ; κ^{(b)}_3 ; ω^{bot}_3`)
   `= κ3_1 ; Σ^{top}_1 ; κ3_3⁻¹ ; Sh_P(a°₃)` by (O).
6. `RHS = κ3^{(b)}_1 ; Σ^{bot}_1 ; (κ3^{(a)}_2)⁻¹ ; κ3^{(b)}_2 ; Σ^{bot}_2 ; (κ3^{(a)}_3)⁻¹ ; Sh_P(a°₃) = κ3_1 ; Σ^{bot}_1 ; Σ^{bot}_2 ; κ3_3⁻¹ ; Sh_P(a°₃)`
   by (O) at `j = 1, 2, 3` (the middle pair cancels).
7. By (Σ) the two right sides coincide: `LHS = RHS`. Laws beyond (O), (Σ): associativity of `≫` and the calculus
   of inverses in `B(I, I)` (`Iso.hom_inv_id`, `Iso.inv_hom_id`, `Category.assoc`). -/
theorem gammaLower_cocycle :
    (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (closedAssoc dR dS dP M N Q).hom ≫ (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (closedAssoc dS dP dR N Q M).hom ≫ (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
        (closedAssoc dP dR dS Q M N).hom := by
  -- step 2: the three `γ` unfolded (`gammaLower_eq`) in the names of the three-block necklace
  have e1 : (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (kappaTop dR dS dP M N Q).hom ≫ (sigmaTop dR dS dP M N Q).hom ≫
        (kappaBot dP dR dS Q M N).inv := rfl
  have e2 : (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom =
      (kappaBot dR dS dP M N Q).hom ≫ (sigmaBot dR dS dP M N Q).hom ≫
        (kappaTop dS dP dR N Q M).inv := rfl
  have e3 : (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom =
      (kappaBot dS dP dR N Q M).hom ≫ (sigmaBot dS dP dR N Q M).hom ≫
        (kappaTop dP dR dS Q M N).inv := rfl
  -- steps 4, 5: (O) at `j = 1, 2, 3` and (Σ)
  have h1 := openingsAgree dR dS dP M N Q
  have h2 := openingsAgree dS dP dR N Q M
  have h3 := openingsAgree dP dR dS Q M N
  have hSig := swapsCompose dR dS dP M N Q
  simp only [sigmaThreeTop, sigmaThreeBot, Iso.trans_hom, Iso.symm_hom,
    Category.assoc] at hSig
  -- (O) in the three forms used: `κ^{(a)}_1`, `ω^{top}_2` and `(κ^{(b)}_3)⁻¹` through the other opening
  have k1 : (kappaTop dR dS dP M N Q).hom =
      ((closedAssoc dR dS dP M N Q).hom ≫ (kappaBot dR dS dP M N Q).hom ≫
        (omegaBot dR dS dP M N Q).hom) ≫ (omegaTop dR dS dP M N Q).inv :=
    (Iso.eq_comp_inv _).mpr h1
  have k2 : (omegaTop dS dP dR N Q M).hom =
      (kappaTop dS dP dR N Q M).inv ≫ (closedAssoc dS dP dR N Q M).hom ≫
        (kappaBot dS dP dR N Q M).hom ≫ (omegaBot dS dP dR N Q M).hom :=
    (Iso.eq_inv_comp _).mpr h2
  have h3' : (kappaBot dP dR dS Q M N).hom ≫ (omegaBot dP dR dS Q M N).hom =
      (closedAssoc dP dR dS Q M N).inv ≫ (kappaTop dP dR dS Q M N).hom ≫
        (omegaTop dP dR dS Q M N).hom :=
    (Iso.eq_inv_comp _).mpr h3.symm
  have k3 : (kappaBot dP dR dS Q M N).inv =
      (omegaBot dP dR dS Q M N).hom ≫ (omegaTop dP dR dS Q M N).inv ≫
        (kappaTop dP dR dS Q M N).inv ≫ (closedAssoc dP dR dS Q M N).hom := by
    apply Iso.inv_ext
    rw [← Category.assoc, h3']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  -- steps 6-8: both sides through the fully opened form, (Σ), cancellation of the `ω`
  rw [e1, e2, e3, k1, k3]
  simp only [Category.assoc]
  rw [reassoc_of% hSig, k2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The cocycle as an equality of isomorphisms `Cl_1 ≅ Cl'_3`: `Iso.ext` of `gammaLower_cocycle` (no further
`sorry`). -/
theorem gammaLower_cocycle_iso :
    gammaLower dR dP (M ≫ (dS.T ≫ N)) Q =
      closedAssoc dR dS dP M N Q ≪≫ gammaLower dR dS M (N ≫ (dP.T ≫ Q)) ≪≫
        closedAssoc dS dP dR N Q M ≪≫ gammaLower dS dP N (Q ≫ (dR.T ≫ M)) ≪≫
        closedAssoc dP dR dS Q M N :=
  Iso.ext (by rw [gammaLower_cocycle dR dS dP M N Q]; simp only [Iso.trans_hom])

/-- The two sides of the cocycle are 2-cells `Cl_1 ⇒ Cl'_3` of `B(I, I)` in the necklace module's names:
the source is `closedForm dR dS dP M N Q` (`C1`) and the target `closedForm' dP dR dS Q M N` (`B2` rebracketed). -/
example : closedForm dR dS dP M N Q ⟶ closedForm' dP dR dS Q M N :=
  (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom

example : closedForm dR dS dP M N Q ⟶ closedForm' dP dR dS Q M N :=
  (closedAssoc dR dS dP M N Q).hom ≫ (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
    (closedAssoc dS dP dR N Q M).hom ≫ (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
    (closedAssoc dP dR dS Q M N).hom

end ShadowDatum

end Cattrace
