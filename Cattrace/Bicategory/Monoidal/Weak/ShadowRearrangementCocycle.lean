import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockComposites
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockOpeningsAgree
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose

/-!
# The cocycle of the lower rearrangement over a fully weak symmetric monoidal bicategory

DAG node `lem_shadow_rearrangement_cocycle_lower_weak`, the weak twin of `lem_shadow_rearrangement_cocycle_lower`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementCocycle`): the same statement over `Cattrace.SymmetricMonoidalBicategoryWeak`,
the fully weak symmetric monoidal bicategory of Definitions 6.3 and 6.10 as the paper recalls them (Stay's;
`coord/changes/weak_classes.md`), every constraint a genuine cell. Source as for the quasistrict node: Campbell–Ponto,
*Iterated traces in 2-categories and Lefschetz theorems*, proof of Proposition 6.11, Figure `fig:shadow_isomorphism_assoc`
(`literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`; PDF Figure 6.14, p. 21), the three unlabeled arrows `γ`
between the nodes `C1 → B1 → B2` and `C1 → B2` ("All regions in these diagram commute by the naturality of the monoidal
symmetry map and the unit maps", line 1111); this region is not a naturality.

For lower shadow data `dR, dS, dP` (`Cattrace.ShadowDatum .lower`, `Cattrace.Paper.ShadowEitherSide`) of the 0-cells
`R, S, P` and 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R`, with `Sh = shadowFunctor`, `T = ShadowDatum.T` and the lower
rearrangement `γ = gammaLower = κ ≪≫ σ ≪≫ κ⁻¹` (`Cattrace.Bicategory.Monoidal.ShadowRearrangement`), the CLAIM is

  `γ_{M⊙(T_S⊙N), Q} = Sh_R(a°₁) ; γ_{M, N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ_{N, Q⊙(T_R⊙M)} ; Sh_P(a°₃)`

as 2-cells `Sh_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)) ⇒ Sh_P(Q ⊙ (T_R ⊙ (M ⊙ (T_S ⊙ N))))` (`gammaLower_cocycle_weak`), where `Sh_{A_j}(a°_j)`
is the fixed composite of associators of `⊙` inside `Sh`, `a°_{f_j, T⊙f_{j+1}, T⊙f_{j+2}} ; (f_j ◁ a°_{T, f_{j+1}, T⊙f_{j+2}})`, the
`closedAssoc` of `Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace` (any two agree, `mathlib_bicategory_coherence`), with sources
and targets `closedForm dR dS dP M N Q`, `closedForm' dP dR dS Q M N`. Text and proof are those of the quasistrict module, which use
no normalization field: the data modules imported here are the library's, generalized in place to the weak classes
(`coord/changes/weak_generalization.md`), and the two residues are the weak twins `lem_shadow_three_block_openings_agree_lower_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockOpeningsAgree`, (O)) and `lem_shadow_three_block_swaps_compose_lower_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose`, (Σ)), where the whole weak content of the hexagon axiom sits (the
quasistrict residues are closed by cast erasure, which does not exist over weak `B`, SETUP.md direction 3). OVER WEAK `B`: the cells of
`κ`, `σ`, `ω` are genuine tensorators, unit constraints, pseudonaturality 2-cells of `a`, `L`, `R`, `b`, the modifications `π`, `λ`,
`μ`, `ρ`, `υ_I`, the unit cells and `Θ` with its syllepsis components; (O) is a coherence identity of the monoidal structure and (Σ) the
place where the full twists are cancelled by the syllepsis. Declarations carry the suffix `_weak` because the quasistrict module declares
the same names in this namespace and both chains are reached from the targets. Composition is diagrammatic (`f ≫ g` is the paper's
`f ⊙ g`, `α ≫ β` is "`α` then `β`").

Proof version (2026-11-14): `gammaLower_cocycle_weak` is proved from `swapsCompose_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose`) and `openingsAgree_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockOpeningsAgree`), both named sorries until the human's decision on
their (Σ)/(O) residue instances; design `CANONICAL_FORMS.md` v3.4 FINAL, md5 aab8048ce7f141db0ef645c1451a1a36.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- **The cocycle of `γ` over a fully weak symmetric monoidal bicategory** (DAG node
`lem_shadow_rearrangement_cocycle_lower_weak`): `γ_{M⊙(T_S⊙N),Q} = Sh_R(a°₁) ; γ_{M,N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ_{N,Q⊙(T_R⊙M)} ;
Sh_P(a°₃)` as 2-cells `Cl_1 ⇒ Cl'_3`. **Proof (the node's seven steps; every cell genuine over weak `B`).** Indices modulo 3,
`(A₁,A₂,A₃) = (R,S,P)`, `(f₁,f₂,f₃) = (M,N,Q)`.
1. *Unfolding* (`gammaLower_eq`, `κ ; σ ; κ⁻¹`, by `rfl`): `LHS = κ^{(a)}_1 ; σ^{top}_1 ; (κ^{(b)}_3)⁻¹` with
   `κ^{(a)}_1 = kappaTop dR dS dP M N Q`, `σ^{top}_1 = sigmaTop dR dS dP M N Q`, `κ^{(b)}_3 = kappaBot dP dR dS Q M N`;
   `RHS = Sh_R(a°₁) ; κ^{(b)}_1 ; σ^{bot}_1 ; (κ^{(a)}_2)⁻¹ ; Sh_S(a°₂) ; κ^{(b)}_2 ; σ^{bot}_2 ; (κ^{(a)}_3)⁻¹ ; Sh_P(a°₃)`; the `Sh(a°)`
   are the three `closedAssoc`. The cells of `κ`, `σ` are genuine: tensorators and unit constraints, `L_{(−)}`, `λ`, `R_{(−)}`, `ρ`,
   `b_{(φ,U)}`, `υ_I`, `a`, `a^•`, `π`, `η_a`, `ε_a`, the unit cells, `b`'s pseudonaturality 2-cells and `Θ` with its syllepsis
   components.
2. *The fully opened form*: the three-block necklaces `Φ_3^{[j]} = necklaceThree`, the partial openings `ω^{top}_j = omegaTop`,
   `ω^{bot}_j = omegaBot` (cells (w1)-(w5), genuine), the full openings `κ3^{(a)}_j := κ^{(a)}_j ; ω^{top}_j = kappa3Top`,
   `κ3^{(b)}_j := Sh(a°_j) ; κ^{(b)}_j ; ω^{bot}_j = kappa3Bot : Cl_j ⇒ Φ_3^{[j]}` and the transported swaps `Σ^{top}_j = sigmaThreeTop`,
   `Σ^{bot}_j = sigmaThreeBot`; all invertible.
3. *(O)* `κ3^{(a)}_j = κ3^{(b)}_j =: κ3_j` for `j = 1, 2, 3`: `lem_shadow_three_block_openings_agree_lower_weak`, over weak `B` a
   coherence identity of the monoidal structure (instance (O) of `lem_three_block_cyclic_shift_compat_weak`).
4. *(Σ)* `Σ^{top}_1 = Σ^{bot}_1 ; Σ^{bot}_2`: `lem_shadow_three_block_swaps_compose_lower_weak`, where the full twists are cancelled by
   the syllepsis `ν` (inside `Ξ` at each level and inside the three `Θ`; instance (Σ) of the same node).
5. `LHS = κ3^{(a)}_1 ; Σ^{top}_1 ; (κ3^{(b)}_3)⁻¹ ; Sh_P(a°₃) = κ3_1 ; Σ^{top}_1 ; κ3_3⁻¹ ; Sh_P(a°₃)` by (O).
6. `RHS = κ3^{(b)}_1 ; Σ^{bot}_1 ; (κ3^{(a)}_2)⁻¹ ; κ3^{(b)}_2 ; Σ^{bot}_2 ; (κ3^{(a)}_3)⁻¹ ; Sh_P(a°₃) = κ3_1 ; Σ^{bot}_1 ; Σ^{bot}_2 ; κ3_3⁻¹ ;
   Sh_P(a°₃)` by (O) at `j = 1, 2, 3`.
7. By (Σ) the two right sides coincide. Laws beyond (O), (Σ): associativity of `≫` and the calculus of inverses in `B(I, I)`.
   The proof text is the quasistrict module's, with the residues taken from the weak twins. 

**Proof version (2026-11-14).** Proved from `swapsCompose_weak` (`Weak.ShadowThreeBlockSwapsCompose`, (Σ)) and
`openingsAgree_weak` (`Weak.ShadowThreeBlockOpeningsAgree`, (O) at `j = 1, 2, 3`), both named sorries until the human's
decision on their residue instances (design `CANONICAL_FORMS.md` v3.4 FINAL, md5 aab8048ce7f141db0ef645c1451a1a36): the
three `γ` are unfolded by `rfl`, (O) is put in the three forms `k1`, `k2`, `k3` by the calculus of inverses, (Σ) is unfolded
through `sigmaThreeTop`, `sigmaThreeBot`, and both sides meet in the fully opened form (`Category.assoc`,
`Iso.hom_inv_id_assoc`, `reassoc_of%`). -/
theorem gammaLower_cocycle_weak :
    (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (closedAssoc dR dS dP M N Q).hom ≫ (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (closedAssoc dS dP dR N Q M).hom ≫ (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
        (closedAssoc dP dR dS Q M N).hom := by
  -- step 1: the three `γ` unfolded (`gammaLower_eq`) in the names of the three-block necklace
  have e1 : (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (kappaTop dR dS dP M N Q).hom ≫ (sigmaTop dR dS dP M N Q).hom ≫
        (kappaBot dP dR dS Q M N).inv := rfl
  have e2 : (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom =
      (kappaBot dR dS dP M N Q).hom ≫ (sigmaBot dR dS dP M N Q).hom ≫
        (kappaTop dS dP dR N Q M).inv := rfl
  have e3 : (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom =
      (kappaBot dS dP dR N Q M).hom ≫ (sigmaBot dS dP dR N Q M).hom ≫
        (kappaTop dP dR dS Q M N).inv := rfl
  -- steps 3, 4: (O) at `j = 1, 2, 3` and (Σ), from the weak twins
  have h1 := openingsAgree_weak dR dS dP M N Q
  have h2 := openingsAgree_weak dS dP dR N Q M
  have h3 := openingsAgree_weak dP dR dS Q M N
  have hSig := swapsCompose_weak dR dS dP M N Q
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
  -- steps 5-7: both sides through the fully opened form, (Σ), cancellation of the `ω`
  rw [e1, e2, e3, k1, k3]
  simp only [Category.assoc]
  rw [reassoc_of% hSig, k2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The cocycle as an equality of isomorphisms `Cl_1 ≅ Cl'_3`: `Iso.ext` of `gammaLower_cocycle_weak`. -/
theorem gammaLower_cocycle_iso_weak :
    gammaLower dR dP (M ≫ (dS.T ≫ N)) Q =
      closedAssoc dR dS dP M N Q ≪≫ gammaLower dR dS M (N ≫ (dP.T ≫ Q)) ≪≫
        closedAssoc dS dP dR N Q M ≪≫ gammaLower dS dP N (Q ≫ (dR.T ≫ M)) ≪≫
        closedAssoc dP dR dS Q M N :=
  Iso.ext (by rw [gammaLower_cocycle_weak dR dS dP M N Q]; simp only [Iso.trans_hom])

/-- Both sides of the claim are 2-cells `closedForm dR dS dP M N Q ⟶ closedForm' dP dR dS Q M N` (`C1 ⇒ B2` rebracketed). -/
example : closedForm dR dS dP M N Q ⟶ closedForm' dP dR dS Q M N :=
  (gammaLower dR dP (M ≫ (dS.T ≫ N)) Q).hom

example : closedForm dR dS dP M N Q ⟶ closedForm' dP dR dS Q M N :=
  (closedAssoc dR dS dP M N Q).hom ≫ (gammaLower dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
    (closedAssoc dS dP dR N Q M).hom ≫ (gammaLower dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
    (closedAssoc dP dR dS Q M N).hom

end ShadowDatum

end Cattrace
