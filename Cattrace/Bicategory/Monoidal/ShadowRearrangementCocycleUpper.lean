import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCompositesUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningsAgreeUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsComposeUpper

/-!
# The cocycle of the upper rearrangement (the triangle of `γ`'s in Figure 6.14, upper side)

DAG node `lem_shadow_rearrangement_cocycle_upper` (upper side of `lem_shadow_rearrangement_cocycle`):
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of Proposition 6.11,
Figure `fig:shadow_isomorphism_assoc` (`literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`;
PDF Figure 6.14, p. 21), the three unlabeled arrows `γ` between the nodes `C1 → B1 → B2` and `C1 → B2`,
of which the paper says only "All regions in these diagram commute by the naturality of the monoidal
symmetry map and the unit maps" (line 1111), read for the upper side (the data of Theorem 6.18's second shadow
`⟨⟨−⟩⟩`, braiding before `M`), which the paper does not draw. This module is G3's lower module
`Cattrace.Bicategory.Monoidal.ShadowRearrangementCocycle` read through the mirror dictionary of
`def_shadow_functor_either_side` and conjugated by the transport `β`, declaration by declaration.

For upper shadow data `dR, dS, dP` (`Cattrace.ShadowDatum .upper`, `Cattrace.Paper.ShadowEitherSide`) of the
0-cells `R, S, P` and 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R`, with the upper functor `Sh = shadowFunctor`
(`Sh_A(M) = C' ⊙ b_{A',A} ⊙ (M ⊗ U_{A'}) ⊙ E'`), the mirror functor `Sh° = mirrorShadowFunctor`
(`Sh°_A(M) = C' ⊙ (U_{A'} ⊗ M) ⊙ b_{A',A} ⊙ E'`), the transport `β = shadowTransportIso : Sh° ≅ Sh`, natural in `M`
(`shadowTransportIso_naturality`; `Cattrace.Paper.ShadowUpperTransport`, `def_shadow_functor_upper_transport`),
`T = ShadowDatum.T` and the rearrangements `γ° = gammaMirror = κ° ≪≫ σ° ≪≫ κ°⁻¹` on `Sh°` and
`γ^{up} = gammaUpper = β⁻¹ ≪≫ γ° ≪≫ β` on `Sh` (`Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper`,
`def_shadow_rearrangement_either_side_upper`), the CLAIM is

  `γ^{up}_{M⊙(T_S⊙N), Q} = Sh_R(a°₁) ; γ^{up}_{M, N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ^{up}_{N, Q⊙(T_R⊙M)} ; Sh_P(a°₃)`

as 2-cells `Sh_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)) ⇒ Sh_P(Q ⊙ (T_R ⊙ (M ⊙ (T_S ⊙ N))))` (`gammaUpper_cocycle`), where
`a°_j : W_j ⇒ W'_j` is the node's FIXED CHOICE of the rebracketing 2-cell of `B(A_j, A_j)`,
`a°_{f_j, T⊙f_{j+1}, T⊙f_{j+2}} ; (f_j ◁ a°_{T, f_{j+1}, T⊙f_{j+2}})`, from `W_j = (f_j ⊙ (T ⊙ f_{j+1})) ⊙ (T ⊙ f_{j+2})` to
`W'_j = f_j ⊙ (T ⊙ (f_{j+1} ⊙ (T ⊙ f_{j+2})))` — the same 2-cell as the lower side's `closedAssoc`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklace`), the mirror dictionary acting on the `⊗`-structure only
(any two composites of associators of `⊙` between `W_j` and `W'_j` agree, `mathlib_bicategory_coherence`);
`Sh_{A_j}(a°_j) = closedAssocUpper` (defined here, the upper functor applied to it) and `Sh°_{A_j}(a°_j) =
closedAssocMirror` (`ShadowThreeBlockNecklaceUpper`, the mirror functor applied to it). The sources and targets are
the closed forms `Cl_1 = closedFormUpper dR dS dP M N Q`, `Cl'_3 = closedFormUpper' dP dR dS Q M N` of the upper
functor and `Cl°_1 = closedFormMirror dR dS dP M N Q`, `Cl°'_3 = closedFormMirror' dP dR dS Q M N` of the mirror
functor, with `β_{W_j} = closedTransport : Cl°_j ≅ Cl_j`, `β_{W'_j} = closedTransport' : Cl°'_j ≅ Cl'_j`.

The node's step 1 reduces the claim to the MIRROR CLAIM on `Sh°`,

  `γ°_{M⊙(T_S⊙N), Q} = Sh°_R(a°₁) ; γ°_{M, N⊙(T_P⊙Q)} ; Sh°_S(a°₂) ; γ°_{N, Q⊙(T_R⊙M)} ; Sh°_P(a°₃)`

as 2-cells `Cl°_1 ⇒ Cl°'_3` (`gammaMirror_cocycle`, the one `sorry`; the lower claim read through the mirror
dictionary), by the naturality of `β`: `Sh_{A_j}(a°_j) = β_{W_j}⁻¹ ; Sh°_{A_j}(a°_j) ; β_{W'_j}`
(`closedAssocUpper_eq_transport`, proved) and `γ^{up} = β⁻¹ ; γ° ; β` (`gammaUpper_eq`), so that every inner `β ; β⁻¹`
cancels; `gammaUpper_cocycle` is proved here from `gammaMirror_cocycle` by that cancellation, and
`gammaUpper_cocycle_iso`, `gammaMirror_cocycle_iso` are the two claims as equalities of isomorphisms (`Iso.ext`).
Steps 2-8 (the proof of the mirror claim, in the docstring of `gammaMirror_cocycle`) are the lower node's seven
steps one to one through the dictionary, on the mirrored three-block necklace `Φ°_3 = necklaceThreeMirror`
(`ShadowThreeBlockNecklaceUpper`), its partial openings `ω°^{top} = omegaTopMirror`, `ω°^{bot} = omegaBotMirror`
(`ShadowThreeBlockOpeningUpper`), full openings `κ3°^{(a)} = kappa3TopMirror`, `κ3°^{(b)} = kappa3BotMirror`
(`ShadowThreeBlockCompositesUpper`) and transported swaps `Σ°^{top} = sigmaThreeTopMirror`, `Σ°^{bot} =
sigmaThreeBotMirror` (`ShadowThreeBlockSwapsComposeUpper`), with the two residues in their `Sh°`-form: (O°)
`openingsAgreeMirror` (`ShadowThreeBlockOpeningsAgreeUpper`, `lem_shadow_three_block_openings_agree_upper`) and (Σ°)
`swapsComposeMirror` (`lem_shadow_three_block_swaps_compose_upper`), both `sorry` at their own level and both resting
in their last step on `gurski_osorno_cor_coherenceset` (blocked, `coord/HUMAN.md` question 1). Composition is
diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β` is "`α` then `β`"); indices modulo 3, `(A₁, A₂, A₃) = (R, S, P)`,
`(f₁, f₂, f₃) = (M, N, Q)`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `Sh_R(a°_1) : Cl_1 ≅ Cl'_1` on the upper functor `Sh_R` itself: the node's fixed rebracketing 2-cell
`a°_1 = a°_{M, T_S ⊙ N, T_P ⊙ Q} ; (M ◁ a°_{T_S, N, T_P ⊙ Q})` of `B(R, R)` carried by `shadowFunctor dR` — the same
2-cell of `B(R, R)` as the lower side's `closedAssoc` and as `closedAssocMirror` (on `Sh°_R`), the mirror dictionary
not touching `⊙`. `Sh_S(a°_2) = closedAssocUpper dS dP dR N Q M`, `Sh_P(a°_3) = closedAssocUpper dP dR dS Q M N`. -/
def closedAssocUpper : closedFormUpper dR dS dP M N Q ≅ closedFormUpper' dR dS dP M N Q :=
  (shadowFunctor dR).mapIso
    (α_ M (dS.T ≫ N) (dP.T ≫ Q) ≪≫ whiskerLeftIso M (α_ dS.T N (dP.T ≫ Q)))

/-- **Step 1 (b) of the node**: `Sh_R(a°_1) = β_{W_1}⁻¹ ; Sh°_R(a°_1) ; β_{W'_1}`, the naturality of the transport `β`
at the 2-cell `a°_1 : W_1 ⇒ W'_1` (`shadowTransportIso_naturality`: `Sh°(a°_1) ; β_{W'_1} = β_{W_1} ; Sh(a°_1)`),
with `β_{W_1} = closedTransport`, `β_{W'_1} = closedTransport'`. -/
theorem closedAssocUpper_eq_transport :
    closedAssocUpper dR dS dP M N Q =
      (closedTransport dR dS dP M N Q).symm ≪≫ closedAssocMirror dR dS dP M N Q ≪≫
        closedTransport' dR dS dP M N Q := by
  ext
  simp only [closedAssocUpper, closedAssocMirror, closedTransport, closedTransport', Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [shadowTransportIso_naturality, Iso.inv_hom_id_assoc]

/-- **The mirror claim: the cocycle of `γ°` on the mirror functor** (DAG node
`lem_shadow_rearrangement_cocycle_upper`, step 1 (c); the lower claim `gammaLower_cocycle` read through the mirror
dictionary): `γ°_{M⊙(T_S⊙N),Q} = Sh°_R(a°₁) ; γ°_{M,N⊙(T_P⊙Q)} ; Sh°_S(a°₂) ; γ°_{N,Q⊙(T_R⊙M)} ; Sh°_P(a°₃)` as 2-cells
`Cl°_1 ⇒ Cl°'_3`. The claim for the upper functor, `gammaUpper_cocycle`, follows from it by the transport `β`
(step 1); this is the one `sorry` of the module.

**Proof (the node's steps 2-8; `sorry`, stage 2).** Indices modulo 3, `(A₁,A₂,A₃) = (R,S,P)`, `(f₁,f₂,f₃) = (M,N,Q)`.
2. *Unfolding* (`gammaMirror_eq`, `κ° ; σ° ; κ°⁻¹`): `LHS° = κ°^{(a)}_1 ; σ°^{top}_1 ; (κ°^{(b)}_3)⁻¹` with
   `κ°^{(a)}_1 = kappaTopMirror dR dS dP M N Q`, `σ°^{top}_1 = sigmaTopMirror dR dS dP M N Q`,
   `κ°^{(b)}_3 = kappaBotMirror dP dR dS Q M N`; `RHS° = Sh°_R(a°₁) ; κ°^{(b)}_1 ; σ°^{bot}_1 ; (κ°^{(a)}_2)⁻¹ ; Sh°_S(a°₂) ;
   κ°^{(b)}_2 ; σ°^{bot}_2 ; (κ°^{(a)}_3)⁻¹ ; Sh°_P(a°₃)` (`kappaBotMirror dR dS dP M N Q`, `sigmaBotMirror dR dS dP M N Q`,
   `kappaTopMirror dS dP dR N Q M`, `kappaBotMirror dS dP dR N Q M`, `sigmaBotMirror dS dP dR N Q M`,
   `kappaTopMirror dP dR dS Q M N`; the `Sh°(a°)` are the three `closedAssocMirror`). The labels top/bot are the lower
   side's names kept: the mirror puts the lower side's top block first in the tensor word.
3. *The fully opened form*: the mirrored three-block necklaces `Φ°_3^{[j]} = necklaceThreeMirror` (at the three cyclic
   arguments), the partial openings `ω°^{top}_j = omegaTopMirror : Ψ°^{top}_j ⇒ Φ°_3^{[j]}`, `ω°^{bot}_j = omegaBotMirror :
   Ψ°^{bot}_j ⇒ Φ°_3^{[j]}` (cells (w1°)-(w5°) of `def_shadow_three_block_necklace_upper`), the full openings
   `κ3°^{(a)}_j := κ°^{(a)}_j ; ω°^{top}_j = kappa3TopMirror`, `κ3°^{(b)}_j := Sh°(a°_j) ; κ°^{(b)}_j ; ω°^{bot}_j = kappa3BotMirror :
   Cl°_j ⇒ Φ°_3^{[j]}` and the transported swaps `Σ°^{top}_j := (ω°^{top}_j)⁻¹ ; σ°^{top}_j ; ω°^{bot}_{j+2} = sigmaThreeTopMirror`,
   `Σ°^{bot}_j := (ω°^{bot}_j)⁻¹ ; σ°^{bot}_j ; ω°^{top}_{j+1} = sigmaThreeBotMirror`; all invertible.
4. *(O°)* `κ3°^{(a)}_j = κ3°^{(b)}_j =: κ3°_j` for `j = 1, 2, 3` (`openingsAgreeMirror` at the three cyclic arguments;
   `lem_shadow_three_block_openings_agree_upper` — BLOCKED RESIDUE: its last step rests on
   `gurski_osorno_cor_coherenceset`).
5. *(Σ°)* `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2` (`swapsComposeMirror`; `lem_shadow_three_block_swaps_compose_upper` — BLOCKED
   RESIDUE: its step S7° rests on `gurski_osorno_cor_coherenceset`; the one place where the syllepsis enters beyond
   `lem_cyclic_shift_braiding_compat_mirror`).
6. `LHS° = κ3°^{(a)}_1 ; Σ°^{top}_1 ; (κ3°^{(b)}_3)⁻¹ ; Sh°_P(a°₃)` (insert `ω° ; ω°⁻¹`, use
   `κ3°^{(b)}_3 = Sh°_P(a°₃) ; κ°^{(b)}_3 ; ω°^{bot}_3`) `= κ3°_1 ; Σ°^{top}_1 ; (κ3°_3)⁻¹ ; Sh°_P(a°₃)` by (O°).
7. `RHS° = κ3°^{(b)}_1 ; Σ°^{bot}_1 ; (κ3°^{(a)}_2)⁻¹ ; κ3°^{(b)}_2 ; Σ°^{bot}_2 ; (κ3°^{(a)}_3)⁻¹ ; Sh°_P(a°₃) = κ3°_1 ; Σ°^{bot}_1 ; Σ°^{bot}_2 ;
   (κ3°_3)⁻¹ ; Sh°_P(a°₃)` by (O°) at `j = 1, 2, 3` (the middle pair cancels).
8. By (Σ°) the two right sides coincide: `LHS° = RHS°`. Laws beyond (O°), (Σ°): associativity of `≫` and the calculus
   of inverses in `B(I, I)` (`Iso.hom_inv_id`, `Iso.inv_hom_id`, `Category.assoc`). Back through `β` is
   `gammaUpper_cocycle` below. -/
theorem gammaMirror_cocycle :
    (gammaMirror dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (closedAssocMirror dR dS dP M N Q).hom ≫ (gammaMirror dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (closedAssocMirror dS dP dR N Q M).hom ≫ (gammaMirror dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
        (closedAssocMirror dP dR dS Q M N).hom := by
  -- step 2: the three `γ°` unfolded (`gammaMirror_eq`) in the names of the three-block necklace
  have e1 : (gammaMirror dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (kappaTopMirror dR dS dP M N Q).hom ≫ (sigmaTopMirror dR dS dP M N Q).hom ≫
        (kappaBotMirror dP dR dS Q M N).inv := rfl
  have e2 : (gammaMirror dR dS M (N ≫ (dP.T ≫ Q))).hom =
      (kappaBotMirror dR dS dP M N Q).hom ≫ (sigmaBotMirror dR dS dP M N Q).hom ≫
        (kappaTopMirror dS dP dR N Q M).inv := rfl
  have e3 : (gammaMirror dS dP N (Q ≫ (dR.T ≫ M))).hom =
      (kappaBotMirror dS dP dR N Q M).hom ≫ (sigmaBotMirror dS dP dR N Q M).hom ≫
        (kappaTopMirror dP dR dS Q M N).inv := rfl
  -- steps 4, 5: (O°) at `j = 1, 2, 3` and (Σ°)
  have h1 := openingsAgreeMirror dR dS dP M N Q
  have h2 := openingsAgreeMirror dS dP dR N Q M
  have h3 := openingsAgreeMirror dP dR dS Q M N
  have hSig := swapsComposeMirror dR dS dP M N Q
  simp only [sigmaThreeTopMirror, sigmaThreeBotMirror, Iso.trans_hom, Iso.symm_hom,
    Category.assoc] at hSig
  -- (O°) in the three forms used: `κ°^{(a)}_1`, `ω°^{top}_2` and `(κ°^{(b)}_3)⁻¹` through the other opening
  have k1 : (kappaTopMirror dR dS dP M N Q).hom =
      ((closedAssocMirror dR dS dP M N Q).hom ≫ (kappaBotMirror dR dS dP M N Q).hom ≫
        (omegaBotMirror dR dS dP M N Q).hom) ≫ (omegaTopMirror dR dS dP M N Q).inv :=
    (Iso.eq_comp_inv _).mpr h1
  have k2 : (omegaTopMirror dS dP dR N Q M).hom =
      (kappaTopMirror dS dP dR N Q M).inv ≫ (closedAssocMirror dS dP dR N Q M).hom ≫
        (kappaBotMirror dS dP dR N Q M).hom ≫ (omegaBotMirror dS dP dR N Q M).hom :=
    (Iso.eq_inv_comp _).mpr h2
  have h3' : (kappaBotMirror dP dR dS Q M N).hom ≫ (omegaBotMirror dP dR dS Q M N).hom =
      (closedAssocMirror dP dR dS Q M N).inv ≫ (kappaTopMirror dP dR dS Q M N).hom ≫
        (omegaTopMirror dP dR dS Q M N).hom :=
    (Iso.eq_inv_comp _).mpr h3.symm
  have k3 : (kappaBotMirror dP dR dS Q M N).inv =
      (omegaBotMirror dP dR dS Q M N).hom ≫ (omegaTopMirror dP dR dS Q M N).inv ≫
        (kappaTopMirror dP dR dS Q M N).inv ≫ (closedAssocMirror dP dR dS Q M N).hom := by
    apply Iso.inv_ext
    rw [← Category.assoc, h3']
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
  -- steps 6-8: both sides through the fully opened form, (Σ°), cancellation of the `ω°`
  rw [e1, e2, e3, k1, k3]
  simp only [Category.assoc]
  rw [reassoc_of% hSig, k2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The mirror claim as an equality of isomorphisms `Cl°_1 ≅ Cl°'_3`: `Iso.ext` of `gammaMirror_cocycle` (no further
`sorry`). -/
theorem gammaMirror_cocycle_iso :
    gammaMirror dR dP (M ≫ (dS.T ≫ N)) Q =
      closedAssocMirror dR dS dP M N Q ≪≫ gammaMirror dR dS M (N ≫ (dP.T ≫ Q)) ≪≫
        closedAssocMirror dS dP dR N Q M ≪≫ gammaMirror dS dP N (Q ≫ (dR.T ≫ M)) ≪≫
        closedAssocMirror dP dR dS Q M N :=
  Iso.ext (by rw [gammaMirror_cocycle dR dS dP M N Q]; simp only [Iso.trans_hom])

/-- **The cocycle of `γ^{up}`** (DAG node `lem_shadow_rearrangement_cocycle_upper`, CLAIM):
`γ^{up}_{M⊙(T_S⊙N),Q} = Sh_R(a°₁) ; γ^{up}_{M,N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ^{up}_{N,Q⊙(T_R⊙M)} ; Sh_P(a°₃)` as 2-cells
`Cl_1 ⇒ Cl'_3` of `B(I, I)`, for the upper shadow functors and the upper triangle 1-cells. The mirror of
`gammaLower_cocycle`.

**Proof (the node's step 1, proved here; steps 2-8 are `gammaMirror_cocycle`).** (a) `γ^{up}_{X,Y} = β_{X⊙(T⊙Y)}⁻¹ ; γ°_{X,Y}
; β_{Y⊙(T⊙X)}` (`gammaUpper_eq`), at the three arguments `γ^{up}_{M⊙(T_S⊙N),Q} = β_{W_1}⁻¹ ; γ° ; β_{W'_3}`,
`γ^{up}_{M,N⊙(T_P⊙Q)} = β_{W'_1}⁻¹ ; γ° ; β_{W_2}`, `γ^{up}_{N,Q⊙(T_R⊙M)} = β_{W'_2}⁻¹ ; γ° ; β_{W_3}`. (b) `Sh_{A_j}(a°_j) =
β_{W_j}⁻¹ ; Sh°_{A_j}(a°_j) ; β_{W'_j}` (`closedAssocUpper_eq_transport`, the naturality of `β`). (c) Substituting, every
inner pair `β_{W'_1} ; β_{W'_1}⁻¹`, `β_{W_2} ; β_{W_2}⁻¹`, `β_{W'_2} ; β_{W'_2}⁻¹`, `β_{W_3} ; β_{W_3}⁻¹` is an identity
(`Iso.hom_inv_id_assoc`), so `RHS = β_{W_1}⁻¹ ; [Sh°_R(a°₁) ; γ° ; Sh°_S(a°₂) ; γ° ; Sh°_P(a°₃)] ; β_{W'_3}` and
`LHS = β_{W_1}⁻¹ ; γ° ; β_{W'_3}`; the brackets agree by the mirror claim `gammaMirror_cocycle`. ∎ -/
theorem gammaUpper_cocycle :
    (gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (closedAssocUpper dR dS dP M N Q).hom ≫ (gammaUpper dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (closedAssocUpper dS dP dR N Q M).hom ≫ (gammaUpper dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
        (closedAssocUpper dP dR dS Q M N).hom := by
  rw [closedAssocUpper_eq_transport, closedAssocUpper_eq_transport, closedAssocUpper_eq_transport]
  simp only [gammaUpper_eq, closedTransport, closedTransport', Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [gammaMirror_cocycle]
  simp only [Category.assoc]

/-- The cocycle as an equality of isomorphisms `Cl_1 ≅ Cl'_3`: `Iso.ext` of `gammaUpper_cocycle` (no further
`sorry`). The mirror of `gammaLower_cocycle_iso`. -/
theorem gammaUpper_cocycle_iso :
    gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q =
      closedAssocUpper dR dS dP M N Q ≪≫ gammaUpper dR dS M (N ≫ (dP.T ≫ Q)) ≪≫
        closedAssocUpper dS dP dR N Q M ≪≫ gammaUpper dS dP N (Q ≫ (dR.T ≫ M)) ≪≫
        closedAssocUpper dP dR dS Q M N :=
  Iso.ext (by rw [gammaUpper_cocycle dR dS dP M N Q]; simp only [Iso.trans_hom])

/-- The two sides of the upper cocycle are 2-cells `Cl_1 ⇒ Cl'_3` of `B(I, I)` in the upper necklace module's names:
the source is `closedFormUpper dR dS dP M N Q` (`C1`) and the target `closedFormUpper' dP dR dS Q M N` (`B2`
rebracketed). -/
example : closedFormUpper dR dS dP M N Q ⟶ closedFormUpper' dP dR dS Q M N :=
  (gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q).hom

example : closedFormUpper dR dS dP M N Q ⟶ closedFormUpper' dP dR dS Q M N :=
  (closedAssocUpper dR dS dP M N Q).hom ≫ (gammaUpper dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
    (closedAssocUpper dS dP dR N Q M).hom ≫ (gammaUpper dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
    (closedAssocUpper dP dR dS Q M N).hom

/-- The two sides of the mirror claim are 2-cells `Cl°_1 ⇒ Cl°'_3`: source `closedFormMirror dR dS dP M N Q`, target
`closedFormMirror' dP dR dS Q M N`. -/
example : closedFormMirror dR dS dP M N Q ⟶ closedFormMirror' dP dR dS Q M N :=
  (gammaMirror dR dP (M ≫ (dS.T ≫ N)) Q).hom

example : closedFormMirror dR dS dP M N Q ⟶ closedFormMirror' dP dR dS Q M N :=
  (closedAssocMirror dR dS dP M N Q).hom ≫ (gammaMirror dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
    (closedAssocMirror dS dP dR N Q M).hom ≫ (gammaMirror dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
    (closedAssocMirror dP dR dS Q M N).hom

end ShadowDatum

end Cattrace
