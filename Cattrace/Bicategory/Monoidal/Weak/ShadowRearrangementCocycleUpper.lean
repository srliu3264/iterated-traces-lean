import Cattrace.Paper.ShadowUpperTransport
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCompositesUpper
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockOpeningsAgreeUpper
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper

/-!
# The cocycle of the upper rearrangement over a fully weak symmetric monoidal bicategory

DAG node `lem_shadow_rearrangement_cocycle_upper_weak`, the weak twin of `lem_shadow_rearrangement_cocycle_upper`
(`Cattrace.Bicategory.Monoidal.ShadowRearrangementCocycleUpper`): the same statement over
`Cattrace.SymmetricMonoidalBicategoryWeak`, the fully weak symmetric monoidal bicategory of Definitions 6.3 and 6.10 as the
paper recalls them (Stay's; `coord/changes/weak_classes.md`), every constraint a genuine cell. Source as for the quasistrict
node: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of Proposition 6.11, Figure
`fig:shadow_isomorphism_assoc` (`literature/iterated_traces-src/II-shadow_isomorphism_assoc.tex`; PDF Figure 6.14, p. 21),
the three unlabeled arrows `γ` between the nodes `C1 → B1 → B2` and `C1 → B2` ("All regions in these diagram commute by the
naturality of the monoidal symmetry map and the unit maps", line 1111), read for the upper side (Theorem 6.18's second
shadow, braiding before `M`), which the paper does not draw.

For upper shadow data `dR, dS, dP` (`Cattrace.ShadowDatum .upper`, `Cattrace.Paper.ShadowEitherSide`) of the 0-cells
`R, S, P` and 1-cells `M : R ⟶ S`, `N : S ⟶ P`, `Q : P ⟶ R`, with the upper functor `Sh = shadowFunctor`, the mirror functor
`Sh° = mirrorShadowFunctor`, the transport `β = shadowTransportIso : Sh° ≅ Sh` (`Cattrace.Paper.ShadowUpperTransport`),
`T = ShadowDatum.T`, `γ° = gammaMirror` and `γ^{up} = gammaUpper = β⁻¹ ≪≫ γ° ≪≫ β` (`Cattrace.Bicategory.Monoidal.
ShadowRearrangementUpper`), the CLAIM is

  `γ^{up}_{M⊙(T_S⊙N), Q} = Sh_R(a°₁) ; γ^{up}_{M, N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ^{up}_{N, Q⊙(T_R⊙M)} ; Sh_P(a°₃)`

as 2-cells `Sh_R((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q)) ⇒ Sh_P(Q ⊙ (T_R ⊙ (M ⊙ (T_S ⊙ N))))` (`gammaUpper_cocycle_weak`), with the
node's fixed rebracketing 2-cell `a°_j = a°_{f_j, T⊙f_{j+1}, T⊙f_{j+2}} ; (f_j ◁ a°_{T, f_{j+1}, T⊙f_{j+2}})` carried by `Sh`
(`closedAssocUpper_weak`); sources and targets `closedFormUpper dR dS dP M N Q`, `closedFormUpper' dP dR dS Q M N`
(`Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper`). Text and proofs are those of the quasistrict module, which
use no normalization field: the data modules imported here are the library's, generalized in place to the weak classes
(`coord/changes/weak_generalization.md`), and the two residues are the weak twins `lem_shadow_three_block_openings_agree_upper_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockOpeningsAgreeUpper`, (O°)) and `lem_shadow_three_block_swaps_compose_upper_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper`, (Σ°)), where the whole weak content of the hexagon axiom
sits (the quasistrict residues are closed by cast erasure, which does not exist over weak `B`, SETUP.md direction 3). OVER WEAK `B`
(the node's steps): `β` is a genuine braiding-naturality cell `b_{(U_{A'},M)}` (step 1), the cells of `κ°`, `σ°`, `ω°` are genuine
tensorators, unit constraints, pseudonaturality 2-cells of `a`, `L`, `R`, `b`, the modifications `π`, `λ`, `μ`, `ρ`, `υ_I`, the
unit cells and `Θ^{mir}` with its two syllepsis components (steps 2-3); steps 4-5 are the residues; steps 6-8 the Iso calculus of
`B(I, I)`. Declarations carry the suffix `_weak` because the quasistrict module declares the same names in this namespace and
both chains are reached from the targets. Composition is diagrammatic; indices modulo 3, `(A₁, A₂, A₃) = (R, S, P)`,
`(f₁, f₂, f₃) = (M, N, Q)`.

Proof version (2026-11-14): `gammaMirror_cocycle_weak` is proved from `swapsComposeMirror_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper`) and `openingsAgreeMirror_weak`
(`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockOpeningsAgreeUpper`), both named sorries until the human's decision on
their (Σ°)/(O°) residue instances; design `CANONICAL_FORMS.md` v3.4 FINAL, md5 aab8048ce7f141db0ef645c1451a1a36.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `Sh_R(a°_1) : Cl_1 ≅ Cl'_1` on the upper functor over weak `B`: the node's fixed rebracketing 2-cell
`a°_1 = a°_{M, T_S ⊙ N, T_P ⊙ Q} ; (M ◁ a°_{T_S, N, T_P ⊙ Q})` of `B(R, R)` (two genuine associators of `⊙` of the
bicategory `B`) carried by `shadowFunctor dR`; the same 2-cell as `closedAssocMirror` on `Sh°_R` and as the lower
`closedAssoc`. `Sh_S(a°_2) = closedAssocUpper_weak dS dP dR N Q M`, `Sh_P(a°_3) = closedAssocUpper_weak dP dR dS Q M N`. -/
def closedAssocUpper_weak : closedFormUpper dR dS dP M N Q ≅ closedFormUpper' dR dS dP M N Q :=
  (shadowFunctor dR).mapIso
    (α_ M (dS.T ≫ N) (dP.T ≫ Q) ≪≫ whiskerLeftIso M (α_ dS.T N (dP.T ≫ Q)))

/-- **Step 1 (b) of the node**: `Sh_R(a°_1) = β_{W_1}⁻¹ ; Sh°_R(a°_1) ; β_{W'_1}`, the naturality of the transport `β` at the
2-cell `a°_1 : W_1 ⇒ W'_1` (`shadowTransportIso_naturality`; over weak `B` the component `β_M = C' ◁ (b_{(U,M)} ▷ E')` is a
genuine pseudonaturality 2-cell of the braiding, natural in `M` by `lem_braiding_naturality_2cell_natural`), with
`β_{W_1} = closedTransport`, `β_{W'_1} = closedTransport'`. -/
theorem closedAssocUpper_eq_transport_weak :
    closedAssocUpper_weak dR dS dP M N Q =
      (closedTransport dR dS dP M N Q).symm ≪≫ closedAssocMirror dR dS dP M N Q ≪≫
        closedTransport' dR dS dP M N Q := by
  ext
  simp only [closedAssocUpper_weak, closedAssocMirror, closedTransport, closedTransport', Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [shadowTransportIso_naturality, Iso.inv_hom_id_assoc]

/-- **The mirror claim over weak `B`: the cocycle of `γ°` on the mirror functor** (node
`lem_shadow_rearrangement_cocycle_upper_weak`, step 1 (c), proved by steps 2-8):
`γ°_{M⊙(T_S⊙N),Q} = Sh°_R(a°₁) ; γ°_{M,N⊙(T_P⊙Q)} ; Sh°_S(a°₂) ; γ°_{N,Q⊙(T_R⊙M)} ; Sh°_P(a°₃)` as 2-cells `Cl°_1 ⇒ Cl°'_3`.

**Proof (the node's steps 2-8; every cell genuine over weak `B`).** Indices modulo 3, `(A₁,A₂,A₃) = (R,S,P)`,
`(f₁,f₂,f₃) = (M,N,Q)`.
2. *Unfolding* (`gammaMirror_eq`, `κ° ; σ° ; κ°⁻¹`, by `rfl`): `LHS° = κ°^{(a)}_1 ; σ°^{top}_1 ; (κ°^{(b)}_3)⁻¹` with
   `κ°^{(a)}_1 = kappaTopMirror dR dS dP M N Q`, `σ°^{top}_1 = sigmaTopMirror dR dS dP M N Q`,
   `κ°^{(b)}_3 = kappaBotMirror dP dR dS Q M N`; `RHS° = Sh°_R(a°₁) ; κ°^{(b)}_1 ; σ°^{bot}_1 ; (κ°^{(a)}_2)⁻¹ ; Sh°_S(a°₂) ;
   κ°^{(b)}_2 ; σ°^{bot}_2 ; (κ°^{(a)}_3)⁻¹ ; Sh°_P(a°₃)`; the `Sh°(a°)` are the three `closedAssocMirror`. The cells of `κ°`
   and `σ°` are genuine: tensorators and unit constraints (k1°, k3°), `R_{(−)}`, `ρ`, `L_{(−)}`, `λ`, `b_{(U,φ)}`, `υ_I` (k2°, k4°),
   `a`, `a^•`, `π`, `η_a`, `ε_a` (k5°), the unit cells and `b`'s pseudonaturality 2-cells (s1°, s2°, s4°), `Θ^{mir}` with its two
   syllepsis components (s3°).
3. *The fully opened form*: the mirrored three-block necklaces `Φ°_3^{[j]} = necklaceThreeMirror`, the partial openings
   `ω°^{top}_j = omegaTopMirror`, `ω°^{bot}_j = omegaBotMirror` (cells (w1°)-(w5°), genuine), the full openings
   `κ3°^{(a)}_j := κ°^{(a)}_j ; ω°^{top}_j = kappa3TopMirror`, `κ3°^{(b)}_j := Sh°(a°_j) ; κ°^{(b)}_j ; ω°^{bot}_j = kappa3BotMirror`
   and the transported swaps `Σ°^{top}_j = sigmaThreeTopMirror`, `Σ°^{bot}_j = sigmaThreeBotMirror`; all invertible.
4. *(O°)* `κ3°^{(a)}_j = κ3°^{(b)}_j =: κ3°_j` for `j = 1, 2, 3`: `lem_shadow_three_block_openings_agree_upper_weak`, over weak `B`
   a coherence identity of the monoidal structure (its step S7°, instance (O°) of `lem_three_block_cyclic_shift_compat_weak`).
5. *(Σ°)* `Σ°^{top}_1 = Σ°^{bot}_1 ; Σ°^{bot}_2`: `lem_shadow_three_block_swaps_compose_upper_weak`, where the full twists are
   cancelled by the syllepsis `ν` (inside `Ξ'` at each level and inside the three `Θ^{mir}`; instance (Σ°) of the same node).
6. `LHS° = κ3°^{(a)}_1 ; Σ°^{top}_1 ; (κ3°^{(b)}_3)⁻¹ ; Sh°_P(a°₃) = κ3°_1 ; Σ°^{top}_1 ; (κ3°_3)⁻¹ ; Sh°_P(a°₃)` by (O°).
7. `RHS° = κ3°^{(b)}_1 ; Σ°^{bot}_1 ; (κ3°^{(a)}_2)⁻¹ ; κ3°^{(b)}_2 ; Σ°^{bot}_2 ; (κ3°^{(a)}_3)⁻¹ ; Sh°_P(a°₃) = κ3°_1 ; Σ°^{bot}_1 ; Σ°^{bot}_2 ;
   (κ3°_3)⁻¹ ; Sh°_P(a°₃)` by (O°) at `j = 1, 2, 3`.
8. By (Σ°) the two right sides coincide. Laws beyond (O°), (Σ°): associativity of `≫` and the calculus of inverses in
   `B(I, I)`. The proof text is the quasistrict module's, with the residues taken from the weak twins. 

**Proof version (2026-11-14).** Proved from `swapsComposeMirror_weak` (`Weak.ShadowThreeBlockSwapsComposeUpper`, (Σ°)) and
`openingsAgreeMirror_weak` (`Weak.ShadowThreeBlockOpeningsAgreeUpper`, (O°) at `j = 1, 2, 3`), both named sorries until the
human's decision on their residue instances (design `CANONICAL_FORMS.md` v3.4 FINAL, md5 aab8048ce7f141db0ef645c1451a1a36):
the three `γ°` are unfolded by `rfl`, (O°) is put in the three forms `k1`, `k2`, `k3` by the calculus of inverses, (Σ°) is
unfolded through `sigmaThreeTopMirror`, `sigmaThreeBotMirror`, and both sides meet in the fully opened form
(`Category.assoc`, `Iso.hom_inv_id_assoc`, `reassoc_of%`); `gammaUpper_cocycle_weak` then follows through the transport
`closedAssocUpper_eq_transport_weak`. -/
theorem gammaMirror_cocycle_weak :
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
  -- steps 4, 5: (O°) at `j = 1, 2, 3` and (Σ°), from the weak twins
  have h1 := openingsAgreeMirror_weak dR dS dP M N Q
  have h2 := openingsAgreeMirror_weak dS dP dR N Q M
  have h3 := openingsAgreeMirror_weak dP dR dS Q M N
  have hSig := swapsComposeMirror_weak dR dS dP M N Q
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

/-- The mirror claim as an equality of isomorphisms `Cl°_1 ≅ Cl°'_3`: `Iso.ext` of `gammaMirror_cocycle_weak`. -/
theorem gammaMirror_cocycle_iso_weak :
    gammaMirror dR dP (M ≫ (dS.T ≫ N)) Q =
      closedAssocMirror dR dS dP M N Q ≪≫ gammaMirror dR dS M (N ≫ (dP.T ≫ Q)) ≪≫
        closedAssocMirror dS dP dR N Q M ≪≫ gammaMirror dS dP N (Q ≫ (dR.T ≫ M)) ≪≫
        closedAssocMirror dP dR dS Q M N :=
  Iso.ext (by rw [gammaMirror_cocycle_weak dR dS dP M N Q]; simp only [Iso.trans_hom])

/-- **The cocycle of `γ^{up}` over a fully weak symmetric monoidal bicategory** (DAG node
`lem_shadow_rearrangement_cocycle_upper_weak`, CLAIM):
`γ^{up}_{M⊙(T_S⊙N),Q} = Sh_R(a°₁) ; γ^{up}_{M,N⊙(T_P⊙Q)} ; Sh_S(a°₂) ; γ^{up}_{N,Q⊙(T_R⊙M)} ; Sh_P(a°₃)` as 2-cells
`Cl_1 ⇒ Cl'_3` of `B(I, I)`, for the upper shadow functors and the upper triangle 1-cells.

**Proof (the node's step 1; steps 2-8 are `gammaMirror_cocycle_weak`).** (a) `γ^{up}_{X,Y} = β_{X⊙(T⊙Y)}⁻¹ ; γ°_{X,Y} ;
β_{Y⊙(T⊙X)}` (`gammaUpper_eq`). (b) `Sh_{A_j}(a°_j) = β_{W_j}⁻¹ ; Sh°_{A_j}(a°_j) ; β_{W'_j}` (`closedAssocUpper_eq_transport_weak`,
the naturality of `β`, a genuine braiding-naturality cell over weak `B`). (c) Substituting, every inner pair `β ; β⁻¹` is an
identity (`Iso.hom_inv_id_assoc`), so `RHS = β_{W_1}⁻¹ ; [Sh°_R(a°₁) ; γ° ; Sh°_S(a°₂) ; γ° ; Sh°_P(a°₃)] ; β_{W'_3}` and
`LHS = β_{W_1}⁻¹ ; γ° ; β_{W'_3}`; the brackets agree by the mirror claim. ∎ -/
theorem gammaUpper_cocycle_weak :
    (gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q).hom =
      (closedAssocUpper_weak dR dS dP M N Q).hom ≫ (gammaUpper dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
        (closedAssocUpper_weak dS dP dR N Q M).hom ≫ (gammaUpper dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
        (closedAssocUpper_weak dP dR dS Q M N).hom := by
  rw [closedAssocUpper_eq_transport_weak, closedAssocUpper_eq_transport_weak,
    closedAssocUpper_eq_transport_weak]
  simp only [gammaUpper_eq, closedTransport, closedTransport', Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [gammaMirror_cocycle_weak]
  simp only [Category.assoc]

/-- The cocycle as an equality of isomorphisms `Cl_1 ≅ Cl'_3`: `Iso.ext` of `gammaUpper_cocycle_weak`. -/
theorem gammaUpper_cocycle_iso_weak :
    gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q =
      closedAssocUpper_weak dR dS dP M N Q ≪≫ gammaUpper dR dS M (N ≫ (dP.T ≫ Q)) ≪≫
        closedAssocUpper_weak dS dP dR N Q M ≪≫ gammaUpper dS dP N (Q ≫ (dR.T ≫ M)) ≪≫
        closedAssocUpper_weak dP dR dS Q M N :=
  Iso.ext (by rw [gammaUpper_cocycle_weak dR dS dP M N Q]; simp only [Iso.trans_hom])

/-- Both sides of the claim are 2-cells `closedFormUpper dR dS dP M N Q ⟶ closedFormUpper' dP dR dS Q M N` (`C1 ⇒ B2`
rebracketed), and both sides of the mirror claim 2-cells `closedFormMirror dR dS dP M N Q ⟶ closedFormMirror' dP dR dS Q M N`. -/
example : closedFormUpper dR dS dP M N Q ⟶ closedFormUpper' dP dR dS Q M N :=
  (gammaUpper dR dP (M ≫ (dS.T ≫ N)) Q).hom

example : closedFormMirror dR dS dP M N Q ⟶ closedFormMirror' dP dR dS Q M N :=
  (closedAssocMirror dR dS dP M N Q).hom ≫ (gammaMirror dR dS M (N ≫ (dP.T ≫ Q))).hom ≫
    (closedAssocMirror dS dP dR N Q M).hom ≫ (gammaMirror dS dP N (Q ≫ (dR.T ≫ M))).hom ≫
    (closedAssocMirror dP dR dS Q M N).hom

end ShadowDatum

end Cattrace
