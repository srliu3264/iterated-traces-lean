import Cattrace.Paper.ThreeBlockCyclicShiftCompat
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpening
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Paper.PairSwapWordEquationCastsK
import Cattrace.Paper.ThreeBlockOpeningsS7.ChainLeft
import Cattrace.Paper.ThreeBlockOpeningsS7.ChainRight
import Cattrace.Paper.ThreeBlockOpeningsS7.PhaseC2C
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands

/-!
# The coherence residue of the three-block necklace, instance (O) (lower openings)

DAG node `lem_three_block_cyclic_shift_compat`, INSTANCE (O): the strand-level residue of
`lem_shadow_three_block_openings_agree_lower` (step S7), the equality of the two assemblies of the three-block cyclic
shift `P^{(3)}_{[j]} = cyclicShiftThree` from the single braiding `b_{−,X'}` of the closed form `Cl_j = Sh_X(…)`, once
the generating 1-cells `C'_i`, `f_i`, `E'_i` have been moved out by the steps S1-S6 of that node (Campbell–Ponto,
proof of Proposition 6.11, Figure 6.14). The lower side of `Cattrace.Paper.ThreeBlockCyclicShiftCompatOpeningsMirror`,
declaration by declaration without the suffix `Mirror` (tensor order reversed, `a ↔ a•`, `L ↔ R`).

Six 0-cells `X X' Y Y' Z Z'` as in `cyclicShiftThree X X' Y Y' Z Z'` (at `j = 1`: `(R, dR.dual, P, dP.dual, S, dS.dual)`);
blocks `Bx = X ⊗ Y'`, `By = Y ⊗ Z'`, `Bz = Z ⊗ X'`, `Ex = X' ⊗ X`, `Ey = Y' ⊗ Y`, `Ez = Z' ⊗ Z` as in
`ThreeBlockCyclicShiftCompat`; the compounds `W = (Y ⊗ Z') ⊗ Z` (the pair `Z` opened inside the strand `Y`) and
`V = (X ⊗ Y') ⊗ Y` (the pair `Y` opened inside the strand `X`).

The two routes of `openingsAgree` reach the strand level at two different closed-form skeletons, the coherence
1-cells `(X ⊗ Y') ⊗ ((Y ⊗ Z') ⊗ (Z ⊗ X')) → (X' ⊗ X) ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z))` that remain of
`C'_X ⊙ (W ⊗ U_{X'}) ⊙ b_{X,X'} ⊙ E'_X` when the coevaluations, boxes and evaluations have been moved to the ends and
the closing words `blockClose = a ⊙ (U ⊗ E') ⊙ R` of the two inner pairs have crossed the braiding (`k14` of
`kappaLower`, `strandShiftSecond`/`strandShiftFirst`):

* `closedSkeletonTop` (the route `κ^{(a)} ; ω^{top}`: the pair `Y` opened first, the pair `Z` inside it): `b_{Bx⊗W,X'}`
  with the closing a-parts `a_{X,Y',W}` and `a_{Y,Z',Z}` after it — the braiding of `cyclicShiftThree`;
* `closedSkeletonBot` (the route `Sh(a°) ; κ^{(b)} ; ω^{bot}`: the pair `Z` first, the pair `Y` inside): `b_{(V⊗Z')⊗Z,X'}`
  with `a_{V,Z',Z}` and `a_{X,Y',Y}` after it, the fully left-nested word — the braiding of `cyclicShiftThreeFirst`.

`topAssembly : closedSkeletonTop ≅ cyclicShiftThree` is the strand-level content of the top route's assembly (the
pentagonator cells `pentagonInvPair` of `k15` and of `closeOpen`, the naturality of `a`, its units);
`botAssembly : closedSkeletonBot ≅ cyclicShiftThreeFirst` that of the bottom route up to the (w5) rebracketing, which is
`cyclicShiftThreeFirstIso`; `skeletonLink` is the identification of the two skeletons (the pseudonaturality of `b` at
the five-strand rebracketing `ρ`, QS.2, and the five-strand pentagon identity `fiveStrand`). The claim
`threeBlockOpeningsResidue`: the top assembly equals the link followed by the bottom assembly and the rebracketing.
Every factor is a cast under the quasistrict ruling, so the theorem is `IsCast.ext`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

section Assemblies

variable (X X' Y Y' Z Z' : B)

set_option maxHeartbeats 400000 in
/-- INSTANCE (O) of DAG node `lem_three_block_cyclic_shift_compat` (the residue of step S7 of
`lem_shadow_three_block_openings_agree_lower`; at `j = 1`: `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S, dS.dual)`):
the two assemblies of `P^{(3)}_{[j]} = cyclicShiftThree X X' Y Y' Z Z'` from the braiding of the closed form agree. From
the closed-form skeleton of the top route (`closedSkeletonTop`, the pair `Y` opened first): the top route's assembly
`topAssembly` ((k5) of `kappaTop`, (w4)-(w5) of `omegaTop`) equals the identification of the two skeletons `skeletonLink`,
followed by the bottom route's assembly `botAssembly` ((k5) of `kappaBot`, (w4) of `omegaBot`) to the first-block form,
followed by the (w5) rebracketing `cyclicShiftThreeFirstIso` (`omegaBotRebracketFront/Back`).

**Source.** Campbell–Ponto, proof of Proposition 6.11 (Figure 6.14, `iterated_traces.tex` line 1111); DAG nodes
`lem_three_block_cyclic_shift_compat` (O) and `lem_shadow_three_block_openings_agree_lower` S7. What S1-S6 leave of
`openingsAgree` is the pair of 2-cells `(pre ≫ c_1 ≫ β_1) ◁ − ▷ (e_1 ≫ suf)` of this equation: the generating 1-cells, the
unit cells they carry (`lunitInvTensor`, `rightTwoUnitor`, `k18`, `unitBlockMerge`, `υ_I`) and the interchangers between
generating 1-cells are the common part; the skeletons record where the two closing words stand after they have crossed
the braiding (`k14` of the two `kappaLower`s, `strandShiftSecond` of `ω^{top}`, `strandShiftFirst` of `ω^{bot}`), the two
routes nesting the opened pairs differently (`Y` outside / `Z` outside); `skeletonLink` is the pseudonaturality of `b` at
the rebracketing of the five strands that relates them (S6: "the pseudonaturality 2-cells of `b` at the associators
rebracketing the block are related by `lem_strong_trans_naturality_composite`").

**Proof** (cast erasure): every factor is a cast under the quasistrict ruling — `pentagonInvPair`, `pentVar₁`,
`pentShiftRight` (`isCast_pentagonator`, `isCast_assocUnit`, `isCast_assocCounit`), `assocNat` (`isCast_assocNat`),
`tensorIdLeft` (`isCast_tensorIdLeft`), `tensorLeftComp`, `tensorRightComp` (`isCast_tensorLeftComp`,
`isCast_tensorRightComp`), `(tensorFun B).mapId` (`isCast_mapId`), `assocUnit`, `assocCounit`, `braidNat` with the identity
in the second slot (`isCast_braidNat_id_snd`), `rebracketPre`, `rebracketPostA`, `rebracketPostB` (`isCast_pentRev`,
`isCast_pentagonator`, `isCast_assocNat`, `isCast_assocInvNat`, `isCast_tensorLeftComp₃`), the associators and unitors of
`⊙`, whiskerings and `≪⊗≫` of casts. Both sides are casts between the same two 1-cells; `IsCast.ext`. ∎ -/
theorem threeBlockOpeningsResidue :
    (topAssembly X X' Y Y' Z Z').hom =
      (skeletonLink X X' Y Y' Z Z' ≪≫ botAssembly X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeFirstIso X X' Y Y' Z Z').hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  -- the closing cells of `closeOpen`
  have hCR : IsCastIso (closeRebracket Y Y' Z Z') := by
    unfold closeRebracket; tbc_closure [isCast_pentagonInvPair, isCast_assocUnit]
  have hCP : IsCastIso (closePhi X X' Y Y') := by
    unfold closePhi; tbc_closure [isCast_pentagonInvPair]
  -- the top route: `k15` at the compound and the assembly
  have hTT : IsCastIso (topTailShift X X' Y Y' Z Z') := by
    unfold topTailShift
    tbc_closure [isCast_pentagonInvPair, isCast_assocNat, isCast_tensorIdLeft, isCast_assocUnit]
  have hTop : IsCastIso (topAssembly X X' Y Y' Z Z') := by
    unfold topAssembly; tbc_closure [isCast_tensorLeftComp, hCR]
  -- the bottom route: the tensorator pieces pre-closed, then `k15` at the compound and the assembly
  have hP1 : IsCastIso (((tensorFun B).mapId (X' ⊗ (X ⊗ (Y' ⊗ Y)), Z' ⊗ Z)).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (assocCounit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
      (tensorRightComp (assocInv X' X (Y' ⊗ Y)) (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm) :=
    (isCast_mapId _).symm.trans ((IsCastIso.tensor_map₂_prod (isCast_assocCounit _ _ _).symm (IsCastIso.refl _)).trans
      (isCast_tensorRightComp _ _ _).symm)
  have hP2 : IsCastIso (tensorLeftComp X' (assocInv X (Y' ⊗ Y) (Z' ⊗ Z)) (assoc X (Y' ⊗ Y) (Z' ⊗ Z)) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X')) (assocCounit X (Y' ⊗ Y) (Z' ⊗ Z))) ≪≫
      (tensorFun B).mapId (X', X ⊗ ((Y' ⊗ Y) ⊗ (Z' ⊗ Z)))) :=
    (isCast_tensorLeftComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (isCast_assocCounit _ _ _)).trans
      (isCast_mapId _))
  have hBT : IsCastIso (botTailShift X X' Y Y' Z Z') := by
    unfold botTailShift
    tbc_closure [isCast_pentagonInvPair, isCast_assocNat, hP1, isCast_pentShiftRight, hP2, isCast_assocUnit]
  have hP3 : IsCastIso ((tensorFun B).map₂Iso (Iso.prod (closePhi X X' Y Y') (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
      (tensorRightComp (assocInv X' (X ⊗ Y') Y ≫ (assocInv X' X Y' ⊗ₘ 𝟙 Y) ≫ assoc (X' ⊗ X) Y' Y)
        (assoc X' X (Y' ⊗ Y)) (Z' ⊗ Z)).symm) :=
    (IsCastIso.tensor_map₂_prod hCP (IsCastIso.refl _)).trans (isCast_tensorRightComp _ _ _).symm
  have hP4 : IsCastIso (tensorRightComp (assoc X' X (Y' ⊗ Y)) (assocInv X' X (Y' ⊗ Y)) (Z' ⊗ Z) ≪≫
      (tensorFun B).map₂Iso (Iso.prod (assocUnit X' X (Y' ⊗ Y)).symm (Iso.refl (𝟙 (Z' ⊗ Z)))) ≪≫
      (tensorFun B).mapId ((X' ⊗ X) ⊗ (Y' ⊗ Y), Z' ⊗ Z)) :=
    (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (isCast_assocUnit _ _ _).symm (IsCastIso.refl _)).trans
      (isCast_mapId _))
  have hBot : IsCastIso (botAssembly X X' Y Y' Z Z') := by
    unfold botAssembly; tbc_closure [hP3, hP4]
  -- the link of the skeletons: the five-strand identity, `b_{(ρ, U_{X'})}` (QS.2), `rebracketPre`
  have hFS : IsCastIso (fiveStrand X Y Y' Z Z') := by
    unfold fiveStrand
    tbc_closure [isCast_pentVar₁, isCast_assocCounit, isCast_pentShiftRight, isCast_tensorIdLeft, isCast_assocNat]
  have hCL : IsCastIso (closingLink X X' Y Y' Z Z') := by
    unfold closingLink
    tbc_closure [isCast_tensorLeftComp, hFS, isCast_braidNat_id_snd, isCast_rebracketPre]
  have hLink : IsCastIso (skeletonLink X X' Y Y' Z Z') := by
    unfold skeletonLink; exact hTT.symm.trans (hCL.trans hBT)
  -- the (w5) rebracketing of the bottom route
  have hFirst : IsCastIso (cyclicShiftThreeFirstIso X X' Y Y' Z Z') := by
    unfold cyclicShiftThreeFirstIso
    tbc_closure [isCast_rebracketPre, isCast_braidNat_id_snd, isCast_rebracketPostA, isCast_rebracketPostB]
  exact IsCast.ext hTop (hLink.trans (hBot.trans hFirst))

end Assemblies

end Cattrace.BraidedMonoidalBicategory

/-! ### The form step S7 of `openingsAgree` cites -/

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

set_option maxHeartbeats 2000000 in
/-- INSTANCE (O) of DAG node `lem_three_block_cyclic_shift_compat` in the form step S7 of
`lem_shadow_three_block_openings_agree_lower` cites: the residual goal of `openingsAgree` after S1-S6 as G3's erasure
leaves it (`lean/.sandbox/G3/threeblock/S7_GOAL_O.md`, md5 `ba47f04e`; the statement text is `S7_statement.txt` verbatim,
produced by `generalize_proofs` from the goal of `Main2.lean`; `simp only [erasure set]; exact shadowThreeBlockOpeningsAgree_S7 …`
closes `openingsAgree`). The 29 hypotheses `pf0 … pf28` are the 1-cell equalities behind the casts `eqToHom ⋯` of the goal
(each the `.choose` of an `IsCastIso` row of `ShadowThreeBlockCasts`; any proof of them is interchangeable, `IsCast.ext`),
so the theorem is stated for arbitrary proofs of them. The left side is `(kappaTop ≫ omegaTop).hom`, the right side
`(closedAssoc ≫ kappaBot ≫ omegaBot).hom`, each written `eqToHom ≫ atom ≫ eqToHom ≫ …` with the GENUINE atoms (the cells
the quasistrict ruling leaves weak: the interchangers between generating 1-cells) in the library's spelling — left:
`dR.k3 dP F`, `unitBlockMerge dP.coev dR.coev`, `dR.k10 dP Q`, `unitBlockMerge (Q ⊗ 1) (F ⊗ 1)` and its inverse,
`unitBlockMerge dR.ev dP.ev`, the inner opening `innerOpen dR dS M N` in the `𝟙 dP.coev` slot (`dR.k3 dS M`,
`unitBlockMerge dS.coev dR.coev`, `dR.w10 dS N`, `unitBlockMerge (N ⊗ 1) (M ⊗ 1)`), `blockInterchange (Q ⊗ 1) (blockClose dS P ⊗ 1)`,
`unitBlockMerge (Q ⊗ 1) ((N ⊗ 1) ⊗ (M ⊗ 1))`, `tensorIdCompLeft dR.ev (𝟙 ⊗ blockClose dS P) dP.ev`, `unitBlockMerge dP.ev dS.ev`
in the `𝟙 dR.ev` slot; right: `dR.k3 dS M`, `unitBlockMerge dS.coev dR.coev`, `dR.k10 dS G`, `unitBlockMerge (G ⊗ 1) (M ⊗ 1)`,
`unitBlockMerge dR.ev dS.ev`, `compTensorRightId dR.coev dS.coev (G ⊗ 1)`, the inner opening `innerOpen dS dP N Q` in the
`𝟙 dR.coev` slot (`dS.k3 dP N`, `unitBlockMerge dP.coev dS.coev`, `dS.w10 dP Q`, `unitBlockMerge (Q ⊗ 1) (N ⊗ 1)`),
`compTensorRightId dR.coev (dP.coev ⊗ dS.coev) (…)`⁻¹, `blockInterchange (blockClose dP R ⊗ 1) (M ⊗ 1)`⁻¹,
`unitBlockMerge dR.ev dP.ev` in the `𝟙 dS.ev` slot (`F = M ≫ dS.T ≫ N`, `G = N ≫ dP.T ≫ Q`).

**Source.** Campbell–Ponto, proof of Proposition 6.11 (Figure 6.14, `iterated_traces.tex` line 1111); DAG nodes
`lem_shadow_three_block_openings_agree_lower` S3-S7 and `lem_three_block_cyclic_shift_compat` (O).

**Proof** (the node's S3-S6, then the cast residue (O)). *Sorting.* The two sides carry the same genuine atoms up to the
decomposition at the composite boxes `F ⊗ 1`, `G ⊗ 1` (`lem_strong_trans_naturality_composite`: `dR.k3 dP F` against
`dR.k3 dS M` with `dS.T`'s factors, `dR.k10 dP Q` against `dR.k10 dS G`; `tensorIdCompLeft`/`compTensorRightId` at a
composite against the pasting at its factors) and up to the order in which they act on disjoint tensor factors
(`whisker_exchange`; the interchanger laws GM1-GM4 of `blockInterchange`/`unitBlockMerge`/`compTensorRightId`: naturality
in both slots, composition in each slot — `blockInterchange_comp_right_hom` iterated —, identity and tensor), the
casts `eqToHom pfᵢ` moving through by `eqToHom_comp_iff`/`conj_eqToHom_iff_heq`; both sides become one list of atoms in
the canonical order of S3 (splittings; the coevaluations to the front — `dR.k3`, `unitBlockMerge dP.coev dR.coev`,
`unitBlockMerge dS.coev dR.coev`, the inner openings; the boxes before the evaluations — `k10`, `w10`, `unitBlockMerge`
of the boxes; the evaluations to the end — `tensorIdCompLeft`, `blockInterchange`, `compTensorRightId`,
`unitBlockMerge` of the evaluations). *Residue.* Between matching atoms the remaining factors are casts between the
same 1-cells and agree by `IsCast.ext`; at the strand level they are the two assemblies of `cyclicShiftThree R R' P P' S S'`
from the braiding of the closed form, the instance `threeBlockOpeningsResidue R dR.dual P dP.dual S dS.dual`
(`topAssembly` against `skeletonLink ≫ botAssembly ≫ cyclicShiftThreeFirstIso`), whiskered by the prefix
`lunitInv I ≫ (𝟙 I ⊗ lunitInv I) ≫ (dP.coev ⊗ (dS.coev ⊗ dR.coev)) ≫ ((Q ⊗ 1) ⊗ ((N ⊗ 1) ⊗ (M ⊗ 1)))` and the suffix
`(dR.ev ⊗ (dP.ev ⊗ dS.ev)) ≫ (𝟙 I ⊗ lunit I) ≫ lunit I`, up to the cast bookkeeping of the sorting. ∎ -/
theorem shadowThreeBlockOpeningsAgree_S7
    (pf28 :
      dR.closedForm dS dP M N Q =
        dR.coev ≫
          (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
            (((𝟙 (unitObj B) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dR.dual)) ≫
              (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf27 :
      dR.coev ≫
          (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
            (((dP.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)) ≫
              (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dP.coev ⊗ₘ 𝟙 (ShadowSide.lower.pair R dR.dual))) ≫
            assocInv (P ⊗ dP.dual) R dR.dual ≫
              ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫
                (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf26 :
      lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            assocInv (P ⊗ dP.dual) R dR.dual ≫
              ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫
                (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (P ⊗ dP.dual) P dR.dual ≫
                (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫
                    (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf25 :
      lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (P ⊗ dP.dual) P dR.dual ≫
                (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  (((Q ⊗ₘ 𝟙 (dP.dual ⊗ P)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual)) ≫
                    (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫
              assocInv (R ⊗ dP.dual) P dR.dual ≫
                (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf24 :
      lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (R ⊗ dP.dual) P dR.dual ≫
                (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (R ⊗ dP.dual) P dR.dual ≫
                braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫
                  assocInv dR.dual (R ⊗ dP.dual) P ≫
                    (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
                      assoc (dR.dual ⊗ R) dP.dual P ≫
                        ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))
    (pf23 :
      lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (R ⊗ dP.dual) P dR.dual ≫
                braid ((R ⊗ dP.dual) ⊗ P) dR.dual ≫
                  assocInv dR.dual (R ⊗ dP.dual) P ≫
                    (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
                      assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B) =
        dR.passengerTop dS dP M N Q)
    (pf22 :
      lunitInv (unitObj B) ≫
          (dP.coev ⊗ₘ dR.coev) ≫
            ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫
              cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                dR.coev ≫
                  (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
                    (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫
                      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
    (pf21 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                dR.coev ≫
                  (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
                    (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫
                      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                lunitInv (unitObj B) ≫
                  ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (ShadowSide.lower.pair R dR.dual))) ≫
                    assocInv (S ⊗ dS.dual) R dR.dual ≫
                      ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
                        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
    (pf20 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                lunitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dR.coev) ≫
                    assocInv (S ⊗ dS.dual) R dR.dual ≫
                      ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
                        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                          ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                lunitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dR.coev) ≫
                    (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      assocInv (S ⊗ dS.dual) S dR.dual ≫
                        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                          (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫ (runit P ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
    (pf19 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                lunitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dR.coev) ≫
                    (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      assocInv (S ⊗ dS.dual) S dR.dual ≫
                        (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                          (((N ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫
                            (runit P ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                lunitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dR.coev) ≫
                    ((𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                      assocInv (P ⊗ dS.dual) S dR.dual ≫
                        (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
    (pf18 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dP.coev ×ₘ
                lunitInv (unitObj B) ≫
                  (dS.coev ⊗ₘ dR.coev) ≫
                    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      assocInv (P ⊗ dS.dual) S dR.dual ≫
                        (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual)) ≫
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  ((𝟙 (P ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫
                    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
    (pf17 :
      lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (((P ⊗ dS.dual) ⊗ S) ⊗ dR.dual)) ≫
                      (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual)) ≫
                    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S ⊗ dR.dual))) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
    (pf16 :
      lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫
                    ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                      lunit (unitObj B))
    (pf15 :
      lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫
                    (dR.ev ⊗ₘ (𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ dP.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫
                    (tensorFun B).map
                        (dR.ev ×ₘ
                          assocInv dP.dual (P ⊗ dS.dual) S ≫
                            (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫
                              assoc (dP.dual ⊗ P) dS.dual S ≫
                                ((𝟙 (ShadowSide.lower.pair dP.dual P) ⊗ₘ dS.ev) ≫ (dP.ev ⊗ₘ 𝟙 (unitObj B))) ≫
                                  runit (unitObj B)) ≫
                      lunit (unitObj B))
    (pf14 :
      lunitInv (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
            (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫
                    (tensorFun B).map
                        (dR.ev ×ₘ
                          assocInv dP.dual (P ⊗ dS.dual) S ≫
                            (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ≫
                              assoc (dP.dual ⊗ P) dS.dual S ≫ (dP.ev ⊗ₘ dS.ev) ≫ runit (unitObj B)) ≫
                      lunit (unitObj B) =
        dR.necklaceThree dS dP M N Q)
    (pf13 :
      dR.closedForm dS dP M N Q =
        dR.coev ≫
          (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
            (((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ≫
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf12 :
      dR.coev ≫
          (lunitInv R ⊗ₘ 𝟙 dR.dual) ≫
            (((dS.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual)) ≫
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          ((𝟙 (unitObj B) ⊗ₘ dR.coev) ≫ (dS.coev ⊗ₘ 𝟙 (ShadowSide.lower.pair R dR.dual))) ≫
            assocInv (S ⊗ dS.dual) R dR.dual ≫
              ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
                (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                    (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf11 :
      lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            assocInv (S ⊗ dS.dual) R dR.dual ≫
              ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
                (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                    (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (S ⊗ dS.dual) S dR.dual ≫
                (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  (((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dR.dual)) ≫
                    (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf10 :
      lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (S ⊗ dS.dual) S dR.dual ≫
                (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  (((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 (dS.dual ⊗ S)) ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ≫
                    (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            ((𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
              assocInv (R ⊗ dS.dual) S dR.dual ≫
                (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)
    (pf9 :
      lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (R ⊗ dS.dual) S dR.dual ≫
                (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev =
        lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (R ⊗ dS.dual) S dR.dual ≫
                braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫
                  assocInv dR.dual (R ⊗ dS.dual) S ≫
                    (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫
                      assoc (dR.dual ⊗ R) dS.dual S ≫
                        ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ dS.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B))
    (pf8 :
      lunitInv (unitObj B) ≫
          (dS.coev ⊗ₘ dR.coev) ≫
            ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
              assocInv (R ⊗ dS.dual) S dR.dual ≫
                braid ((R ⊗ dS.dual) ⊗ S) dR.dual ≫
                  assocInv dR.dual (R ⊗ dS.dual) S ≫
                    (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ≫
                      assoc (dR.dual ⊗ R) dS.dual S ≫ (dR.ev ⊗ₘ dS.ev) ≫ runit (unitObj B) =
        lunitInv (unitObj B) ≫
          ((dS.coev ⊗ₘ dR.coev) ≫ ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (ShadowSide.lower.pair R dR.dual))) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf7 :
      lunitInv (unitObj B) ≫
          (dS.coev ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dS.coev ≫
                  (lunitInv S ⊗ₘ 𝟙 dS.dual) ≫
                    (((𝟙 (unitObj B) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual) ≫ ((dP.coev ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 dS.dual)) ≫
                      (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                        ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf6 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (dS.coev ≫
                  (lunitInv S ⊗ₘ 𝟙 dS.dual) ≫
                    (((dP.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual)) ≫
                      (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                        ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (lunitInv (unitObj B) ≫
                  ((𝟙 (unitObj B) ⊗ₘ dS.coev) ≫ (dP.coev ⊗ₘ 𝟙 (ShadowSide.lower.pair S dS.dual))) ≫
                    assocInv (P ⊗ dP.dual) S dS.dual ≫
                      ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual) ≫
                        (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf5 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (lunitInv (unitObj B) ≫
                  (dP.coev ⊗ₘ dS.coev) ≫
                    assocInv (P ⊗ dP.dual) S dS.dual ≫
                      ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual) ≫
                        (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                          ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (lunitInv (unitObj B) ≫
                  (dP.coev ⊗ₘ dS.coev) ≫
                    (𝟙 (P ⊗ dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      assocInv (P ⊗ dP.dual) P dS.dual ≫
                        (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                          (((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ ((Q ⊗ₘ 𝟙 (unitObj B)) ⊗ₘ 𝟙 dS.dual)) ≫ (runit R ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf4 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (lunitInv (unitObj B) ≫
                  (dP.coev ⊗ₘ dS.coev) ≫
                    (𝟙 (P ⊗ dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      assocInv (P ⊗ dP.dual) P dS.dual ≫
                        (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                          (((Q ⊗ₘ 𝟙 (dP.dual ⊗ P)) ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual)) ≫
                            (runit R ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (tensorFun B).map
              (lunitInv (unitObj B) ≫
                  (dP.coev ⊗ₘ dS.coev) ≫
                    ((𝟙 (P ⊗ dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dS.dual))) ≫
                      assocInv (R ⊗ dP.dual) P dS.dual ≫
                        (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf3 :
      lunitInv (unitObj B) ≫
          (tensorFun B).map
              (lunitInv (unitObj B) ≫
                  (dP.coev ⊗ₘ dS.coev) ≫
                    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                      assocInv (R ⊗ dP.dual) P dS.dual ≫
                        (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫ ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual) ×ₘ
                dR.coev) ≫
            (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dP.coev ⊗ₘ dS.coev) ≫
                  ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                    assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ
                dR.coev) ≫
              (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf2 :
      lunitInv (unitObj B) ≫
          (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            (((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
                (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫ assocInv (R ⊗ dP.dual) P dS.dual ≫ (dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ
                  𝟙 (ShadowSide.lower.pair R dR.dual))) ≫
              (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫ cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                  (((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫ (𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)) ≫
                    cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B))
    (pf1 :
      lunitInv (unitObj B) ≫
          (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ≫
                  ((𝟙 (((R ⊗ dP.dual) ⊗ P) ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      ((dP.blockClose R ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
                    cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B) =
        lunitInv (unitObj B) ≫
          (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
                  cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
                    (tensorFun B).map
                        (assocInv dR.dual (R ⊗ dP.dual) P ≫
                            (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
                              assoc (dR.dual ⊗ R) dP.dual P ≫
                                ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ dP.ev) ≫ (dR.ev ⊗ₘ 𝟙 (unitObj B))) ≫
                                  runit (unitObj B) ×ₘ
                          dS.ev) ≫
                      lunit (unitObj B))
    (pf0 :
      lunitInv (unitObj B) ≫
          (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
            ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ≫
              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ≫
                  cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ≫
                    (tensorFun B).map
                        (assocInv dR.dual (R ⊗ dP.dual) P ≫
                            (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
                              assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ runit (unitObj B) ×ₘ
                          dS.ev) ≫
                      lunit (unitObj B) =
        dR.necklaceThree dS dP M N Q) :
    eqToHom pf28 ≫
        dR.coev ◁
            (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
              (dR.k3 dP (M ≫ dS.T ≫ N)).hom ▷
                ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
          eqToHom pf27 ≫
            lunitInv (unitObj B) ◁
                (unitBlockMerge dP.coev dR.coev).hom ▷
                  (assocInv (P ⊗ dP.dual) R dR.dual ≫
                    ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫
                      (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                        ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
                          (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
              eqToHom pf26 ≫
                lunitInv (unitObj B) ◁
                    (dP.coev ⊗ₘ dR.coev) ◁
                      (𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ◁
                        assocInv (P ⊗ dP.dual) P dR.dual ◁
                          (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ◁
                            (dR.k10 dP Q).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
                  eqToHom pf25 ≫
                    lunitInv (unitObj B) ◁
                        (dP.coev ⊗ₘ dR.coev) ◁
                          (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).hom ▷
                            (assocInv (R ⊗ dP.dual) P dR.dual ≫
                              (assoc R dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                                ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
                      eqToHom pf24 ≫
                        lunitInv (unitObj B) ◁
                            (dP.coev ⊗ₘ dR.coev) ◁
                              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ◁
                                assocInv (R ⊗ dP.dual) P dR.dual ◁
                                  braid ((R ⊗ dP.dual) ⊗ P) dR.dual ◁
                                    assocInv dR.dual (R ⊗ dP.dual) P ◁
                                      (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁
                                        assoc (dR.dual ⊗ R) dP.dual P ◁
                                          (unitBlockMerge dR.ev dP.ev).hom ▷ runit (unitObj B) ≫
                          eqToHom pf23 ≫
                            lunitInv (unitObj B) ◁
                                (dP.coev ⊗ₘ dR.coev) ◁
                                  (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).inv ▷
                                    (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                              eqToHom pf22 ≫
                                lunitInv (unitObj B) ◁
                                    (tensorFun B).map₂
                                        (𝟙 dP.coev ×ₘ
                                          dR.coev ◁
                                            (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
                                              (dR.k3 dS M).hom ▷
                                                ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                                                  ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                                                    (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ▷
                                      (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                                        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                                  eqToHom pf21 ≫
                                    lunitInv (unitObj B) ◁
                                        (tensorFun B).map₂
                                            (𝟙 dP.coev ×ₘ
                                              lunitInv (unitObj B) ◁
                                                (unitBlockMerge dS.coev dR.coev).hom ▷
                                                  (assocInv (S ⊗ dS.dual) R dR.dual ≫
                                                    ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
                                                      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                                                        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                                                          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ▷
                                          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                                            cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                                      eqToHom pf20 ≫
                                        lunitInv (unitObj B) ◁
                                            (tensorFun B).map₂
                                                (𝟙 dP.coev ×ₘ
                                                  lunitInv (unitObj B) ◁
                                                    (dS.coev ⊗ₘ dR.coev) ◁
                                                      (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                                                        assocInv (S ⊗ dS.dual) S dR.dual ◁
                                                          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
                                                            (dR.w10 dS N).hom ▷ (runit P ⊗ₘ 𝟙 dR.dual)) ▷
                                              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                                                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                                          eqToHom pf19 ≫
                                            lunitInv (unitObj B) ◁
                                                (tensorFun B).map₂
                                                    (𝟙 dP.coev ×ₘ
                                                      lunitInv (unitObj B) ◁
                                                        (dS.coev ⊗ₘ dR.coev) ◁
                                                          (unitBlockMerge (N ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷
                                                            (assocInv (P ⊗ dS.dual) S dR.dual ≫
                                                              (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                                                                ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ▷
                                                  (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                                                    cyclicShift R dR.dual P dP.dual ≫
                                                      (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                                              eqToHom pf18 ≫
                                                lunitInv (unitObj B) ◁
                                                    (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
                                                      (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
                                                        (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                                                          (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
                                                            (blockInterchange (Q ⊗ₘ 𝟙 dP.dual)
                                                                  (dS.blockClose P ⊗ₘ 𝟙 dR.dual)).hom ▷
                                                              (cyclicShift R dR.dual P dP.dual ≫
                                                                (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                                                  eqToHom pf17 ≫
                                                    lunitInv (unitObj B) ◁
                                                        (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
                                                          (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
                                                            (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual)
                                                                  ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)).hom ▷
                                                              ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                                                                (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                                                                  cyclicShift R dR.dual P dP.dual ≫
                                                                    (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                                                      eqToHom pf16 ≫
                                                        lunitInv (unitObj B) ◁
                                                            (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
                                                              (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
                                                                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                                                                  (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
                                                                    cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
                                                                      (tensorIdCompLeft dR.ev
                                                                            (𝟙 dP.dual ⊗ₘ dS.blockClose P) dP.ev).hom ▷
                                                                        lunit (unitObj B) ≫
                                                          eqToHom pf15 ≫
                                                            lunitInv (unitObj B) ◁
                                                                (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
                                                                  (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
                                                                    ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ
                                                                        (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                                                                      (𝟙 (R ⊗ dP.dual) ⊗ₘ
                                                                          assocInv (P ⊗ dS.dual) S dR.dual) ◁
                                                                        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S)
                                                                            dP.dual ◁
                                                                          (tensorFun B).map₂
                                                                              (𝟙 dR.ev ×ₘ
                                                                                assocInv dP.dual (P ⊗ dS.dual) S ◁
                                                                                  (assocInv dP.dual P dS.dual ⊗ₘ 𝟙 S) ◁
                                                                                    assoc (dP.dual ⊗ P) dS.dual S ◁
                                                                                      (unitBlockMerge dP.ev dS.ev).hom ▷
                                                                                        runit (unitObj B)) ▷
                                                                            lunit (unitObj B) ≫
                                                              eqToHom pf14 =
      eqToHom pf13 ≫
        dR.coev ◁
            (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
              (dR.k3 dS M).hom ▷
                ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                    (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
          eqToHom pf12 ≫
            lunitInv (unitObj B) ◁
                (unitBlockMerge dS.coev dR.coev).hom ▷
                  (assocInv (S ⊗ dS.dual) R dR.dual ≫
                    ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
                      (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                        ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                          (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
              eqToHom pf11 ≫
                lunitInv (unitObj B) ◁
                    (dS.coev ⊗ₘ dR.coev) ◁
                      (𝟙 (S ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                        assocInv (S ⊗ dS.dual) S dR.dual ◁
                          (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ◁
                            (dR.k10 dS (N ≫ dP.T ≫ Q)).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
                  eqToHom pf10 ≫
                    lunitInv (unitObj B) ◁
                        (dS.coev ⊗ₘ dR.coev) ◁
                          (unitBlockMerge (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) (M ⊗ₘ 𝟙 dR.dual)).hom ▷
                            (assocInv (R ⊗ dS.dual) S dR.dual ≫
                              (assoc R dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                                ((𝟙 R ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev) ≫
                      eqToHom pf9 ≫
                        lunitInv (unitObj B) ◁
                            (dS.coev ⊗ₘ dR.coev) ◁
                              ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                                assocInv (R ⊗ dS.dual) S dR.dual ◁
                                  braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁
                                    assocInv dR.dual (R ⊗ dS.dual) S ◁
                                      (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁
                                        assoc (dR.dual ⊗ R) dS.dual S ◁
                                          (unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B) ≫
                          eqToHom pf8 ≫
                            lunitInv (unitObj B) ◁
                                (compTensorRightId dR.coev dS.coev (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual)).hom ▷
                                  ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                                    cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                              eqToHom pf7 ≫
                                lunitInv (unitObj B) ◁
                                    (tensorFun B).map₂
                                        (dS.coev ◁
                                            (lunitInv S ⊗ₘ 𝟙 dS.dual) ◁
                                              (dS.k3 dP N).hom ▷
                                                ((assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                                                  ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫
                                                    (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ×ₘ
                                          𝟙 dR.coev) ▷
                                      ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                                        cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                                  eqToHom pf6 ≫
                                    lunitInv (unitObj B) ◁
                                        (tensorFun B).map₂
                                            (lunitInv (unitObj B) ◁
                                                (unitBlockMerge dP.coev dS.coev).hom ▷
                                                  (assocInv (P ⊗ dP.dual) S dS.dual ≫
                                                    ((𝟙 (P ⊗ dP.dual) ⊗ₘ N) ⊗ₘ 𝟙 dS.dual) ≫
                                                      (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                                                        ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫
                                                          (runit P ⊗ₘ 𝟙 dS.dual) ≫ (Q ⊗ₘ 𝟙 dS.dual)) ×ₘ
                                              𝟙 dR.coev) ▷
                                          ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                                            cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                                      eqToHom pf5 ≫
                                        lunitInv (unitObj B) ◁
                                            (tensorFun B).map₂
                                                (lunitInv (unitObj B) ◁
                                                    (dP.coev ⊗ₘ dS.coev) ◁
                                                      (𝟙 (P ⊗ dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ◁
                                                        assocInv (P ⊗ dP.dual) P dS.dual ◁
                                                          (assoc P dP.dual P ⊗ₘ 𝟙 dS.dual) ◁
                                                            (dS.w10 dP Q).hom ▷ (runit R ⊗ₘ 𝟙 dS.dual) ×ₘ
                                                  𝟙 dR.coev) ▷
                                              ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                                                cyclicShift R dR.dual S dS.dual ≫ (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                                          eqToHom pf4 ≫
                                            lunitInv (unitObj B) ◁
                                                (tensorFun B).map₂
                                                    (lunitInv (unitObj B) ◁
                                                        (dP.coev ⊗ₘ dS.coev) ◁
                                                          (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (N ⊗ₘ 𝟙 dS.dual)).hom ▷
                                                            (assocInv (R ⊗ dP.dual) P dS.dual ≫
                                                              (assoc R dP.dual P ⊗ₘ 𝟙 dS.dual) ≫
                                                                ((𝟙 R ⊗ₘ dP.ev) ⊗ₘ 𝟙 dS.dual) ≫ (runit R ⊗ₘ 𝟙 dS.dual)) ×ₘ
                                                      𝟙 dR.coev) ▷
                                                  ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                                                    cyclicShift R dR.dual S dS.dual ≫
                                                      (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                                              eqToHom pf3 ≫
                                                lunitInv (unitObj B) ◁
                                                    (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
                                                      (compTensorRightId dR.coev (dP.coev ⊗ₘ dS.coev)
                                                            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ≫
                                                              assocInv (R ⊗ dP.dual) P dS.dual ≫
                                                                (dP.blockClose R ⊗ₘ 𝟙 dS.dual))).inv ▷
                                                        ((𝟙 (R ⊗ dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                                                          cyclicShift R dR.dual S dS.dual ≫
                                                            (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                                                  eqToHom pf2 ≫
                                                    lunitInv (unitObj B) ◁
                                                        (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
                                                          ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁
                                                            (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
                                                              (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (R ⊗ dR.dual)) ◁
                                                                (blockInterchange (dP.blockClose R ⊗ₘ 𝟙 dS.dual)
                                                                      (M ⊗ₘ 𝟙 dR.dual)).inv ▷
                                                                  (cyclicShift R dR.dual S dS.dual ≫
                                                                    (dR.ev ⊗ₘ dS.ev) ≫ lunit (unitObj B)) ≫
                                                      eqToHom pf1 ≫
                                                        lunitInv (unitObj B) ◁
                                                            (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁
                                                              ((dP.coev ⊗ₘ dS.coev) ⊗ₘ dR.coev) ◁
                                                                (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
                                                                  (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual)) ◁
                                                                    cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual ◁
                                                                      (tensorFun B).map₂
                                                                          (assocInv dR.dual (R ⊗ dP.dual) P ◁
                                                                              (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ◁
                                                                                assoc (dR.dual ⊗ R) dP.dual P ◁
                                                                                  (unitBlockMerge dR.ev dP.ev).hom ▷
                                                                                    runit (unitObj B) ×ₘ
                                                                            𝟙 dS.ev) ▷
                                                                        lunit (unitObj B) ≫
                                                          eqToHom pf0 := by
  have hL := s7_chainL_ex3 dR dS dP M N Q pf28 pf27 pf26 pf25 pf24 pf23 pf22 pf21 pf20 pf19 pf18 pf17 pf16 pf15 pf14  -- ChainLeft: 19 witnesses
  cases hL with | intro Lw1 hL => ?_
  cases hL with | intro Lw2 hL => ?_
  cases hL with | intro Lw3 hL => ?_
  cases hL with | intro Lw4 hL => ?_
  cases hL with | intro Lw5 hL => ?_
  cases hL with | intro Lw6 hL => ?_
  cases hL with | intro Lw7 hL => ?_
  cases hL with | intro Lw8 hL => ?_
  cases hL with | intro Lw9 hL => ?_
  cases hL with | intro Lw10 hL => ?_
  cases hL with | intro Lw11 hL => ?_
  cases hL with | intro Lw12 hL => ?_
  cases hL with | intro Lw13 hL => ?_
  cases hL with | intro Lw14 hL => ?_
  cases hL with | intro Lw15 hL => ?_
  cases hL with | intro Lw16 hL => ?_
  cases hL with | intro Lw17 hL => ?_
  cases hL with | intro Lw18 hL => ?_
  cases hL with | intro Lw19 hL => ?_
  have hR := s7_chainR_ex3 dR dS dP M N Q pf13 pf12 pf11 pf10 pf9 pf8 pf7 pf6 pf5 pf4 pf3 pf2 pf1 pf0  -- ChainRight: 17 witnesses
  cases hR with | intro Rw1 hR => ?_
  cases hR with | intro Rw2 hR => ?_
  cases hR with | intro Rw3 hR => ?_
  cases hR with | intro Rw4 hR => ?_
  cases hR with | intro Rw5 hR => ?_
  cases hR with | intro Rw6 hR => ?_
  cases hR with | intro Rw7 hR => ?_
  cases hR with | intro Rw8 hR => ?_
  cases hR with | intro Rw9 hR => ?_
  cases hR with | intro Rw10 hR => ?_
  cases hR with | intro Rw11 hR => ?_
  cases hR with | intro Rw12 hR => ?_
  cases hR with | intro Rw13 hR => ?_
  cases hR with | intro Rw14 hR => ?_
  cases hR with | intro Rw15 hR => ?_
  cases hR with | intro Rw16 hR => ?_
  cases hR with | intro Rw17 hR => ?_
  exact hL.trans ((s7_phaseC dR dS dP M N Q Lw1 Lw2 Lw3 Lw4 Lw5 Lw6 Lw7 Lw8 Lw9 Lw10 Lw11 Lw12 Lw13 Lw14 Lw15 Lw16 Lw17 Lw18 Lw19 Rw1 Rw2 Rw3 Rw4 Rw5 Rw6 Rw7 Rw8 Rw9 Rw10 Rw11 Rw12 Rw13 Rw14 Rw15 Rw16 Rw17).trans hR.symm)  -- LEFT₀ = <sorted LEFT> = <final RIGHT> = RIGHT₀

end Cattrace.ShadowDatum
