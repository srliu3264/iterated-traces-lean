import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirror
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.Strands

/-!
# The coherence residue of the three-block necklace, instance (O°) (upper openings)

DAG node `lem_three_block_cyclic_shift_compat`, INSTANCE (O°): the strand-level residue of
`lem_shadow_three_block_openings_agree_upper` (step S7°), the equality of the two assemblies of the mirrored
three-block cyclic shift `P^{(3)mir}_{[j]} = cyclicShiftThreeMirror` from the single braiding `b_{X',−}` of the
mirrored closed form `Cl°_j = Sh°_X(…)`, once the generating 1-cells `C'_i`, `f_i`, `E'_i` have been moved out by
the steps S1°-S6° of that node (Campbell–Ponto, proof of Proposition 6.11, Figure 6.14, read for the second shadow
of Theorem 6.18).

Six 0-cells `X X' Y Y' Z Z'` as in `cyclicShiftThreeMirror X X' Y Y' Z Z'` (at `j = 1`: `(R, dR.dual, P, dP.dual, S,
dS.dual)`); blocks `Bx° = Y' ⊗ X`, `By° = Z' ⊗ Y`, `Bz° = X' ⊗ Z`, `Ex° = X ⊗ X'`, `Ey° = Y ⊗ Y'`, `Ez° = Z ⊗ Z'` as in
`ThreeBlockCyclicShiftCompatMirror`; the compounds `W° = Z ⊗ (Z' ⊗ Y)` (the pair `Z` opened inside the strand `Y`)
and `V° = Y ⊗ (Y' ⊗ X)` (the pair `Y` opened inside the strand `X`).

The two routes of `openingsAgreeMirror` reach the strand level at two different *closed-form skeletons*, the
coherence 1-cells `((X' ⊗ Z) ⊗ (Z' ⊗ Y)) ⊗ (Y' ⊗ X) → ((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ (X ⊗ X')` that remain of
`C'_X ⊙ (U_{X'} ⊗ W) ⊙ b_{X',X} ⊙ E'_X` when the coevaluations, boxes and evaluations have been moved to the ends and
the closing words of the two inner pairs have crossed the braiding (`k14°` of `kappaMirror`, `strandShiftSecond/FirstMirror`):

* `closedSkeletonTopMirror` (the route `κ°^{(a)} ; ω°^{top}`: the pair `Y` opened first, the pair `Z` inside it):
  `b_{X',W°⊗Bx°}` with the closing a-parts `a•_{W°,Y',X}` and `a•_{Z,Z',Y}` after it;
* `closedSkeletonBotMirror` (the route `Sh°(a°) ; κ°^{(b)} ; ω°^{bot}`: the pair `Z` first, the pair `Y` inside):
  `b_{X',Z⊗(Z'⊗V°)}` with `a•_{Z,Z',V°}` and `a•_{Y,Y',X}` after it, the fully right-nested word.

`topAssemblyMirror : closedSkeletonTopMirror ≅ cyclicShiftThreeMirror` is the strand-level content of the top
route's assembly (the pentagonator cells `pentagonInvPairMirror` of `k15°` and of `closeOpenMirror`, the
naturality of `a•`, its units); `botAssemblyMirror : closedSkeletonBotMirror ≅ cyclicShiftThreeMirrorFirst` that of
the bottom route up to the (w5°) rebracketing, which is `cyclicShiftThreeMirrorFirstIso`; `skeletonLinkMirror` is
the identification of the two skeletons (the pseudonaturality of `b` at the five-strand rebracketing `ρ°`, QS.2,
and a five-strand pentagon identity `fiveStrandMirror`). The claim `threeBlockOpeningsResidueMirror`: the top
assembly equals the link followed by the bottom assembly and the rebracketing. Every factor is a cast under the
quasistrict ruling, so the theorem is `IsCast.ext`.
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
/-- INSTANCE (O°) of DAG node `lem_three_block_cyclic_shift_compat` (the residue of step S7° of
`lem_shadow_three_block_openings_agree_upper`; at `j = 1`: `(X, X', Y, Y', Z, Z') = (R, dR.dual, P, dP.dual, S,
dS.dual)`): the two assemblies of `P^{(3)mir}_{[j]} = cyclicShiftThreeMirror X X' Y Y' Z Z'` from the braiding of the
mirrored closed form agree. From the closed-form skeleton of the top route (`closedSkeletonTopMirror`, the pair `Y`
opened first): the top route's assembly `topAssemblyMirror` ((k5°) of `kappaTopMirror`, (w4°)-(w5°) of `omegaTopMirror`)
equals the identification of the two skeletons `skeletonLinkMirror`, followed by the bottom route's assembly
`botAssemblyMirror` ((k5°) of `kappaBotMirror`, (w4°) of `omegaBotMirror`) to the first-block form, followed by the
(w5°) rebracketing `cyclicShiftThreeMirrorFirstIso` (`omegaBotRebracketFront/BackMirror`).

**Source.** Campbell–Ponto, proof of Proposition 6.11 (Figure 6.14, `iterated_traces.tex` line 1111) read for the
upper side; DAG nodes `lem_three_block_cyclic_shift_compat` (O°) and `lem_shadow_three_block_openings_agree_upper`
S7°. What S1°-S6° leave of `openingsAgreeMirror` is the pair of 2-cells `(pre° ≫ c°_1 ≫ β°_1) ◁ − ▷ (e°_1 ≫ suf°)` of
this equation: the generating 1-cells, the unit cells they carry (`runitInvTensor`, `leftTwoUnitorAssocInv`, `k18°`,
`blockUnitMerge`, `υ_I`) and the interchangers between generating 1-cells are the common part; the skeletons record
where the two closing words stand after they have crossed the braiding (`k14°` of the two `kappaMirror`s,
`strandShiftSecondMirror` of `ω°^{top}`, `strandShiftFirstMirror` of `ω°^{bot}`), the two routes nesting the opened
pairs differently (`Y` outside / `Z` outside); `skeletonLinkMirror` is the pseudonaturality of `b` at the rebracketing
of the five strands that relates them (S6°: "the pseudonaturality 2-cells of `b` at the associators rebracketing
the block are related by `lem_strong_trans_naturality_composite`").

**Proof** (cast erasure): every factor is a cast under the quasistrict ruling — `pentagonInvPairMirror`
(`isCast_pentagonInvPairMirror`, G4's dictionary), `pentVar₁Mirror`, `pentShiftLeft` (`isCast_pentagonator`,
`isCast_assocUnit`, `isCast_assocCounit`), `assocInvNat` (`isCast_assocInvNat`), `tensorIdRight`
(`isCast_tensorIdRight`), `tensorLeftComp`, `tensorRightComp` (`isCast_tensorLeftComp`, `isCast_tensorRightComp`),
`(tensorFun B).mapId` (`isCast_mapId`), `assocUnit`, `assocCounit`, `braidNat` with the identity in the first slot
(`isCast_braidNat_id_fst`), `rebracketPreMirror`, `rebracketPostAMirror`, `rebracketPostBMirror` (the components of
`isCast_omegaBotRebracketFrontMirror`/`BackMirror`), the associators and unitors of `⊙`, whiskerings and `≪⊗≫` of
casts. Both sides are casts between the same two 1-cells; `IsCast.ext`. ∎ -/
theorem threeBlockOpeningsResidueMirror :
    (topAssemblyMirror X X' Y Y' Z Z').hom =
      (skeletonLinkMirror X X' Y Y' Z Z' ≪≫ botAssemblyMirror X X' Y Y' Z Z' ≪≫
        cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z').hom := by
  have : Bicategory.Strict B := MonoidalBicategory.strict
  have : IsGrayMonoid B := MonoidalBicategory.isGrayMonoid
  -- the closing cells of `closeOpenMirror`
  have hCR : IsCastIso (closeRebracketMirror Y Y' Z Z') := by
    unfold closeRebracketMirror; dict_closure_only [isCast_pentagonInvPairMirror, isCast_assocCounit]
  have hCP : IsCastIso (closePhiMirror X X' Y Y') := by
    unfold closePhiMirror; dict_closure_only [isCast_pentagonInvPairMirror]
  -- the top route: `k15°` at the compound and the assembly
  have hTT : IsCastIso (topTailShiftMirror X X' Y Y' Z Z') := by
    unfold topTailShiftMirror
    dict_closure_only [isCast_pentagonInvPairMirror, isCast_assocInvNat, isCast_tensorIdRight, isCast_assocCounit]
  have hTop : IsCastIso (topAssemblyMirror X X' Y Y' Z Z') := by
    unfold topAssemblyMirror; dict_closure_only [isCast_tensorRightComp, hCR]
  -- the bottom route: the tensorator pieces pre-closed, then `k15°` at the compound and the assembly
  have hP1 : IsCastIso (((tensorFun B).mapId (Z ⊗ Z', ((Y ⊗ Y') ⊗ X) ⊗ X')).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (assocUnit (Y ⊗ Y') X X')) ≪≫
      (tensorLeftComp (Z ⊗ Z') (assoc (Y ⊗ Y') X X') (assocInv (Y ⊗ Y') X X')).symm) :=
    (isCast_mapId _).symm.trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (isCast_assocUnit _ _ _)).trans
      (isCast_tensorLeftComp _ _ _).symm)
  have hP2 : IsCastIso (tensorRightComp (assoc (Z ⊗ Z') (Y ⊗ Y') X) (assocInv (Z ⊗ Z') (Y ⊗ Y') X) X' ≪≫
      (tensorFun B).map₂Iso (Iso.prod (assocUnit (Z ⊗ Z') (Y ⊗ Y') X).symm (Iso.refl (𝟙 X'))) ≪≫
      (tensorFun B).mapId (((Z ⊗ Z') ⊗ (Y ⊗ Y')) ⊗ X, X')) :=
    (isCast_tensorRightComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (isCast_assocUnit _ _ _).symm (IsCastIso.refl _)).trans
      (isCast_mapId _))
  have hBT : IsCastIso (botTailShiftMirror X X' Y Y' Z Z') := by
    unfold botTailShiftMirror
    dict_closure_only [isCast_pentagonInvPairMirror, isCast_assocInvNat, hP1, isCast_pentShiftLeft, hP2, isCast_assocCounit]
  have hP3 : IsCastIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (closePhiMirror X X' Y Y')) ≪≫
      (tensorLeftComp (Z ⊗ Z') (assoc Y (Y' ⊗ X) X' ≫ (𝟙 Y ⊗ₘ assoc Y' X X') ≫ assocInv Y Y' (X ⊗ X'))
        (assocInv (Y ⊗ Y') X X')).symm) :=
    (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) hCP).trans (isCast_tensorLeftComp _ _ _).symm
  have hP4 : IsCastIso (tensorLeftComp (Z ⊗ Z') (assocInv (Y ⊗ Y') X X') (assoc (Y ⊗ Y') X X') ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (Z ⊗ Z'))) (assocCounit (Y ⊗ Y') X X')) ≪≫
      (tensorFun B).mapId (Z ⊗ Z', (Y ⊗ Y') ⊗ (X ⊗ X'))) :=
    (isCast_tensorLeftComp _ _ _).trans ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (isCast_assocCounit _ _ _)).trans
      (isCast_mapId _))
  have hBot : IsCastIso (botAssemblyMirror X X' Y Y' Z Z') := by
    unfold botAssemblyMirror; dict_closure_only [hP3, hP4]
  -- the link of the skeletons: the five-strand identity, `b_{(U_{X'}, ρ°)}` (QS.2), `rebracketPreMirror`
  have hFS : IsCastIso (fiveStrandMirror X Y Y' Z Z') := by
    unfold fiveStrandMirror
    dict_closure_only [isCast_pentVar₁Mirror, isCast_assocUnit, isCast_pentShiftLeft, isCast_tensorIdRight, isCast_assocInvNat]
  have hCL : IsCastIso (closingLinkMirror X X' Y Y' Z Z') := by
    unfold closingLinkMirror
    dict_closure_only [isCast_tensorRightComp, hFS, isCast_braidNat_id_fst, isCast_rebracketPreMirror]
  have hLink : IsCastIso (skeletonLinkMirror X X' Y Y' Z Z') := by
    unfold skeletonLinkMirror; exact hTT.symm.trans (hCL.trans hBT)
  -- the (w5°) rebracketing of the bottom route
  have hFirst : IsCastIso (cyclicShiftThreeMirrorFirstIso X X' Y Y' Z Z') := by
    unfold cyclicShiftThreeMirrorFirstIso
    dict_closure_only [isCast_rebracketPreMirror, isCast_braidNat_id_fst, isCast_rebracketPostAMirror, isCast_rebracketPostBMirror]
  exact IsCast.ext hTop (hLink.trans (hBot.trans hFirst))

end Assemblies

end Cattrace.BraidedMonoidalBicategory
