import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockNecklaceUpper
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockOpeningUpper
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.CompatCells
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper

/-!
# The mirrored swap `σ°`, the intrinsic top swap `T°^{top}` and the partial openings `ω°^{top}`, `ω°^{bot}` in `hom` form

Step S1 of the upper transport (B°), `lem_three_block_swaps_transport_top_upper` (G1 hand IV; a `lean.parts` module of that node,
beside `TransportTopBoxLevel` and `TransportTopJunction`; the mirror of G4 hand TT's `SwapHoms` / `OpeningHoms` for the lower (B)):
every `≪⊗≫`-glued iso of `ShadowRearrangementUpper` (`s1Mirror`, `s2Mirror`, `s4Mirror`, `sigmaMirror`),
`Weak.ThreeBlockCanonical.CompatCells` (`swapTopBlockMirror`, `unitSwapTopPreMirror`, `unitSwapTopSufMirror`, `stbsm_swapTopIntrinsic`) and
`ShadowThreeBlockOpeningUpper` (the parts of `omegaTopMirror` and `omegaBotMirror`, `evalTailMirror`) written as the `⊗≫`-chain of its
whiskered cells, so that the sorting proofs can `rw` with them. The statements are the definitions with `.hom` pushed through the glue
(`bicategoricalIsoComp_hom`: `(η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom`), the whiskerings and the inverses; the cells `innerOpenMirror`,
`closeOpenMirror`, `strandShiftFirstMirror`, `strandShiftSecondMirror`, `cyclicShiftMirrorBraid`, `cyclicShiftThreeMirrorFirstIso`, the
tensorator cells and the unit cells stay named. Source: the agent's bookkeeping for Campbell–Ponto, proof of Proposition 6.11
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111); no mathematics beyond the definitions.
Not restated here (G2 landed them meanwhile, under the same names, in `Weak.ThreeBlockOpenings.SortBotLevelsOpenMirror`,
`SortBotLevelsTailMirror` and `EvalLinkMirrorHoms`): `omegaBotOpenMirror_hom`, `omegaBotRebracketFrontMirror_hom`, `omegaBotTailMirror_hom`,
`omegaTopTailMirror_hom`; the transport does not use them (it uses `TransportTopBoxLevel`'s `_gen` forms and `omegaBotRebracketMirror_hom_firstIso`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

/-- `(η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom`: the glue of isomorphisms is the glue of their `hom`s (by definition of
`bicategoricalIsoComp` and `bicategoricalComp`). -/
theorem bicategoricalIsoComp_hom {C : Type u} [Bicategory.{w, v} C] {a b : C} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] (η : f ≅ g) (θ : h ≅ i) : (η ≪⊗≫ θ).hom = η.hom ⊗≫ θ.hom :=
  rfl

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section SwapCells

variable (X X' Y Y' Z Z' : B)

/-- `swapTopBlockMirror` in `hom` form. -/
theorem swapTopBlockMirror_hom :
    (swapTopBlockMirror X X' Y Y' Z Z').hom =
      𝟙 _ ⊗≫ ((assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ braid (Y' ⊗ X) ((X' ⊗ Z) ⊗ (Z' ⊗ Y))) ◁ (((assocUnit (X' ⊗ Z) (Z' ⊗ Y) (Y' ⊗ X)).inv ▷ (cyclicShiftThreeMirror X X' Y Y' Z Z')))) ⊗≫ ((assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y)) ◁ (((braidNat (𝟙 (Y' ⊗ X)) (assoc X' Z (Z' ⊗ Y))).inv ▷ (cyclicShiftMirror X X' (Z ⊗ (Z' ⊗ Y)) Y' ≫ ((assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y')) ⊗ₘ 𝟙 (X ⊗ X')))))) ⊗≫ ((assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ (𝟙 (Y' ⊗ X) ⊗ₘ assoc X' Z (Z' ⊗ Y))) ◁ ((((cyclicShiftMirrorBraid X X' (Z ⊗ (Z' ⊗ Y)) Y').hom) ▷ ((assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y')) ⊗ₘ 𝟙 (X ⊗ X'))))) ⊗≫ ((assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ (𝟙 (Y' ⊗ X) ⊗ₘ assoc X' Z (Z' ⊗ Y)) ≫ cyclicShiftMirror (Z ⊗ (Z' ⊗ Y)) Y' X X') ◁ ((braidNat (𝟙 (X ⊗ X')) (assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y'))).inv)) ⊗≫ ((assoc (Y' ⊗ X) (X' ⊗ Z) (Z' ⊗ Y) ≫ (𝟙 (Y' ⊗ X) ⊗ₘ assoc X' Z (Z' ⊗ Y)) ≫ cyclicShiftMirror (Z ⊗ (Z' ⊗ Y)) Y' X X' ≫ (𝟙 (X ⊗ X') ⊗ₘ (assoc Z (Z' ⊗ Y) Y' ≫ (𝟙 Z ⊗ₘ assoc Z' Y Y') ≫ assocInv Z Z' (Y ⊗ Y')))) ◁ (((assocCounit (X ⊗ X') (Z ⊗ Z') (Y ⊗ Y')).inv ▷ (braid (X ⊗ X') ((Z ⊗ Z') ⊗ (Y ⊗ Y')))))) ⊗≫ (((cyclicShiftThreeMirrorFirstIso Y Y' Z Z' X X').hom) ▷ (assoc (X ⊗ X') (Z ⊗ Z') (Y ⊗ Y') ≫ braid (X ⊗ X') ((Z ⊗ Z') ⊗ (Y ⊗ Y')))) ⊗≫ ((cyclicShiftThreeMirror Y Y' Z Z' X X' ≫ assoc (X ⊗ X') (Z ⊗ Z') (Y ⊗ Y') ≫ braid (X ⊗ X') ((Z ⊗ Z') ⊗ (Y ⊗ Y'))) ◁ ((assocUnit (Z ⊗ Z') (Y ⊗ Y') (X ⊗ X')).hom)) ⊗≫ 𝟙 _ := by
  simp only [swapTopBlockMirror, bicategoricalIsoComp_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `unitSwapTopPreMirror` in `hom` form. -/
theorem unitSwapTopPreMirror_hom :
    (unitSwapTopPreMirror B).hom =
      𝟙 _ ⊗≫ braidUnitRunitInvIso.inv ▷ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ⊗≫ (runitInv (unitObj B)) ◁ (braidNat (𝟙 (unitObj B)) (runitInv (unitObj B))).inv ⊗≫ runitInvUnitSplit.hom ▷ (braid (unitObj B) (unitObj B ⊗ unitObj B)) ⊗≫ ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B)) ◁ ((assocUnit (unitObj B) (unitObj B) (unitObj B)).hom)) ⊗≫ 𝟙 _ := by
  simp only [unitSwapTopPreMirror, bicategoricalIsoComp_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `unitSwapTopSufMirror` in `hom` form. -/
theorem unitSwapTopSufMirror_hom :
    (unitSwapTopSufMirror B).hom =
      𝟙 _ ⊗≫ ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B)) ◁ (((assocUnit (unitObj B) (unitObj B) (unitObj B)).inv ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B)) ◁ (((braidNat (𝟙 (unitObj B)) (runit (unitObj B))).inv ▷ (runit (unitObj B)))) ⊗≫ ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ◁ braidUnitRunitIso.hom) ⊗≫ (assoc (unitObj B) (unitObj B) (unitObj B)) ◁ runitUnitMerge.hom ⊗≫ ((assocUnit (unitObj B) (unitObj B) (unitObj B)).inv ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [unitSwapTopSufMirror, bicategoricalIsoComp_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

end SwapCells

end BraidedMonoidalBicategory

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Sigma

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (M : R ⟶ S) (N : S ⟶ R)

/-- `s1Mirror` in `hom` form. -/
theorem s1Mirror_hom :
    (s1Mirror dR dS).hom =
      braidUnitRunitInvIso.inv ▷ (dR.coev ⊗ₘ dS.coev) ≫ (α_ _ _ _).hom ≫ (runitInv (unitObj B)) ◁ (braidNat dS.coev dR.coev).inv := by
  simp only [s1Mirror, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `s2Mirror` in `hom` form. -/
theorem s2Mirror_hom :
    (s2Mirror dR dS M N).hom =
      (braidNat (𝟙 dS.dual ⊗ₘ N) (𝟙 dR.dual ⊗ₘ M)).inv := by
  simp only [s2Mirror, Iso.symm_hom]

/-- `s4Mirror` in `hom` form. -/
theorem s4Mirror_hom :
    (s4Mirror dR dS).hom =
      (α_ _ _ _).inv ≫ (braidNat dR.ev dS.ev).inv ▷ (runit (unitObj B)) ≫ (α_ _ _ _).hom ≫ (dR.ev ⊗ₘ dS.ev) ◁ braidUnitRunitIso.hom := by
  simp only [s4Mirror, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `sigmaMirror` in `hom` form. -/
theorem sigmaMirror_hom :
    (sigmaMirror dR dS M N).hom =
      𝟙 _ ⊗≫ (((s1Mirror dR dS).hom) ▷ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))) ⊗≫ ((runitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev) ◁ ((((s2Mirror dR dS M N).hom) ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev) ◁ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ◁ ((((cyclicShiftMirrorBraid R dR.dual S dS.dual).hom) ▷ ((dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))) ⊗≫ (runitInv (unitObj B)) ◁ (((dS.coev ⊗ₘ dR.coev) ◁ ((((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ◁ (((cyclicShiftMirror S dS.dual R dR.dual) ◁ ((s4Mirror dR dS).hom))))))) ⊗≫ 𝟙 _ := by
  simp only [sigmaMirror, bicategoricalIsoComp_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

end Sigma

section ThreeBlock

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- `stbsm_swapTopIntrinsic` in `hom` form. -/
theorem stbsm_swapTopIntrinsic_hom :
    (stbsm_swapTopIntrinsic dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ (((unitSwapTopPreMirror B).hom) ▷ (((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ≫ (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁ (((stbsm_tgtNat dP.coev dR.coev dS.coev).inv ▷ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev)) ◁ (((stbsm_tgtNat (𝟙 dP.dual ⊗ₘ Q) (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ N)).inv ▷ (cyclicShiftThreeMirror R dR.dual P dP.dual S dS.dual ≫ ((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫ (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N))) ◁ ((((swapTopBlockMirror R dR.dual P dP.dual S dS.dual).hom) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫ (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual) ◁ (((stbsm_tgtNat dR.ev dS.ev dP.ev).inv ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ ((dP.coev ⊗ₘ dR.coev) ⊗ₘ dS.coev) ≫ (((𝟙 dP.dual ⊗ₘ Q) ⊗ₘ (𝟙 dR.dual ⊗ₘ M)) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ cyclicShiftThreeMirror P dP.dual S dS.dual R dR.dual ≫ ((dR.ev ⊗ₘ dS.ev) ⊗ₘ dP.ev)) ◁ ((unitSwapTopSufMirror B).hom)) ⊗≫ 𝟙 _ := by
  simp only [stbsm_swapTopIntrinsic, bicategoricalIsoComp_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `omegaTopOpenRestMirror` in `hom` form. -/
theorem omegaTopOpenRestMirror_hom :
    (omegaTopOpenRestMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((tensorRightComp ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P)) (dP.dual ⊗ P)).inv) ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (((tensorRightComp (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (dP.dual ⊗ P)).inv ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (((blockInterchange (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) (𝟙 dP.dual ⊗ₘ Q)).inv ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ 𝟙 (dP.dual ⊗ P)) ◁ (((blockInterchange (assoc dR.dual S (dS.dual ⊗ P)) (𝟙 dP.dual ⊗ₘ Q)).inv ▷ (((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ ((((blockUnitMerge ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) (𝟙 dP.dual ⊗ₘ Q)).hom) ▷ ((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ ((𝟙 dR.dual ⊗ₘ blockCloseMirror dS P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopOpenRestMirror, bicategoricalIsoComp_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `omegaTopOpenMirror` in `hom` form. -/
theorem omegaTopOpenMirror_hom :
    (omegaTopOpenMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ ((runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ dP.coev) ◁ ((((blockUnitMerge (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N))) (𝟙 dP.dual ⊗ₘ Q)).inv) ▷ (cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((((compTensorRightId dP.coev dR.coev (𝟙 dR.dual ⊗ₘ (M ≫ (dS.T ≫ N)))).hom)) ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((((tensorFun B).map₂Iso (Iso.prod (innerOpenMirror dR dS M N) (Iso.refl dP.coev))).hom) ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B)) ◁ ((((tensorIdCompRight dP.coev (runitInv (unitObj B)) ((dR.coev ⊗ₘ dS.coev) ≫ ((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).inv) ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((compTensorRightId dP.coev (dR.coev ⊗ₘ dS.coev) (((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ≫ assoc dR.dual S (dS.dual ⊗ P) ≫ (𝟙 dR.dual ⊗ₘ blockCloseMirror dS P))).inv) ▷ ((𝟙 (dR.dual ⊗ P) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ≫ cyclicShiftMirror R dR.dual P dP.dual ≫ (dP.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))) ⊗≫ (omegaTopOpenRestMirror dR dS dP M N Q).hom := by
  simp only [omegaTopOpenMirror, bicategoricalIsoComp_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]


/-- `omegaTopCloseMirror` in `hom` form. -/
theorem omegaTopCloseMirror_hom :
    (omegaTopCloseMirror dR dS dP M N Q).hom =
      (runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ ((omegaTopTailMirror dR dS dP).hom))))))))) ⊗≫ 𝟙 _ := by
  simp only [omegaTopCloseMirror, bicategoricalIsoComp_hom, Iso.refl_hom, whiskerLeftIso_hom]

/-- `omegaTopMirror` in `hom` form. -/
theorem omegaTopMirror_hom :
    (omegaTopMirror dR dS dP M N Q).hom =
      (omegaTopOpenMirror dR dS dP M N Q).hom ≫ (omegaTopCloseMirror dR dS dP M N Q).hom := by
  simp only [omegaTopMirror, Iso.trans_hom]

/-- `evalTailMirror` in `hom` form. -/
theorem evalTailMirror_hom :
    (evalTailMirror dR dS dP).hom =
      (dS.ev ⊗ₘ (dP.ev ⊗ₘ dR.ev)) ◁ runitUnitMerge.hom ⊗≫ (((assocInvNat dS.ev dP.ev dR.ev).hom) ▷ ((runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))) ⊗≫ 𝟙 _ := by
  simp only [evalTailMirror, bicategoricalIsoComp_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `omegaBotOpenRestMirror` in `hom` form. -/
theorem omegaBotOpenRestMirror_hom :
    (omegaBotOpenRestMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ ((runitInv (unitObj B)) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ◁ (((𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ (((𝟙 (dR.dual ⊗ R) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((((blockInterchange (𝟙 dR.dual ⊗ₘ M) (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)).hom) ▷ (cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ◁ (((𝟙 (dR.dual ⊗ R) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ ((((blockInterchange (𝟙 dR.dual ⊗ₘ M) (assoc dS.dual P (dP.dual ⊗ R))).hom) ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))))) ⊗≫ ((runitInv (unitObj B)) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ◁ ((((unitBlockMerge (𝟙 dR.dual ⊗ₘ M) ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))).hom) ▷ ((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ≫ (𝟙 (dR.dual ⊗ S) ⊗ₘ (𝟙 dS.dual ⊗ₘ blockCloseMirror dP R)) ≫ cyclicShiftMirror R dR.dual S dS.dual ≫ (dS.ev ⊗ₘ dR.ev) ≫ runit (unitObj B))))))))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotOpenRestMirror, bicategoricalIsoComp_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]



/-- `omegaBotCloseMirror` in `hom` form. -/
theorem omegaBotCloseMirror_hom :
    (omegaBotCloseMirror dR dS dP M N Q).hom =
      (runitInv (unitObj B)) ◁ (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ◁ (((dR.coev ⊗ₘ (dS.coev ⊗ₘ dP.coev)) ◁ ((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ ((𝟙 dS.dual ⊗ₘ N) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q))) ◁ (((𝟙 (dR.dual ⊗ S) ⊗ₘ assoc dS.dual P (dP.dual ⊗ R)) ◁ ((omegaBotTailMirror dR dS dP).hom))))))))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotCloseMirror, bicategoricalIsoComp_hom, Iso.refl_hom, whiskerLeftIso_hom]


/-- `omegaBotRebracketBackMirror` in `hom` form. -/
theorem omegaBotRebracketBackMirror_hom :
    (omegaBotRebracketBackMirror dR dS dP M N Q).hom =
      𝟙 _ ⊗≫ ((runitInv (unitObj B)) ◁ (((runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ ((((dR.coev ⊗ₘ dS.coev) ⊗ₘ dP.coev) ◁ (((((𝟙 dR.dual ⊗ₘ M) ⊗ₘ (𝟙 dS.dual ⊗ₘ N)) ⊗ₘ (𝟙 dP.dual ⊗ₘ Q)) ◁ (((assoc dR.dual S (dS.dual ⊗ P) ⊗ₘ 𝟙 (dP.dual ⊗ R)) ◁ (((assoc dR.dual (S ⊗ (dS.dual ⊗ P)) (dP.dual ⊗ R)) ◁ (((braid dR.dual ((S ⊗ (dS.dual ⊗ P)) ⊗ (dP.dual ⊗ R))) ◁ (((((rebracketPostAMirror dR.dual R dP.dual P dS.dual S).hom ≫ (rebracketPostBMirror dR.dual R dP.dual P dS.dual S).hom)) ▷ (((dS.ev ⊗ₘ dP.ev) ⊗ₘ dR.ev) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))))))))))))))) ⊗≫ 𝟙 _ := by
  simp only [omegaBotRebracketBackMirror, bicategoricalIsoComp_hom, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]

/-- `omegaBotMirror` in `hom` form. -/
theorem omegaBotMirror_hom :
    (omegaBotMirror dR dS dP M N Q).hom =
      (omegaBotOpenMirror dR dS dP M N Q).hom ≫ (omegaBotCloseMirror dR dS dP M N Q).hom ≫ (omegaBotRebracketFrontMirror dR dS dP M N Q).hom ≫ (omegaBotRebracketBackMirror dR dS dP M N Q).hom := by
  simp only [omegaBotMirror, Iso.trans_hom]

end ThreeBlock

end ShadowDatum

end Cattrace
