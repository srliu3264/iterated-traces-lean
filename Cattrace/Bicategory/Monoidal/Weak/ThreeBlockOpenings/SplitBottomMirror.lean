import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCanonical.UpperLevels
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotSplitMirror

/-!
# The splitting of the bottom route, upper side (S1° of `lem_three_block_openings_sort_bot_upper`), as its own module

`splitBottomMirror` and `closedAssocMirror_trans_splitBottomMirror`, MOVED verbatim from `Weak/ThreeBlockOpeningsSortBotUpper.lean` (G2 hand su,
landed f764dc31) so that the upper levels parts (`SortBotLevelsHeadMirror` …) can import them without importing the node's module, and the node's
module can import the assembly: the import cycle `SortBotUpper ← HeadMirror ← … ← AssemblyMirror ← SortBotUpper` is cut here — the mirror of bc's
re-cut `ThreeBlockOpenings/SplitBottom` (50aac1a9, set 20261114T163229-G2-2684687). Names and statements unchanged; the docstrings are su's.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S P : B}
  (dR : ShadowDatum .upper R) (dS : ShadowDatum .upper S) (dP : ShadowDatum .upper P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-! ### S1°: the splitting of the bottom route -/

/-- The splitting of the bottom route (S1° of `lem_three_block_openings_sort_bot_upper`): `Cl°'_1 = Sh°_R(M ⊙ (T_S ⊙ G)) ≅ splitWordMirror` by
the rfl-unfolding of `Sh°_R`, `k1Mirror dR dS M G` (the seven factors of the pair `S`, the box `1_{R'} ⊗ G` composite) and the splitting of
`1_{R'} ⊗ G` into the seven factors of the pair `P` (`KappaMirrorGenericCells2.w1MirrorGen dR.dual dP N Q`, under the six factors before it),
glued by `≪⊗≫` as `splitIsoMirror` is. The first cell `eqToIso (mirrorShadowFunctor_obj dR _)` casts along
`Paper/ShadowUpperTransport.lean`'s `@[simp] theorem mirrorShadowFunctor_obj … := rfl` — the DEFINITIONAL unfolding
`(mirrorShadowFunctor d).obj M = d.coev ≫ ((𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A ≫ d.ev))` of `Sh°_R`, not a quasistrict equation (the design's
"rfl-unfolding of `Sh_R`, not a normalization", §1 item 1); it is the same first cell as the landed `kappaMirror` and bc's `splitIsoMirror`,
kept as `eqToIso` because the coherence instance of `≪⊗≫` does not see through `Functor.obj`; after `Iso.ext` it is `eqToHom rfl = 𝟙`.
Mirror of SB's `splitBottom`. -/
def splitBottomMirror : closedFormMirror' dR dS dP M N Q ≅ splitWordMirror dR dS dP M N Q :=
  eqToIso (mirrorShadowFunctor_obj dR (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))) ≪⊗≫
    whiskerLeftIso dR.coev
      (whiskerRightIso (k1Mirror dR dS M (N ≫ (dP.T ≫ Q))) (braid dR.dual R ≫ dR.ev)) ≪⊗≫
    whiskerLeftIso dR.coev (whiskerLeftIso (𝟙 dR.dual ⊗ₘ M) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ runitInv S)
      (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (𝟙 S ⊗ₘ dS.coev)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ assocInv S dS.dual S)
        (whiskerLeftIso (𝟙 dR.dual ⊗ₘ (dS.ev ⊗ₘ 𝟙 S)) (whiskerLeftIso (𝟙 dR.dual ⊗ₘ lunit S)
          (whiskerRightIso (w1MirrorGen dR.dual dP N Q) (braid dR.dual R ≫ dR.ev)))))))) ≪⊗≫
    Iso.refl _

set_option maxHeartbeats 1600000 in
/-- **S1°**: `Sh°_R(a°_1) ; splitBottomMirror = splitIsoMirror` — the two ways of splitting `1_{R'} ⊗ ((M ⊙ T_S ⊙ N) ⊙ (T_P ⊙ Q))` into its
fourteen whiskered factors agree, the associator of `⊙` on the box being carried by `Sh°_R` (`mirrorShadowFunctor_map`, `⊗.map₂ (𝟙 ×ₘ α_)`).
Mirror of SB's `closedAssoc_trans_splitBottom`, step for step.
PROOF (as written below, after the words). After `Iso.ext`, both sides are `C'_R ◁ (θ ▷ (b_{R',R} ⊙ E'_R))` for 2-cells `θ` from
`1 ⊗ ((M ⊙ (T_S ⊙ N)) ⊙ (T_P ⊙ Q))` to the fourteen-factor word, glued by the associators of `⊙` (`bicategoricalIsoComp`). On the left `θ` is
`⊗.map₂ (𝟙 ×ₘ α_) ; ⊗.map₂ (𝟙 ×ₘ (M ◁ α_))` (the two associators of `closedAssocMirror`, `⊗.map₂` of a composite being the composite,
`Prod.ext`) followed by the right-nested splittings of `k1Mirror dR dS M G` and `w1MirrorGen dR.dual dP N Q`; on the right it is the splittings
of `splitIsoMirror` (`k1Mirror dR dP F Q` then `w1Mirror dR dS M N`). In Lean the slot content of each side is a composite of the kit's
collected tensorators (`SplitGenericCellsFlatMirror.w1MirrorGen_hom_eq`: `k1Mirror = w1Mirror = w1MirrorGen` is `splitLeft` at the pair word
followed by four associators), and the two slot contents agree by `SortBotSplitMirror.bottomSlotMirror_eq` (`splitLeft_assoc` twice — the
inner one under `M ◁` by `splitLeft_whiskerLeft` —, `splitLeft_refine_left`, one node of `splitLeft_comp_hom`; the pseudofunctor-generic
facts of MS's `WordSplitAssoc` at `tensorLeft R'`); the rest is the coherence of `⊙`. -/
theorem closedAssocMirror_trans_splitBottomMirror :
    closedAssocMirror dR dS dP M N Q ≪≫ splitBottomMirror dR dS dP M N Q = splitIsoMirror dR dS dP M N Q := by
  have hm : (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ ((α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom ≫ M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) :
        𝟙 dR.dual ×ₘ ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ⟶ 𝟙 dR.dual ×ₘ (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))) =
      (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (α_ M (dS.T ≫ N) (dP.T ≫ Q)).hom :
        𝟙 dR.dual ×ₘ ((M ≫ (dS.T ≫ N)) ≫ (dP.T ≫ Q)) ⟶ 𝟙 dR.dual ×ₘ (M ≫ ((dS.T ≫ N) ≫ (dP.T ≫ Q)))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 dR.dual) ×ₘ (M ◁ (α_ dS.T N (dP.T ≫ Q)).hom) :
        𝟙 dR.dual ×ₘ (M ≫ ((dS.T ≫ N) ≫ (dP.T ≫ Q))) ⟶ 𝟙 dR.dual ×ₘ (M ≫ (dS.T ≫ (N ≫ (dP.T ≫ Q))))) := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have e : ∀ (x : R ⟶ R), eqToHom (mirrorShadowFunctor_obj dR x) = 𝟙 _ := fun x => rfl
  apply Iso.ext
  simp only [Iso.trans_hom, closedAssocMirror, Functor.mapIso_hom, whiskerLeftIso_hom, mirrorShadowFunctor_map, splitBottomMirror,
    splitIsoMirror, bicategoricalIsoComp, Iso.refl_hom, whiskerRightIso_hom, eqToIso.hom, e, k1Mirror_eq_w1MirrorGen,
    w1Mirror_eq_w1MirrorGen, Category.comp_id]
  rw [hm]
  simp only [w1MirrorGen_hom_eq]
  calc _ = dR.coev ◁ (bottomSlotMirror dR dS dP M N Q ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫ 𝟙 (splitWordMirror dR dS dP M N Q) := by
        simp only [bottomSlotMirror, flatFourteenMirror, bicategoricalComp, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = dR.coev ◁ ((canonicalSlotMirror dR dS dP M N Q ⊗≫ 𝟙 (flatFourteenMirror dR dS dP M N Q)) ▷ (braid dR.dual R ≫ dR.ev)) ⊗≫
          𝟙 (splitWordMirror dR dS dP M N Q) := by rw [bottomSlotMirror_eq]
    _ = _ := by
        simp only [canonicalSlotMirror, flatSixPMirror, flatFourteenMirror, bicategoricalComp, Category.assoc, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory

end Cattrace.ShadowDatum
