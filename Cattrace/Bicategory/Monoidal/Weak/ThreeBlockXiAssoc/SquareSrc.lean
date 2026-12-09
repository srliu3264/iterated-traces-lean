import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Ends
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.EngSrcFrame
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Frame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelFront
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.SquareSrca

/-!
# Brick TΞ, region SF: the source frame of the lower route in the `D`-first normal form

DAG node `lem_three_block_xi_lower_source_frame` (region SF of `lem_three_block_xi_lower_normal_form`; G2 hand tx, 2026-12-02;
`lean/.sandbox/G2/txi_tx/REGIONS.md` §10). The statement is the agent's; no axiom of the braiding is used (frame work only).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Bridge of region SF, left** (DAG node `lem_three_block_xi_lower_source_frame`, step "bridges"): the flat chain `xiSrcFrameL` is the composite
of the first piece `xiBotFr` of the lower route, the `D`-front form `xiFrontTgt A B C D` of the merged rotation in the frame `xiBotFrame₁`, and the end
cell `xiEndSrc`.

Proof (coherence of the bicategory only — a regrouping). The three composites are `≪⊗≫`-chains, `xiBotFrame₁Iso` whiskers a chain by the prefix
`b_{A,(B⊗C)⊗D} ⊙ a ⊙ a` and the suffix `a`, and a whiskered chain is the chain of the whiskered cells; `xiSrcFrameL` lists the same eighteen cells
with the same prefixes and suffixes. `Iso.ext`, the chains unfolded to `hom`s, `bicategory`. -/
theorem xiSrcFrameL_eq (A B₁ C D : B) :
    xiSrcFrameL A B₁ C D =
      xiBotFr A B₁ C D ≪≫ xiBotFrame₁Iso (xiFrontTgt A B₁ C D) ≪≫ xiEndSrc A B₁ C D (threeBlockTgt A B₁ C) := by
  ext
  simp only [xiSrcFrameL, xiBotFr, xiBotFrame₁Iso, xiFrontTgt, xiEndSrc, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
  bicategory

/-- **Bridge of region SF, right** (DAG node `lem_three_block_xi_lower_source_frame`, step "bridges"): the flat chain `xiSrcFrameR` is the source
normal form `xiNFSrc` followed by `D ⊗ xiTurnFr`.

Proof (in words; functoriality of `⊗`, no axiom of the braiding). `xiNFSrc = Ξ_{D,A,B⊗C} ≪≫ xiNFUnit ≪≫ xiNFIso D ν_{A,B⊗C}⁻¹`. The factors
(x1)–(x4) of `threeBlockXiIso D A (B ⊗ C)` with their units and counits are the first seven cells of `xiSrcFrameR` (same cells, same whiskers up to
the associators of the bicategory). Its last factor (x5) is `whiskerLeftEquivCounit D ν = tensorLeftComp D b b ≪≫ (D ⊗ ν) ≪≫ tensor.mapId`
(`Struct`); `xiNFUnit` is `tensor.mapId⁻¹` and `xiNFIso D ν⁻¹` is `D ⊗ ν⁻¹`: the three cancel to the tensorator `tensorLeftComp D (b_{A,B⊗C})
(b_{B⊗C,A})` (functoriality of `⊗` on 2-cells, `tensorLeftIso₁₁` of an inverse pair). Then `D ⊗ xiTurnFr`, the image of the two cells
`b ◁ η_{a,(B,C,A)} ▷ b`, `− ◁ ε_{a,(A,B,C)}⁻¹` under `D ⊗ −`, is, between tensorators, `whiskerLeftEquivUnit D η` and
`(whiskerLeftEquivCounit D ε)⁻¹` on the letters (their definitions; naturality of the tensorators, as in `xiFrontHalf₁_eq`) — the cells 8, 9 of
`xiSrcFrameR`; the tensorators of `xiSrcFrameR` are the ones this leaves. -/
theorem xiSrcFrameR_eq (A B₁ C D : B) :
    xiSrcFrameR A B₁ C D = xiNFSrc A B₁ C D ≪≫ xiNFIso D (xiTurnFr A B₁ C) := by
  rw [xiSrcFrameR_nfSrc_turnFr_letters]
  ext
  simp only [xiSrcFrameR, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **Region SF of brick TΞ** (DAG node `lem_three_block_xi_lower_source_frame`): the first piece `xiBotFr` of the lower route, followed by the
`D`-front form `xiFrontTgt A B C D` of the merged rotation and the end cell `xiEndSrc`, is the source normal form `xiNFSrc` followed by `D ⊗` the
first piece `xiTurnFr` of the lower full-turn route. From the chain equation `xiSrcFrame_chain_eq` (`EngSrcFrame`: frame work only) and the two
bridges. -/
theorem xiBotFr_normalForm (A B₁ C D : B) :
    xiBotFr A B₁ C D ≪≫ xiBotFrame₁Iso (xiFrontTgt A B₁ C D) ≪≫ xiEndSrc A B₁ C D (threeBlockTgt A B₁ C) =
      xiNFSrc A B₁ C D ≪≫ xiNFIso D (xiTurnFr A B₁ C) := by
  rw [← xiSrcFrameL_eq, ← xiSrcFrameR_eq]
  exact xiSrcFrame_chain_eq A B₁ C D

end BraidedMonoidalBicategory

end Cattrace
