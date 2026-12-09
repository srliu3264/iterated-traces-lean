import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Ends
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.EngTgtFrame
import Cattrace.Bicategory.Monoidal.ThreeBlockBraiding
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.BotChain
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Frame
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.SquareTgta
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.SquareTgtb

/-!
# Brick TΞ, region TF: the target frame of the lower route in the `D`-first normal form

DAG node `lem_three_block_xi_lower_target_frame` (region TF of `lem_three_block_xi_lower_normal_form`; G2 hand tx, 2026-12-02;
`lean/.sandbox/G2/txi_tx/REGIONS.md` §10). Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the braiding as a pseudonatural
transformation (l. 1119: composition axiom, 2-naturality); the statement is the agent's. No shuffle axiom is used.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Bridge of region TF, left** (DAG node `lem_three_block_xi_lower_target_frame`, step "bridges"): the flat chain `xiTgtFrameL` is the last
piece `xiBotGlue₂` of the lower route followed by the target normal form `xiNFTgt`.

Proof (in words; functoriality of `⊗`, coherence). `xiNFTgt = xiAssocTopTail⁻¹ ≪≫ xiNFUnit ≪≫ xiNFIso D xiTurnTopTail`. The cells 1–3 of
`xiTgtFrameL` are those of `xiBotGlue₂`; the cells 4–8 are the five factors of `xiAssocTopTail` inverted in reverse order (`Iso.trans_symm`, the
whiskerings of inverses). `xiNFUnit` followed by `D ⊗ (ε_{a,(A,B,C)}⁻¹ ; ν_{A⊗B,C}⁻¹)` is, between tensorators and the unit constraint,
`(whiskerLeftEquivCounit D ε)⁻¹` followed by `(whiskerLeftEquivCounit D ν_{A⊗B,C})⁻¹` on the letters (their definitions in `Struct`; naturality of
the tensorators, as in `xiFrontHalf₁_eq`): the cells 9, 10, with the tensorators 11, 12. -/
theorem xiTgtFrameL_eq (A B₁ C D : B) :
    xiTgtFrameL A B₁ C D = xiBotGlue₂ A B₁ C D ≪≫ xiNFTgt A B₁ C D := by
  rw [xiNFTgt, xiTgtFrameL_nfUnit_topTail_letters]
  ext
  simp only [xiTgtFrameL, xiBotGlue₂, xiAssocTopTail, threeBlockXiIso, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- **Bridge of region TF, right** (DAG node `lem_three_block_xi_lower_target_frame`, step "bridges"): the flat chain `xiTgtFrameR` is the
`D`-back form `xiBackTgt C A B D` of the merged rotation in the frame `xiBotFrame₂`, the end cell `xiEndTgt` at `Ρ_{C,A,B}`, and `D ⊗ xiTurnCu`.

Proof (in words; functoriality of `⊗`, coherence). The cells 1–4 of `xiTgtFrameR` are those of `xiBackTgt C A B D` whiskered by the frame; the cells
5–15 are those of `xiEndTgt` before its two tensorators. `xiEndTgt`'s tensorators merge `D ⊗ Ρ`, `D ⊗ a`, `D ⊗ b`, `D ⊗ a` into one letter, and
`D ⊗ xiTurnCu` (the image of `− ◁ ε_{a,(C,A,B)} ▷ −`) is, between tensorators, `whiskerLeftEquivCounit D ε_{a,(C,A,B)}` on the letters
`(D ⊗ a•_{C,A,B}) ⊙ (D ⊗ a_{C,A,B})`: merging and splitting again cancel (`tensorLeftComp₃` and its inverse; naturality of the tensorators), which
leaves the cells 16–19. -/
theorem xiTgtFrameR_eq (A B₁ C D : B) :
    xiTgtFrameR A B₁ C D =
      xiBotFrame₂Iso (xiBackTgt C A B₁ D) ≪≫ xiEndTgt A B₁ C D (threeBlockTgt C A B₁) ≪≫ xiNFIso D (xiTurnCu A B₁ C) := by
  rw [xiTgtFrameR_endTgt_turnCu_letters]
  ext
  simp only [xiTgtFrameR, xiBotFrame₂Iso, xiBackTgt, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **Region TF of brick TΞ** (DAG node `lem_three_block_xi_lower_target_frame`): the last piece `xiBotGlue₂` of the lower route followed by the
target normal form `xiNFTgt` is the `D`-back form `xiBackTgt C A B D` of the merged rotation `Ρ_{C⊗D,A,B}`, the end cell `xiEndTgt`, and `D ⊗` the
last piece `xiTurnCu` of the lower full-turn route. From the chain equation `xiTgtFrame_chain_eq` (`EngTgtFrame`) and the two bridges. -/
theorem xiBotGlue₂_normalForm (A B₁ C D : B) :
    xiBotGlue₂ A B₁ C D ≪≫ xiNFTgt A B₁ C D =
      xiBotFrame₂Iso (xiBackTgt C A B₁ D) ≪≫ xiEndTgt A B₁ C D (threeBlockTgt C A B₁) ≪≫ xiNFIso D (xiTurnCu A B₁ C) := by
  rw [← xiTgtFrameL_eq, ← xiTgtFrameR_eq]
  exact xiTgtFrame_chain_eq A B₁ C D

end BraidedMonoidalBicategory

end Cattrace
