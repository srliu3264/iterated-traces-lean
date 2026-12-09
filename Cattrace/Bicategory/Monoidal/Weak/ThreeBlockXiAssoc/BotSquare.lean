import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Peel
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.SquareSrc
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.SquareGlue
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.SquareTgt

/-!
# Brick TΞ, region SqB: the lower route is the image of the lower full-turn route in the `D`-first frame

DAG node `lem_three_block_xi_lower_normal_form` (region SqB of `lem_three_block_xi_associativity`; G2 hand tx, 2026-12-02; region split
`lean/.sandbox/G2/txi_tx/REGIONS.md` §10). Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the axioms (1,3), (2,2),
(3,1) (l. 1182-1792), the modification axioms of `R`, `S` (l. 1122-1180) and the 2-naturality of the braiding (l. 1119); the statement is the
agent's. This is the whole four-letter BRAIDED content of the brick: no syllepsis axiom is used here (the two `ν` of the lower route are carried
by the naturality of `⊗`), and the Yang–Baxter/Zamolodchikov content enters through ONE instance of the 2-naturality of `b_{−,D}`. The statement
is proved here from seven squares, each a named theorem of its own module (`SquareSrc`, `Peel`, `Ends`, `SquareGlue`, `SquareTgt`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Region SqB of brick TΞ** (DAG node `lem_three_block_xi_lower_normal_form`): in the `D`-first frame of `ThreeBlockXiAssoc.Frame` the
lower route `xiAssocBot` (split by `Ξ⁻¹_{D⊗A,B,C}`, merge by `Ξ_{C⊗D,A,B}`, a-glue) is `D ⊗ xiTurnBot` (split by `Ξ⁻¹_{A,B,C}`, merge by
`Ξ_{C,A,B}` on the three-block word).

Proof (in words; seven squares, Iso algebra; `⟦·⟧₁`, `⟦·⟧₂` are the whiskerings `xiBotFrame₁Iso`, `xiBotFrame₂Iso` into the two frames of the
lower route, `BotChain`).
(0) Both routes are split at their two `Ξ`-cells (`xiAssocBot_eq_pieces`, `xiTurnBot_eq_pieces`):
`xiAssocBot = xiBotFr ≪≫ ⟦Ξ⁻¹_{D⊗A,B,C}⟧₁ ≪≫ xiBotGlue₁ ≪≫ ⟦Ξ_{C⊗D,A,B}⟧₂ ≪≫ xiBotGlue₂` and
`xiTurnBot = xiTurnFr ≪≫ ⟦Ξ⁻¹_{A,B,C}⟧ ≪≫ xiTurnRe ≪≫ ⟦Ξ_{C,A,B}⟧ ≪≫ xiTurnCu`; compose both sides of the claim with `xiNFTgt`.
(TF) `xiBotGlue₂_normalForm` (`SquareTgt`): the last glue followed by `xiNFTgt` is the `D`-back form `xiBackTgt C A B D` of the merged rotation, the
end cell `xiEndTgt` and `D ⊗ xiTurnCu` — frame work and the composition law of the pass.
(PB) `threeBlockXiIso_peelBack C A B D` (`Peel`): `Ξ_{C⊗D,A,B}` is `Ξ_{C,A,B} ⊗ D` between the `D`-back forms — Stay's (1,3) at `(A,B,C,D)`,
(2,2) at `(B,A,C,D)`, the modification axiom of `R`, the 2-naturality of `b` at `ν`.
(NAT) `xiEndTgt_natural` at `Ξ_{C,A,B}` (`Ends`): ONE instance of the 2-naturality of the braiding `b_{−,D}` at the 2-cell `Ξ_{C,A,B}` — the
Zamolodchikov tetrahedron of the letters `A B C D`, in passer form.
(M2) `xiBotGlue₁_normalForm` (`SquareGlue`): the two `D`-first normal forms of the triple rotation `ρ_A ; ρ_B ; ρ_C` agree — Stay's (3,1) at
`(C,B,A,D)`, the composition law and the 2-naturality of the pass at `R_1(B,C,A)`.
(PF) `threeBlockXiIso_peelFront A B C D` (`Peel`), solved for `Ξ⁻¹_{D⊗A,B,C}`: `Ξ_{D⊗A,B,C}` is `D ⊗ Ξ_{A,B,C}` between the `D`-front forms —
Stay's (1,3) at `(B,C,D,A)` and `(C,D,A,B)`, (2,2) at `(C,B,D,A)`, the modification axiom of `R`.
(EsN) `xiEndSrc_natural` at `Ξ⁻¹_{A,B,C}` (`Ends`): exchanges and the naturality of the tensorators.
(SF) `xiBotFr_normalForm` (`SquareSrc`): the first frame cells followed by the `D`-front form of the merged rotation and the end cell `xiEndSrc` are
`xiNFSrc` followed by `D ⊗ xiTurnFr` — frame work.
Then `xiNFIso_trans`.
Check on the letters (`REGIONS.md` §2, `scratch/path_check.py`): both sides are the move sequence `U(B,C)`, `YB⁻¹(B;C,A)`, `YB⁻¹(B;C,D)`,
exchanges, `YB(A;B,C)`, `YB(A;B,D)`, `K(A,B)` up to one Zamolodchikov move and one kill-through-exchange. -/
theorem xiAssocBot_eq_normalForm (A B₁ C D : B) :
    xiAssocBot A B₁ C D = xiNFSrc A B₁ C D ≪≫ xiNFIso D (xiTurnBot A B₁ C) ≪≫ (xiNFTgt A B₁ C D).symm := by
  -- it suffices to compare after composing with the target normal form
  suffices h : xiAssocBot A B₁ C D ≪≫ xiNFTgt A B₁ C D = xiNFSrc A B₁ C D ≪≫ xiNFIso D (xiTurnBot A B₁ C) by
    calc xiAssocBot A B₁ C D = (xiAssocBot A B₁ C D ≪≫ xiNFTgt A B₁ C D) ≪≫ (xiNFTgt A B₁ C D).symm := by
          rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      _ = _ := by rw [h, Iso.trans_assoc]
  -- PeelFront, solved for the inverse of `Ξ_{D⊗A,B,C}`
  have hPF : (threeBlockXiIso (D ⊗ A) B₁ C).symm ≪≫ xiFrontSrc A B₁ C D =
      xiFrontTgt A B₁ C D ≪≫ xiFrontIso D (threeBlockXiIso A B₁ C).symm := by
    have h := congrArg Iso.hom (threeBlockXiIso_peelFront A B₁ C D)
    simp only [Iso.trans_hom] at h
    ext
    simp only [Iso.trans_hom, Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc]
    have h2 : (xiFrontIso D (threeBlockXiIso A B₁ C)).hom ≫ (xiFrontIso D (threeBlockXiIso A B₁ C).symm).hom = 𝟙 _ :=
      (xiFrontIso D (threeBlockXiIso A B₁ C)).hom_inv_id
    rw [h2, Category.comp_id]
  rw [xiAssocBot_eq_pieces, xiTurnBot_eq_pieces]
  simp only [Iso.trans_assoc, xiNFIso_trans]
  -- TF
  rw [xiBotGlue₂_normalForm]
  -- PeelBack inside the frame `xiBotFrame₂`
  rw [← Iso.trans_assoc (xiBotFrame₂Iso (threeBlockXiIso (C ⊗ D) A B₁)), ← xiBotFrame₂Iso_trans, threeBlockXiIso_peelBack,
    xiBotFrame₂Iso_trans, Iso.trans_assoc]
  -- NAT: the naturality of `xiEndTgt` at `Ξ_{C,A,B}`
  rw [← Iso.trans_assoc (xiBotFrame₂Iso (xiBackIso D (threeBlockXiIso C A B₁))), xiEndTgt_natural, Iso.trans_assoc]
  -- M2
  rw [← Iso.trans_assoc (xiBotFrame₂Iso (xiBackSrc C A B₁ D)), ← Iso.trans_assoc (xiBotGlue₁ A B₁ C D), xiBotGlue₁_normalForm]
  simp only [Iso.trans_assoc]
  -- PeelFront inside the frame `xiBotFrame₁`
  rw [← Iso.trans_assoc (xiBotFrame₁Iso (threeBlockXiIso (D ⊗ A) B₁ C).symm), ← xiBotFrame₁Iso_trans, hPF, xiBotFrame₁Iso_trans,
    Iso.trans_assoc]
  -- the naturality of `xiEndSrc` at `Ξ⁻¹_{A,B,C}`
  rw [← Iso.trans_assoc (xiBotFrame₁Iso (xiFrontIso D (threeBlockXiIso A B₁ C).symm)), xiEndSrc_natural, Iso.trans_assoc]
  -- SF
  rw [← Iso.trans_assoc (xiBotFrame₁Iso (xiFrontTgt A B₁ C D)), ← Iso.trans_assoc (xiBotFr A B₁ C D), xiBotFr_normalForm]
  simp only [Iso.trans_assoc]

end BraidedMonoidalBicategory

end Cattrace
