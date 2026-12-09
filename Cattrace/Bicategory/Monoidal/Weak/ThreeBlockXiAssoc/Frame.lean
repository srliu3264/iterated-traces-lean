import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Defs
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.FullTurn

/-!
# The common frame of brick TΞ: the `D`-first normal form of the rotation words

Part of DAG node `lem_three_block_xi_associativity` (G2 hand tx, 2026-12-02; region split `lean/.sandbox/G2/txi_tx/REGIONS.md` §3).
ONE frame for every region of the brick: a 1-cell `A ⊗ ((B ⊗ C) ⊗ D) → (D ⊗ A) ⊗ (B ⊗ C)` on the cyclic word `A B C D` is compared with

  `xiNF w = a•_{A,B⊗C,D} ⊙ b_{A⊗(B⊗C),D} ⊙ (D ⊗ w) ⊙ a•_{D,A,B⊗C}`,

"the block `D` passes first, then a rotation word `w` of the THREE-block word `A B C` under `D ⊗ −`" (`w : A ⊗ (B ⊗ C) → A ⊗ (B ⊗ C)`), and a
2-cell of the three-block word acts as `xiNFIso θ = (D ⊗ θ)` in this frame (`tensorLeftIso₁₁ D θ`, whiskered). The two ends:

* `xiNFSrc : xiAssocSrc ≅ xiNF (xiTurnSrc A B C)` — `Ξ_{D,A,B⊗C}` followed by `D ⊗ ν_{A,B⊗C}⁻¹` (merge the two rotations, reopen the full turn
  under `D`);
* `xiNFTgt : xiAssocTgt ≅ xiNF (xiTurnTgt A B C)` — the tail `xiAssocTopTail` of the upper route (its a-glue and `Ξ⁻¹_{D,A⊗B,C}`) inverted, followed
  by `D ⊗ (ε_a⁻¹ ; ν_{A⊗B,C}⁻¹)`.

With these the upper route is the image of the upper full-turn route by construction (`xiAssocTop_eq_normalForm`, region SqT: functoriality of
`xiNFIso` only), and the brick is the statement that the lower route is the image of the lower full-turn route (`BotSquare`, region SqB) together
with the three-letter core `threeBlockXi_fullTurn_assoc` (region E3).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Frame

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] (A B₁ C D : B)

/-- The `D`-first normal form of a rotation word `w` of the three-block word `A B C`:
`a•_{A,B⊗C,D} ⊙ b_{A⊗(B⊗C),D} ⊙ (D ⊗ w) ⊙ a•_{D,A,B⊗C}`. -/
abbrev xiNF (w : A ⊗ (B₁ ⊗ C) ⟶ A ⊗ (B₁ ⊗ C)) : A ⊗ ((B₁ ⊗ C) ⊗ D) ⟶ (D ⊗ A) ⊗ (B₁ ⊗ C) :=
  assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D ≫ (𝟙 D ⊗ₘ w) ≫ assocInv D A (B₁ ⊗ C)

variable {A B₁ C} in
/-- A 2-isomorphism `θ : w ≅ w'` of rotation words of `A B C` in the `D`-first frame: `D ⊗ θ`, whiskered. -/
def xiNFIso {w w' : A ⊗ (B₁ ⊗ C) ⟶ A ⊗ (B₁ ⊗ C)} (θ : w ≅ w') : xiNF A B₁ C D w ≅ xiNF A B₁ C D w' :=
  whiskerLeftIso (assocInv A (B₁ ⊗ C) D) (whiskerLeftIso (braid (A ⊗ (B₁ ⊗ C)) D)
    (whiskerRightIso (tensorLeftIso₁₁ D θ) (assocInv D A (B₁ ⊗ C))))

/-- The merged rotation `ρ_{A⊗(B⊗C)}` (the target of `Ξ_{D,A,B⊗C}`) is the normal form of the empty word: the unit constraint of `⊗` at
`(D, A ⊗ (B ⊗ C))` inserted. -/
def xiNFUnit : threeBlockTgt D A (B₁ ⊗ C) ≅ xiNF A B₁ C D (𝟙 (A ⊗ (B₁ ⊗ C))) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D)
      (whiskerRightIso ((tensorFun B).mapId (D, A ⊗ (B₁ ⊗ C))).symm (assocInv D A (B₁ ⊗ C))) ≪⊗≫
    Iso.refl _

/-- The tail of the upper route `xiAssocTop` after its first factor `Ξ_{D,A,B⊗C}`: the counit of `a`, `pentRev D A B C⁻¹`, the
pseudonaturality 2-cell of `b` at `(a•_{A,B,C}, U_D)` (inverse), the unit of `a`, `Ξ⁻¹_{D,A⊗B,C}` (the factors of `xiAssocTop`, verbatim). -/
def xiAssocTopTail : threeBlockTgt D A (B₁ ⊗ C) ≅ xiAssocTgt A B₁ C D :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D ≫ assocInv D A (B₁ ⊗ C))
      (assocCounit (D ⊗ A) B₁ C).symm ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ braid (A ⊗ (B₁ ⊗ C)) D)
      (whiskerRightIso (pentRev D A B₁ C).symm (assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D)
      (whiskerRightIso (braidNat (assocInv A B₁ C) (𝟙 D)).symm
        (assocInv D (A ⊗ B₁) C ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D))
      (whiskerRightIso (assocUnit (A ⊗ B₁) C D)
        (braid ((A ⊗ B₁) ⊗ C) D ≫ assocInv D (A ⊗ B₁) C ≫ (assocInv D A B₁ ⊗ₘ 𝟙 C) ≫
          assoc (D ⊗ A) B₁ C)) ≪⊗≫
    whiskerLeftIso (assocInv A (B₁ ⊗ C) D ≫ (assocInv A B₁ C ⊗ₘ 𝟙 D) ≫ assoc (A ⊗ B₁) C D)
      (whiskerRightIso (threeBlockXiIso D (A ⊗ B₁) C).symm
        ((assocInv D A B₁ ⊗ₘ 𝟙 C) ≫ assoc (D ⊗ A) B₁ C)) ≪⊗≫
    Iso.refl _

/-- The tail of the upper full-turn route `xiTurnTop` after its first factor `ν_{A,B⊗C}`: the counit of `a` inserting
`a•_{A,B,C} ⊙ a_{A,B,C}`, then `ν_{A⊗B,C}⁻¹`. -/
def xiTurnTopTail : 𝟙 (A ⊗ (B₁ ⊗ C)) ≅ xiTurnTgt A B₁ C :=
  Iso.refl _ ≪⊗≫
    (assocCounit A B₁ C).symm ≪⊗≫
    whiskerLeftIso (assocInv A B₁ C) (whiskerRightIso (syllepsis (A ⊗ B₁) C).symm (assoc A B₁ C)) ≪⊗≫
    Iso.refl _

/-- The source of the brick in the `D`-first frame: `Ξ_{D,A,B⊗C}`, then the full turn reopened under `D` by `D ⊗ ν_{A,B⊗C}⁻¹`. -/
def xiNFSrc : xiAssocSrc A B₁ C D ≅ xiNF A B₁ C D (xiTurnSrc A B₁ C) :=
  threeBlockXiIso D A (B₁ ⊗ C) ≪≫ xiNFUnit A B₁ C D ≪≫ xiNFIso D (syllepsis A (B₁ ⊗ C)).symm

/-- The target of the brick in the `D`-first frame: the tail of the upper route inverted, then `D ⊗ (ε_a⁻¹ ; ν_{A⊗B,C}⁻¹)`. -/
def xiNFTgt : xiAssocTgt A B₁ C D ≅ xiNF A B₁ C D (xiTurnTgt A B₁ C) :=
  (xiAssocTopTail A B₁ C D).symm ≪≫ xiNFUnit A B₁ C D ≪≫ xiNFIso D (xiTurnTopTail A B₁ C)

variable {A B₁ C} in
/-- `xiNFIso` is functorial: composites. -/
theorem xiNFIso_trans {w w' w'' : A ⊗ (B₁ ⊗ C) ⟶ A ⊗ (B₁ ⊗ C)} (θ : w ≅ w') (θ' : w' ≅ w'') :
    xiNFIso D (θ ≪≫ θ') = xiNFIso D θ ≪≫ xiNFIso D θ' := by
  have h : (tensorLeftIso₁₁ D (θ ≪≫ θ')).hom = (tensorLeftIso₁₁ D θ).hom ≫ (tensorLeftIso₁₁ D θ').hom := by
    simp only [tensorLeftIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.refl_hom]
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    simp
  ext
  simp only [xiNFIso, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_hom, h, comp_whiskerRight, whiskerLeft_comp]

variable {A B₁ C} in
/-- `xiNFIso` is functorial: inverses. -/
theorem xiNFIso_symm {w w' : A ⊗ (B₁ ⊗ C) ⟶ A ⊗ (B₁ ⊗ C)} (θ : w ≅ w') :
    xiNFIso D θ.symm = (xiNFIso D θ).symm := by
  rfl

/-- The upper route splits at the merged rotation: `xiAssocTop = Ξ_{D,A,B⊗C} ≪≫ xiAssocTopTail`. -/
theorem xiAssocTop_eq_xi_trans_tail :
    xiAssocTop A B₁ C D = threeBlockXiIso D A (B₁ ⊗ C) ≪≫ xiAssocTopTail A B₁ C D := by
  ext
  simp only [xiAssocTop, xiAssocTopTail, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory

/-- The upper full-turn route splits at the identity: `xiTurnTop = ν_{A,B⊗C} ≪≫ xiTurnTopTail`. -/
theorem xiTurnTop_eq_syllepsis_trans_tail :
    xiTurnTop A B₁ C = syllepsis A (B₁ ⊗ C) ≪≫ xiTurnTopTail A B₁ C := by
  ext
  simp only [xiTurnTop, xiTurnTopTail, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory

/-- **Region SqT of brick TΞ**: the upper route is the image, in the `D`-first frame, of the upper full-turn route. By construction of
`xiNFSrc`, `xiNFTgt`: `xiNFSrc ≪≫ xiNFIso (ν ≪≫ tail) ≪≫ xiNFTgt⁻¹ = Ξ ≪≫ u ≪≫ (D ⊗ ν⁻¹) ≪≫ (D ⊗ ν) ≪≫ (D ⊗ tail) ≪≫ (D ⊗ tail)⁻¹ ≪≫ u⁻¹ ≪≫
xiAssocTopTail`, and the functoriality of `xiNFIso` cancels the middle. -/
theorem xiAssocTop_eq_normalForm :
    xiAssocTop A B₁ C D = xiNFSrc A B₁ C D ≪≫ xiNFIso D (xiTurnTop A B₁ C) ≪≫ (xiNFTgt A B₁ C D).symm := by
  rw [xiAssocTop_eq_xi_trans_tail, xiTurnTop_eq_syllepsis_trans_tail, xiNFIso_trans]
  ext
  simp only [xiNFSrc, xiNFTgt, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc, xiNFIso_symm,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

end Frame

end BraidedMonoidalBicategory

end Cattrace
