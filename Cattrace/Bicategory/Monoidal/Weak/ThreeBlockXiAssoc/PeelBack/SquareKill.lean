import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.Cells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack.KillCore

/-!
# Junction PEEL-BACK of brick TΞ, part `SquareKill`: the square of the step (x5), the 2-naturality of the braiding at the syllepsis

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; G2 hand pb, 2026-12-02).
Closing input: `xiBack_kill_core` (`…PeelBack.KillCore`: the 2-naturality of the braiding at the 2-cell `ν_{Y,Z}`, `braidNat_counit_paste_snd_weak`, between the two nested counit forms `whiskerEquivCounit_mid_eq`, `whiskerLeftEquivCounit_nested_eq`, all landed), the hypothesis of the abstract frame `xiPeel_kill_frame`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **Square (x5) of the junction PEEL-BACK.** `(X ⊗ D) ⊗ ν_{Y,Z}` followed by the letter-level opening of `Ρ_{X⊗D,Y,Z}` is the letter-level opening of `xiHalf₂Word₃ (X ⊗ D) Y Z` followed by `(X ⊗ ν_{Y,Z}) ⊗ D`.

Proof (the statement is the agent's; source of the input: Stay, `ccb.tex` l. 1119, the braiding is a pseudonatural transformation). The two sides are the two routes of the abstract frame `xiPeel_kill_frame` (`…PeelBack.KillFrame`: `R_1(Y⊗Z,X,D)`, `π•⁻¹_{Y,Z,X,D}` and `(ε_a ⊗ D)⁻¹` act on other letters; two interchanges) at the letters of the junction (two framing coherence steps). Its hypothesis is `xiBack_kill_core` (`…PeelBack.KillCore`): the counit `(X ⊗ ν_{Y,Z}) ⊗ D` in front of `a_{X,Y⊗Z,D} ⊙ (X ⊗ b_{Y⊗Z,D}) ⊙ a•_{X,D,Y⊗Z}` is the counit `(X ⊗ D) ⊗ ν_{Y,Z}` behind it after the two crossings are carried through, one layer per letter: `whiskerEquivCounit_mid_eq X (syllepsis Y Z) D`, `braidNat_counit_paste_snd_weak D (syllepsis Y Z)` (the 2-naturality of the braiding at the 2-cell `ν_{Y,Z}`) under `X ⊗ −`, `whiskerLeftEquivCounit_nested_eq X D (syllepsis Y Z)`. No axiom of the syllepsis is used. -/
theorem xiBack_square_kill (X Y Z D : B) :
    xiHalf₂Kill (X ⊗ D) Y Z ≪≫ xiBackTgtOpen X Y Z D = xiBackVert₃ X Y Z D ≪≫ xiBackLetKill X Y Z D := by
  have key := xiPeel_kill_frame (a₁ := assocInv Y Z (X ⊗ D) ≫ braid (Y ⊗ Z) (X ⊗ D)) (t := assocInv (X ⊗ D) Y Z)
      (P' := (𝟙 Y ⊗ₘ assocInv Z X D) ≫ assocInv Y (Z ⊗ X) D ≫ (assocInv Y Z X ⊗ₘ 𝟙 D) ≫ (braid (Y ⊗ Z) X ⊗ₘ 𝟙 D))
      (j' := xiBackSlide X D (Y ⊗ Z)) (e := assocInv X Y Z ⊗ₘ 𝟙 D) (e' := assoc X Y Z ⊗ₘ 𝟙 D)
      (𝟙 _ ⊗≫ assocInv Y Z (X ⊗ D) ◁ (hexRVar₁ (Y ⊗ Z) X D).hom ⊗≫
        (pentRev Y Z X D).inv ▷ ((braid (Y ⊗ Z) X ⊗ₘ 𝟙 D) ≫ xiBackSlide X D (Y ⊗ Z)) ⊗≫ 𝟙 _)
      (whiskerLeftEquivCounit (X ⊗ D) (syllepsis Y Z)).hom (xiBackPass X D Y Z) (xiBackPass X D Z Y)
      (whiskerRightEquivCounit (assocCounit X Y Z) D).inv (whiskerRightEquivCounit (whiskerLeftEquivCounit X (syllepsis Y Z)) D).hom
      (xiBack_kill_core X Y Z D)
  have key' := congrArg (fun t => (𝟙 (xiHalf₂Word₃ (X ⊗ D) Y Z) ⊗≫ t ⊗≫ 𝟙 (xiBackWord₄ X Y Z D) :
      xiHalf₂Word₃ (X ⊗ D) Y Z ⟶ xiBackWord₄ X Y Z D)) key
  ext
  refine Eq.trans ?_ (key'.trans ?_)
  · simp only [xiHalf₂Kill, xiBackTgtOpen, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · simp only [xiBackVert₃, xiBackLetKill, xiBackPass, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory

end BraidedMonoidalBicategory

end Cattrace
