import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# Brick TΞ, the end cells: three naturality windows (tensorators and the braiding)

Part of DAG node `lem_three_block_xi_lower_normal_form` (region SqB of brick TΞ, G2 hand tx; these windows: G1 hand LA2 on loan,
2026-12-02; `lean/.sandbox/G2/txi_tx/REGIONS.md` §10). The end cells `xiEndSrc w`, `xiEndTgt w` (ThreeBlockXiAssoc/Ends) are chains of cells
on a word that contains the letter `D ⊗ w` (resp. `w ⊗ D`); their naturality in `w` carries a 2-isomorphism `θ : w ≅ w'` under `D ⊗ −`
(`tensorLeftIso₁₁ D θ`) or `− ⊗ D` (`tensorRightIso₁₁ θ D`) through the chain. Through a cell on other letters this is an interchange; through
the three cells that act on the letter itself it is one of the windows below — the landed naturality facts in the `⊗≫`-block form in which
a move of a chain is stated (a window of two consecutive cells on its own letters):

* `tensorLeftComp_natural_fst_window D θ a` — `D ⊗ θ` passes the tensorator `tensorLeftComp D w a` in its first slot and comes out as
  `D ⊗ (θ ▷ a)` (`DualPair.tensorLeftComp_natural_left`, DualPairHomEquiv);
* `tensorLeftComp₃_natural_thd_window D b a φ` — `D ⊗ φ` passes the three-letter tensorator `tensorLeftComp₃ D b a v` in its third slot and
  comes out as `D ⊗ (b ◁ a ◁ φ)` (`DualPair.tensorLeftComp_natural_right` twice: `tensorLeftComp₃` is two tensorators);
* `braidNat_natural_fst_window θ D` — `θ ⊗ D` passes the pseudonaturality cell `b_{(w,U_D)}` of the braiding and comes out as `D ⊗ θ`
  behind `b`: the 2-naturality of the braiding, `braidNat_natural θ.hom (𝟙 (𝟙 D))` (BraidingNaturality).

`tensorLeftIso₁₁ D e` and `tensorRightIso₁₁ e D` are `⊗` applied to `(𝟙, e)`, `(e, 𝟙)` by definition. No coherence theorem.
Binder `[BraidedMonoidalBicategoryStructWeak B]` and namespace `Cattrace.BraidedMonoidalBicategory` for all three: `tensorLeftIso₁₁`,
`tensorRightIso₁₁` are declared there (Weak/Sylleptic).
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **A 2-cell under `D ⊗ −` passes a tensorator in its first slot.** On `(D ⊗ w) ⊙ (D ⊗ a)`: `D ⊗ θ` on the first letter, then the tensorator
at `(w', a)`, is the tensorator at `(w, a)`, then `D ⊗ (θ ▷ a)`. -/
theorem tensorLeftComp_natural_fst_window (D : B) {Y Z W : B} {w w' : Y ⟶ Z} (θ : w ≅ w') (a : Z ⟶ W) :
    𝟙 ((𝟙 D ⊗ₘ w) ≫ (𝟙 D ⊗ₘ a)) ⊗≫
        (tensorLeftIso₁₁ D θ).hom ▷ (𝟙 D ⊗ₘ a) ⊗≫
        (tensorLeftComp D w' a).hom ⊗≫
        𝟙 (𝟙 D ⊗ₘ (w' ≫ a)) =
      𝟙 ((𝟙 D ⊗ₘ w) ≫ (𝟙 D ⊗ₘ a)) ⊗≫
        (tensorLeftComp D w a).hom ⊗≫
        (tensorLeftIso₁₁ D (whiskerRightIso θ a)).hom ⊗≫
        𝟙 (𝟙 D ⊗ₘ (w' ≫ a)) := by
  have hL : (tensorLeftIso₁₁ D θ).hom = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) := rfl
  have hR : (tensorLeftIso₁₁ D (whiskerRightIso θ a)).hom = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ (θ.hom ▷ a)) := rfl
  rw [hL, hR]
  calc _ = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) ▷ (𝟙 D ⊗ₘ a) ≫ (tensorLeftComp D w' a).hom := by bicategory
    _ = (tensorLeftComp D w a).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ (θ.hom ▷ a)) := DualPair.tensorLeftComp_natural_left D θ.hom a
    _ = _ := by bicategory

/-- **A 2-cell under `D ⊗ −` passes a three-letter tensorator in its third slot.** On `(D ⊗ b) ⊙ (D ⊗ a) ⊙ (D ⊗ v)`: `D ⊗ φ` on the third
letter, then `tensorLeftComp₃ D b a v'`, is `tensorLeftComp₃ D b a v`, then `D ⊗ (b ◁ a ◁ φ)`. -/
theorem tensorLeftComp₃_natural_thd_window (D : B) {X Y Z W : B} (b : X ⟶ Y) (a : Y ⟶ Z) {v v' : Z ⟶ W} (φ : v ≅ v') :
    𝟙 ((𝟙 D ⊗ₘ b) ≫ (𝟙 D ⊗ₘ a) ≫ (𝟙 D ⊗ₘ v)) ⊗≫
        ((𝟙 D ⊗ₘ b) ≫ (𝟙 D ⊗ₘ a)) ◁ (tensorLeftIso₁₁ D φ).hom ⊗≫
        (tensorLeftComp₃ D b a v').hom ⊗≫
        𝟙 (𝟙 D ⊗ₘ (b ≫ a ≫ v')) =
      𝟙 ((𝟙 D ⊗ₘ b) ≫ (𝟙 D ⊗ₘ a) ≫ (𝟙 D ⊗ₘ v)) ⊗≫
        (tensorLeftComp₃ D b a v).hom ⊗≫
        (tensorLeftIso₁₁ D (whiskerLeftIso b (whiskerLeftIso a φ))).hom ⊗≫
        𝟙 (𝟙 D ⊗ₘ (b ≫ a ≫ v')) := by
  have h3 : (tensorLeftComp₃ D b a v).hom = (𝟙 D ⊗ₘ b) ◁ (tensorLeftComp D a v).hom ≫ (tensorLeftComp D b (a ≫ v)).hom := rfl
  have h3' : (tensorLeftComp₃ D b a v').hom = (𝟙 D ⊗ₘ b) ◁ (tensorLeftComp D a v').hom ≫ (tensorLeftComp D b (a ≫ v')).hom := rfl
  have hL : (tensorLeftIso₁₁ D φ).hom = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ φ.hom) := rfl
  have hR : (tensorLeftIso₁₁ D (whiskerLeftIso b (whiskerLeftIso a φ))).hom = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ (b ◁ a ◁ φ.hom)) := rfl
  have n1 := DualPair.tensorLeftComp_natural_right D a φ.hom
  have n2 := DualPair.tensorLeftComp_natural_right D b (a ◁ φ.hom)
  rw [h3, h3', hL, hR]
  calc _ = (𝟙 D ⊗ₘ b) ◁ ((𝟙 D ⊗ₘ a) ◁ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ φ.hom) ≫ (tensorLeftComp D a v').hom) ≫
          (tensorLeftComp D b (a ≫ v')).hom := by bicategory
    _ = (𝟙 D ⊗ₘ b) ◁ ((tensorLeftComp D a v).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ (a ◁ φ.hom))) ≫
          (tensorLeftComp D b (a ≫ v')).hom := by rw [n1]
    _ = (𝟙 D ⊗ₘ b) ◁ (tensorLeftComp D a v).hom ≫
          ((𝟙 D ⊗ₘ b) ◁ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ (a ◁ φ.hom)) ≫ (tensorLeftComp D b (a ≫ v')).hom) := by bicategory
    _ = (𝟙 D ⊗ₘ b) ◁ (tensorLeftComp D a v).hom ≫
          ((tensorLeftComp D b (a ≫ v)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ (b ◁ a ◁ φ.hom))) := by rw [n2]
    _ = _ := by bicategory

/-- **A 2-cell under `− ⊗ D` passes the braiding with `D`.** On `(w ⊗ D) ⊙ b_{X',D}`: `θ ⊗ D`, then the pseudonaturality cell `b_{(w',U_D)}`,
is `b_{(w,U_D)}`, then `D ⊗ θ` behind `b_{X,D}` — the 2-naturality of the braiding at `(θ, 𝟙)`. -/
theorem braidNat_natural_fst_window {X X' : B} {w w' : X ⟶ X'} (θ : w ≅ w') (D : B) :
    𝟙 ((w ⊗ₘ 𝟙 D) ≫ braid X' D) ⊗≫
        (tensorRightIso₁₁ θ D).hom ▷ braid X' D ⊗≫
        (braidNat w' (𝟙 D)).hom ⊗≫
        𝟙 (braid X D ≫ (𝟙 D ⊗ₘ w')) =
      𝟙 ((w ⊗ₘ 𝟙 D) ≫ braid X' D) ⊗≫
        (braidNat w (𝟙 D)).hom ⊗≫
        braid X D ◁ (tensorLeftIso₁₁ D θ).hom ⊗≫
        𝟙 (braid X D ≫ (𝟙 D ⊗ₘ w')) := by
  have hR : (tensorRightIso₁₁ θ D).hom = (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) := rfl
  have hL : (tensorLeftIso₁₁ D θ).hom = (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) := rfl
  rw [hR, hL]
  calc _ = (tensorFun B).map₂ (θ.hom ×ₘ 𝟙 (𝟙 D)) ▷ braid X' D ≫ (braidNat w' (𝟙 D)).hom := by bicategory
    _ = (braidNat w (𝟙 D)).hom ≫ braid X D ◁ (tensorFun B).map₂ (𝟙 (𝟙 D) ×ₘ θ.hom) := braidNat_natural θ.hom (𝟙 (𝟙 D))
    _ = _ := by bicategory

end BraidedMonoidalBicategory

end Cattrace
