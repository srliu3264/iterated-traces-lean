import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp

/-!
# Brick TΞ, junction J_D, part `DPassLetters`: a block passes a three-letter word letter by letter

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DPass` (DAG node `lem_three_block_xi_pass_cut`; G3 hand KT under the text
protocol, 2026-12-02; region text `lean/.sandbox/G2/txi_tx/REGIONS.md` §9). Generic in the letters; no letter of the brick enters. Source: Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, the braiding as a pseudonatural transformation (its composition axiom and its
2-naturality).

* `braidNat_comp₃_unit_eq_pass D f₁ f₂ f₃`: the pseudonaturality cell `b_{(f₁ ⊙ f₂ ⊙ f₃, U_D)}` of the braiding at a three-letter word is the
  tensorator splitting `(f₁ ⊙ f₂ ⊙ f₃) ⊗ D` (`tensorRightComp₃`), the cells at `f₃`, at `f₂`, at `f₁`, and the tensorator merging
  `D ⊗ (f₁ ⊙ f₂ ⊙ f₃)` (`tensorLeftComp₃`) — the shape of `xiSwapsPass`.
* `braidNat_conj_comp₃_unit_eq_pass D c`: the same for a 1-cell `G` with a 2-isomorphism `c : G ≅ f₁ ⊙ f₂ ⊙ f₃`, between `c ⊗ D` and `D ⊗ c⁻¹`
  (`tensorRightIso₁₁`, `tensorLeftIso₁₁`) — the shape of `xiMidPass`.

Proofs: the two-letter composition law in the landed form `braidNat_tensorRightComp_hom` (`ThreeBlockCells/BraidNatSlotComp`: `braidNat_comp` with
the unitor of `U_D`) applied twice — at `(f₁, f₂ ⊙ f₃)`, then at `(f₂, f₃)` —, one `whisker_exchange` (the merge of `D ⊗ f₂`, `D ⊗ f₃` past the cell
at `f₁`), coherence; the 2-naturality `braidNat_natural c.hom (𝟙 (𝟙 D))` (`BraidingNaturality`). Binder `[BraidedMonoidalBicategoryStructWeak B]`
(that of the two inputs). The ISO forms of the same two inputs landed by G1 are `braidNat_comp_id_weak`, `braidNat_conj_id_weak`
(`Weak/CyclicShiftMirrorSyllepsisMate/Region6e5a`); they are not imported here, to keep the brick's closure free of G1's mirror chain.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- **A block passes a three-letter word letter by letter**: `b_{(f₁ ⊙ f₂ ⊙ f₃, U_D)}` is the tensorator `tensorRightComp₃` inverted, the
pseudonaturality cells of `b_{−,D}` at `f₃`, at `f₂` and at `f₁`, and the tensorator `tensorLeftComp₃`. The composition axiom of the braiding twice
(`braidNat_tensorRightComp_hom`) and one interchange. -/
theorem braidNat_comp₃_unit_eq_pass (D : B) {Y₀ Y₁ Y₂ Y₃ : B} (f₁ : Y₀ ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂) (f₃ : Y₂ ⟶ Y₃) :
    braidNat (f₁ ≫ f₂ ≫ f₃) (𝟙 D) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorRightComp₃ f₁ f₂ f₃ D).symm (braid Y₃ D) ≪⊗≫
        whiskerLeftIso ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) (braidNat f₃ (𝟙 D)) ≪⊗≫
        whiskerLeftIso (f₁ ⊗ₘ 𝟙 D) (whiskerRightIso (braidNat f₂ (𝟙 D)) (𝟙 D ⊗ₘ f₃)) ≪⊗≫
        whiskerRightIso (braidNat f₁ (𝟙 D)) ((𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) ≪⊗≫
        whiskerLeftIso (braid Y₀ D) (tensorLeftComp₃ D f₁ f₂ f₃) ≪⊗≫
        Iso.refl _ := by
  ext
  rw [braidNat_tensorRightComp_hom (X := D) f₁ (f₂ ≫ f₃), squarePaste_hom, braidNat_tensorRightComp_hom (X := D) f₂ f₃, squarePaste_hom]
  calc _ = 𝟙 _ ⊗≫ (tensorRightComp f₁ (f₂ ≫ f₃) D).inv ▷ braid Y₃ D ⊗≫ (f₁ ⊗ₘ 𝟙 D) ◁ ((tensorRightComp f₂ f₃ D).inv ▷ braid Y₃ D) ⊗≫
          ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) ◁ (braidNat f₃ (𝟙 D)).hom ⊗≫ (f₁ ⊗ₘ 𝟙 D) ◁ ((braidNat f₂ (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ f₃)) ⊗≫
          (((f₁ ⊗ₘ 𝟙 D) ≫ braid Y₁ D) ◁ (tensorLeftComp D f₂ f₃).hom ≫ (braidNat f₁ (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ (f₂ ≫ f₃))) ⊗≫
          braid Y₀ D ◁ (tensorLeftComp D f₁ (f₂ ≫ f₃)).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (tensorRightComp f₁ (f₂ ≫ f₃) D).inv ▷ braid Y₃ D ⊗≫ (f₁ ⊗ₘ 𝟙 D) ◁ ((tensorRightComp f₂ f₃ D).inv ▷ braid Y₃ D) ⊗≫
          ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) ◁ (braidNat f₃ (𝟙 D)).hom ⊗≫ (f₁ ⊗ₘ 𝟙 D) ◁ ((braidNat f₂ (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ f₃)) ⊗≫
          ((braidNat f₁ (𝟙 D)).hom ▷ ((𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) ≫ (braid Y₀ D ≫ (𝟙 D ⊗ₘ f₁)) ◁ (tensorLeftComp D f₂ f₃).hom) ⊗≫
          braid Y₀ D ◁ (tensorLeftComp D f₁ (f₂ ≫ f₃)).hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [tensorRightComp₃, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
        bicategory

/-- **A block passes a word given up to a 2-isomorphism**: for `c : G ≅ f₁ ⊙ f₂ ⊙ f₃`, `b_{(G, U_D)}` is `c ⊗ D`, the pass of the three letters
(`braidNat_comp₃_unit_eq_pass`), `D ⊗ c⁻¹`. The 2-naturality of the braiding at `c` (`braidNat_natural c.hom (𝟙 (𝟙 D))`). -/
theorem braidNat_conj_comp₃_unit_eq_pass (D : B) {W W' Y₁ Y₂ : B} {G : W ⟶ W'} {f₁ : W ⟶ Y₁} {f₂ : Y₁ ⟶ Y₂} {f₃ : Y₂ ⟶ W'}
    (c : G ≅ f₁ ≫ f₂ ≫ f₃) :
    braidNat G (𝟙 D) =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (tensorRightIso₁₁ c D) (braid W' D) ≪⊗≫
        whiskerRightIso (tensorRightComp₃ f₁ f₂ f₃ D).symm (braid W' D) ≪⊗≫
        whiskerLeftIso ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) (braidNat f₃ (𝟙 D)) ≪⊗≫
        whiskerLeftIso (f₁ ⊗ₘ 𝟙 D) (whiskerRightIso (braidNat f₂ (𝟙 D)) (𝟙 D ⊗ₘ f₃)) ≪⊗≫
        whiskerRightIso (braidNat f₁ (𝟙 D)) ((𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) ≪⊗≫
        whiskerLeftIso (braid W D) (tensorLeftComp₃ D f₁ f₂ f₃) ≪⊗≫
        whiskerLeftIso (braid W D) (tensorLeftIso₁₁ D c.symm) ≪⊗≫
        Iso.refl _ := by
  have hn : (tensorRightIso₁₁ c D).hom ▷ braid W' D ≫ (braidNat (f₁ ≫ f₂ ≫ f₃) (𝟙 D)).hom =
      (braidNat G (𝟙 D)).hom ≫ braid W D ◁ (tensorLeftIso₁₁ D c).hom := braidNat_natural c.hom (𝟙 (𝟙 D))
  have hc : (tensorLeftIso₁₁ D c.symm).hom = (tensorLeftIso₁₁ D c).inv := rfl
  have h3 := congrArg Iso.hom (braidNat_comp₃_unit_eq_pass D f₁ f₂ f₃)
  ext
  rw [← cancel_mono (braid W D ◁ (tensorLeftIso₁₁ D c).hom), ← hn, h3]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hc]
  symm
  calc _ = 𝟙 _ ⊗≫ (tensorRightIso₁₁ c D).hom ▷ braid W' D ⊗≫ (tensorRightComp₃ f₁ f₂ f₃ D).inv ▷ braid W' D ⊗≫
          ((f₁ ⊗ₘ 𝟙 D) ≫ (f₂ ⊗ₘ 𝟙 D)) ◁ (braidNat f₃ (𝟙 D)).hom ⊗≫ (f₁ ⊗ₘ 𝟙 D) ◁ ((braidNat f₂ (𝟙 D)).hom ▷ (𝟙 D ⊗ₘ f₃)) ⊗≫
          (braidNat f₁ (𝟙 D)).hom ▷ ((𝟙 D ⊗ₘ f₂) ≫ (𝟙 D ⊗ₘ f₃)) ⊗≫ braid W D ◁ (tensorLeftComp₃ D f₁ f₂ f₃).hom ⊗≫
          braid W D ◁ ((tensorLeftIso₁₁ D c).inv ≫ (tensorLeftIso₁₁ D c).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory

end Cattrace
