import Cattrace.Bicategory.Monoidal.Weak.SyllepsisYangBaxterMirror
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR2

/-!
# Bricks YB-R / YB-L (statements): the Yang–Baxter cell of a letter slide, transported along `− ⊗ V` and `V ⊗ −`

Statement module (G1 hand SU2, 2026-11-18; Stage 3, CS's §7.6.P0 M-(A) and Θ regions; LA proves, CR and SU2 cite). The letter slides of
LA's bricks BRK-Y (`braid_slide_whiskerRight_eq_hexR`, `braid_slide_whiskerLeft_eq_hexR`) and CR's T20b carry their Yang–Baxter cell as
`whiskerNatRight (braidNatSndViaBreen X Y₁ Y₂) (𝟙 V)` and `whiskerNatLeft (𝟙 V) (braidNatSndViaBreen X Y₁ Y₂)` — the slide
`braidNatSndViaBreen X Y₁ Y₂ = hexRVar₁ X Y₂ Y₁ ≪⊗≫ (breenFramedIsoMirror X Y₁ Y₂)⁻¹ ≪⊗≫ (hexRVar₁ X Y₁ Y₂)⁻¹` transported along
`− ⊗ V` / `V ⊗ −` by the pseudofunctor `⊗` (`whiskerNatRight`, `whiskerNatLeft`: the tensorators `mapComp` and `map₂` of the pair with the
unitors). The reductions (`cyclicShiftReduce₀/₅`) and the kill brick BRK-K read the same Yang–Baxter cell letter by letter:
`tensorRightIso₆₆ (breenFramedIsoMirror X Y₁ Y₂).symm V` / `tensorLeftIso₆₆ V (…)`, with the block openings as `tensorRightIso₃₃ (hexR …) V`
between the transported `a`-units. The two bricks identify the two readings:

* `hexRVar₁TensorRight X Y Z V`, `hexRVar₁TensorLeft V X Y Z`: `hexRVar₁ X Y Z` transported letter by letter — the (V1)/(V3) mates of
  `tensorRightIso₃₃ (hexR X Y Z) V` (resp. `tensorLeftIso₃₃ V (hexR X Y Z)`) along the transported counit and unit of `a`
  (`whiskerRightEquivCounit (assocCounit X Y Z) V`, `whiskerRightEquivUnit (assocUnit Y Z X) V`; resp. `whiskerLeftEquiv…`);
* `whiskerNatRight_braidNatSndViaBreen_eq`: `whiskerNatRight (braidNatSndViaBreen X Y₁ Y₂) (𝟙 V)` is
  `(X ⊗ b_{Y₁,Y₂}) ⊗ V ◁ hexRVar₁TensorRight X Y₂ Y₁ V ≪⊗≫ tensorRightIso₆₆ (breenFramedIsoMirror X Y₁ Y₂).symm V ≪⊗≫ (hexRVar₁TensorRight X Y₁ Y₂ V)⁻¹ ▷ (b_{Y₁,Y₂} ⊗ X) ⊗ V`;
* `whiskerNatLeft_braidNatSndViaBreen_eq`: the `V ⊗ −` twin with `tensorLeftIso₆₆`.

**Proof (for LA).** `whiskerNatRight n (𝟙 V)` is `mapComp⁻¹ ≫ map₂ (n ×ₘ (ρ ≪≫ λ⁻¹)) ≫ mapComp`; for `n = n₁ ≪⊗≫ n₂ ≪⊗≫ n₃` the pseudofunctor's
`map₂` of a vertical composite is the composite of the `map₂`'s, and `map₂` of a whiskered cell `f ◁ θ` / `θ ▷ g` is the whiskered `map₂ θ`
conjugated by the tensorator `mapComp` (the landed `mapComp_hom_whiskerLeft`, `map₂_whiskerRight_mapComp_inv_assoc`, as in Region6fT20c);
`tensorRightIso₆₆ e V` is by definition `tensorRightComp₆ ≪≫ map₂Iso (e ×ₘ refl) ≪≫ tensorRightComp₆⁻¹` and `tensorRightComp₆` is the
iterated tensorator; the transported `hexRVar₁` unfolds the same way with `whiskerRightEquivCounit/Unit` as `map₂` of the counit/unit between
tensorators; the unitors `ρ_ (𝟙 V) ≪≫ (λ_ (𝟙 V))⁻¹` cancel against the `mapId`'s. Coherence (`bicategory`) for the glue. The left twin is the mirror.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

/-- `hexRVar₁ X Y Z` transported along `− ⊗ V`, letter by letter: the block crossing `b_{X,Y⊗Z} ⊗ V` opened by `tensorRightIso₃₃ (hexR X Y Z) V`
between the transported counit of `a_{X,Y,Z}` in front ((V1)) and the transported unit of `a_{Y,Z,X}` behind ((V3)). -/
def hexRVar₁TensorRight (X Y Z V : B) :
    (braid X (Y ⊗ Z) ⊗ₘ 𝟙 V) ≅
      (assocInv X Y Z ⊗ₘ 𝟙 V) ≫ ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 V) ≫ (assoc Y X Z ⊗ₘ 𝟙 V) ≫ ((𝟙 Y ⊗ₘ braid X Z) ⊗ₘ 𝟙 V) ≫
        (assocInv Y Z X ⊗ₘ 𝟙 V) :=
  varSrcLast (whiskerRightEquivUnit (assocUnit Y Z X) V)
    (varSrcFirst (whiskerRightEquivCounit (assocCounit X Y Z) V) (tensorRightIso₃₃ (hexR X Y Z) V)) ≪⊗≫ Iso.refl _

/-- `hexRVar₁ X Y Z` transported along `V ⊗ −`, letter by letter (the `tensorLeftIso₃₃` twin). -/
def hexRVar₁TensorLeft (V X Y Z : B) :
    (𝟙 V ⊗ₘ braid X (Y ⊗ Z)) ≅
      (𝟙 V ⊗ₘ assocInv X Y Z) ≫ (𝟙 V ⊗ₘ (braid X Y ⊗ₘ 𝟙 Z)) ≫ (𝟙 V ⊗ₘ assoc Y X Z) ≫ (𝟙 V ⊗ₘ (𝟙 Y ⊗ₘ braid X Z)) ≫
        (𝟙 V ⊗ₘ assocInv Y Z X) :=
  varSrcLast (whiskerLeftEquivUnit V (assocUnit Y Z X))
    (varSrcFirst (whiskerLeftEquivCounit V (assocCounit X Y Z)) (tensorLeftIso₃₃ V (hexR X Y Z))) ≪⊗≫ Iso.refl _

/-- **YB-R.** The Yang–Baxter cell `braidNatSndViaBreen X Y₁ Y₂` transported along `− ⊗ V` by `whiskerNatRight` is its three cells
transported letter by letter: the opening `hexRVar₁TensorRight X Y₂ Y₁ V` under `(X ⊗ b_{Y₁,Y₂}) ⊗ V`, the Yang–Baxter
`tensorRightIso₆₆ (breenFramedIsoMirror X Y₁ Y₂).symm V`, the closing `(hexRVar₁TensorRight X Y₁ Y₂ V)⁻¹` before `(b_{Y₁,Y₂} ⊗ X) ⊗ V`.
Proof in the module docstring (the pseudofunctoriality of `map₂` over `≪⊗≫` and the tensorators). -/
theorem whiskerNatRight_braidNatSndViaBreen_eq (X Y₁ Y₂ V : B) :
    whiskerNatRight (braidNatSndViaBreen X Y₁ Y₂) (𝟙 V) =
      whiskerLeftIso ((𝟙 X ⊗ₘ braid Y₁ Y₂) ⊗ₘ 𝟙 V) (hexRVar₁TensorRight X Y₂ Y₁ V) ≪⊗≫
        tensorRightIso₆₆ (breenFramedIsoMirror X Y₁ Y₂).symm V ≪⊗≫
        whiskerRightIso (hexRVar₁TensorRight X Y₁ Y₂ V).symm ((braid Y₁ Y₂ ⊗ₘ 𝟙 X) ⊗ₘ 𝟙 V) := by
  have hT : ∀ X Y Z : B, trWhisk (hexRVar₁ X Y Z) V = hexRVar₁TensorRight X Y Z V ≪≫
      tensorRightComp₅ (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) V :=
    fun X Y Z => trWhisk_hexRVar₁ X Y Z V
  rw [whiskerNatRight_id_eq_trWhisk]
  simp only [braidNatSndViaBreen, bicategoricalIsoComp, trWhisk_trans_weak]
  rw [trWhisk_eq_tensorRightIso₆₆ (breenFramedIsoMirror X Y₁ Y₂).symm V, trWhisk_assoc₆_last, trWhisk_coh_whiskerLeft_refl]
  simp only [trWhisk_whiskerLeftIso_weak, trWhisk_whiskerRightIso_weak, trWhisk_symm_weak, hT]
  rw [tensorRightComp₆_eq (𝟙 X ⊗ₘ braid Y₁ Y₂)]
  ext
  simp only [bicategoricalCoherence_whiskerLeft_refl_eq, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp,
    Category.comp_id, Iso.hom_inv_id, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]

/-- **YB-L.** The `V ⊗ −` twin: `whiskerNatLeft (𝟙 V) (braidNatSndViaBreen X Y₁ Y₂)` is the opening `hexRVar₁TensorLeft V X Y₂ Y₁` under
`V ⊗ (X ⊗ b_{Y₁,Y₂})`, the Yang–Baxter `tensorLeftIso₆₆ V (breenFramedIsoMirror X Y₁ Y₂).symm`, the closing `(hexRVar₁TensorLeft V X Y₁ Y₂)⁻¹`
before `V ⊗ (b_{Y₁,Y₂} ⊗ X)`. Proof: the mirror of `whiskerNatRight_braidNatSndViaBreen_eq`'s (module docstring). -/
theorem whiskerNatLeft_braidNatSndViaBreen_eq (V X Y₁ Y₂ : B) :
    whiskerNatLeft (𝟙 V) (braidNatSndViaBreen X Y₁ Y₂) =
      whiskerLeftIso (𝟙 V ⊗ₘ (𝟙 X ⊗ₘ braid Y₁ Y₂)) (hexRVar₁TensorLeft V X Y₂ Y₁) ≪⊗≫
        tensorLeftIso₆₆ V (breenFramedIsoMirror X Y₁ Y₂).symm ≪⊗≫
        whiskerRightIso (hexRVar₁TensorLeft V X Y₁ Y₂).symm (𝟙 V ⊗ₘ (braid Y₁ Y₂ ⊗ₘ 𝟙 X)) := by
  have hT : ∀ X Y Z : B, tlWhisk V (hexRVar₁ X Y Z) = hexRVar₁TensorLeft V X Y Z ≪≫
      tensorLeftComp₅ V (assocInv X Y Z) (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z) (assocInv Y Z X) :=
    fun X Y Z => tlWhisk_hexRVar₁ V X Y Z
  rw [whiskerNatLeft_id_eq_tlWhisk]
  simp only [braidNatSndViaBreen, bicategoricalIsoComp, tlWhisk_trans]
  rw [tlWhisk_eq_tensorLeftIso₆₆ V (breenFramedIsoMirror X Y₁ Y₂).symm, tlWhisk_assoc₆_last, tlWhisk_coh_whiskerLeft_refl]
  simp only [tlWhisk_whiskerLeftIso_weak, tlWhisk_whiskerRightIso_weak, tlWhisk_symm, hT]
  rw [tensorLeftComp₆_eq V (𝟙 X ⊗ₘ braid Y₁ Y₂)]
  ext
  simp only [bicategoricalCoherence_whiskerLeft_refl_eq, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, Iso.refl_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp,
    Category.comp_id, Iso.hom_inv_id, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc]

end BraidedMonoidalBicategory
end Cattrace
