import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6f1b

/-!
# Region 6f₅a₀ (P3) of the MIRROR mate identity: the mirror pair at the end of `Wordᵐ₀` and the path `Pᵐ3`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of CS's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5a0P3` (md5 d9a8596a; DESIGN57.md §7.6.P0 M-(B), `P0_M_B_PATHS.md`). In the lower (B)
derivation the pair `S×R' · R'×S` is created at the end of `Word₀` and survives every move of `Reduce₀`; the mirror image is the pair
`R'×S · S×R'` in the slot `(R ⊗ −) ⊗ S'` of the codomain `(R ⊗ R') ⊗ (S ⊗ S')` of the mirror words (the letterwise mirror; CS's module note
names the slot in other letters — the landed mirror words fix it as here). The four definitions and the one theorem are the letterwise mirrors
of CS's (generator `BB/cs/s3/gen_6f5a0P3.py` on the generic mirror `gm.py`: objects reversed, `assoc ↔ assocInv`, `syllepsis S R' ↦ syllepsis R' S`,
`whiskerLeftEquivCounit X ε ↦ whiskerRightEquivCounit εᵐ X`, `assocCounit X Y Z ↦ (assocUnit Z Y X).symm`, `assocUnit X Y Z ↦ (assocCounit Z Y X).symm`,
`cyclicShiftX ↦ cyclicShiftMirrorX` at the same `R R' S S'`):

* `cyclicShiftMirrorBPairWord`, `cyclicShiftMirrorBPairClose`, `cyclicShiftMirrorBPairOpen`;
* `cyclicShiftMirrorBPath₃ : cyclicShiftMirrorOpenWord₀ ≅ cyclicShiftMirrorMinWord` := pair opened, `cyclicShiftMirrorReduce₀` whiskered, pair closed;
* `bPathMirror₃_eq_reduce₀ : cyclicShiftMirrorBPath₃ = cyclicShiftMirrorReduce₀`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The mirror pair `(R ⊗ b_{R',S}) ⊗ S'` followed by `(R ⊗ b_{S,R'}) ⊗ S'` in its slot, framed by
`a•_{R⊗R',S,S'} ⊙ (a_{R,R',S} ⊗ S')` and back: an endomorphism of the codomain `(R ⊗ R') ⊗ (S ⊗ S')` of `cyclicShiftMirrorOpenWord₀`
(the letterwise mirror of `cyclicShiftBPairWord`). -/
abbrev cyclicShiftMirrorBPairWord (R R' S S' : B) :
    (R ⊗ R') ⊗ (S ⊗ S') ⟶ (R ⊗ R') ⊗ (S ⊗ S') :=
  assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid R' S) ⊗ₘ 𝟙 S') ≫ ((𝟙 R ⊗ₘ braid S R') ⊗ₘ 𝟙 S') ≫ (assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S'

/-- The mirror pair closes: the kill `ν_{R',S}` in its slot, the inner frame's cell `(η^a_{R,R',S})⁻¹ ⊗ S'`, the outer frame's cell
`ε^a_{R⊗R',S,S'}` (the mirror of `cyclicShiftBPairClose`). -/
def cyclicShiftMirrorBPairClose (R R' S S' : B) :
    cyclicShiftMirrorBPairWord R R' S S' ≅ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (assocInv (R ⊗ R') S S' ≫ (assoc R R' S ⊗ₘ 𝟙 S')) (whiskerRightIso (whiskerRightEquivCounit (whiskerLeftEquivCounit R (syllepsis R' S)) S') ((assocInv R R' S ⊗ₘ 𝟙 S') ≫ assoc (R ⊗ R') S S')) ≪⊗≫
    whiskerLeftIso (assocInv (R ⊗ R') S S') (whiskerRightIso (whiskerRightEquivCounit ((assocUnit R R' S).symm) S') (assoc (R ⊗ R') S S')) ≪⊗≫
    (assocCounit (R ⊗ R') S S') ≪⊗≫ Iso.refl _

/-- The mirror pair opens: the un-kill `ν⁻¹_{R',S}` in its slot with its frame (the inverse of `cyclicShiftMirrorBPairClose`). -/
def cyclicShiftMirrorBPairOpen (R R' S S' : B) :
    𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≅ cyclicShiftMirrorBPairWord R R' S S' :=
  (cyclicShiftMirrorBPairClose R R' S S').symm

/-- `Pᵐ3`: the pair opened at the end of `Wordᵐ₀`, `cyclicShiftMirrorReduce₀` on the letters before it, the pair closed
(the mirror of `cyclicShiftBPath₃`). -/
def cyclicShiftMirrorBPath₃ (R R' S S' : B) :
    cyclicShiftMirrorOpenWord₀ R R' S S' ≅ cyclicShiftMirrorMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (cyclicShiftMirrorOpenWord₀ R R' S S') (cyclicShiftMirrorBPairOpen R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftMirrorReduce₀ R R' S S') (cyclicShiftMirrorBPairWord R R' S S') ≪⊗≫
    whiskerLeftIso (cyclicShiftMirrorMinWord R R' S S') (cyclicShiftMirrorBPairClose R R' S S') ≪⊗≫
    Iso.refl _

/-- `Pᵐ3 = Reduceᵐ₀`: the pair's opening and closing commute with `cyclicShiftMirrorReduce₀` (`whisker_exchange`) and cancel (`Iso.inv_hom_id`);
the mirror of `bPath₃_eq_reduce₀` (blocks B2 + B3 of the (B) derivation). -/
theorem bPathMirror₃_eq_reduce₀ (R R' S S' : B) :
    cyclicShiftMirrorBPath₃ R R' S S' = cyclicShiftMirrorReduce₀ R R' S S' := by
  ext
  simp only [cyclicShiftMirrorBPath₃, cyclicShiftMirrorBPairOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (cyclicShiftMirrorOpenWord₀ R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').inv ≫ (cyclicShiftMirrorReduce₀ R R' S S').hom ▷ cyclicShiftMirrorBPairWord R R' S S') ⊗≫ cyclicShiftMirrorMinWord R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((cyclicShiftMirrorReduce₀ R R' S S').hom ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ≫ cyclicShiftMirrorMinWord R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').inv) ⊗≫ cyclicShiftMirrorMinWord R R' S S' ◁ (cyclicShiftMirrorBPairClose R R' S S').hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (cyclicShiftMirrorReduce₀ R R' S S').hom ▷ 𝟙 ((R ⊗ R') ⊗ (S ⊗ S')) ⊗≫ cyclicShiftMirrorMinWord R R' S S' ◁ ((cyclicShiftMirrorBPairClose R R' S S').inv ≫ (cyclicShiftMirrorBPairClose R R' S S').hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace

