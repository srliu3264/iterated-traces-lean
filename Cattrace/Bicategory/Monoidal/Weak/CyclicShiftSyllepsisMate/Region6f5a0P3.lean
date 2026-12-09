import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f1b

/-!
# Region 6f₅a₀/P3: the (S,R') pair on the codomain, and the path `P3 = Reduce₀` with the pair

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-11-18; DESIGN57.md §7.6.P0 M-(B), P0_M_B_REGIONS.md, P0_M_B_PATHS.md
rule 4). In the (B) half the pair `S×R' · R'×S` created by the P'-side's un-kill `ν⁻¹_{S,R'}` is, in every path after block B0, the last two letters
of the word, in the slot `S' ⊗ ((S ⊗ R') ⊗ R)` of the codomain `(S' ⊗ S) ⊗ (R' ⊗ R)` (the slot of `syllepsisHexRStrandsW S' S R' R`), reached by
the frame `a_{S',S,R'⊗R} ⊙ (S' ⊗ a•_{S,R',R})`.

* `cyclicShiftBPairWord`: the pair with its frame, an endomorphism of the codomain (6 letters);
* `cyclicShiftBPairClose : cyclicShiftBPairWord ≅ 𝟙`: the kill `ν_{S,R'}` in its slot (`whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R)`),
  the inner frame's counit, the outer frame's unit; `cyclicShiftBPairOpen` its inverse (the un-kill);
* `cyclicShiftBPath₃ : cyclicShiftOpenWord₀ ≅ cyclicShiftMinWord` — the path `P3` of P0_M_B_PATHS.md: open the pair at the end of `Word₀`, run
  `cyclicShiftReduce₀` on the letters before it, close the pair: `pairOpen ⊙ (Reduce₀ ▷ pair) ⊙ pairClose`;
* `bPath₃_eq_reduce₀ : cyclicShiftBPath₃ = cyclicShiftReduce₀` — blocks B2 + B3 of the (B) derivation: the pair's cells commute with `Reduce₀`
  (`whisker_exchange`) and cancel (`Iso.inv_hom_id`).

Block B1.4–B1.8 (LA, Region6f5d) ends at `cyclicShiftBPath₃` up to the position of the kill `K(S',R')` (SQ); with this module the assembly of (B) needs
no further frame work after it. Mirror (BB): the pair `R×S' · S'×R` in the slot `R' ⊗ ((R ⊗ S') ⊗ S)`, the same four definitions.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- The (S,R') pair `S' ⊗ (b_{S,R'} ⊗ R) ⊙ S' ⊗ (b_{R',S} ⊗ R)` in its slot, framed by `a_{S',S,R'⊗R} ⊙ (S' ⊗ a•_{S,R',R})` and back:
an endomorphism of the codomain `(S' ⊗ S) ⊗ (R' ⊗ R)` of `cyclicShiftOpenWord₀`. -/
abbrev cyclicShiftBPairWord (R R' S S' : B) : (S' ⊗ S) ⊗ (R' ⊗ R) ⟶ (S' ⊗ S) ⊗ (R' ⊗ R) :=
  assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R) ≫ (𝟙 S' ⊗ₘ (braid S R' ⊗ₘ 𝟙 R)) ≫ (𝟙 S' ⊗ₘ (braid R' S ⊗ₘ 𝟙 R)) ≫
    (𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R)

/-- The pair closes: the kill `ν_{S,R'}` in its slot, the inner frame's counit `S' ⊗ ε^a_{S,R',R}`, the outer frame's unit `η^a_{S',S,R'⊗R}` inverted. -/
def cyclicShiftBPairClose (R R' S S' : B) : cyclicShiftBPairWord R R' S S' ≅ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc S' S (R' ⊗ R) ≫ (𝟙 S' ⊗ₘ assocInv S R' R))
      (whiskerRightIso (whiskerLeftEquivCounit S' (whiskerRightEquivCounit (syllepsis S R') R))
        ((𝟙 S' ⊗ₘ assoc S R' R) ≫ assocInv S' S (R' ⊗ R))) ≪⊗≫
    whiskerLeftIso (assoc S' S (R' ⊗ R)) (whiskerRightIso (whiskerLeftEquivCounit S' (assocCounit S R' R)) (assocInv S' S (R' ⊗ R))) ≪⊗≫
    (assocUnit S' S (R' ⊗ R)).symm ≪⊗≫
    Iso.refl _

/-- The pair opens: the un-kill `ν⁻¹_{S,R'}` in its slot with its frame (the inverse of `cyclicShiftBPairClose`). -/
def cyclicShiftBPairOpen (R R' S S' : B) : 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≅ cyclicShiftBPairWord R R' S S' :=
  (cyclicShiftBPairClose R R' S S').symm

/-- `P3`: the pair opened at the end of `Word₀`, `Reduce₀` on the letters before it, the pair closed. -/
def cyclicShiftBPath₃ (R R' S S' : B) : cyclicShiftOpenWord₀ R R' S S' ≅ cyclicShiftMinWord R R' S S' :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (cyclicShiftOpenWord₀ R R' S S') (cyclicShiftBPairOpen R R' S S') ≪⊗≫
    whiskerRightIso (cyclicShiftReduce₀ R R' S S') (cyclicShiftBPairWord R R' S S') ≪⊗≫
    whiskerLeftIso (cyclicShiftMinWord R R' S S') (cyclicShiftBPairClose R R' S S') ≪⊗≫
    Iso.refl _

/-- Blocks B2 + B3 of the (B) derivation: `P3 = Reduce₀` — the pair's opening and closing commute with `Reduce₀` and cancel. -/
theorem bPath₃_eq_reduce₀ (R R' S S' : B) : cyclicShiftBPath₃ R R' S S' = cyclicShiftReduce₀ R R' S S' := by
  ext
  simp only [cyclicShiftBPath₃, cyclicShiftBPairOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (cyclicShiftOpenWord₀ R R' S S' ◁ (cyclicShiftBPairClose R R' S S').inv ≫
            (cyclicShiftReduce₀ R R' S S').hom ▷ cyclicShiftBPairWord R R' S S') ⊗≫
          cyclicShiftMinWord R R' S S' ◁ (cyclicShiftBPairClose R R' S S').hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((cyclicShiftReduce₀ R R' S S').hom ▷ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ≫
            cyclicShiftMinWord R R' S S' ◁ (cyclicShiftBPairClose R R' S S').inv) ⊗≫
          cyclicShiftMinWord R R' S S' ◁ (cyclicShiftBPairClose R R' S S').hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (cyclicShiftReduce₀ R R' S S').hom ▷ 𝟙 ((S' ⊗ S) ⊗ (R' ⊗ R)) ⊗≫
          cyclicShiftMinWord R R' S S' ◁ ((cyclicShiftBPairClose R R' S S').inv ≫ (cyclicShiftBPairClose R R' S S').hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
