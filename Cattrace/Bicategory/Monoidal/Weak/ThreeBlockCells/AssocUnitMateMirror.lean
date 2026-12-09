import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairMirrorNatural
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# Upper mirror of `AssocUnitMate` (the lower module, G3 hand UE) under the mirror dictionary (CANONICAL_FORMS.md §5 / UPPER_NOTES.md §1), for
`lem_three_block_openings_eval_link_upper_post_assoc_k2a`; transcribed (mtools/mirror.py) and compiled by G2 hand et, 2026-11-15. The lower
header follows, transcribed; "N1/N2", pieces and letters are the lower's names read in the mirror.

# The mate identity of `k6Gen` and `assocNatFirst` through the unit of `a ⊣ a•`

Generic bricks for (K2a) (`post_link_assoc_k2a`, EVAL_LINK_PLAN.md §5e-(I') (K2'), wave 2b). On the bottom route a letter `U_X ⊗ (U_Y ⊗ f)`
moves LEFT past `a_{X,Y,−}` (`k6Gen X Y f`) and the pair `a_{X,Y,V'} ⊙ a•_{X,Y,V'}` then cancels by the unit; on the cut's side
(`postLinkKappaTransport`) the pair cancels FIRST, at `V`, and the letter moves RIGHT past `a•_{X,Y,−}` (`assocNatFirst X Y f`). The two
agree: the naturality cell of `a•` is the mate of that of `a` under the unit (`assocUnit_isModif (𝟙 X) (𝟙 Y) f`, with the unit constraint
`tensorIdRight` on both sides). `k16Gen_assocUnit_mate_mirror` is the one-letter form, `k16Gen_assocUnit_mate₂_mirror` the two-letter form the chain needs
(N1's pieces 13, 14, 15 against `κ_transport`'s `assocCounit R' (R⊗P') (P⊗(S'⊗S))⁻¹` and the two `assocNatFirst` passages of
`pentTgt₄Mirror`). `whiskerNatLeft_id_symm_hom_mirror` reads `κ_slot`'s face `whiskerNatRight (𝟙 R') (k6Gen R P' a)` as `(pentSrc₄Mirror R' R P' a)⁻¹`
(`pentSrc₄Mirror_eq_whiskerNatLeft`). G3 hand UE, text protocol for G1 hands, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

set_option maxHeartbeats 1600000 in
/-- **The mate identity, one letter.** From `a_{X,Y,V} ⊙ U_X ⊗ (U_Y ⊗ f) ⊙ a•_{X,Y,V'}` to `U_{X⊗Y} ⊗ f`: the letter left past `a`
(`k6Gen X Y f`) and the unit at `V'`, or the letter right past `a•` (`assocNatFirst X Y f`) and the unit at `V`. Proof (natural language):
`assocUnit_isModif (𝟙 X) (𝟙 Y) f` is `((U_X ⊗ U_Y) ⊗ f) ◁ η_{V'} ≫ (compNat (assocInvNat 𝟙 𝟙 f) (assocNat 𝟙 𝟙 f)).hom = (idNat _).hom ≫ η_V ▷ ((U_X ⊗ U_Y) ⊗ f)`;
unfold `compNat`, `idNat`, `k6Gen` (`assocInvNat⁻¹` then `tensorIdRight ▷ a`), `assocNatFirst` (`assocNat` then `a• ◁ tensorIdRight`), move the
unit constraint `tensorIdRight X Y f` to the other side of the equation and the two `η` to their inverses (`Iso.hom_inv_id`, `cancel_epi`);
`bicategory` for the associators and unitors. -/
theorem k16Gen_assocUnit_mate_mirror (X Y : B) {V V' : B} (f : V ⟶ V') :
    (α_ _ _ _).inv ≫ (k6Gen f Y X).hom ▷ assoc V' Y X ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocCounit V' Y X).hom ≫ (ρ_ _).hom =
      assocInv V Y X ◁ (assocNatFirst f Y X).hom ≫ (α_ _ _ _).inv ≫
        (assocCounit V Y X).hom ▷ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (λ_ _).hom := by
  -- EG (G1), 2026-11-15. Both sides are precomposed with the iso `Φ = Q ◁ η_{V'} ≫ α⁻¹ ≫ assocInvNat ▷ a• ≫ α` (`cancel_epi`), where
  -- `Q = (U_X ⊗ U_Y) ⊗ f`; the modification axiom `assocUnit_isModif (𝟙 X) (𝟙 Y) f` then rewrites the right side's `a ◁ assocNat`,
  -- and both sides reduce to `ρ ≫ tensorIdRight X Y f` by one `whisker_exchange` each and the unitors' naturality.
  have MA := (assocCounit_isModif f (𝟙 Y) (𝟙 X)).symm
  simp only [IsModif, compNat, idNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at MA
  simp only [k6Gen, assocNatFirst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [← cancel_epi ((f ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocCounit V' Y X).inv ≫ (α_ _ _ _).inv ≫
    (assocInvNat f (𝟙 Y) (𝟙 X)).hom ▷ assoc V' Y X ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc]
  calc _ = (ρ_ _).hom ≫ (tensorIdRight f Y X).hom := by
        rw [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
          whisker_exchange_assoc, whiskerLeft_inv_hom_assoc, rightUnitor_naturality]
    _ = _ := by
        rw [associator_inv_naturality_right_assoc, reassoc_of% MA, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
          leftUnitor_naturality, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1600000 in
/-- **The mate identity, two letters** `f : V₀ ⟶ V₁`, `g : V₁ ⟶ V₂` (the chain's `U_P ⊗ E'_S`, `r_P`): N1's pieces 13, 14, 15 — `f` left past
`a` (`k6Gen X Y f`), `g` left past `a`, the unit at `V₂` — equal `g` right past `a•` (`assocNatFirst X Y g`), `f` right past `a•`, the unit
at `V₀`. Proof (natural language): `k16Gen_assocUnit_mate_mirror` for `g` (pieces 14, 15 → `assocNatFirst g`, unit at `V₁`), then for `f`
(piece 13 with the unit at `V₁` → `assocNatFirst f`, unit at `V₀`); `bicategory` for the regroupings. -/
theorem k16Gen_assocUnit_mate₂_mirror (X Y : B) {V₀ V₁ V₂ : B} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂) :
    (𝟙 _ ⊗≫ (k6Gen f Y X).hom ▷ (((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X) ⊗≫
        (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((k6Gen g Y X).hom ▷ assoc V₂ Y X) ⊗≫
        (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((g ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocCounit V₂ Y X).hom) ⊗≫ 𝟙 _ :
      assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶
        (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) =
    𝟙 _ ⊗≫ (assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ (assocNatFirst g Y X).hom ⊗≫
        assocInv V₀ Y X ◁ ((assocNatFirst f Y X).hom ▷ (g ⊗ₘ 𝟙 (Y ⊗ X))) ⊗≫
        (assocCounit V₀ Y X).hom ▷ ((f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) ⊗≫ 𝟙 _ := by
  -- (1) for `g`: N1's pieces 14, 15 under `U_{X⊗Y}⊗f ◁ (−)` are its left side; then `k6Gen X Y f` (on `a_{X,Y,V₀} ⊙ U⊗(U⊗f)`) and
  -- `assocNatFirst X Y g` (on `U⊗(U⊗g) ⊙ a•_{X,Y,V₂}`) act on disjoint factors — one `whisker_exchange`; what is left of piece 13 and
  -- the unit at `V₁`, whiskered `▷ U_{X⊗Y}⊗g`, is (1)'s left side for `f`. `bicategory` for the regroupings between the three steps.
  have hg := k16Gen_assocUnit_mate_mirror X Y g
  have hf := k16Gen_assocUnit_mate_mirror X Y f
  have ex : (k6Gen f Y X).hom ▷ _ ≫ ((f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv V₁ Y X) ◁ (assocNatFirst g Y X).hom = (assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ (assocNatFirst g Y X).hom ≫ (k6Gen f Y X).hom ▷ _ := (whisker_exchange _ _).symm
  calc _ = (𝟙 _ ⊗≫ (k6Gen f Y X).hom ▷ (((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X) ⊗≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((α_ _ _ _).inv ≫ (k6Gen g Y X).hom ▷ assoc V₂ Y X ≫ (α_ _ _ _).hom ≫ (g ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocCounit V₂ Y X).hom ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ :
          assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (k6Gen f Y X).hom ▷ (((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X) ⊗≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocInv V₁ Y X ◁ (assocNatFirst g Y X).hom ≫ (α_ _ _ _).inv ≫ (assocCounit V₁ Y X).hom ▷ (g ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (λ_ _).hom) ⊗≫ 𝟙 _ :
          assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) := by
        rw [hg]
    _ = (𝟙 _ ⊗≫ ((k6Gen f Y X).hom ▷ _ ≫ ((f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv V₁ Y X) ◁ (assocNatFirst g Y X).hom) ⊗≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((assocCounit V₁ Y X).hom ▷ (g ⊗ₘ 𝟙 (Y ⊗ X))) ⊗≫ 𝟙 _ :
          assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ (assocNatFirst g Y X).hom ≫ (k6Gen f Y X).hom ▷ _) ⊗≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((assocCounit V₁ Y X).hom ▷ (g ⊗ₘ 𝟙 (Y ⊗ X))) ⊗≫ 𝟙 _ :
          assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) := by
        rw [ex]
    _ = (𝟙 _ ⊗≫ (assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ (assocNatFirst g Y X).hom ⊗≫ ((α_ _ _ _).inv ≫ (k6Gen f Y X).hom ▷ assoc V₁ Y X ≫ (α_ _ _ _).hom ≫ (f ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocCounit V₁ Y X).hom ≫ (ρ_ _).hom) ▷ (g ⊗ₘ 𝟙 (Y ⊗ X)) ⊗≫ 𝟙 _ :
          assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ◁ (assocNatFirst g Y X).hom ⊗≫ (assocInv V₀ Y X ◁ (assocNatFirst f Y X).hom ≫ (α_ _ _ _).inv ≫ (assocCounit V₀ Y X).hom ▷ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (λ_ _).hom) ▷ (g ⊗ₘ 𝟙 (Y ⊗ X)) ⊗≫ 𝟙 _ :
          assocInv V₀ Y X ≫ ((f ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ ((g ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ assoc V₂ Y X ⟶ (f ⊗ₘ 𝟙 (Y ⊗ X)) ≫ (g ⊗ₘ 𝟙 (Y ⊗ X))) := by
        rw [hf]
    _ = _ := by
        bicategory

/-- `whiskerNatRight (𝟙 X) n.symm` is the inverse of `whiskerNatRight (𝟙 X) n` (the unit square `ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm` is its own
inverse, `Bicategory.unitors_equal`). Hence `pentSrc₄Mirror X Y Z f = (whiskerNatRight (𝟙 X) (k6Gen Y Z f)).inv` (`pentSrc₄Mirror_eq_whiskerNatLeft`).
Proof (natural language): `ext`-free: unfold `whiskerNatRight`, `Iso.symm`, `Iso.trans_hom/inv`, `map₂Iso`, `Iso.prod`; the middle factors are
`map₂ ((ρ_ (𝟙 X)).hom ≫ (λ_ (𝟙 X)).inv ×ₘ n.inv)` and `map₂ ((λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv ×ₘ n.inv)`; `Bicategory.unitors_equal`. -/
theorem whiskerNatLeft_id_symm_hom_mirror (X : B) {P P' Q Q' : B} {x : P ⟶ P'} {s' : P' ⟶ Q'} {s : P ⟶ Q} {y : Q ⟶ Q'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatRight n.symm (𝟙 X)).hom = (whiskerNatRight n (𝟙 X)).inv := by
  -- EI (G1), 2026-11-15: both sides unfold to `mapComp⁻¹ ≫ map₂ (unit square ×ₘ n.inv) ≫ mapComp`; the unit squares
  -- `(ρ_ (𝟙 X)).hom ≫ (λ_ (𝟙 X)).inv` and `(λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv` agree by `Bicategory.unitors_equal`
  -- (the shape of the landed `pentSrc₄Mirror_eq_whiskerNatLeft`; a bare `rw [Bicategory.unitors_equal]` rewrites only the right side).
  simp only [whiskerNatRight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  congr 3
  exact Prod.ext rfl (by simp [Bicategory.unitors_equal])

end Cattrace.MonoidalBicategory
