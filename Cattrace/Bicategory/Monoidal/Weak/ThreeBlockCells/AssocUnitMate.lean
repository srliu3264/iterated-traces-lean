import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentagonInvPairNatural
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The mate identity of `k16Gen` and `assocInvNatLast` through the unit of `a ⊣ a•`

Generic bricks for (K2a) (`post_link_assoc_k2a`, EVAL_LINK_PLAN.md §5e-(I') (K2'), wave 2b). On the bottom route a letter `U_X ⊗ (U_Y ⊗ f)`
moves LEFT past `a_{X,Y,−}` (`k16Gen X Y f`) and the pair `a_{X,Y,V'} ⊙ a•_{X,Y,V'}` then cancels by the unit; on the cut's side
(`postLinkKappaTransport`) the pair cancels FIRST, at `V`, and the letter moves RIGHT past `a•_{X,Y,−}` (`assocInvNatLast X Y f`). The two
agree: the naturality cell of `a•` is the mate of that of `a` under the unit (`assocUnit_isModif (𝟙 X) (𝟙 Y) f`, with the unit constraint
`tensorIdLeft` on both sides). `k16Gen_assocUnit_mate` is the one-letter form, `k16Gen_assocUnit_mate₂` the two-letter form the chain needs
(N1's pieces 13, 14, 15 against `κ_transport`'s `assocUnit R' (R⊗P') (P⊗(S'⊗S))⁻¹` and the two `assocInvNatLast` passages of
`pentTgt₄`). `whiskerNatLeft_id_symm_hom` reads `κ_slot`'s face `whiskerNatLeft (𝟙 R') (k16Gen R P' a)` as `(pentSrc₄ R' R P' a)⁻¹`
(`pentSrc₄_eq_whiskerNatLeft`). G3 hand UE, text protocol for G1 hands, 2026-11-15.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

set_option maxHeartbeats 1600000 in
/-- **The mate identity, one letter.** From `a_{X,Y,V} ⊙ U_X ⊗ (U_Y ⊗ f) ⊙ a•_{X,Y,V'}` to `U_{X⊗Y} ⊗ f`: the letter left past `a`
(`k16Gen X Y f`) and the unit at `V'`, or the letter right past `a•` (`assocInvNatLast X Y f`) and the unit at `V`. Proof (natural language):
`assocUnit_isModif (𝟙 X) (𝟙 Y) f` is `((U_X ⊗ U_Y) ⊗ f) ◁ η_{V'} ≫ (compNat (assocNat 𝟙 𝟙 f) (assocInvNat 𝟙 𝟙 f)).hom = (idNat _).hom ≫ η_V ▷ ((U_X ⊗ U_Y) ⊗ f)`;
unfold `compNat`, `idNat`, `k16Gen` (`assocNat⁻¹` then `tensorIdLeft ▷ a`), `assocInvNatLast` (`assocInvNat` then `a• ◁ tensorIdLeft`), move the
unit constraint `tensorIdLeft X Y f` to the other side of the equation and the two `η` to their inverses (`Iso.hom_inv_id`, `cancel_epi`);
`bicategory` for the associators and unitors. -/
theorem k16Gen_assocUnit_mate (X Y : B) {V V' : B} (f : V ⟶ V') :
    (α_ _ _ _).inv ≫ (k16Gen X Y f).hom ▷ assocInv X Y V' ≫ (α_ _ _ _).hom ≫
        (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (assocUnit X Y V').inv ≫ (ρ_ _).hom =
      assoc X Y V ◁ (assocInvNatLast X Y f).hom ≫ (α_ _ _ _).inv ≫
        (assocUnit X Y V).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (λ_ _).hom := by
  -- EG (G1), 2026-11-15. Both sides are precomposed with the iso `Φ = Q ◁ η_{V'} ≫ α⁻¹ ≫ assocNat ▷ a• ≫ α` (`cancel_epi`), where
  -- `Q = (U_X ⊗ U_Y) ⊗ f`; the modification axiom `assocUnit_isModif (𝟙 X) (𝟙 Y) f` then rewrites the right side's `a ◁ assocInvNat`,
  -- and both sides reduce to `ρ ≫ tensorIdLeft X Y f` by one `whisker_exchange` each and the unitors' naturality.
  have MA := assocUnit_isModif (𝟙 X) (𝟙 Y) f
  simp only [IsModif, compNat, idNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at MA
  simp only [k16Gen, assocInvNatLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [← cancel_epi (((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ f) ◁ (assocUnit X Y V').hom ≫ (α_ _ _ _).inv ≫
    (assocNat (𝟙 X) (𝟙 Y) f).hom ▷ assocInv X Y V' ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc]
  calc _ = (ρ_ _).hom ≫ (tensorIdLeft X Y f).hom := by
        rw [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
          whisker_exchange_assoc, whiskerLeft_hom_inv_assoc, rightUnitor_naturality]
    _ = _ := by
        rw [associator_inv_naturality_right_assoc, reassoc_of% MA, ← whisker_exchange_assoc, hom_inv_whiskerRight_assoc,
          leftUnitor_naturality, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 1600000 in
/-- **The mate identity, two letters** `f : V₀ ⟶ V₁`, `g : V₁ ⟶ V₂` (the chain's `U_P ⊗ E'_S`, `r_P`): N1's pieces 13, 14, 15 — `f` left past
`a` (`k16Gen X Y f`), `g` left past `a`, the unit at `V₂` — equal `g` right past `a•` (`assocInvNatLast X Y g`), `f` right past `a•`, the unit
at `V₀`. Proof (natural language): `k16Gen_assocUnit_mate` for `g` (pieces 14, 15 → `assocInvNatLast g`, unit at `V₁`), then for `f`
(piece 13 with the unit at `V₁` → `assocInvNatLast f`, unit at `V₀`); `bicategory` for the regroupings. -/
theorem k16Gen_assocUnit_mate₂ (X Y : B) {V₀ V₁ V₂ : B} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂) :
    (𝟙 _ ⊗≫ (k16Gen X Y f).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂) ⊗≫
        (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((k16Gen X Y g).hom ▷ assocInv X Y V₂) ⊗≫
        (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((𝟙 (X ⊗ Y) ⊗ₘ g) ◁ (assocUnit X Y V₂).inv) ⊗≫ 𝟙 _ :
      assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶
        (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) =
    𝟙 _ ⊗≫ (assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f))) ◁ (assocInvNatLast X Y g).hom ⊗≫
        assoc X Y V₀ ◁ ((assocInvNatLast X Y f).hom ▷ (𝟙 (X ⊗ Y) ⊗ₘ g)) ⊗≫
        (assocUnit X Y V₀).inv ▷ ((𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) ⊗≫ 𝟙 _ := by
  -- (1) for `g`: N1's pieces 14, 15 under `U_{X⊗Y}⊗f ◁ (−)` are its left side; then `k16Gen X Y f` (on `a_{X,Y,V₀} ⊙ U⊗(U⊗f)`) and
  -- `assocInvNatLast X Y g` (on `U⊗(U⊗g) ⊙ a•_{X,Y,V₂}`) act on disjoint factors — one `whisker_exchange`; what is left of piece 13 and
  -- the unit at `V₁`, whiskered `▷ U_{X⊗Y}⊗g`, is (1)'s left side for `f`. `bicategory` for the regroupings between the three steps.
  have hg := k16Gen_assocUnit_mate X Y g
  have hf := k16Gen_assocUnit_mate X Y f
  have ex : (k16Gen X Y f).hom ▷ _ ≫ ((𝟙 (X ⊗ Y) ⊗ₘ f) ≫ assoc X Y V₁) ◁ (assocInvNatLast X Y g).hom = (assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f))) ◁ (assocInvNatLast X Y g).hom ≫ (k16Gen X Y f).hom ▷ _ := (whisker_exchange _ _).symm
  calc _ = (𝟙 _ ⊗≫ (k16Gen X Y f).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂) ⊗≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((α_ _ _ _).inv ≫ (k16Gen X Y g).hom ▷ assocInv X Y V₂ ≫ (α_ _ _ _).hom ≫ (𝟙 (X ⊗ Y) ⊗ₘ g) ◁ (assocUnit X Y V₂).inv ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ :
          assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (k16Gen X Y f).hom ▷ ((𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂) ⊗≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (assoc X Y V₁ ◁ (assocInvNatLast X Y g).hom ≫ (α_ _ _ _).inv ≫ (assocUnit X Y V₁).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ g) ≫ (λ_ _).hom) ⊗≫ 𝟙 _ :
          assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) := by
        rw [hg]
    _ = (𝟙 _ ⊗≫ ((k16Gen X Y f).hom ▷ _ ≫ ((𝟙 (X ⊗ Y) ⊗ₘ f) ≫ assoc X Y V₁) ◁ (assocInvNatLast X Y g).hom) ⊗≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((assocUnit X Y V₁).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ g)) ⊗≫ 𝟙 _ :
          assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) := by
        bicategory
    _ = (𝟙 _ ⊗≫ ((assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f))) ◁ (assocInvNatLast X Y g).hom ≫ (k16Gen X Y f).hom ▷ _) ⊗≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ ((assocUnit X Y V₁).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ g)) ⊗≫ 𝟙 _ :
          assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) := by
        rw [ex]
    _ = (𝟙 _ ⊗≫ (assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f))) ◁ (assocInvNatLast X Y g).hom ⊗≫ ((α_ _ _ _).inv ≫ (k16Gen X Y f).hom ▷ assocInv X Y V₁ ≫ (α_ _ _ _).hom ≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ◁ (assocUnit X Y V₁).inv ≫ (ρ_ _).hom) ▷ (𝟙 (X ⊗ Y) ⊗ₘ g) ⊗≫ 𝟙 _ :
          assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) := by
        bicategory
    _ = (𝟙 _ ⊗≫ (assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f))) ◁ (assocInvNatLast X Y g).hom ⊗≫ (assoc X Y V₀ ◁ (assocInvNatLast X Y f).hom ≫ (α_ _ _ _).inv ≫ (assocUnit X Y V₀).inv ▷ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (λ_ _).hom) ▷ (𝟙 (X ⊗ Y) ⊗ₘ g) ⊗≫ 𝟙 _ :
          assoc X Y V₀ ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ g)) ≫ assocInv X Y V₂ ⟶ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ (𝟙 (X ⊗ Y) ⊗ₘ g)) := by
        rw [hf]
    _ = _ := by
        bicategory

/-- `whiskerNatLeft (𝟙 X) n.symm` is the inverse of `whiskerNatLeft (𝟙 X) n` (the unit square `ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm` is its own
inverse, `Bicategory.unitors_equal`). Hence `pentSrc₄ X Y Z f = (whiskerNatLeft (𝟙 X) (k16Gen Y Z f)).inv` (`pentSrc₄_eq_whiskerNatLeft`).
Proof (natural language): `ext`-free: unfold `whiskerNatLeft`, `Iso.symm`, `Iso.trans_hom/inv`, `map₂Iso`, `Iso.prod`; the middle factors are
`map₂ ((ρ_ (𝟙 X)).hom ≫ (λ_ (𝟙 X)).inv ×ₘ n.inv)` and `map₂ ((λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv ×ₘ n.inv)`; `Bicategory.unitors_equal`. -/
theorem whiskerNatLeft_id_symm_hom (X : B) {P P' Q Q' : B} {x : P ⟶ P'} {s' : P' ⟶ Q'} {s : P ⟶ Q} {y : Q ⟶ Q'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatLeft (𝟙 X) n.symm).hom = (whiskerNatLeft (𝟙 X) n).inv := by
  -- EI (G1), 2026-11-15: both sides unfold to `mapComp⁻¹ ≫ map₂ (unit square ×ₘ n.inv) ≫ mapComp`; the unit squares
  -- `(ρ_ (𝟙 X)).hom ≫ (λ_ (𝟙 X)).inv` and `(λ_ (𝟙 X)).hom ≫ (ρ_ (𝟙 X)).inv` agree by `Bicategory.unitors_equal`
  -- (the shape of the landed `pentSrc₄_eq_whiskerNatLeft`; a bare `rw [Bicategory.unitors_equal]` rewrites only the right side).
  simp only [whiskerNatLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Category.assoc]
  congr 3
  exact Prod.ext (by simp [Bicategory.unitors_equal]) rfl

end Cattrace.MonoidalBicategory
