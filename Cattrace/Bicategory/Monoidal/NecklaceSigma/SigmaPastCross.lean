import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc

/-!
# Σ past a crossing (G4 Erase hand, 2026-10-30; EMITTER_SPLIT.md "CastConj.sigma_past_cross": scratch module, to be folded into Erase)

The interchanger of two events on the two bundles of a crossing, before the braid, is the interchanger of the same events after it, up to the
braid's naturality casts (QS.2). The kit's law `sigma_past_cross` (`NecklaceCasts/Core2`, landed) is read as a conjugacy under R0
(`CastConj.sigma_past_cross_bundles`); `CastConj.sigma_past_cross_above` is the configuration with one event above the crossing.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory


section Quasistrict

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The two brackets of the kit's `sigma_past_cross` are casts under R0 (associators, QS.2 at identities). -/
theorem isCast_sigma_past_cross_bracket₁ {X X' Y Y' : B} (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') :
    IsCast ((α_ (e₁ ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ e₂) (braid X' Y')).hom ≫ (e₁ ⊗ₘ 𝟙 Y) ◁ (braidNat (𝟙 X') e₂).hom ≫
      (α_ (e₁ ⊗ₘ 𝟙 Y) (braid X' Y) (e₂ ⊗ₘ 𝟙 X')).inv ≫ (braidNat e₁ (𝟙 Y)).hom ▷ (e₂ ⊗ₘ 𝟙 X') ≫
      (α_ (braid X Y) (𝟙 Y ⊗ₘ e₁) (e₂ ⊗ₘ 𝟙 X')).hom) :=
  IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp (IsCast.whiskerLeft _ (isCast_braidNat_id_fst e₂))
    (IsCast.comp (IsCastIso.associator _ _ _).symm (IsCast.comp (IsCast.whiskerRight (isCast_braidNat_id_snd e₁) _)
      (IsCastIso.associator _ _ _))))

theorem isCast_sigma_past_cross_bracket₂ {X X' Y Y' : B} (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') :
    IsCast ((α_ (𝟙 X ⊗ₘ e₂) (e₁ ⊗ₘ 𝟙 Y') (braid X' Y')).hom ≫ (𝟙 X ⊗ₘ e₂) ◁ (braidNat e₁ (𝟙 Y')).hom ≫
      (α_ (𝟙 X ⊗ₘ e₂) (braid X Y') (𝟙 Y' ⊗ₘ e₁)).inv ≫ (braidNat (𝟙 X) e₂).hom ▷ (𝟙 Y' ⊗ₘ e₁) ≫
      (α_ (braid X Y) (e₂ ⊗ₘ 𝟙 X) (𝟙 Y' ⊗ₘ e₁)).hom) :=
  IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp (IsCast.whiskerLeft _ (isCast_braidNat_id_snd e₁))
    (IsCast.comp (IsCastIso.associator _ _ _).symm (IsCast.comp (IsCast.whiskerRight (isCast_braidNat_id_fst e₂) _)
      (IsCastIso.associator _ _ _))))

/-- **Σ past a crossing, both events on the crossing's bundles** (cast form of the kit's `sigma_past_cross`): the interchanger of `e₁` (on `X`)
and `e₂` (on `Y`) whiskered by the braid after it is conjugate by casts to the braid followed by the interchanger of `e₂`, `e₁` read
backwards. -/
theorem _root_.Cattrace.CastConj.sigma_past_cross_bundles {X X' Y Y' : B} (e₁ : X ⟶ X') (e₂ : Y ⟶ Y') :
    CastConj ((blockInterchange e₁ e₂).hom ▷ braid X' Y') (braid X Y ◁ (blockInterchange e₂ e₁).inv) := by
  refine CastConj.of_cast_comp (Cattrace.sigma_past_cross e₁ e₂).symm (isCast_sigma_past_cross_bracket₂ e₁ e₂) ?_
  exact CastConj.comp_right (CastConj.refl _) (isCast_sigma_past_cross_bracket₁ e₁ e₂)

omit [SymmetricMonoidalBicategory B] in
/-- A 2-cell of `B × B` with a cast in the first slot and the identity in the second is a cast. -/
theorem isCast_prod_eqToHom_id {X W : B} {c c' : X ⟶ W} (p : c = c') (y : B) :
    @IsCast (B × B) _ (X, y) (W, y) (c ×ₘ 𝟙 y) (c' ×ₘ 𝟙 y) (eqToHom p ×ₘ 𝟙 (𝟙 y)) := by
  subst p; exact ⟨rfl, rfl⟩

/-- **Σ past a crossing, one event above it**: the interchanger of `e₁ ⊗ₘ 𝟙 Wo` (the event `e₁` on the bundle `Zo`, the bundle `Wo` inert)
with `g` on the part `To` above the crossing, whiskered by the braid `b_{Zo', Wo}` after it, is conjugate to the braid `b_{Zo, Wo}` followed by the
interchanger of `𝟙 Wo ⊗ₘ e₁` with `g`. Proof: the cocycle of `blockInterchange` in its first argument (`blockInterchange_comp_left_castConj`)
at `(e₁ ⊗ₘ 𝟙 Wo) ≫ b'` and at `b ≫ (𝟙 Wo ⊗ₘ e₁)`, the two interchangers with the braid being casts (QS.3), and the naturality of
`blockInterchange` in its first argument at the braid's naturality cell `braidNat e₁ (𝟙 Wo)` (a cast, QS.2). -/
theorem _root_.Cattrace.CastConj.sigma_past_cross_above {Zo Zo' Wo To To' : B} (e₁ : Zo ⟶ Zo') (g : To ⟶ To') :
    CastConj ((blockInterchange (e₁ ⊗ₘ 𝟙 Wo) g).hom ▷ (braid Zo' Wo ⊗ₘ 𝟙 To'))
      ((braid Zo Wo ⊗ₘ 𝟙 To) ◁ (blockInterchange (𝟙 Wo ⊗ₘ e₁) g).hom) := by
  -- (1) the left side against Σ((e₁ ⊗ 𝟙) ≫ b', g)
  have h1 : CastConj (blockInterchange ((e₁ ⊗ₘ 𝟙 Wo) ≫ braid Zo' Wo) g).hom
      ((blockInterchange (e₁ ⊗ₘ 𝟙 Wo) g).hom ▷ (braid Zo' Wo ⊗ₘ 𝟙 To')) := by
    refine CastConj.of_comp_cast rfl ?_ (CastConj.blockInterchange_comp_left_castConj (e₁ ⊗ₘ 𝟙 Wo) (braid Zo' Wo) g).symm
    exact IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_blockInterchange_braid_fst _))
  -- (2) Σ((e₁ ⊗ 𝟙) ≫ b', g) against Σ(b ≫ (𝟙 ⊗ e₁), g): naturality at the braid's naturality cell
  have h2 : CastConj (blockInterchange ((e₁ ⊗ₘ 𝟙 Wo) ≫ braid Zo' Wo) g).hom
      (blockInterchange (braid Zo Wo ≫ (𝟙 Wo ⊗ₘ e₁)) g).hom := by
    have hφ : IsCast (braidNat e₁ (𝟙 Wo)).hom := isCast_braidNat_id_snd e₁
    obtain ⟨r, hr⟩ := hφ
    refine CastConj.of_cast_comp (blockInterchange_natural_left (braidNat e₁ (𝟙 Wo)).hom g) ?_
      (CastConj.comp_right (CastConj.refl _) ?_)
    · exact IsCast.whiskerLeft _ (by rw [hr]; exact IsCast.map₂ (tensorFun B) (isCast_prod_eqToHom_id r To'))
    · exact IsCast.whiskerRight (by rw [hr]; exact IsCast.map₂ (tensorFun B) (isCast_prod_eqToHom_id r To)) _
  -- (3) Σ(b ≫ (𝟙 ⊗ e₁), g) against the right side
  have h3 : CastConj (blockInterchange (braid Zo Wo ≫ (𝟙 Wo ⊗ₘ e₁)) g).hom
      ((braid Zo Wo ⊗ₘ 𝟙 To) ◁ (blockInterchange (𝟙 Wo ⊗ₘ e₁) g).hom) := by
    refine CastConj.of_cast_comp rfl (IsCastIso.associator _ _ _) (CastConj.of_cast_comp rfl ?_
      (CastConj.blockInterchange_comp_left_castConj (braid Zo Wo) (𝟙 Wo ⊗ₘ e₁) g).symm)
    exact IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _
  exact (h3.trans h2).trans h1.symm

omit [SymmetricMonoidalBicategory B] in
/-- A cast in front of `W` is absorbed (the designer's ruling of 2026-10-30: the emitter peels κ(w)'s casts with it). -/
theorem _root_.Cattrace.CastConj.cast_left {X Y : B} {s t s'' s' t' : X ⟶ Y} {W : s ⟶ t} {κ : s'' ⟶ s} {θ : s' ⟶ t'} (hκ : IsCast κ)
    (h : CastConj W θ) : CastConj (κ ≫ W) θ := by
  obtain ⟨p, q, e⟩ := h; obtain ⟨r, e'⟩ := hκ
  exact ⟨p.trans r.symm, q, by rw [e, e']; simp only [Category.assoc, eqToHom_trans_assoc]⟩

omit [SymmetricMonoidalBicategory B] in
/-- A cast after `W` is absorbed. -/
theorem _root_.Cattrace.CastConj.cast_right {X Y : B} {s t t'' s' t' : X ⟶ Y} {W : s ⟶ t} {κ : t ⟶ t''} {θ : s' ⟶ t'} (h : CastConj W θ)
    (hκ : IsCast κ) : CastConj (W ≫ κ) θ := by
  obtain ⟨p, q, e⟩ := h; obtain ⟨r, e'⟩ := hκ
  exact ⟨p, r.symm.trans q, by rw [e, e']; simp only [Category.assoc, eqToHom_trans]⟩

omit [SymmetricMonoidalBicategory B] in
/-- The endpoint equation of a `tlComp₁₂`-wrapped brick (one event into two: a source jumping under a strand, κ v4's virtual jumps):
from the brick's `a = a' ≫ b'` to that of its image under `𝟙 x ⊗ −` (strictly functorial on 1-cells, `tensorHom_comp_id_tensorHom`). -/
theorem _root_.Cattrace.CastConj.tlComp₁₂_src_eq_tgt [MonoidalBicategory B] (x : B) {Y Z' W : B} {a : Y ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    (h : a = a' ≫ b') : (𝟙 x ⊗ₘ a) = (𝟙 x ⊗ₘ a') ≫ (𝟙 x ⊗ₘ b') := by
  rw [tensorHom_comp_id_tensorHom, h]

omit [SymmetricMonoidalBicategory B] in
/-- The one-into-two equation of a jump placed in a right-nested chain (the virtual jumps of κ v4 inside the region equalities). -/
theorem _root_.Cattrace.CastConj.comp_congr_tail_jump [Bicategory.Strict B] {Z Z₂ Z'' T : B} {Y₁ : Z ⟶ Z''} {Y₁' : Z ⟶ Z₂} {X : Z₂ ⟶ Z''}
    (h : Y₁ = Y₁' ≫ X) (R : Z'' ⟶ T) : Y₁ ≫ R = Y₁' ≫ (X ≫ R) := by
  subst h; exact Bicategory.Strict.assoc _ _ _


omit [SymmetricMonoidalBicategory B] in
/-- `CastConj.assoc_spelling` with different middle objects: a swap `W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂` of two events changes the object
between them (`Y` before, `Y'` after), which `assoc_spelling`'s binders `{f₁ g₁ : X ⟶ Y}` exclude; the proof is the same (the associators
are casts under `Bicategory.Strict`). -/
theorem _root_.Cattrace.CastConj.assoc_spelling₂ [Bicategory.Strict B] {X Y Y' Z T : B}
    {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g₁ : X ⟶ Y'} {g₂ : Y' ⟶ Z} {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {s' t' : X ⟶ Z} {θ : s' ⟶ t'} (h : CastConj W θ) {S S' : Z ⟶ T} (hS : S = S')
    {a : X ⟶ T} {d : X ⟶ T} {κ : a ⟶ s' ≫ S'} {κ' : t' ≫ S' ⟶ d} (hκ : IsCast κ) (hκ' : IsCast κ') :
    CastConj ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) (κ ≫ θ ▷ S' ≫ κ') := by
  subst hS
  have h₀ : CastConj (W ▷ S) ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) :=
    CastConj.comp_left (IsCastIso.associator _ _ _).inv ((CastConj.refl _).comp_right (IsCastIso.associator _ _ _))
  exact h₀.of_both (CastConj.comp_left hκ ((h.whiskerRight S).comp_right hκ'))

omit [SymmetricMonoidalBicategory B] in
/-- `assoc_spelling₂` with the side spelled by the engine too (`(α_).inv ≫ θ ▷ S' ≫ (α_).hom`): the Σ-step heads of the κ-squares, where
κ(w)'s swap and the side's swap are the same cell between differently spelled words. -/
theorem _root_.Cattrace.CastConj.assoc_spelling₂' [Bicategory.Strict B] {X Y Y' Y₁ Y₁' Z T : B}
    {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g₁ : X ⟶ Y'} {g₂ : Y' ⟶ Z} {W : f₁ ≫ f₂ ⟶ g₁ ≫ g₂}
    {f₁' : X ⟶ Y₁} {f₂' : Y₁ ⟶ Z} {g₁' : X ⟶ Y₁'} {g₂' : Y₁' ⟶ Z} {θ : f₁' ≫ f₂' ⟶ g₁' ≫ g₂'} (h : CastConj W θ)
    {S S' : Z ⟶ T} (hS : S = S') :
    CastConj ((α_ f₁ f₂ S).inv ≫ W ▷ S ≫ (α_ g₁ g₂ S).hom) ((α_ f₁' f₂' S').inv ≫ θ ▷ S' ≫ (α_ g₁' g₂' S').hom) :=
  CastConj.assoc_spelling₂ h hS (IsCastIso.associator _ _ _).inv (IsCastIso.associator _ _ _)

/-- **A 2-cell on the part above a braid word passes it** (G1's S35 hand, `PassWordRight.lean` a54c8d4c, taken into the Σ-library): the whisker
of `ψ : g ⟶ g'` on the top factor, before the braid word `w` on the strands below, is conjugate to the same whisker after it — the naturality
of `blockInterchange w.eval ψ` (`blockInterchange_natural_right`) with the two interchangers casts (QS.3, `isCast_blockInterchange_eval`). -/
theorem _root_.Cattrace.CastConj.pass_word_right {s t : Obj B} (w : Word s t) {Y Y' : B} {g g' : Y ⟶ Y'} (ψ : g ⟶ g') :
    CastConj (((tensorFun B).map₂ (𝟙 (𝟙 s.eval) ×ₘ ψ) : 𝟙 s.eval ⊗ₘ g ⟶ 𝟙 s.eval ⊗ₘ g') ▷ (w.eval ⊗ₘ 𝟙 Y'))
      ((w.eval ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 t.eval) ×ₘ ψ) : 𝟙 t.eval ⊗ₘ g ⟶ 𝟙 t.eval ⊗ₘ g')) := by
  have hn := blockInterchange_natural_right w.eval ψ
  have h1 : CastConj (((tensorFun B).map₂ (𝟙 (𝟙 s.eval) ×ₘ ψ) : 𝟙 s.eval ⊗ₘ g ⟶ 𝟙 s.eval ⊗ₘ g') ▷ (w.eval ⊗ₘ 𝟙 Y'))
      (((tensorFun B).map₂ (𝟙 (𝟙 s.eval) ×ₘ ψ) : 𝟙 s.eval ⊗ₘ g ⟶ 𝟙 s.eval ⊗ₘ g') ▷ (w.eval ⊗ₘ 𝟙 Y') ≫
        (blockInterchange w.eval g').hom) :=
    CastConj.comp_right (CastConj.refl _) (isCast_blockInterchange_eval w g')
  rw [hn] at h1
  exact CastConj.of_cast_comp rfl (isCast_blockInterchange_eval w g) h1

end Quasistrict

end BraidedMonoidalBicategory

end Cattrace
