import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross

/-!
# Σ past a crossing, the other three configurations (`sigma_past_cross_below`; G4 second hand, 2026-10-31)

`CastConj.sigma_past_cross_above e₁ g` (SigmaPastCross) is the configuration "the inert bundle `Wo` sits BELOW the event `e₁`'s bundle
`Zo` and the braid `b_{Zo,Wo}` moves it above; the partner `g` stays below". The three mirrors, each by the same three steps — the cocycle
of `blockInterchange` in the braided argument, its naturality at the braid's naturality cell (a cast, QS.2), and the two interchangers
with the braid being casts (QS.3):
* `sigma_past_cross_above'`: the inert bundle ABOVE `e₁`'s bundle moves below it (`b_{Wo,Zo}`, `braid_natural_id_fst e₁`);
* `sigma_past_cross_below`: the inert bundle below the PARTNER `g`'s bundle moves above it (`b_{To,Wo}`, `braid_natural_id_snd g`);
* `sigma_past_cross_below'`: the inert bundle above the partner's bundle moves below it (`b_{Wo,To}`, `braid_natural_id_fst g`).
(The PERMUTED heads of J1's S5 in which a strand passes under the event bundle of a Σ-pair; K5B's lcgRemA re-nesting heads.)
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

/-- **Σ past a crossing, the inert bundle above the event**: `e₁` on `Zo` with `Wo` inert ABOVE it, `g` on `To` below; the interchanger
of `𝟙 Wo ⊗ₘ e₁` with `g` followed by the braid `b_{Wo, Zo'}` is conjugate to the braid `b_{Wo, Zo}` followed by the interchanger of
`e₁ ⊗ₘ 𝟙 Wo` with `g` (the mirror of `sigma_past_cross_above`: `braid_natural_id_fst e₁`). -/
theorem _root_.Cattrace.CastConj.sigma_past_cross_above' {Zo Zo' Wo To To' : B} (e₁ : Zo ⟶ Zo') (g : To ⟶ To') :
    CastConj ((blockInterchange (𝟙 Wo ⊗ₘ e₁) g).hom ▷ (braid Wo Zo' ⊗ₘ 𝟙 To'))
      ((braid Wo Zo ⊗ₘ 𝟙 To) ◁ (blockInterchange (e₁ ⊗ₘ 𝟙 Wo) g).hom) := by
  have h1 : CastConj (blockInterchange ((𝟙 Wo ⊗ₘ e₁) ≫ braid Wo Zo') g).hom
      ((blockInterchange (𝟙 Wo ⊗ₘ e₁) g).hom ▷ (braid Wo Zo' ⊗ₘ 𝟙 To')) := by
    refine CastConj.of_comp_cast rfl ?_ (CastConj.blockInterchange_comp_left_castConj (𝟙 Wo ⊗ₘ e₁) (braid Wo Zo') g).symm
    exact IsCast.comp (IsCastIso.associator _ _ _) (IsCast.whiskerLeft _ (isCast_blockInterchange_braid_fst _))
  have h2 : CastConj (blockInterchange ((𝟙 Wo ⊗ₘ e₁) ≫ braid Wo Zo') g).hom
      (blockInterchange (braid Wo Zo ≫ (e₁ ⊗ₘ 𝟙 Wo)) g).hom := by
    have hφ : IsCast (braidNat (𝟙 Wo) e₁).hom := isCast_braidNat_id_fst e₁
    obtain ⟨r, hr⟩ := hφ
    refine CastConj.of_cast_comp (blockInterchange_natural_left (braidNat (𝟙 Wo) e₁).hom g) ?_
      (CastConj.comp_right (CastConj.refl _) ?_)
    · exact IsCast.whiskerLeft _ (by rw [hr]; exact IsCast.map₂ (tensorFun B) (isCast_prod_eqToHom_id r To'))
    · exact IsCast.whiskerRight (by rw [hr]; exact IsCast.map₂ (tensorFun B) (isCast_prod_eqToHom_id r To)) _
  have h3 : CastConj (blockInterchange (braid Wo Zo ≫ (e₁ ⊗ₘ 𝟙 Wo)) g).hom
      ((braid Wo Zo ⊗ₘ 𝟙 To) ◁ (blockInterchange (e₁ ⊗ₘ 𝟙 Wo) g).hom) := by
    refine CastConj.of_cast_comp rfl (IsCastIso.associator _ _ _) (CastConj.of_cast_comp rfl ?_
      (CastConj.blockInterchange_comp_left_castConj (braid Wo Zo) (e₁ ⊗ₘ 𝟙 Wo) g).symm)
    exact IsCast.whiskerRight (isCast_blockInterchange_braid_fst _) _
  exact (h3.trans h2).trans h1.symm

/-- **Σ past a crossing, the inert bundle below the partner**: `e₁` on `Zo` above, `g` on `To` with `Wo` inert BELOW it; the interchanger of
`e₁` with `g ⊗ₘ 𝟙 Wo` followed by the braid `b_{To', Wo}` under `Zo'` is conjugate to the braid `b_{To, Wo}` under `Zo` followed by the
interchanger of `e₁` with `𝟙 Wo ⊗ₘ g` (the cocycle in the second argument, `braid_natural_id_snd g`). -/
theorem _root_.Cattrace.CastConj.sigma_past_cross_below {Zo Zo' Wo To To' : B} (e₁ : Zo ⟶ Zo') (g : To ⟶ To') :
    CastConj ((blockInterchange e₁ (g ⊗ₘ 𝟙 Wo)).hom ▷ (𝟙 Zo' ⊗ₘ braid To' Wo))
      ((𝟙 Zo ⊗ₘ braid To Wo) ◁ (blockInterchange e₁ (𝟙 Wo ⊗ₘ g)).hom) := by
  have h1 : CastConj (blockInterchange e₁ ((g ⊗ₘ 𝟙 Wo) ≫ braid To' Wo)).hom
      ((blockInterchange e₁ (g ⊗ₘ 𝟙 Wo)).hom ▷ (𝟙 Zo' ⊗ₘ braid To' Wo)) := by
    refine CastConj.of_cast_comp rfl (IsCastIso.associator _ _ _).inv (CastConj.of_cast_comp rfl ?_
      (CastConj.blockInterchange_comp_right_castConj e₁ (g ⊗ₘ 𝟙 Wo) (braid To' Wo)).symm)
    exact IsCast.whiskerLeft _ (isCast_blockInterchange_braid_snd _)
  have h2 : CastConj (blockInterchange e₁ ((g ⊗ₘ 𝟙 Wo) ≫ braid To' Wo)).hom
      (blockInterchange e₁ (braid To Wo ≫ (𝟙 Wo ⊗ₘ g))).hom := by
    have hφ : IsCast (braidNat g (𝟙 Wo)).hom := isCast_braidNat_id_snd g
    obtain ⟨r, hr⟩ := hφ
    refine CastConj.of_cast_comp (blockInterchange_natural_right e₁ (braidNat g (𝟙 Wo)).hom) ?_
      (CastConj.comp_right (CastConj.refl _) ?_)
    · exact IsCast.whiskerRight (by rw [hr]; exact IsCast.map₂ (tensorFun B) (CastConj.isCast_prod_id_eqToHom Zo r)) _
    · exact IsCast.whiskerLeft _ (by rw [hr]; exact IsCast.map₂ (tensorFun B) (CastConj.isCast_prod_id_eqToHom Zo' r))
  have h3 : CastConj (blockInterchange e₁ (braid To Wo ≫ (𝟙 Wo ⊗ₘ g))).hom
      ((𝟙 Zo ⊗ₘ braid To Wo) ◁ (blockInterchange e₁ (𝟙 Wo ⊗ₘ g)).hom) := by
    refine CastConj.of_comp_cast rfl ?_ (CastConj.blockInterchange_comp_right_castConj e₁ (braid To Wo) (𝟙 Wo ⊗ₘ g)).symm
    exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (isCast_blockInterchange_braid_snd _) _)
  exact (h3.trans h2).trans h1.symm

/-- **Σ past a crossing, the inert bundle above the partner**: the mirror of `sigma_past_cross_below` (`b_{Wo, To}`,
`braid_natural_id_fst g`). -/
theorem _root_.Cattrace.CastConj.sigma_past_cross_below' {Zo Zo' Wo To To' : B} (e₁ : Zo ⟶ Zo') (g : To ⟶ To') :
    CastConj ((blockInterchange e₁ (𝟙 Wo ⊗ₘ g)).hom ▷ (𝟙 Zo' ⊗ₘ braid Wo To'))
      ((𝟙 Zo ⊗ₘ braid Wo To) ◁ (blockInterchange e₁ (g ⊗ₘ 𝟙 Wo)).hom) := by
  have h1 : CastConj (blockInterchange e₁ ((𝟙 Wo ⊗ₘ g) ≫ braid Wo To')).hom
      ((blockInterchange e₁ (𝟙 Wo ⊗ₘ g)).hom ▷ (𝟙 Zo' ⊗ₘ braid Wo To')) := by
    refine CastConj.of_cast_comp rfl (IsCastIso.associator _ _ _).inv (CastConj.of_cast_comp rfl ?_
      (CastConj.blockInterchange_comp_right_castConj e₁ (𝟙 Wo ⊗ₘ g) (braid Wo To')).symm)
    exact IsCast.whiskerLeft _ (isCast_blockInterchange_braid_snd _)
  have h2 : CastConj (blockInterchange e₁ ((𝟙 Wo ⊗ₘ g) ≫ braid Wo To')).hom
      (blockInterchange e₁ (braid Wo To ≫ (g ⊗ₘ 𝟙 Wo))).hom := by
    have hφ : IsCast (braidNat (𝟙 Wo) g).hom := isCast_braidNat_id_fst g
    obtain ⟨r, hr⟩ := hφ
    refine CastConj.of_cast_comp (blockInterchange_natural_right e₁ (braidNat (𝟙 Wo) g).hom) ?_
      (CastConj.comp_right (CastConj.refl _) ?_)
    · exact IsCast.whiskerRight (by rw [hr]; exact IsCast.map₂ (tensorFun B) (CastConj.isCast_prod_id_eqToHom Zo r)) _
    · exact IsCast.whiskerLeft _ (by rw [hr]; exact IsCast.map₂ (tensorFun B) (CastConj.isCast_prod_id_eqToHom Zo' r))
  have h3 : CastConj (blockInterchange e₁ (braid Wo To ≫ (g ⊗ₘ 𝟙 Wo))).hom
      ((𝟙 Zo ⊗ₘ braid Wo To) ◁ (blockInterchange e₁ (g ⊗ₘ 𝟙 Wo)).hom) := by
    refine CastConj.of_comp_cast rfl ?_ (CastConj.blockInterchange_comp_right_castConj e₁ (braid Wo To) (g ⊗ₘ 𝟙 Wo)).symm
    exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight (isCast_blockInterchange_braid_snd _) _)
  exact (h3.trans h2).trans h1.symm

end Quasistrict

end BraidedMonoidalBicategory

end Cattrace
