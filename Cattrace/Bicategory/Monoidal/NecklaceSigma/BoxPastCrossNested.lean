import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCrossBelow
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop

/-!
# A box past a crossing letter under the depth wrapper (hand CL for the rcL_sideB leaf's DEPTH head `RcLg1sBOpStep50`, 2026-10-31)

In the κ-words a box `f` on a strand `Zo` passes an event `g` on the strands `To` below it as the interchanger `blockInterchange f g`,
wrapped by `tlComp₂₂ Wo` for every inert strand `Wo` above the box; when the box then crosses `Wo` (the letter `(a• ⊙ (b_{Wo,Zo} ⊗ U)) ⊙ a`),
the same pass is spelled after the crossing with `Wo` inside the partner, `blockInterchange f (𝟙 Wo ⊗ₘ g)`, one wrapper fewer. The two
spellings are cast-conjugate: `sigma_past_cross_above'` (the flat `Σ` of `𝟙 Wo ⊗ₘ f` past `b_{Wo,Zo} ⊗ₘ U`) with its two cells and four
1-cells carried across the associators heterogeneously (`heq_of_castConj`, `heq_tlComp₂₂_tlWhisk`, `sigma_layer_inv_heq`,
`heq_interchanger_inv_tensorHom_id_id_tensorHom`, `heq_src/tgt_tensorHom_id_interchanger`, `CastConj.of_heq_same`). The outer wrappers
of a word are then passed by `CastConj.tlComp₂₂_whisker` (SinkSlideTop).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **A box past a crossing letter under the depth wrapper**: the `tlComp₂₂ Wo`-wrapped `Σ` of the box `f` with `g`, followed by the crossing
letter of the inert bundle `Wo` over the box, is cast-conjugate to the crossing letter followed by the `Σ` of `f` with `𝟙 Wo ⊗ₘ g`; it is
`sigma_past_cross_above'` read in the κ-words' nested spelling: `sigma_past_cross_above'` with the two cells and the four 1-cells carried across the associators heterogeneously
(`heq_of_castConj`, `heq_tlComp₂₂_tlWhisk`, `sigma_layer_inv_heq`, `heq_interchanger_inv_tensorHom_id_id_tensorHom`,
`heq_src/tgt_tensorHom_id_interchanger`, `CastConj.of_heq_same`). -/
theorem castConj_boxPastCrossLetter_nested {Zo Zo' Wo To To' : B} (f : Zo ⟶ Zo') (g : To ⟶ To') :
    CastConj (((assocInv Wo Zo To ≫ (braid Wo Zo ⊗ₘ 𝟙 To)) ≫ assoc Zo Wo To) ◁ (blockInterchange f (𝟙 Wo ⊗ₘ g)).hom)
      ((tlComp₂₂ Wo (blockInterchange f g)).hom ▷ ((assocInv Wo Zo' To' ≫ (braid Wo Zo' ⊗ₘ 𝟙 To')) ≫ assoc Zo' Wo To')) := by
  obtain ⟨p, q, -⟩ := CastConj.sigma_past_cross_above' (Wo := Wo) f g
  have H : HEq ((braid Wo Zo ⊗ₘ 𝟙 To) ◁ (blockInterchange (f ⊗ₘ 𝟙 Wo) g).hom)
      ((blockInterchange (𝟙 Wo ⊗ₘ f) g).hom ▷ (braid Wo Zo' ⊗ₘ 𝟙 To')) :=
    heq_of_castConj (CastConj.sigma_past_cross_above' (Wo := Wo) f g)
  have eL : Wo ⊗ (Zo ⊗ To) = (Wo ⊗ Zo) ⊗ To := (tensorObj_assoc Wo Zo To).symm
  have eL' : Wo ⊗ (Zo' ⊗ To') = (Wo ⊗ Zo') ⊗ To' := (tensorObj_assoc Wo Zo' To').symm
  have eR : Zo ⊗ (Wo ⊗ To) = (Zo ⊗ Wo) ⊗ To := (tensorObj_assoc Zo Wo To).symm
  have eR' : Zo' ⊗ (Wo ⊗ To') = (Zo' ⊗ Wo) ⊗ To' := (tensorObj_assoc Zo' Wo To').symm
  obtain ⟨H₁, Hs₁, Ht₁⟩ := sigma_layer_inv_heq Wo f g rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (blockInterchange_hom_eq_interchanger_inv f g))
  have hθL : HEq (tlComp₂₂ Wo (blockInterchange f g)).hom (blockInterchange (𝟙 Wo ⊗ₘ f) g).hom :=
    (heq_tlComp₂₂_tlWhisk Wo (blockInterchange f g)).trans
      (H₁.trans (heq_of_eq (blockInterchange_hom_eq_interchanger_inv (𝟙 Wo ⊗ₘ f) g).symm))
  have hsL : HEq ((𝟙 Wo ⊗ₘ (𝟙 Zo ⊗ₘ g)) ≫ (𝟙 Wo ⊗ₘ (f ⊗ₘ 𝟙 To'))) ((𝟙 (Wo ⊗ Zo) ⊗ₘ g) ≫ ((𝟙 Wo ⊗ₘ f) ⊗ₘ 𝟙 To')) :=
    (heq_of_eq (id_tensorHom_comp Wo _ _).symm).trans Hs₁
  have htL : HEq ((𝟙 Wo ⊗ₘ (f ⊗ₘ 𝟙 To)) ≫ (𝟙 Wo ⊗ₘ (𝟙 Zo' ⊗ₘ g))) (((𝟙 Wo ⊗ₘ f) ⊗ₘ 𝟙 To) ≫ (𝟙 (Wo ⊗ Zo') ⊗ₘ g)) :=
    (heq_of_eq (id_tensorHom_comp Wo _ _).symm).trans Ht₁
  have hc' : HEq ((assocInv Wo Zo' To' ≫ (braid Wo Zo' ⊗ₘ 𝟙 To')) ≫ assoc Zo' Wo To') (braid Wo Zo' ⊗ₘ 𝟙 To') := by
    rw [assocInv_eqToHom, assoc_eqToHom]; exact (comp_eqToHom_heq _ _).trans (eqToHom_comp_heq _ _)
  have hc : HEq ((assocInv Wo Zo To ≫ (braid Wo Zo ⊗ₘ 𝟙 To)) ≫ assoc Zo Wo To) (braid Wo Zo ⊗ₘ 𝟙 To) := by
    rw [assocInv_eqToHom, assoc_eqToHom]; exact (comp_eqToHom_heq _ _).trans (eqToHom_comp_heq _ _)
  have hL := heq_whiskerRight_congr eL eL' eR' hsL htL hθL hc'
  have hθR : HEq (blockInterchange (f ⊗ₘ 𝟙 Wo) g).hom (blockInterchange f (𝟙 Wo ⊗ₘ g)).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
    exact heq_interchanger_inv_tensorHom_id_id_tensorHom f Wo g
  have hsR : HEq ((𝟙 (Zo ⊗ Wo) ⊗ₘ g) ≫ ((f ⊗ₘ 𝟙 Wo) ⊗ₘ 𝟙 To')) ((𝟙 Zo ⊗ₘ (𝟙 Wo ⊗ₘ g)) ≫ (f ⊗ₘ 𝟙 (Wo ⊗ To'))) :=
    (heq_tgt_tensorHom_id_interchanger f Wo g).symm
  have htR : HEq (((f ⊗ₘ 𝟙 Wo) ⊗ₘ 𝟙 To) ≫ (𝟙 (Zo' ⊗ Wo) ⊗ₘ g)) ((f ⊗ₘ 𝟙 (Wo ⊗ To)) ≫ (𝟙 Zo' ⊗ₘ (𝟙 Wo ⊗ₘ g))) :=
    (heq_src_tensorHom_id_interchanger f Wo g).symm
  have hR := heq_whiskerLeft_congr eL.symm eR.symm eR'.symm hc.symm hsR htR hθR
  refine CastConj.of_heq_same ?_ ?_ (hL.trans (H.symm.trans hR))
  · exact eq_of_heq ((heq_comp_congr eL eL' eR' hsL hc').trans
      ((heq_of_eq p.symm).trans (heq_comp_congr eL.symm eR.symm eR'.symm hc.symm hsR)))
  · exact eq_of_heq (((heq_comp_congr eL.symm eR.symm eR'.symm hc.symm htR).symm.trans (heq_of_eq q.symm)).trans
      (heq_comp_congr eL eL' eR' htL hc').symm)

end Cattrace.MonoidalBicategory
