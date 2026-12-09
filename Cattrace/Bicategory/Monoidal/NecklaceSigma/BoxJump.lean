import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.DepthCores

/-!
# The Σ-commutation library, part 11: the box on the jumped strand (`NecklaceSigma.BoxJump`)

(G1 hand E, 2026-10-31, for S1's braid-separated box heads: Lcw0Step22 h5/h10, Lcw0Step26 h3/h8 (one pair), Lcw0Step13 h9/h14 and
Lcw0Step16 h7/h12 (two pairs).) The engine's crossing letter is the jump of the pair `(z₁, z₂)` over the strand `w` with the rest `R`,
right-nested as in `star_top_src`:
`Jc z₁ z₂ w R := assocInv z₁ z₂ (w ⊗ R) ≫ assocInv (z₁ ⊗ z₂) w R ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 R) ≫ assoc w (z₁ ⊗ z₂) R ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ R)`,
written out in every statement so that `exact` sees the letters. The library's stars put the moved event on the pair's strands
(`star_top_box`, `star_top_box_two`) or a source at the bottom (`star_top_src`); here it is a box `N : w ⟶ w` on the jumped strand `w` itself,
with its partner `E` on the rest `T` beyond the pair: the dual of `star_top_box`.

* §1 `box_slide_pairJump`, `heq_pairJump_restless`: the box slides along the restless crossing `a• ⊙ b_{(z₁ z₂), w}` (QS.2
  `braid_natural_id_fst`), and the jump letter is that crossing tensored with the rest up to the associator casts.
* §2 `box_jumped_core`: κ(w) = the jump, then the swap `Σ(N, 𝟙 z₁ ⊗ (𝟙 z₂ ⊗ E))` with `w` at the top and the pair's strands absorbed into the
  partner; κ(w′) = the swap `Σ(N, E)` under `z₁, z₂`, then the jump. `star_core_g` with `g₁ = N` under `[z₁, z₂]`, `g₂ = N ⊗ 𝟙 (z₁ ⊗ z₂)`
  at depth 0, the restless crossing on both sides, the rows of `braidSlide_rows_of_partner` for the absorbed side.
* §3 `box_jumped_two`: two pairs jump `w` (`(𝟙 z₁ ⊗ (𝟙 z₂ ⊗ Jc z₃ z₄ w T)) ≫ Jc z₁ z₂ w (z₃ ⊗ (z₄ ⊗ T))`): the core twice, the inner
  slide lifted under `z₁ z₂` by `tlComp₂₂_whisker`, as `star_top_box_two` from `star_top_box`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-! ## §1 The restless crossing -/

/-- The jumped strand's box slides along the restless crossing `a• ⊙ b_{(z₁ z₂), w}` (QS.2 `braid_natural_id_fst`; the associator a cast,
`id_tensorObj_tensorHom_eq`). -/
theorem box_slide_pairJump (z₁ z₂ w : B) (N : w ⟶ w) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ N)) ≫ (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) =
      (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ≫ (N ⊗ₘ 𝟙 (z₁ ⊗ z₂)) := by
  have h : (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ N)) =
      eqToHom (tensorObj_assoc z₁ z₂ w).symm ≫ (𝟙 (z₁ ⊗ z₂) ⊗ₘ N) ≫ eqToHom (tensorObj_assoc z₁ z₂ w) := by
    rw [id_tensorObj_tensorHom_eq z₁ z₂ N]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [h, assocInv_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [braid_natural_id_fst]

/-- The engine's jump letter `Jc z₁ z₂ w T` is the restless crossing `a• ⊙ b_{(z₁ z₂), w}` tensored with the rest `T`, up to the associator
casts. -/
theorem heq_pairJump_restless (z₁ z₂ w T : B) :
    HEq (assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
        (𝟙 w ⊗ₘ assoc z₁ z₂ T))
      ((assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) ⊗ₘ 𝟙 T) := by
  refine heq_of_eq_conj (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) ?_
  simp only [comp_tensorHom_id, assocInv_eqToHom, assoc_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-! ## §2 One pair jumps the box's strand -/

/-- **The box on the jumped strand, one pair** (the dual of `star_top_box`): κ(w) is the jump `Jc z₁ z₂ w T` followed by the swap of the box
`N` (on `w`, now at the top) with the partner `E` on the rest beyond the pair, the pair's strands absorbed into the partner
(`Σ(N, 𝟙 z₁ ⊗ (𝟙 z₂ ⊗ E))`); κ(w′) is the swap `Σ(N, E)` with `w` under the pair (`tlComp₂₂ z₁ (tlComp₂₂ z₂ _)`) followed by the jump
`Jc z₁ z₂ w T'`; both swaps in the engine's `.symm` orientation. `star_core_g` with `g₁ = N` under `[z₁, z₂]`, `g₂ = N ⊗ 𝟙 (z₁ ⊗ z₂)` at depth
0, the restless crossing `a• ⊙ b_{(z₁ z₂), w}` on both sides (`box_slide_pairJump`, the jump letters by `heq_pairJump_restless`), the plain
interchanger rows for `Σ(N, E)` and `braidSlide_rows_of_partner` for the absorbed side. At `T = T' = 𝟙_B`, `E = 𝟙` it is the slide itself. -/
theorem box_jumped_core (z₁ z₂ w : B) (N : w ⟶ w) {T T' : B} (E : T ⟶ T') :
    CastConj ((assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ T)) ◁ (blockInterchange N (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).symm.hom)
      ((tlComp₂₂ z₁ (tlComp₂₂ z₂ (blockInterchange N E).symm)).hom ▷
        (assocInv z₁ z₂ (w ⊗ T') ≫ assocInv (z₁ ⊗ z₂) w T' ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T') ≫ assoc w (z₁ ⊗ z₂) T' ≫
          (𝟙 w ⊗ₘ assoc z₁ z₂ T'))) := by
  have rows := braidSlide_rows_of_partner N E (M := z₁ ⊗ z₂) (R := z₁ ⊗ (z₂ ⊗ T)) (R' := z₁ ⊗ (z₂ ⊗ T'))
    (tensorObj_assoc z₁ z₂ T).symm (tensorObj_assoc z₁ z₂ T').symm (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E)) (heq_id_id_tensorHom z₁ z₂ E).symm
  have hc : IsCastIso (blockInterchange (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) E) := by
    kit_closure
  have star := star_core_g [] [z₁, z₂] [] N (N ⊗ₘ 𝟙 (z₁ ⊗ z₂)) E (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w)
    (assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w) (by simp only [nestHom]; exact box_slide_pairJump z₁ z₂ w N) hc hc
    (blockInterchange N E).symm rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (by simp only [Iso.symm_hom]; exact blockInterchange_inv_eq_interchanger_hom N E))
    (blockInterchange N (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ E))).symm (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
    rows.2.1 rows.2.2 rows.1
    _ (heq_pairJump_restless z₁ z₂ w T) _ (heq_pairJump_restless z₁ z₂ w T')
  simp only [nestComp₂₂, nestHom] at star
  exact star.symm

/-! ## §3 Two pairs jump the box's strand -/

/-- **The box on the jumped strand, two pairs** (`(z₁, z₂)` and `(z₃, z₄)`, the dual of `star_top_box_two`): κ(w) is the two jumps
`(𝟙 z₁ ⊗ (𝟙 z₂ ⊗ Jc z₃ z₄ w T)) ≫ Jc z₁ z₂ w (z₃ ⊗ (z₄ ⊗ T))` followed by the swap with all four strands absorbed into the partner; κ(w′) is
the swap `Σ(N, E)` four strands deep followed by the two jumps. `box_jumped_core` twice, the inner slide lifted under `z₁ z₂` by
`tlComp₂₂_whisker`, the whiskers rebracketed by `whiskerLeft_whiskerLeft`, `whiskerLeft_whiskerRight`, `whiskerRight_whiskerRight`. -/
theorem box_jumped_two (z₁ z₂ z₃ z₄ w : B) (N : w ⟶ w) {T T' : B} (E : T ⟶ T') :
    CastConj (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv z₃ z₄ (w ⊗ T) ≫ assocInv (z₃ ⊗ z₄) w T ≫ (braid (z₃ ⊗ z₄) w ⊗ₘ 𝟙 T) ≫
            assoc w (z₃ ⊗ z₄) T ≫ (𝟙 w ⊗ₘ assoc z₃ z₄ T)))) ≫
          (assocInv z₁ z₂ (w ⊗ (z₃ ⊗ (z₄ ⊗ T))) ≫ assocInv (z₁ ⊗ z₂) w (z₃ ⊗ (z₄ ⊗ T)) ≫
            (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 (z₃ ⊗ (z₄ ⊗ T))) ≫ assoc w (z₁ ⊗ z₂) (z₃ ⊗ (z₄ ⊗ T)) ≫
            (𝟙 w ⊗ₘ assoc z₁ z₂ (z₃ ⊗ (z₄ ⊗ T))))) ◁
        (blockInterchange N (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 z₃ ⊗ₘ (𝟙 z₄ ⊗ₘ E))))).symm.hom)
      ((tlComp₂₂ z₁ (tlComp₂₂ z₂ (tlComp₂₂ z₃ (tlComp₂₂ z₄ (blockInterchange N E).symm)))).hom ▷
        ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (assocInv z₃ z₄ (w ⊗ T') ≫ assocInv (z₃ ⊗ z₄) w T' ≫ (braid (z₃ ⊗ z₄) w ⊗ₘ 𝟙 T') ≫
            assoc w (z₃ ⊗ z₄) T' ≫ (𝟙 w ⊗ₘ assoc z₃ z₄ T')))) ≫
          (assocInv z₁ z₂ (w ⊗ (z₃ ⊗ (z₄ ⊗ T'))) ≫ assocInv (z₁ ⊗ z₂) w (z₃ ⊗ (z₄ ⊗ T')) ≫
            (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 (z₃ ⊗ (z₄ ⊗ T'))) ≫ assoc w (z₁ ⊗ z₂) (z₃ ⊗ (z₄ ⊗ T')) ≫
            (𝟙 w ⊗ₘ assoc z₁ z₂ (z₃ ⊗ (z₄ ⊗ T')))))) := by
  have inner := CastConj.tlComp₂₂_whisker z₁ (CastConj.tlComp₂₂_whisker z₂ (box_jumped_core z₃ z₄ w N E))
  have outer := box_jumped_core z₁ z₂ w N (𝟙 z₃ ⊗ₘ (𝟙 z₄ ⊗ₘ E))
  refine CastConj.trans ?_ (CastConj.whiskerLeft_whiskerLeft _ _ _)
  refine CastConj.trans ?_ (CastConj.whiskerLeft _ outer)
  refine CastConj.trans ?_ (CastConj.whiskerLeft_whiskerRight _ _ _)
  refine CastConj.trans ?_ (CastConj.whiskerRight inner _)
  exact CastConj.symm (CastConj.whiskerRight_whiskerRight _ _ _)

end

end Cattrace.MonoidalBicategory
