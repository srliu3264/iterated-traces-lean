import Cattrace.Paper.CompareThreeShadowsRearrangementCompat.OpenStart

/-! # `CompareThreeShadowsRearrangementCompat.FrameOpen`: the left `B`-frame's start word opened, against `pentLFComp`

STATEMENT MODULE (G3, RESIDUES worker, 2026-10-30; one `sorry`, `rcL_FComp_opened`; the mirror of `…CompatRight.FrameOpen`'s first half —
the second half, `pre` against `pentLFrameAOpen`, is `rcL_pairCancel` in `PairCancel`). `sideB` passes through `pentLNormB = pentLFrameBOpen
≪≫ pentLnB` at `Z₀ = C*_2 ⊙ C_5`; the start word `pentLnBWord0 Z₀` with its F-form slot (depth 0, position 13) opened by `slotSinkSrc`
is `rcLW0BpentText` (`OpenStart`), which is `pentLB3` (`B3_left ⊙ sink C*_2 ⊙ src C_5 ⊙ B3_right`) up to the association of `⊙`
(`rcL_B3open`). `F-comp` is the frame opening followed by the slot opening: the same cells `tensorRightComp⁻¹` and the unit of `L`
(`lunitUnitIso`/`lunitUnitIso'`) in the same place.

## Proof of `rcL_FComp_opened` (natural language)
`pentLFComp = B3_left ◁ (a• ◁ (tensorRightComp⁻¹ ▷ a) ▷ B3_right)` by definition (`pentLFComp`: `tensorRightComp⁻¹` and `lunitUnitIso`, the first
two components of `pairCancel`, whiskered); `pentLFrameBOpen Z₀ = eqToIso rfl ≪⊗≫ refl` (associators of `⊙` only); `rcL_open0BPent` is
`slotSinkSrc d.coevDual d.coev R` whiskered at the slot then `α_`, and `slotSinkSrc = a• ◁ (tensorRightComp⁻¹ ▷ a) ≪⊗≫ (lunitUnitIso' R
inserted between `C*_2 ⊗ U` and `C_5 ⊗ U`)`. Both sides are the same two structural cells whiskered into the same word, between
re-associations of `⊙` (`rcL_B3open`): `ext`, unfold `≪⊗≫` (`bicategoricalIsoComp`, `BicategoricalCoherence`), `whisker_exchange` once if the
two cells are composed in the other order, then `bicategory`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The opened start word of `pentLnB` is `pentLB3` up to the association of `⊙` (`B3_left`, `B3_right` are composites). -/
def rcL_B3open (d : TwoDualizableData A) (M N P : A ⟶ A) : rcLW0BpentText d M N P ≅ pentLB3 d M N P :=
  Iso.refl _ ≪⊗≫ Iso.refl _

/-- `openF` at the start word of `pentLnB`, landing on `pentLB3`. -/
def rcL_open0BPentB3 (d : TwoDualizableData A) (M N P : A ⟶ A) : pentLnBWord0 d M N P (d.coevDual ≫ d.coev) ≅ pentLB3 d M N P :=
  rcL_open0BPent d M N P ≪≫ rcL_B3open d M N P

/-- **`F-comp` is the frame opening followed by the slot opening**: `pentLFComp : 𝔚_B(Z₀) ≅ B3` equals `pentLFrameBOpen Z₀` (the frame as the
start word of `pentLnB`) followed by `rcL_open0BPentB3` (its slot opened into `C*_2`, `C_5`) — the same cells `tensorRightComp⁻¹`,
`lunitUnitIso` in the same place (the module docstring). -/
theorem rcL_FComp_opened (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (pentLFComp d M N P).hom =
      (pentLFrameBOpen d M N P (d.coevDual ≫ d.coev)).hom ≫ (rcL_open0BPentB3 d M N P).hom := by
  -- the frame opening is the re-association of `⊙` alone (`pentLFrameB_obj` is `rfl`, so its `eqToIso` is the identity)
  have hB : (pentLFrameBOpen d M N P (d.coevDual ≫ d.coev)).hom =
      (⊗𝟙 : pentLB3left d M N P ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        assoc A d.dual (A ⊗ d.dual)) ≫ pentLB3right d M N P ≅ pentLnBWord0 d M N P (d.coevDual ≫ d.coev)).hom := by
    show 𝟙 _ ≫ ((⊗𝟙 : pentLB3left d M N P ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        assoc A d.dual (A ⊗ d.dual)) ≫ pentLB3right d M N P ≅ pentLnBWord0 d M N P (d.coevDual ≫ d.coev)).hom ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  -- `pentLFComp`'s two components are `slotSinkSrc`'s (`lunitUnitIso` is `lunitUnitIso'` by definition), whiskered into the same word
  -- between re-associations: coherence
  have key : (whiskerLeftIso (pentLB3left d M N P) (whiskerRightIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
          (whiskerRightIso (tensorRightComp d.coevDual d.coev (A ⊗ d.dual)).symm (assoc A d.dual (A ⊗ d.dual))))
        (pentLB3right d M N P)) ≪⊗≫
      whiskerLeftIso (pentLB3left d M N P) (whiskerRightIso (whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
          (whiskerLeftIso (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))
            (whiskerRightIso (lunitUnitIso (A ⊗ d.dual)) ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))))
        (pentLB3right d M N P)) ≪⊗≫
      Iso.refl (pentLB3 d M N P)).hom =
      (⊗𝟙 : pentLB3left d M N P ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫
        assoc A d.dual (A ⊗ d.dual)) ≫ pentLB3right d M N P ≅ pentLnBWord0 d M N P (d.coevDual ≫ d.coev)).hom ≫
        (rcL_open0BPentB3 d M N P).hom := by
    have hl : lunitUnitIso' (A ⊗ d.dual) = lunitUnitIso (A ⊗ d.dual) := rfl
    simp only [rcL_open0BPentB3, rcL_open0BPent, rcL_B3open, slotSinkSrc, hl, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
    bicategory
  rw [hB]
  exact key

end

end TwoDualizableData

end Cattrace
