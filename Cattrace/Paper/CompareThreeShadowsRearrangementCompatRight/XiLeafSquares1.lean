import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafSquaresA
import Cattrace.Paper.CompareThreeShadowsRearrangementCompatRight.XiLeafRungCerts2a
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.OpenBlock

/-! # The right xi leaf: the squares of the slot stage (1–7)

`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7.3; G3 worker K5B_T35, 2026-10-31. Squares 1, 5, 6, 7 (whisker exchange) are
`XiLeafSquaresA`, imported; this module adds the three jump squares 2, 3, 4 (`P/Ey`, `N/Ey`, `M/Ey`): on the A side the source `E*_y`
is emitted one strand above `ccA*` and the box passes it there; on the B side it is emitted below, and the rung casts carry the jump
`jumpUnderStrand` of the source under the strand and the box past the jump's braid. Each square is one hexagon, read in the chain:

* the hexagon as a modification axiom (`IsModif n (compNat n₁' n₂') θ.hom θ'.hom`): for the boxes `M`, `P` on a strand above the
  source, `xlc_bi_swap₁₂_isModif` (the interchanger `blockInterchange` is natural in the event, `blockInterchange_natural_right`,
  `blockInterchange_comp_right_hom`); for the box `N` on the stack below the source, the library's `jumpUnderStrand_isModif`
  (the jump is natural in the stacked strand; its transport cell `crossUnder_natural` is RESIDUE_R's `Word.transport` cell
  `rcRxl_s8Aux1` by `IsCastIso.ext`);
* lifted through the strands between the box and the top by `IsModif.tlComp₁₂` (none for `M`, four for `P`, five for `N`);
* `xlc_yb12_chain`: the modification read on the rest of the word: pass, jump, box past the braid = jump under the box, pass of the
  jumped event; then the remaining steps of the rung cast exchange with that pass (`xlc_passBefore`).

For squares 3 and 4 the before-cast is literally the jump-shifted after-cast; for square 2 the before-cast so obtained (the jump
under `P`, g4, Π₂ on `rcRbrAslotWord6`) is a cast between the same words as `rcRxl_s6`, hence equal to it (`IsCastIso.ext`). -/


universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

section Generic
variable {C : Type u} [Bicategory.{w, v} C]
open MonoidalBicategory

/-- A three-cell square under a left whisker. -/
theorem xlc_wl_sq3 {a b c : C} (u : a ⟶ b) {f g g₁ g₂ f' : b ⟶ c} {X : f ≅ g} {Y : g ≅ g₁} {Z : g₁ ≅ g₂} {FA : f ≅ f'}
    {X' : f' ≅ g₂} (h : X ≪≫ (Y ≪≫ Z) = FA ≪≫ X') :
    whiskerLeftIso u X ≪≫ (whiskerLeftIso u Y ≪≫ whiskerLeftIso u Z) = whiskerLeftIso u FA ≪≫ whiskerLeftIso u X' := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, ← Bicategory.whiskerLeft_comp]
  rw [← Iso.trans_hom, ← Iso.trans_hom, h, Iso.trans_hom]

/-- **The jump hexagon read in the chain.** A modification `h` between the pass `n` of a box `x` past an event `s` and the
pasting of the passes `n₁'`, `n₂'` of the box past the two letters of the jumped event (`θ : s ≅ s₁' ≫ s₂'` after the box,
`θ' : t ≅ t₁' ≫ t₂'` before it) says: the pass, the jump, the box past the braid `t₂'` (as `τ = n₂'.symm`) equal the
jump under the box and the pass of the box past the jumped event, all on the rest `Rr`. -/
theorem xlc_yb12_chain {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : C} {x : o₀ ⟶ o₁} {s : o₁ ⟶ o₂} {s₁' : o₁ ⟶ o₄} {s₂' : o₄ ⟶ o₂} {t : o₀ ⟶ o₃}
    {y : o₃ ⟶ o₂} {t₁' : o₀ ⟶ o₅} {x₁' : o₅ ⟶ o₄} {t₂' : o₅ ⟶ o₃} {n : x ≫ s ≅ t ≫ y} {n₁' : x ≫ s₁' ≅ t₁' ≫ x₁'}
    {n₂' : x₁' ≫ s₂' ≅ t₂' ≫ y} {θ : s ≅ s₁' ≫ s₂'} {θ' : t ≅ t₁' ≫ t₂'}
    (h : IsModif n (compNat n₁' n₂') θ.hom θ'.hom) {τ : t₂' ≫ y ≅ x₁' ≫ s₂'} (hτ : τ = n₂'.symm) (Rr : o₂ ⟶ o₆) :
    xlc_pass n Rr ≪≫ ((whiskerRightIso θ' (y ≫ Rr) ≪≫ α_ t₁' t₂' (y ≫ Rr)) ≪≫ whiskerLeftIso t₁' (xlc_pass τ Rr)) =
      whiskerLeftIso x (whiskerRightIso θ Rr ≪≫ α_ s₁' s₂' Rr) ≪≫ xlc_pass n₁' (s₂' ≫ Rr) := by
  subst hτ
  have key : n.hom ≫ θ'.hom ▷ y ≫ (α_ t₁' t₂' y).hom ≫ t₁' ◁ n₂'.inv ≫ (α_ t₁' x₁' s₂').inv =
      x ◁ θ.hom ≫ (α_ x s₁' s₂').inv ≫ n₁'.hom ▷ s₂' := by
    have e := h
    unfold IsModif at e
    simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at e
    rw [← reassoc_of% e]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id]
  ext
  have e₁ : (xlc_pass n Rr ≪≫ ((whiskerRightIso θ' (y ≫ Rr) ≪≫ α_ t₁' t₂' (y ≫ Rr)) ≪≫
      whiskerLeftIso t₁' (xlc_pass n₂'.symm Rr))).hom =
      (α_ x s Rr).inv ≫ (n.hom ≫ θ'.hom ▷ y ≫ (α_ t₁' t₂' y).hom ≫ t₁' ◁ n₂'.inv ≫ (α_ t₁' x₁' s₂').inv) ▷ Rr ≫
        (α_ (t₁' ≫ x₁') s₂' Rr).hom ≫ (α_ t₁' x₁' (s₂' ≫ Rr)).hom := by
    simp only [xlc_pass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have e₂ : (whiskerLeftIso x (whiskerRightIso θ Rr ≪≫ α_ s₁' s₂' Rr) ≪≫ xlc_pass n₁' (s₂' ≫ Rr)).hom =
      (α_ x s Rr).inv ≫ (x ◁ θ.hom ≫ (α_ x s₁' s₂').inv ≫ n₁'.hom ▷ s₂') ▷ Rr ≫
        (α_ (t₁' ≫ x₁') s₂' Rr).hom ≫ (α_ t₁' x₁' (s₂' ≫ Rr)).hom := by
    simp only [xlc_pass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  rw [e₁, e₂, key]

end Generic

section Monoidal
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
open MonoidalBicategory

/-- The hexagon of a block `f ⊗ₘ 𝟙` crossing a one-to-two rewriting `j : e ≅ u ≫ v` of the other block (the jump of a strand's event):
the interchanger with `e`, then `j` on the far side, equals `j` first and the interchangers with `u`, `v` pasted
(`blockInterchange_comp_right_hom` and `blockInterchange_natural_right`; the `1 → 2` form of SEG-B's `xlc_bi_swap`). -/
theorem xlc_bi_swap₁₂ {X X' Y Y₁ Y₂ : B} (f : X ⟶ X') {e : Y ⟶ Y₂} {u : Y ⟶ Y₁} {v : Y₁ ⟶ Y₂} (j : e ≅ u ≫ v) :
    (tlComp₁₂ X j).hom ▷ (f ⊗ₘ 𝟙 Y₂) ≫ (squarePaste (blockInterchange f u) (blockInterchange f v)).hom =
      (blockInterchange f e).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₁₂ X' j).hom := by
  have sp : (squarePaste (blockInterchange f u) (blockInterchange f v)).hom =
      (tensorLeftComp X u v).hom ▷ (f ⊗ₘ 𝟙 Y₂) ≫ (blockInterchange f (u ≫ v)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' u v).inv := by
    rw [blockInterchange_comp_right_hom, squarePaste_hom]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [sp]
  have n := blockInterchange_natural_right f j.hom
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% n]


/-- `xlc_bi_swap₁₂` as a modification axiom: the pass `(blockInterchange f e).symm` of the block `f ⊗ₘ 𝟙` past `𝟙 X ⊗ e`
and the pasting of its passes past `𝟙 X ⊗ u`, `𝟙 X ⊗ v`, along the jump `tlComp₁₂ X j` (`j : e ≅ u ≫ v`). -/
theorem xlc_bi_swap₁₂_isModif {X X' Y Y₁ Y₂ : B} (f : X ⟶ X') {e : Y ⟶ Y₂} {u : Y ⟶ Y₁} {v : Y₁ ⟶ Y₂} (j : e ≅ u ≫ v) :
    IsModif (blockInterchange f e).symm (compNat (blockInterchange f u).symm (blockInterchange f v).symm)
      (tlComp₁₂ X' j).hom (tlComp₁₂ X j).hom := by
  unfold IsModif
  have hb := xlc_bi_swap₁₂ f j
  simp only [squarePaste_hom] at hb
  rw [← Iso.inv_comp_eq] at hb
  simp only [compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, ← hb,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id,
    Category.comp_id]

end Monoidal


section Squares
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
set_option linter.unusedVariables false

/-- Square 2 (`P/Ey`, the box `P` on the fifth strand past the source `E*_y` emitted one strand above it): the jump hexagon
`xlc_bi_swap₁₂` as a modification, lifted through the four strands `d.dual, A, d.dual, A` by `IsModif.tlComp₁₂` and read in the
chain by `xlc_yb12_chain` (the pass, the jump `rcRxl_s7Step1`, `P` past the jump's braid `rcRxl_s7Step2`), then g4 and Π₂
exchanged with the pass of the jumped event. The before-cast so obtained (the jump under `P`, g4, Π₂ on `rcRbrAslotWord6`) is
a cast between the same words as `rcRxl_s6`, hence equal to it (`IsCastIso.ext`, `kit_closure`, `isCast_rcRxl_s6`). -/
theorem rcRxl_sq2_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep7 d M N P ≪≫ rcRxl_s7 d M N P = rcRxl_s6 d M N P ≪≫ rcRbrBslotStep6 d M N P := by
  have hlift := IsModif.tlComp₁₂ A (IsModif.tlComp₁₂ d.dual (IsModif.tlComp₁₂ A (IsModif.tlComp₁₂ d.dual
    (xlc_bi_swap₁₂_isModif P (jumpUnderStrand d.dual (d.dual ⊗ A) d.evDual)))))
  unfold rcRxl_s7 rcRbrAslotStep7 rcRbrBslotStep6 rcRxl_s7Step1 rcRxl_s7Step2 rcRxl_s7Step3 rcRxl_s7Step4
  refine (xlc_sq_comp3
    (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_yb12_chain hlift (by simp only [tlComp₂₂_symm, Iso.symm_symm_eq]) _)))))))
    (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))) (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))))).trans ?_
  congr 1
  exact IsCastIso.ext (by kit_closure) (isCast_rcRxl_s6 d M N P)

/-- **Square 2** of §7.3. -/
theorem rcRxl_sq2 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep7 d M N P).hom ≫ (rcRxl_s7 d M N P).hom = (rcRxl_s6 d M N P).hom ≫ (rcRbrBslotStep6 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq2_iso d M N P)

/-- Square 3 (`N/Ey`, the box `N` on the eighth strand past the source `E*_y` emitted one strand above it): the library's
modification `jumpUnderStrand_isModif` (the jump under `d.dual` is natural in the stacked strand: `srcBottomPast` under the strand
against the jump, `srcBottomPast` at the bottom and the transport `crossUnder_natural`), lifted through the five strands
`A, d.dual, A, d.dual, A` by `IsModif.tlComp₁₂` and read in the chain by `xlc_yb12_chain`; RESIDUE_R's transport cell
`rcRxl_s8Aux1` (a `Word.transport`) is the library's `crossUnder_natural` by `IsCastIso.ext`. The remaining three steps of
`rcRxl_s8` exchange with the pass of the jumped event; the before-cast `rcRxl_s7` is literally the jump-shifted after-cast. -/
theorem rcRxl_sq3_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep8 d M N P ≪≫ rcRxl_s8 d M N P = rcRxl_s7 d M N P ≪≫ rcRbrBslotStep7 d M N P := by
  have hAux : rcRxl_s8Aux1 d M N P = crossUnder_natural (z₁ := d.dual) (z₂ := A) d.dual (𝟙 d.dual ⊗ₘ N) :=
    IsCastIso.ext (by unfold rcRxl_s8Aux1; kit_closure) (by unfold crossUnder_natural; kit_closure)
  have hmod : IsModif (tlComp₂₂ d.dual (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ N)))
      (compNat (srcBottomPast d.evDual (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))) (crossUnder_natural d.dual (𝟙 d.dual ⊗ₘ N)))
      (jumpUnderStrand d.dual (d.dual ⊗ A) d.evDual).hom (jumpUnderStrand d.dual (d.dual ⊗ A) d.evDual).hom :=
    jumpUnderStrand_isModif (S := d.evDual) d.dual (𝟙 d.dual ⊗ₘ N)
  have hlift := IsModif.tlComp₁₂ A (IsModif.tlComp₁₂ d.dual (IsModif.tlComp₁₂ A (IsModif.tlComp₁₂ d.dual
    (IsModif.tlComp₁₂ A hmod))))
  unfold rcRxl_s8 rcRxl_s7 rcRbrAslotStep8 rcRbrBslotStep7
    rcRxl_s8Step1 rcRxl_s8Step2 rcRxl_s8Step3 rcRxl_s8Step4 rcRxl_s8Step5
    rcRxl_s7Step1 rcRxl_s7Step2 rcRxl_s7Step3 rcRxl_s7Step4
  exact xlc_sq_comp3
    (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_yb12_chain hlift (by rw [hAux]; simp only [tlComp₂₂_symm]) _))))))
    (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _)))))) (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))))

/-- **Square 3** of §7.3. -/
theorem rcRxl_sq3 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep8 d M N P).hom ≫ (rcRxl_s8 d M N P).hom = (rcRxl_s7 d M N P).hom ≫ (rcRbrBslotStep7 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq3_iso d M N P)

/-- Square 4 (`M/Ey`, the box `M` on the first strand past the source `E*_y`): the jump hexagon `xlc_bi_swap₁₂` read in the
chain (the pass, the jump `rcRbrAslotStep10`, `M` past the jump's braid), then the four remaining steps of `rcRxl_s10`
exchanged with the pass of the jumped event; the before-cast `rcRxl_s8` is literally the jump-shifted after-cast. -/
theorem rcRxl_sq4_iso (d : TwoDualizableData A) (M N P : A ⟶ A) :
    rcRbrAslotStep9 d M N P ≪≫ rcRxl_s9 d M N P = rcRxl_s8 d M N P ≪≫ rcRbrBslotStep8 d M N P := by
  unfold rcRxl_s9 rcRxl_s10 rcRxl_s8 rcRbrAslotStep9 rcRbrAslotStep10 rcRbrBslotStep8
    rcRxl_s10Step1 rcRxl_s10Step2 rcRxl_s10Step3 rcRxl_s10Step4 rcRxl_s10Step5
    rcRxl_s8Step1 rcRxl_s8Step2 rcRxl_s8Step3 rcRxl_s8Step4 rcRxl_s8Step5
  exact xlc_sq_comp3
    (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_wl_sq3 _ (xlc_yb12_chain (xlc_bi_swap₁₂_isModif M (tlComp₁₂ d.dual (tlComp₁₂ A (tlComp₁₂ d.dual (tlComp₁₂ A (jumpUnderStrand d.dual (d.dual ⊗ A) d.evDual)))))) rfl _)))))
    (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))) (xlc_sq_comp (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))) (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_wl_sq _ (xlc_passBefore _ _))))))))

/-- **Square 4** of §7.3. -/
theorem rcRxl_sq4 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (rcRbrAslotStep9 d M N P).hom ≫ (rcRxl_s9 d M N P).hom = (rcRxl_s8 d M N P).hom ≫ (rcRbrBslotStep8 d M N P).hom :=
  xlc_sq_hom (rcRxl_sq4_iso d M N P)

end Squares

end TwoDualizableData
end Cattrace
