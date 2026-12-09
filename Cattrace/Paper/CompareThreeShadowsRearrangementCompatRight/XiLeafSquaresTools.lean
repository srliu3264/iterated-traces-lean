import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBShapes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegLTools
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBYB

/-! # `XiLeafSquaresTools`: the generic shapes of the twelve rung squares of `rcR_xi_leaf`

G3 worker K5B_T35, 2026-10-31 (`lean/.sandbox/G3/residues/R/SCOPE_XI_R_DIRECT.md` §7.3). Everything here is generic in a
category `D` (the gluing of squares) or a bicategory `C` (the whisker-exchange shapes) or a monoidal bicategory `B` (the jump
hexagon). The rung squares are `S ≪≫ c' = c ≪≫ T` for a Σ pass `S`/`T` and the rung casts `c`, `c'`:

* **gluing**: `xlc_sq_comp` (composite casts), `xlc_sq_comp3` (a three-cell square glued to a tail), `xlc_sq_inv`,
  `xlc_sq_flip'` (the square with the passes inverted: the pentagon stage is read backwards), `xlc_sq_hom`, `xlc_sq_inv_hom`;
* **a block before the pass**: a chain `Z : blk ≅ blk'` rewriting `n` consecutive letters into `m`, written as the generated
  words write it (the letters regrouped by nested inverse associators, `whiskerRightIso Z`, the output regrouped back),
  commutes with a cell `D` on the rest after the block: `xlc_blk2_3` (Π₁: 2 ↦ 3), `xlc_blk5_2` (Π₂: 5 ↦ 2),
  `xlc_blk5_4` (g4: 5 ↦ 4), `xlc_blk8_3` (Ξ_pent: 8 ↦ 3), all from SEG-B's `xlc_regStep`, `xlc_assocNat_wl`,
  `xlc_wl_wr_exchange`; the pass before a block is SEG-L's `xlc_passBefore`;
* **the jump hexagon**: `xlc_bi_swap₁₂` (a block `f ⊗ₘ 𝟙` crossing a one-to-two rewriting `j : e ≅ u ≫ v`), its lift
  `xlc_yb12_tl` through `U_W ⊗ −`, and `xlc_yb12_ctx`, which reads the hexagon in the chain: the pass of the box past the
  event, the jump, the box past the jump's braid, against the jump and the pass of the box past the jumped event. -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

section Gluing
variable {D : Type u} [Category.{v} D]

/-- A commutation square read from the other corner: `W ≪≫ ρ' = ρ ≪≫ V` gives `ρ.symm ≪≫ W = V ≪≫ ρ'.symm`. -/
theorem xlc_sq_flip {f g f' g' : D} {W : f ≅ g} {ρ' : g ≅ g'} {ρ : f ≅ f'} {V : f' ≅ g'} (h : W ≪≫ ρ' = ρ ≪≫ V) :
    ρ.symm ≪≫ W = V ≪≫ ρ'.symm := by
  have hh : W.hom ≫ ρ'.hom = ρ.hom ≫ V.hom := by simpa only [Iso.trans_hom] using congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_comp_inv, Category.assoc, hh, Iso.inv_hom_id_assoc]

/-- The square with both casts inverted: `W ≪≫ ρ' = ρ ≪≫ V` gives `V ≪≫ ρ'.symm = ρ.symm ≪≫ W`. -/
theorem xlc_sq_inv {f g f' g' : D} {W : f ≅ g} {ρ' : g ≅ g'} {ρ : f ≅ f'} {V : f' ≅ g'} (h : W ≪≫ ρ' = ρ ≪≫ V) :
    V ≪≫ ρ'.symm = ρ.symm ≪≫ W := (xlc_sq_flip h).symm

/-- The square with both passes inverted: `W ≪≫ ρ' = ρ ≪≫ V` gives `W.symm ≪≫ ρ = ρ' ≪≫ V.symm`. -/
theorem xlc_sq_flip' {f g f' g' : D} {W : f ≅ g} {ρ' : g ≅ g'} {ρ : f ≅ f'} {V : f' ≅ g'} (h : W ≪≫ ρ' = ρ ≪≫ V) :
    W.symm ≪≫ ρ = ρ' ≪≫ V.symm := by
  have hh : W.hom ≫ ρ'.hom = ρ.hom ≫ V.hom := by simpa only [Iso.trans_hom] using congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_comp_inv, Category.assoc, ← hh, Iso.inv_hom_id_assoc]

/-- A square whose two casts are composites: `W ≪≫ (ρ'₁ ≪≫ ρ'₂) = (ρ₁ ≪≫ ρ₂) ≪≫ V` from the two halves. -/
theorem xlc_sq_comp {f g f₁ g₁ f₂ g₂ : D} {W : f ≅ g} {ρ₁ : f ≅ f₁} {ρ'₁ : g ≅ g₁} {V₁ : f₁ ≅ g₁} {ρ₂ : f₁ ≅ f₂} {ρ'₂ : g₁ ≅ g₂}
    {V₂ : f₂ ≅ g₂} (h₁ : W ≪≫ ρ'₁ = ρ₁ ≪≫ V₁) (h₂ : V₁ ≪≫ ρ'₂ = ρ₂ ≪≫ V₂) : W ≪≫ (ρ'₁ ≪≫ ρ'₂) = (ρ₁ ≪≫ ρ₂) ≪≫ V₂ := by
  rw [← Iso.trans_assoc, h₁, Iso.trans_assoc, h₂, Iso.trans_assoc]

/-- A three-cell square `W ≪≫ (X ≪≫ Y) = ρ ≪≫ V` glued to a tail `Rest` that commutes with `V`. -/
theorem xlc_sq_comp3 {f g g₁ g₂ f' g₃ f'' : D} {W : f ≅ g} {X : g ≅ g₁} {Y : g₁ ≅ g₂} {ρ : f ≅ f'} {V : f' ≅ g₂}
    {Rest : g₂ ≅ g₃} {Rest' : f' ≅ f''} {V' : f'' ≅ g₃} (h : W ≪≫ (X ≪≫ Y) = ρ ≪≫ V) (h' : V ≪≫ Rest = Rest' ≪≫ V') :
    W ≪≫ (X ≪≫ (Y ≪≫ Rest)) = (ρ ≪≫ Rest') ≪≫ V' := by
  rw [← Iso.trans_assoc X Y Rest, ← Iso.trans_assoc W, h, Iso.trans_assoc, h', Iso.trans_assoc]

/-- The hom form of a square. -/
theorem xlc_sq_hom {f g f' g' : D} {W : f ≅ g} {ρ' : g ≅ g'} {ρ : f ≅ f'} {V : f' ≅ g'} (h : W ≪≫ ρ' = ρ ≪≫ V) :
    W.hom ≫ ρ'.hom = ρ.hom ≫ V.hom := by simpa only [Iso.trans_hom] using congrArg Iso.hom h

/-- The hom form of a square with the passes inverted (the pentagon stage read backwards). -/
theorem xlc_sq_inv_hom {f g f' g' : D} {W : f ≅ g} {ρ' : g ≅ g'} {ρ : f ≅ f'} {V : f' ≅ g'} (h : W ≪≫ ρ' = ρ ≪≫ V) :
    W.inv ≫ ρ.hom = ρ'.hom ≫ V.inv := by
  simpa only [Iso.trans_hom, Iso.symm_hom] using congrArg Iso.hom (xlc_sq_flip' h)

end Gluing

section Shapes
variable {C : Type u} [Bicategory.{w, v} C]

/-- The naturality of the associator in its last argument, as isos (the un-regrouping of two letters). -/
theorem xlc_assocNat_wl' {a x y z : C} (b : a ⟶ x) (c : x ⟶ y) {R R' : y ⟶ z} (D : R ≅ R') :
    whiskerLeftIso (b ≫ c) D ≪≫ α_ b c R' = α_ b c R ≪≫ whiskerLeftIso b (whiskerLeftIso c D) := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom]; exact associator_naturality_right b c D.hom

/-- **Π₁'s shape** (2 letters ↦ 3): a cell `D` on the rest after the block commutes with the block's rewriting. -/
theorem xlc_blk2_3 {x₀ x₁ x₂ y₁ y₂ z : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {c₁ : x₀ ⟶ y₁} {c₂ : y₁ ⟶ y₂} {c₃ : y₂ ⟶ x₂}
    (Z : b₁ ≫ b₂ ≅ c₁ ≫ (c₂ ≫ c₃)) {R R' : x₂ ⟶ z} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ D) ≪≫
        ((α_ b₁ b₂ R').symm ≪≫ whiskerRightIso Z R' ≪≫
          (whiskerLeftIso c₁ (α_ c₂ c₃ R').symm ≪≫ (α_ c₁ (c₂ ≫ c₃) R').symm).symm) =
      ((α_ b₁ b₂ R).symm ≪≫ whiskerRightIso Z R ≪≫
          (whiskerLeftIso c₁ (α_ c₂ c₃ R).symm ≪≫ (α_ c₁ (c₂ ≫ c₃) R).symm).symm) ≪≫
        whiskerLeftIso c₁ (whiskerLeftIso c₂ (whiskerLeftIso c₃ D)) :=
  xlc_sq_comp (xlc_assocNat_wl b₁ b₂ D)
    (xlc_sq_comp (xlc_wl_wr_exchange Z D) (xlc_sq_inv (xlc_regStep c₁ (xlc_assocNat_wl c₂ c₃ D))))

/-- **Π₂'s shape** (5 letters ↦ 2). -/
theorem xlc_blk5_2 {x₀ x₁ x₂ x₃ x₄ x₅ y₁ z : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄} {b₅ : x₄ ⟶ x₅}
    {c₁ : x₀ ⟶ y₁} {c₂ : y₁ ⟶ x₅} (Z : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ b₅))) ≅ c₁ ≫ c₂) {R R' : x₅ ⟶ z} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ D)))) ≪≫
        (whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (α_ b₄ b₅ R').symm ≪≫ (α_ b₃ (b₄ ≫ b₅) R').symm) ≪≫
            (α_ b₂ (b₃ ≫ (b₄ ≫ b₅)) R').symm) ≪≫
          (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ b₅))) R').symm ≪≫ whiskerRightIso Z R' ≪≫ α_ c₁ c₂ R') =
      (whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (α_ b₄ b₅ R).symm ≪≫ (α_ b₃ (b₄ ≫ b₅) R).symm) ≪≫
            (α_ b₂ (b₃ ≫ (b₄ ≫ b₅)) R).symm) ≪≫
          (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ b₅))) R).symm ≪≫ whiskerRightIso Z R ≪≫ α_ c₁ c₂ R) ≪≫
        whiskerLeftIso c₁ (whiskerLeftIso c₂ D) :=
  xlc_sq_comp (xlc_wl_sq b₁ (xlc_regStep b₂ (xlc_regStep b₃ (xlc_assocNat_wl b₄ b₅ D))))
    (xlc_sq_comp (xlc_assocNat_wl b₁ _ D) (xlc_sq_comp (xlc_wl_wr_exchange Z D) (xlc_assocNat_wl' c₁ c₂ D)))

/-- **g4's shape** (5 letters ↦ 4). -/
theorem xlc_blk5_4 {x₀ x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ z : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄}
    {b₅ : x₄ ⟶ x₅} {c₁ : x₀ ⟶ y₁} {c₂ : y₁ ⟶ y₂} {c₃ : y₂ ⟶ y₃} {c₄ : y₃ ⟶ x₅}
    (Z : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ b₅))) ≅ c₁ ≫ (c₂ ≫ (c₃ ≫ c₄))) {R R' : x₅ ⟶ z} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ D)))) ≪≫
        (whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (α_ b₄ b₅ R').symm ≪≫ (α_ b₃ (b₄ ≫ b₅) R').symm) ≪≫
            (α_ b₂ (b₃ ≫ (b₄ ≫ b₅)) R').symm) ≪≫
          (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ b₅))) R').symm ≪≫ whiskerRightIso Z R' ≪≫
          (whiskerLeftIso c₁ (whiskerLeftIso c₂ (α_ c₃ c₄ R').symm ≪≫ (α_ c₂ (c₃ ≫ c₄) R').symm) ≪≫
            (α_ c₁ (c₂ ≫ (c₃ ≫ c₄)) R').symm).symm) =
      (whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (α_ b₄ b₅ R).symm ≪≫ (α_ b₃ (b₄ ≫ b₅) R).symm) ≪≫
            (α_ b₂ (b₃ ≫ (b₄ ≫ b₅)) R).symm) ≪≫
          (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ b₅))) R).symm ≪≫ whiskerRightIso Z R ≪≫
          (whiskerLeftIso c₁ (whiskerLeftIso c₂ (α_ c₃ c₄ R).symm ≪≫ (α_ c₂ (c₃ ≫ c₄) R).symm) ≪≫
            (α_ c₁ (c₂ ≫ (c₃ ≫ c₄)) R).symm).symm) ≪≫
        whiskerLeftIso c₁ (whiskerLeftIso c₂ (whiskerLeftIso c₃ (whiskerLeftIso c₄ D))) :=
  xlc_sq_comp (xlc_wl_sq b₁ (xlc_regStep b₂ (xlc_regStep b₃ (xlc_assocNat_wl b₄ b₅ D))))
    (xlc_sq_comp (xlc_assocNat_wl b₁ _ D) (xlc_sq_comp (xlc_wl_wr_exchange Z D)
      (xlc_sq_inv (xlc_regStep c₁ (xlc_regStep c₂ (xlc_assocNat_wl c₃ c₄ D))))))

/-- **Ξ_pent's shape** (8 letters ↦ 3). -/
theorem xlc_blk8_3 {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₁ y₂ z : C} {b₁ : x₀ ⟶ x₁} {b₂ : x₁ ⟶ x₂} {b₃ : x₂ ⟶ x₃} {b₄ : x₃ ⟶ x₄}
    {b₅ : x₄ ⟶ x₅} {b₆ : x₅ ⟶ x₆} {b₇ : x₆ ⟶ x₇} {b₈ : x₇ ⟶ x₈} {c₁ : x₀ ⟶ y₁} {c₂ : y₁ ⟶ y₂} {c₃ : y₂ ⟶ x₈}
    (Z : b₁ ≫ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈)))))) ≅ c₁ ≫ (c₂ ≫ c₃)) {R R' : x₈ ⟶ z} (D : R ≅ R') :
    whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅ (whiskerLeftIso b₆
        (whiskerLeftIso b₇ (whiskerLeftIso b₈ D))))))) ≪≫
        (whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅
              (whiskerLeftIso b₆ (α_ b₇ b₈ R').symm ≪≫ (α_ b₆ (b₇ ≫ b₈) R').symm) ≪≫
              (α_ b₅ (b₆ ≫ (b₇ ≫ b₈)) R').symm) ≪≫ (α_ b₄ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈))) R').symm) ≪≫
            (α_ b₃ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈)))) R').symm) ≪≫ (α_ b₂ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈))))) R').symm) ≪≫
          (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈)))))) R').symm ≪≫ whiskerRightIso Z R' ≪≫
          (whiskerLeftIso c₁ (α_ c₂ c₃ R').symm ≪≫ (α_ c₁ (c₂ ≫ c₃) R').symm).symm) =
      (whiskerLeftIso b₁ (whiskerLeftIso b₂ (whiskerLeftIso b₃ (whiskerLeftIso b₄ (whiskerLeftIso b₅
              (whiskerLeftIso b₆ (α_ b₇ b₈ R).symm ≪≫ (α_ b₆ (b₇ ≫ b₈) R).symm) ≪≫
              (α_ b₅ (b₆ ≫ (b₇ ≫ b₈)) R).symm) ≪≫ (α_ b₄ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈))) R).symm) ≪≫
            (α_ b₃ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈)))) R).symm) ≪≫ (α_ b₂ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈))))) R).symm) ≪≫
          (α_ b₁ (b₂ ≫ (b₃ ≫ (b₄ ≫ (b₅ ≫ (b₆ ≫ (b₇ ≫ b₈)))))) R).symm ≪≫ whiskerRightIso Z R ≪≫
          (whiskerLeftIso c₁ (α_ c₂ c₃ R).symm ≪≫ (α_ c₁ (c₂ ≫ c₃) R).symm).symm) ≪≫
        whiskerLeftIso c₁ (whiskerLeftIso c₂ (whiskerLeftIso c₃ D)) :=
  xlc_sq_comp (xlc_wl_sq b₁ (xlc_regStep b₂ (xlc_regStep b₃ (xlc_regStep b₄ (xlc_regStep b₅ (xlc_regStep b₆
      (xlc_assocNat_wl b₇ b₈ D)))))))
    (xlc_sq_comp (xlc_assocNat_wl b₁ _ D) (xlc_sq_comp (xlc_wl_wr_exchange Z D)
      (xlc_sq_inv (xlc_regStep c₁ (xlc_assocNat_wl c₂ c₃ D)))))

end Shapes

end TwoDualizableData
end Cattrace
