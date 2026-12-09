import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegAShapes
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBShapes

/-!
# The left xi ladder: the generic shapes of the pass squares

Twins of SEG-A/SEG-B's regrouping shapes for the block lengths of the left residue (A slot block 4 letters —
`xlc_reg4` landed; B slot block 10 — `xlc_reg10` landed; pent-A block 12; pent-B block 3), the flip of a square, and the shape-P squares (the block
before the Σ pair). Shape Q (the pair before the block) is the landed `xlc_passBefore`, the tower `xlc_wl_sq`, the glue `xlc_step`/`xlc_glue`
(XiLAssemblyCoreSegLTools/SegAShapes). Everything here holds in every bicategory. SCOPE_XI_L_DIRECT.md §7.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace TwoDualizableData

variable {C : Type u} [Bicategory.{w, v} C]

/-- The 2 inverse associators regrouping a 3-letter block nested in the rest `R` (the twin of `xlc_reg4`/`xlc_reg10`). -/
abbrev xlc_reg3 {x0 x1 x2 x3 y : C} (b1 : x0 ⟶ x1) (b2 : x1 ⟶ x2) (b3 : x2 ⟶ x3) (R : x3 ⟶ y) :
    b1 ≫ (b2 ≫ (b3 ≫ R)) ≅ (b1 ≫ (b2 ≫ b3)) ≫ R :=
  whiskerLeftIso b1 ((α_ b2 b3 R).symm) ≪≫ (α_ b1 (b2 ≫ b3) R).symm

/-- The 11 inverse associators regrouping a 12-letter block nested in the rest `R` (the twin of `xlc_reg4`/`xlc_reg10`). -/
abbrev xlc_reg12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y : C} (b1 : x0 ⟶ x1) (b2 : x1 ⟶ x2) (b3 : x2 ⟶ x3) (b4 : x3 ⟶ x4) (b5 : x4 ⟶ x5) (b6 : x5 ⟶ x6) (b7 : x6 ⟶ x7) (b8 : x7 ⟶ x8) (b9 : x8 ⟶ x9) (b10 : x9 ⟶ x10) (b11 : x10 ⟶ x11) (b12 : x11 ⟶ x12) (R : x12 ⟶ y) :
    b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ (b12 ≫ R))))))))))) ≅ (b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))))))) ≫ R :=
  whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 ((α_ b11 b12 R).symm) ≪≫ (α_ b10 (b11 ≫ b12) R).symm) ≪≫ (α_ b9 (b10 ≫ (b11 ≫ b12)) R).symm) ≪≫ (α_ b8 (b9 ≫ (b10 ≫ (b11 ≫ b12))) R).symm) ≪≫ (α_ b7 (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))) R).symm) ≪≫ (α_ b6 (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))) R).symm) ≪≫ (α_ b5 (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))) R).symm) ≪≫ (α_ b4 (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))) R).symm) ≪≫ (α_ b3 (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))) R).symm) ≪≫ (α_ b2 (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))))) R).symm) ≪≫ (α_ b1 (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))))) R).symm

/-- Shape Q for 3 letters: a cell `D` on the rest commutes with the regrouping. -/
theorem xlc_shQ3 {x0 x1 x2 x3 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {R R' : x3 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (D))) ≪≫ xlc_reg3 b1 b2 b3 R' = xlc_reg3 b1 b2 b3 R ≪≫ whiskerLeftIso (b1 ≫ (b2 ≫ b3)) D :=
  xlc_regStep b1 (xlc_assocNat_wl b2 b3 D)

/-- Shape Q for 4 letters: a cell `D` on the rest commutes with the regrouping. -/
theorem xlc_shQ4 {x0 x1 x2 x3 x4 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {R R' : x4 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (D)))) ≪≫ xlc_reg4 b1 b2 b3 b4 R' = xlc_reg4 b1 b2 b3 b4 R ≪≫ whiskerLeftIso (b1 ≫ (b2 ≫ (b3 ≫ b4))) D :=
  xlc_regStep b1 (xlc_regStep b2 (xlc_assocNat_wl b3 b4 D))

/-- Shape Q for 12 letters: a cell `D` on the rest commutes with the regrouping. -/
theorem xlc_shQ12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {b5 : x4 ⟶ x5} {b6 : x5 ⟶ x6} {b7 : x6 ⟶ x7} {b8 : x7 ⟶ x8} {b9 : x8 ⟶ x9} {b10 : x9 ⟶ x10} {b11 : x10 ⟶ x11} {b12 : x11 ⟶ x12} {R R' : x12 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 (whiskerLeftIso b11 (whiskerLeftIso b12 (D)))))))))))) ≪≫ xlc_reg12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 R' = xlc_reg12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 R ≪≫ whiskerLeftIso (b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))))))) D :=
  xlc_regStep b1 (xlc_regStep b2 (xlc_regStep b3 (xlc_regStep b4 (xlc_regStep b5 (xlc_regStep b6 (xlc_regStep b7 (xlc_regStep b8 (xlc_regStep b9 (xlc_regStep b10 (xlc_assocNat_wl b11 b12 D))))))))))

/-- A square read on the other diagonal: from `A ≪≫ G' = G ≪≫ B` to `B ≪≫ G'.symm = G.symm ≪≫ A`. -/
theorem xlc_flip {X Y : C} {f g f' g' : X ⟶ Y} {A : f ≅ f'} {G' : f' ≅ g'} {G : f ≅ g} {B : g ≅ g'} (h : A ≪≫ G' = G ≪≫ B) :
    B ≪≫ G'.symm = G.symm ≪≫ A := by
  have h' := congrArg Iso.hom h; simp only [Iso.trans_hom] at h'
  ext; simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h', Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Shape P** (4 vs 10 letters): a cell `D` on the rest after the block commutes with the regroup–compare–regroup of the block. -/
theorem xlc_sqP_4_10 {x0 x1 x2 x3 x4 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {z1 z2 z3 z4 z5 z6 z7 z8 z9 : C} {c1 : x0 ⟶ z1} {c2 : z1 ⟶ z2} {c3 : z2 ⟶ z3} {c4 : z3 ⟶ z4} {c5 : z4 ⟶ z5} {c6 : z5 ⟶ z6} {c7 : z6 ⟶ z7} {c8 : z7 ⟶ z8} {c9 : z8 ⟶ z9} {c10 : z9 ⟶ x4}
    (Z : b1 ≫ (b2 ≫ (b3 ≫ b4)) ≅ c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ (c6 ≫ (c7 ≫ (c8 ≫ (c9 ≫ c10))))))))) {R R' : x4 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (D)))) ≪≫ (xlc_reg4 b1 b2 b3 b4 R' ≪≫ whiskerRightIso Z R' ≪≫ (xlc_reg10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 R').symm) =
      (xlc_reg4 b1 b2 b3 b4 R ≪≫ whiskerRightIso Z R ≪≫ (xlc_reg10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 R).symm) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (D)))))))))) := by
  have hb : whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (D)))) ≪≫ xlc_reg4 b1 b2 b3 b4 R' = xlc_reg4 b1 b2 b3 b4 R ≪≫ whiskerLeftIso (b1 ≫ (b2 ≫ (b3 ≫ b4))) D := xlc_shQ4 D
  have hc : whiskerLeftIso (c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ (c6 ≫ (c7 ≫ (c8 ≫ (c9 ≫ c10))))))))) D ≪≫ (xlc_reg10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 R').symm = (xlc_reg10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 R).symm ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (D)))))))))) :=
    xlc_flip (xlc_shQ10 D)
  have hx := xlc_wl_wr_exchange Z D
  have hb' := congrArg Iso.hom hb; have hc' := congrArg Iso.hom hc; have hx' := congrArg Iso.hom hx
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hb' hc' hx'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% hb', reassoc_of% hx', hc']

/-- **Shape P** (12 vs 3 letters): a cell `D` on the rest after the block commutes with the regroup–compare–regroup of the block. -/
theorem xlc_sqP_12_3 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {b5 : x4 ⟶ x5} {b6 : x5 ⟶ x6} {b7 : x6 ⟶ x7} {b8 : x7 ⟶ x8} {b9 : x8 ⟶ x9} {b10 : x9 ⟶ x10} {b11 : x10 ⟶ x11} {b12 : x11 ⟶ x12} {z1 z2 : C} {c1 : x0 ⟶ z1} {c2 : z1 ⟶ z2} {c3 : z2 ⟶ x12}
    (Z : b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))))) ≅ c1 ≫ (c2 ≫ c3)) {R R' : x12 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 (whiskerLeftIso b11 (whiskerLeftIso b12 (D)))))))))))) ≪≫ (xlc_reg12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 R' ≪≫ whiskerRightIso Z R' ≪≫ (xlc_reg3 c1 c2 c3 R').symm) =
      (xlc_reg12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 R ≪≫ whiskerRightIso Z R ≪≫ (xlc_reg3 c1 c2 c3 R).symm) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (D))) := by
  have hb : whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 (whiskerLeftIso b11 (whiskerLeftIso b12 (D)))))))))))) ≪≫ xlc_reg12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 R' = xlc_reg12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 R ≪≫ whiskerLeftIso (b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))))))) D := xlc_shQ12 D
  have hc : whiskerLeftIso (c1 ≫ (c2 ≫ c3)) D ≪≫ (xlc_reg3 c1 c2 c3 R').symm = (xlc_reg3 c1 c2 c3 R).symm ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (D))) :=
    xlc_flip (xlc_shQ3 D)
  have hx := xlc_wl_wr_exchange Z D
  have hb' := congrArg Iso.hom hb; have hc' := congrArg Iso.hom hc; have hx' := congrArg Iso.hom hx
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hb' hc' hx'
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% hb', reassoc_of% hx', hc']


/-- Shape P (4 vs 10) in the shape the engine's `splice_iso` writes (the regroup's last associator a separate chain element). -/
theorem xlc_sqP_4_10f {x0 x1 x2 x3 x4 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {z1 z2 z3 z4 z5 z6 z7 z8 z9 : C} {c1 : x0 ⟶ z1} {c2 : z1 ⟶ z2} {c3 : z2 ⟶ z3} {c4 : z3 ⟶ z4} {c5 : z4 ⟶ z5} {c6 : z5 ⟶ z6} {c7 : z6 ⟶ z7} {c8 : z7 ⟶ z8} {c9 : z8 ⟶ z9} {c10 : z9 ⟶ x4}
    (Z : b1 ≫ (b2 ≫ (b3 ≫ b4)) ≅ c1 ≫ (c2 ≫ (c3 ≫ (c4 ≫ (c5 ≫ (c6 ≫ (c7 ≫ (c8 ≫ (c9 ≫ c10))))))))) {R R' : x4 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (D)))) ≪≫ (whiskerLeftIso b1 (whiskerLeftIso b2 ((α_ b3 b4 R').symm) ≪≫ (α_ b2 (b3 ≫ b4) R').symm) ≪≫ (α_ b1 (b2 ≫ (b3 ≫ b4)) R').symm ≪≫ whiskerRightIso Z R' ≪≫ (xlc_reg10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 R').symm) =
      (whiskerLeftIso b1 (whiskerLeftIso b2 ((α_ b3 b4 R).symm) ≪≫ (α_ b2 (b3 ≫ b4) R).symm) ≪≫ (α_ b1 (b2 ≫ (b3 ≫ b4)) R).symm ≪≫ whiskerRightIso Z R ≪≫ (xlc_reg10 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 R).symm) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (whiskerLeftIso c4 (whiskerLeftIso c5 (whiskerLeftIso c6 (whiskerLeftIso c7 (whiskerLeftIso c8 (whiskerLeftIso c9 (whiskerLeftIso c10 (D)))))))))) := by
  have h := xlc_sqP_4_10 Z D
  simp only [xlc_reg4, xlc_reg10, xlc_reg3, Iso.trans_assoc] at h ⊢
  exact h

/-- Shape P (12 vs 3) in the shape the engine's `splice_iso` writes (the regroup's last associator a separate chain element). -/
theorem xlc_sqP_12_3f {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y : C} {b1 : x0 ⟶ x1} {b2 : x1 ⟶ x2} {b3 : x2 ⟶ x3} {b4 : x3 ⟶ x4} {b5 : x4 ⟶ x5} {b6 : x5 ⟶ x6} {b7 : x6 ⟶ x7} {b8 : x7 ⟶ x8} {b9 : x8 ⟶ x9} {b10 : x9 ⟶ x10} {b11 : x10 ⟶ x11} {b12 : x11 ⟶ x12} {z1 z2 : C} {c1 : x0 ⟶ z1} {c2 : z1 ⟶ z2} {c3 : z2 ⟶ x12}
    (Z : b1 ≫ (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))))) ≅ c1 ≫ (c2 ≫ c3)) {R R' : x12 ⟶ y} (D : R ≅ R') :
    whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 (whiskerLeftIso b11 (whiskerLeftIso b12 (D)))))))))))) ≪≫ (whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 ((α_ b11 b12 R').symm) ≪≫ (α_ b10 (b11 ≫ b12) R').symm) ≪≫ (α_ b9 (b10 ≫ (b11 ≫ b12)) R').symm) ≪≫ (α_ b8 (b9 ≫ (b10 ≫ (b11 ≫ b12))) R').symm) ≪≫ (α_ b7 (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))) R').symm) ≪≫ (α_ b6 (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))) R').symm) ≪≫ (α_ b5 (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))) R').symm) ≪≫ (α_ b4 (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))) R').symm) ≪≫ (α_ b3 (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))) R').symm) ≪≫ (α_ b2 (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))))) R').symm) ≪≫ (α_ b1 (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))))) R').symm ≪≫ whiskerRightIso Z R' ≪≫ (xlc_reg3 c1 c2 c3 R').symm) =
      (whiskerLeftIso b1 (whiskerLeftIso b2 (whiskerLeftIso b3 (whiskerLeftIso b4 (whiskerLeftIso b5 (whiskerLeftIso b6 (whiskerLeftIso b7 (whiskerLeftIso b8 (whiskerLeftIso b9 (whiskerLeftIso b10 ((α_ b11 b12 R).symm) ≪≫ (α_ b10 (b11 ≫ b12) R).symm) ≪≫ (α_ b9 (b10 ≫ (b11 ≫ b12)) R).symm) ≪≫ (α_ b8 (b9 ≫ (b10 ≫ (b11 ≫ b12))) R).symm) ≪≫ (α_ b7 (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))) R).symm) ≪≫ (α_ b6 (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))) R).symm) ≪≫ (α_ b5 (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))) R).symm) ≪≫ (α_ b4 (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))) R).symm) ≪≫ (α_ b3 (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))) R).symm) ≪≫ (α_ b2 (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12))))))))) R).symm) ≪≫ (α_ b1 (b2 ≫ (b3 ≫ (b4 ≫ (b5 ≫ (b6 ≫ (b7 ≫ (b8 ≫ (b9 ≫ (b10 ≫ (b11 ≫ b12)))))))))) R).symm ≪≫ whiskerRightIso Z R ≪≫ (xlc_reg3 c1 c2 c3 R).symm) ≪≫ whiskerLeftIso c1 (whiskerLeftIso c2 (whiskerLeftIso c3 (D))) := by
  have h := xlc_sqP_12_3 Z D
  simp only [xlc_reg12, xlc_reg3, Iso.trans_assoc] at h ⊢
  exact h

end TwoDualizableData
end Cattrace
