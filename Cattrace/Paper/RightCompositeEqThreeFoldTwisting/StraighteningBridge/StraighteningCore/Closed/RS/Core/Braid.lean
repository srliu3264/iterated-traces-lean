import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Reduction.SlotCells
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.HandRead.Glue
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Fold
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Bridge
import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.Boundaries
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Paper
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc2

/-!
# `rcrRS_squares`, core I: the braid transport of `Σ_R` (G1 text-protocol hand, 2026-10-31)

The right start junction `rcr_start_junction` of G4's closed core compares the hand's run `rcl1A ⊙ rcrS0_bridge` with conn''s
engine route. This module carries the common letters (`rsE8L`, `rsPre`, `rsRest`, …), the two 1-cell equations (e1), (e2) of
the crossing, and **the braid transport** `rs_braidT`: conn''s `Σ_R = Σ_{U ⊗ N, E*_y}` before the crossing `bp` is, up to casts,
`Σ_{N, E8L}` after it (two braid faces `rs_faceA`, `rs_faceB` chained by `CastConj.whisker_chain`).
-/

universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans
namespace Cattrace.RSCore
open TwoDualizableData MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory Cattrace.CastConj
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
noncomputable section

macro "rs_objeq" : tactic => `(tactic| simp only [tensorObj_assoc, tensorObj_unit, unit_tensorObj])

/-! ### Generic: the flat braid-slide cores in `hom` orientation -/

/-- `braidSlide_flat_core₂` for the `hom`s. -/
theorem rs_flat_core₂_hom {W₁ W₂ W₁' W₂' : B} (c₁ : W₁ ⟶ W₂) (c₂ : W₁' ⟶ W₂') (box₁ : W₁ ⟶ W₁') (box₂ : W₂ ⟶ W₂')
    {E : B} (ε : unitObj B ⟶ E) (hslide : box₁ ≫ c₂ = c₁ ≫ box₂)
    (hc₁ : IsCastIso (blockInterchange c₁ ε)) (hc₂ : IsCastIso (blockInterchange c₂ ε)) :
    CastConj ((blockInterchange box₁ ε).hom ▷ (c₂ ⊗ₘ 𝟙 E)) ((c₁ ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange box₂ ε).hom) := by
  have h := braidSlide_flat_core₂ c₁ c₂ box₁ box₂ ε hslide hc₁ hc₂
  have h' := CastConj.inv (W := whiskerRightIso (blockInterchange box₁ ε).symm (c₂ ⊗ₘ 𝟙 E))
    (e := whiskerLeftIso (c₁ ⊗ₘ 𝟙 (unitObj B)) (blockInterchange box₂ ε).symm)
    (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] using h)
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv] using h'

/-- `braidSlide_flat_core_snd` for the `hom`s. -/
theorem rs_flat_core_snd_hom {Y Y' N₁ N₂ N₁' N₂' : B} (g : Y ⟶ Y') (c₁ : N₁ ⟶ N₂) (c₂ : N₁' ⟶ N₂') (k₁ : N₁ ⟶ N₁')
    (k₂ : N₂ ⟶ N₂') (hslide : k₁ ≫ c₂ = c₁ ≫ k₂)
    (hc₁ : IsCastIso (blockInterchange g c₁)) (hc₂ : IsCastIso (blockInterchange g c₂)) :
    CastConj ((blockInterchange g k₁).hom ▷ (𝟙 Y' ⊗ₘ c₂)) ((𝟙 Y ⊗ₘ c₁) ◁ (blockInterchange g k₂).hom) := by
  have h := braidSlide_flat_core_snd g c₁ c₂ k₁ k₂ hslide hc₁ hc₂
  have h' := CastConj.inv (W := whiskerRightIso (blockInterchange g k₁).symm (𝟙 Y' ⊗ₘ c₂))
    (e := whiskerLeftIso (𝟙 Y ⊗ₘ c₁) (blockInterchange g k₂).symm)
    (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] using h)
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv] using h'

/-- `castConj_blockInterchange_cubical_snd` for the `hom`s. -/
theorem rs_cubical_snd_hom {X X' R Y Y' : B} (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj ((eqToHom (tensorObj_assoc X R Y).symm ◁ (blockInterchange (f ⊗ₘ 𝟙 R) k).hom) ▷
        eqToHom (tensorObj_assoc X' R Y'))
      (blockInterchange f (𝟙 R ⊗ₘ k)).hom := by
  have h := castConj_blockInterchange_cubical_snd (B := B) f (R := R) k
  have h' := CastConj.inv (W := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc X R Y).symm)
      (blockInterchange (f ⊗ₘ 𝟙 R) k).symm) (eqToHom (tensorObj_assoc X' R Y')))
    (e := (blockInterchange f (𝟙 R ⊗ₘ k)).symm)
    (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] using h)
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv] using h'

/-- `castConj_tlWhisk_blockInterchange_cubical` for the `hom`s. -/
theorem rs_cubical_fst_hom {X X' Y Y' : B} (R : B) (f : X ⟶ X') (k : Y ⟶ Y') :
    CastConj ((eqToHom (tensorObj_assoc R X Y).symm ◁ (blockInterchange (𝟙 R ⊗ₘ f) k).hom) ▷
        eqToHom (tensorObj_assoc R X' Y'))
      (tlWhisk R (blockInterchange f k)).hom := by
  have h := castConj_tlWhisk_blockInterchange_cubical (B := B) R f k
  have h' := CastConj.inv (W := whiskerRightIso (whiskerLeftIso (eqToHom (tensorObj_assoc R X Y).symm)
      (blockInterchange (𝟙 R ⊗ₘ f) k).symm) (eqToHom (tensorObj_assoc R X' Y')))
    (e := tlWhisk R (blockInterchange f k).symm)
    (by simpa only [whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] using h)
  have e : (tlWhisk R (blockInterchange f k).symm).inv = (tlWhisk R (blockInterchange f k)).hom := rfl
  simpa only [whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv, e] using h'

/-- `𝟙 ◁ θ` is conjugate to `θ` (strict: the unitors are casts). -/
theorem rs_id_whiskerLeft {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) : CastConj θ (𝟙 X ◁ θ) := by
  refine ⟨Bicategory.Strict.id_comp f, (Bicategory.Strict.id_comp g).symm, ?_⟩
  rw [Bicategory.id_whiskerLeft]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv]

section Brick
variable (d : TwoDualizableData A)

/-- `E8`'s letter in `rcrS0`'s spelling: the insertion of `E*_8` above the strand `A*`. -/
abbrev rsE8L : d.dual ⟶ d.dual ⊗ (A ⊗ d.dual) := lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual
/-- The second crossing `cycb`, flat: `b_{A*, A*⊗A} ⊙ a`. -/
abbrev rsCycb : d.dual ⊗ (d.dual ⊗ A) ⟶ d.dual ⊗ (A ⊗ d.dual) := braid d.dual (d.dual ⊗ A) ≫ assoc d.dual A d.dual
/-- The common tail of `rcrS0` after `E8`: `P, C2, M, b, E6`. -/
abbrev rsRest (M P : A ⟶ A) : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ unitObj B :=
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.coevDual) ≫ runit d.dual)) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
    braid A d.dual ≫ d.ev
/-- `Ey ⊙ bp`. -/
abbrev rsPre : unitObj B ⟶ A ⊗ d.dual := d.evDual ≫ braid d.dual A
/-- conn''s prefix before `Σ_R`. -/
abbrev rsU0 : unitObj B ⟶ (d.dual ⊗ A) ⊗ unitObj B := runitInv (unitObj B) ≫ (d.evDual ⊗ₘ 𝟙 (unitObj B))
/-- conn''s suffix after `Σ_R` (cells 7-14 as 1-cells: `P`, the hexagon's two crossings, the associators). -/
abbrev rsS0 (P : A ⟶ A) : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  (𝟙 (d.dual ⊗ A) ⊗ₘ (𝟙 d.dual ⊗ₘ P)) ≫ (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A) ≫
    (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)
/-- The frame's tail after `W'_+`: `(U_X ⊗ C*_2) ⊙ R_X ⊙ 𝟙 ⊙ X_M ⊙ b ⊙ E_6`. -/
abbrev rsTail (M : A ⟶ A) : (A ⊗ d.dual) ⊗ (A ⊗ d.dual) ⟶ unitObj B :=
  ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ 𝟙 (A ⊗ d.dual) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)
/-- The flat crossing `bp` with its associator, after the Σ. -/
abbrev rsC2a : (d.dual ⊗ A) ⊗ (d.dual ⊗ A) ⟶ A ⊗ (d.dual ⊗ (d.dual ⊗ A)) :=
  (braid d.dual A ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc A d.dual (d.dual ⊗ A)
/-- The flat crossing `bp` with its associator, before the Σ (the unit in place of the `E8` pair). -/
abbrev rsC1a : (d.dual ⊗ A) ⊗ unitObj B ⟶ A ⊗ (d.dual ⊗ unitObj B) :=
  (braid d.dual A ⊗ₘ 𝟙 (unitObj B)) ≫ assoc A d.dual (unitObj B)

variable (M N P : A ⟶ A)

/-- (e2) the suffix of `Σ_R` in conn''s spelling is the two flat crossings followed by `rsRest` (`P` passes the crossings by QS.2,
`topSinkUnnest` is a cast). -/
theorem rs_e2 : rsS0 d P ≫ rsTail d M = (rsC2a d ≫ (𝟙 A ⊗ₘ rsCycb d)) ≫ rsRest d M P := by
  have hP := (isCast_blockInterchange_braid_fst (B := B) (a := d.dual) (b := A) (𝟙 d.dual ⊗ₘ P)).choose
  have hA := (isCast_assocNat (B := B) (𝟙 A) (𝟙 d.dual) (𝟙 d.dual ⊗ₘ P)).choose
  rw [id_tensorHom_id] at hA
  have hT := (isCast_topSinkUnnest (B := B) A d.dual d.coevDual).choose
  have hB := braid_natural_id_fst (B := B) (X := d.dual) (𝟙 d.dual ⊗ₘ P)
  have hC := tensorHom_assoc_comp_assoc (B := B) (𝟙 d.dual) P (𝟙 d.dual)
  have hBC : (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ P))) ≫ (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) =
      (𝟙 A ⊗ₘ braid d.dual (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) := by
    simp only [← id_tensorHom_comp]
    congr 1
    rw [← Category.assoc, hB, Category.assoc, hC]
  simp only [rsS0, rsTail, rsRest, rsC2a, Category.assoc, Category.id_comp]
  rw [reassoc_of% hP, reassoc_of% hA, id_tensorHom_comp A (braid d.dual (d.dual ⊗ A)) (assoc d.dual A d.dual), Category.assoc,
    reassoc_of% hBC, ← reassoc_of% hT]

/-- (e1) conn''s prefix followed by the flat crossing `bp` and the unit casts is `Ey ⊙ bp`. -/
theorem rs_e1 : rsU0 d ≫ rsC1a d ≫ (𝟙 A ⊗ₘ runit d.dual) = rsPre d := by
  simp only [rsU0, rsC1a, rsPre, tensorHom_id, runitInv_eqToHom, assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Face A (the crossing `bp` of the box `N`'s strand, the partner `E8` at the bottom, as the hom of `Σ_R`): `Σ_R ▷ (bp ⊙ a)` is
conjugate to `(bp ⊙ a) ◁ Σ_{N, U ⊗ E8}` (`braidSlide_flat_core₂` at `bp` with the slide QS.2, then the cubical law). -/
theorem rs_faceA :
    CastConj ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ rsC2a d)
      (rsC1a d ◁ (blockInterchange N (𝟙 d.dual ⊗ₘ d.evDual)).hom) := by
  have h1 := rs_flat_core₂_hom (braid d.dual A) (braid d.dual A) (𝟙 d.dual ⊗ₘ N) (N ⊗ₘ 𝟙 d.dual) d.evDual
    (braid_natural_id_fst N) (isCast_blockInterchange_braid_fst _) (isCast_blockInterchange_braid_fst _)
  have h2 := rs_cubical_snd_hom (B := B) N (R := d.dual) d.evDual
  -- the left side: `(Σ_R ▷ (bp ⊗ 𝟙)) ▷ a`
  have l1 : CastConj ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ rsC2a d)
      (((braid d.dual A ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (N ⊗ₘ 𝟙 d.dual) d.evDual).hom) ▷ assoc A d.dual (d.dual ⊗ A)) :=
    (h1.whiskerRight _).trans (CastConj.whiskerRight_whiskerRight _ _ _)
  -- `σ ▷ a` against `a' ◁ Σ'` by the cubical law (`a' ≫ eqToHom = 𝟙`, `a = eqToHom`)
  have hq : assoc A d.dual (unitObj B) ≫ eqToHom (tensorObj_assoc A d.dual (unitObj B)).symm = 𝟙 _ := by
    rw [assoc_eqToHom, eqToHom_trans, eqToHom_refl]
  have inner : CastConj ((blockInterchange (N ⊗ₘ 𝟙 d.dual) d.evDual).hom ▷ assoc A d.dual (d.dual ⊗ A))
      (assoc A d.dual (unitObj B) ◁ (blockInterchange N (𝟙 d.dual ⊗ₘ d.evDual)).hom) := by
    refine CastConj.trans (CastConj.whiskerLeft _ h2) ?_
    refine CastConj.trans (CastConj.whiskerLeft_whiskerRight _ _ _).symm ?_
    refine CastConj.trans ((CastConj.whiskerLeft_whiskerLeft _ _ _).whiskerRight _) ?_
    refine CastConj.trans ((CastConj.whiskerLeft_congr hq (CastConj.refl _)).symm.whiskerRight _) ?_
    rw [assoc_eqToHom (B := B) A d.dual (d.dual ⊗ A)]
    exact (rs_id_whiskerLeft _).whiskerRight _
  have s1 : CastConj (((braid d.dual A ⊗ₘ 𝟙 (unitObj B)) ◁ (blockInterchange (N ⊗ₘ 𝟙 d.dual) d.evDual).hom) ▷
        assoc A d.dual (d.dual ⊗ A))
      ((braid d.dual A ⊗ₘ 𝟙 (unitObj B)) ◁ ((blockInterchange (N ⊗ₘ 𝟙 d.dual) d.evDual).hom ▷ assoc A d.dual (d.dual ⊗ A))) :=
    (CastConj.whiskerLeft_whiskerRight _ _ _).symm
  have s3 : CastConj ((braid d.dual A ⊗ₘ 𝟙 (unitObj B)) ◁ (assoc A d.dual (unitObj B) ◁ (blockInterchange N (𝟙 d.dual ⊗ₘ d.evDual)).hom))
      (rsC1a d ◁ (blockInterchange N (𝟙 d.dual ⊗ₘ d.evDual)).hom) :=
    (CastConj.whiskerLeft_whiskerLeft _ _ _).symm
  exact CastConj.trans (CastConj.trans s3 (CastConj.trans (inner.whiskerLeft _) s1)) l1

/-- Face B (the crossing `cycb` inside the second slot: `E8` from the bottom to `rcrS0`'s letter `rsE8L`; `jump_over` a cast). -/
theorem rs_faceB :
    CastConj ((blockInterchange N (𝟙 d.dual ⊗ₘ d.evDual)).hom ▷ (𝟙 A ⊗ₘ rsCycb d))
      ((𝟙 A ⊗ₘ runit d.dual) ◁ (blockInterchange N (rsE8L d)).hom) := by
  have hs : (𝟙 d.dual ⊗ₘ d.evDual) ≫ rsCycb d = runit d.dual ≫ rsE8L d := by
    have h := (isCast_jumpOverTop (B := B) d.dual d.evDual).choose
    simp only [rsE8L, rsCycb, Category.assoc] at h ⊢
    rw [h, ← Category.assoc (runit d.dual) (runitInv d.dual), runit_comp_runitInv, Category.id_comp]
  exact rs_flat_core_snd_hom N (runit d.dual) (rsCycb d) (𝟙 d.dual ⊗ₘ d.evDual) (rsE8L d) hs
    (isCast_blockInterchange_runit_snd N d.dual)
    (isCast_blockInterchange_eval_snd N (Word.comp (Word.braid (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A)))
      (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))

/-- **The braid transport of `Σ(E8, N)`**: conn''s `Σ_R` (before the crossing, `E8` at the bottom) against the bridge's `Σ_L`
(after `bp`, `E8` as `rcrS0`'s letter), both whiskered to the junction words. -/
theorem rs_braidT :
    CastConj (rsPre d ◁ ((blockInterchange N (rsE8L d)).hom ▷ rsRest d M P))
      ((rsU0 d ◁ ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ rsS0 d P)) ▷ rsTail d M) := by
  have hc := CastConj.whisker_chain (rs_faceA d N) (rs_faceB d N)
  -- the right side merged: `rsU0 ◁ (Σ_R ▷ (rsS0 ≫ rsTail))`, the suffix rewritten by (e2)
  have u1 := CastConj.whiskerLeft_whiskerRight (rsU0 d) ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom ▷ rsS0 d P) (rsTail d M)
  have u2 := CastConj.whiskerLeft (rsU0 d) (CastConj.whiskerRight_whiskerRight ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom)
    (rsS0 d P) (rsTail d M))
  have u3 := CastConj.whiskerLeft (rsU0 d) (CastConj.whiskerRight_congr (CastConj.refl ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom))
    (rs_e2 d M P).symm)
  have r1 := (u1.trans u2).trans u3
  -- the Σ transported by the chain of the two faces, the prefix merged
  have t1 := CastConj.whiskerLeft (rsU0 d) (CastConj.whiskerRight_whiskerRight ((blockInterchange (𝟙 d.dual ⊗ₘ N) d.evDual).hom)
    (rsC2a d ≫ (𝟙 A ⊗ₘ rsCycb d)) (rsRest d M P)).symm
  have t2 := CastConj.whiskerLeft (rsU0 d) (hc.symm.whiskerRight (rsRest d M P))
  have t3 := CastConj.whiskerLeft (rsU0 d) (CastConj.whiskerLeft_whiskerRight (rsC1a d ≫ (𝟙 A ⊗ₘ runit d.dual))
    ((blockInterchange N (rsE8L d)).hom) (rsRest d M P))
  have t4 := CastConj.whiskerLeft_whiskerLeft (rsU0 d) (rsC1a d ≫ (𝟙 A ⊗ₘ runit d.dual))
    ((blockInterchange N (rsE8L d)).hom ▷ rsRest d M P)
  have r2 := ((t1.trans t2).trans t3).trans t4
  exact r1.trans (r2.trans (CastConj.whiskerLeft_congr (rs_e1 d) (CastConj.refl _)).symm)

end Brick
end
end Cattrace.RSCore
