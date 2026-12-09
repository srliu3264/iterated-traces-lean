import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide

/-!
# The Σ-commutation library, part 9: a sink carried past a slid or straddled partner, and the crossing exchange
(NecklaceSigma.SinkPastSlide)

(G1 hand CRB, for the κ-square heads of G4's S17 walk `lcj1s17NB16` — `Lcj1w30Step27/28`, `Lcj1w32Step26/27`, the heads the walk
labels KIND-DIFF / "a transposition straddles the pair" / "crossings never exchange" — and S13's twins.) All statements are about the
engine's own letters: the crossing letter `slideBlock y₁ y₂ Z T` (NecklaceSigma.SinkSlide), the top crossing `a^• ⊙ b`, the sink carry
`sinkBottomPast F E` under the depth wrapper `tlComp₂₂ x` in the engine's splice `(α_).inv ≫ − ▷ rest ≫ (α_).hom`.

* §1 The crossing letter: `heq_slideBlock` (its flat braid), the far interchanges `slideBlock_far`, `slideBlock_far_left`,
  `slideBlock_far_tail`, `slideBlock_far_top` (the letter `k` on the rest commutes with the crossing; QS.3 `isCast_blockInterchange_braid_fst`).
* §2 The sink carry past a composite: `CastConj.sinkBottomPast_congr`, `sinkBottomPast_comp_left`, `sinkBottomPast_comp_right`
  (`sinkBottomPast_comp`, the carry past the cast factor erased), the casts `isCast_sinkBottomPast_topCross`, `isCast_sinkBottomPast_slideBlock`
  (the kit's `isCast_sinkBottomPast_braid`).
* §3 The two κ-square shapes: `CastConj.sinkBottomPast_slide_left` (the partner slid: `E' = X ⊙ E`, the crossing `X` a letter before the
  pair on the other side — the sink twin of `CastConj.srcBottomPast_jump_right`), `CastConj.sinkBottomPast_straddle` (the crossing before the
  pair on one side, after it on the other, the partners related by the far interchange).
* §4 The crossing exchange: `braid_tensor_eq` (QS.1 as a rewrite), the hexagon merges `slideBlock_merge`, `slideBlock_merge₃`,
  `slideBlock_merge₃_tail`, the naturality `slideBlock_natural_cross` (QS.2 `braid_natural_id_fst` at the crossing) and
  `slideBlock_exchange`, `slideBlock_exchange_tail`, `slideBlock_exchange_left`: the block `p₁ ⊗ p₂` crossing the three strands of a crossing `y₁ ⊗ y₂ ∣ Z` before
  or after that crossing.

* §5 The exchange at the top of the word (v3, for J1's S2 `Lcj1w2Step81` head 3): `slideBlock_merge₃_top`, `slideBlock_merge₃_top_tail`,
  `slideBlock_natural_cross_top`, `slideBlock_exchange_top` (the five strands with nothing below, the last crossing the top crossing
  `a^• ⊙ b`), and the pair's jump over a crossed block `slideBlock_exchange_block`, `slideBlock_exchange_block_jump` (the pair `p₁ ⊗ p₂`
  crossing the four strands `y₁ y₂ Z V` before or after `y₁ ⊗ y₂` crosses `Z` and `V`, with one more strand `w` above).
Cast-free in SIGMA_LIB.md's sense except through the quasistrict facts cited by name (`isCast_blockInterchange_braid_fst` (QS.3),
`braid_natural_id_fst`, `hexR_src_eq_tgt` (QS.1, QS.2), `tensorHom_id_comp_runit`, `isCast_sinkBottomPast_braid`, the associator/unitor casts).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §1 The crossing letter and its far interchanges -/

/-- The crossing letter with the rest `R` is the flat braid `b_{y₁⊗y₂, Z} ⊗ 𝟙 R` (the associators casts). -/
theorem heq_slideBlock (y₁ y₂ Z R : B) : HEq (slideBlock y₁ y₂ Z R) (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 R) := by
  have e : slideBlock y₁ y₂ Z R = eqToHom (by simp only [tensorObj_assoc]) ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 R) ≫
      eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [slideBlock, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans]
  rw [e]; exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- **Far interchange of a crossing letter with a letter on its rest** (QS.3: `isCast_blockInterchange_braid_fst`): the letter `k` on
the rest `T` before the crossing of `y₁ ⊗ y₂` over `Z` is the crossing followed by `k`. -/
theorem slideBlock_far {y₁ y₂ Z T T' : B} (k : T ⟶ T') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ k))) ≫ slideBlock y₁ y₂ Z T' = slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k))) := by
  have law := (isCast_blockInterchange_braid_fst (a := y₁ ⊗ y₂) (b := Z) k).choose
  have hL : HEq ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ k))) ≫ slideBlock y₁ y₂ Z T')
      ((𝟙 ((y₁ ⊗ y₂) ⊗ Z) ⊗ₘ k) ≫ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T')) :=
    heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
      (((heq_id_tensorHom_congr y₁ (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
        (heq_id_id_tensorHom y₂ Z k).symm).trans (heq_id_id_tensorHom y₁ (y₂ ⊗ Z) k).symm).trans
        (heq_tensorHom_congr_left (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
          (heq_id (by simp only [tensorObj_assoc])) k))
      (heq_slideBlock y₁ y₂ Z T')
  have hR : HEq (slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k))))
      ((braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T) ≫ (𝟙 (Z ⊗ (y₁ ⊗ y₂)) ⊗ₘ k)) :=
    heq_comp_congr (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
      (heq_slideBlock y₁ y₂ Z T)
      ((heq_id_tensorHom_congr Z (by simp only [tensorObj_assoc]) (by simp only [tensorObj_assoc])
        (heq_id_id_tensorHom y₁ y₂ k).symm).trans (heq_id_id_tensorHom Z (y₁ ⊗ y₂) k).symm)
  exact eq_of_heq (hL.trans ((heq_of_eq law).trans hR.symm))

/-- The far interchange when the crossing ends at the top (the letter `k` a sink `T ⟶ 𝟙`, its unitor absorbed): the crossing letter
followed by the sink under `Z y₁` is the sink under `y₁ y₂` followed by the top crossing `a^• ⊙ b`. -/
theorem slideBlock_far_top {y₁ y₂ Z T : B} (k : T ⟶ unitObj B) :
    slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ k) ≫ runit y₂))) =
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ ((𝟙 Z ⊗ₘ k) ≫ runit Z))) ≫ (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z) := by
  have e : slideBlock y₁ y₂ Z (unitObj B) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ runit y₂)) =
      (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ runit Z)) ≫ (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z) := by
    have hu := tensorHom_id_comp_runit (braid (y₁ ⊗ y₂) Z)
    rw [runit_eqToHom, runit_eqToHom] at hu
    have hu' : braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 (unitObj B) =
        eqToHom (tensorObj_unit _) ≫ braid (y₁ ⊗ y₂) Z ≫ eqToHom (tensorObj_unit _).symm := by
      rw [← Category.assoc, ← hu]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    simp only [slideBlock, runit_eqToHom, assoc_eqToHom, assocInv_eqToHom, id_tensorHom_eqToHom, hu', Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_comp, ← Category.assoc, ← slideBlock_far k,
    Category.assoc, e, Category.assoc]

/-- `slideBlock_far` with a head `p` and left-nested (the shape of a merged prefix `((p ≫ X) ≫ k)`). -/
theorem slideBlock_far_left {y₁ y₂ Z T T' : B} {P : B} (p : P ⟶ y₁ ⊗ (y₂ ⊗ (Z ⊗ T))) (k : T ⟶ T') :
    (p ≫ slideBlock y₁ y₂ Z T) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k))) =
      (p ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ k)))) ≫ slideBlock y₁ y₂ Z T' :=
  calc (p ≫ slideBlock y₁ y₂ Z T) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k)))
      = p ≫ (slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k)))) := Category.assoc _ _ _
    _ = p ≫ ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ k))) ≫ slideBlock y₁ y₂ Z T') := by rw [slideBlock_far k]
    _ = (p ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ k)))) ≫ slideBlock y₁ y₂ Z T' := (Category.assoc _ _ _).symm

/-- `slideBlock_far` with a tail `W`. -/
theorem slideBlock_far_tail {y₁ y₂ Z T T' : B} (k : T ⟶ T') {Q : B} (W : Z ⊗ (y₁ ⊗ (y₂ ⊗ T')) ⟶ Q) :
    slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k))) ≫ W = (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ k))) ≫ slideBlock y₁ y₂ Z T' ≫ W := by
  have h := congrArg (fun f => f ≫ W) (slideBlock_far k)
  simpa only [Category.assoc] using h.symm


/-! ## §2 The sink carry past a composite -/

/-- The sink carry past the top crossing `a^• ⊙ b_{y₁⊗y₂, Z}` is a cast (the kit's `isCast_sinkBottomPast_braid`). -/
theorem isCast_sinkBottomPast_topCross {a b : B} (F : a ⊗ b ⟶ unitObj B) (y₁ y₂ Z : B) :
    IsCastIso (sinkBottomPast F (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z)) :=
  isCast_sinkBottomPast_braid F (Word.comp (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.atom Z))
    (Word.braid (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom Z)))

/-- The sink carry past the crossing letter `slideBlock y₁ y₂ Z T` is a cast. -/
theorem isCast_sinkBottomPast_slideBlock {a b : B} (F : a ⊗ b ⟶ unitObj B) (y₁ y₂ Z T : B) :
    IsCastIso (sinkBottomPast F (slideBlock y₁ y₂ Z T)) :=
  isCast_sinkBottomPast_braid F (Word.comp (Word.comp (Word.comp
    (Word.assocInv (Obj.atom y₁) (Obj.atom y₂) (Obj.tensor (Obj.atom Z) (Obj.atom T)))
    (Word.assocInv (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom Z) (Obj.atom T)))
    (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom Z)) (Obj.atom T)))
    (Word.comp (Word.assoc (Obj.atom Z) (Obj.tensor (Obj.atom y₁) (Obj.atom y₂)) (Obj.atom T))
      (Word.whiskerL (Obj.atom Z) (Word.assoc (Obj.atom y₁) (Obj.atom y₂) (Obj.atom T)))))

end MonoidalBicategory

section SinkCarry

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The sink carry is congruent in the event: two spellings of one 1-cell `E` give conjugate carries. -/
theorem CastConj.sinkBottomPast_congr {R R' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {E E' : R ⟶ R'} (h : E = E') :
    CastConj (sinkBottomPast F E).hom (sinkBottomPast F E').hom := by
  subst h; exact CastConj.refl _

/-- **A sink carried past `X ⊙ E` with the carry past `X` a cast** is conjugate to the carry past `E` whiskered by the letter
`U_{y₁} ⊗ (U_{y₂} ⊗ X)` (`sinkBottomPast_comp`, the pasting's associators and the `tlComp₂₁` regrouping casts). -/
theorem CastConj.sinkBottomPast_comp_left {R R' R'' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (X : R ⟶ R') (E : R' ⟶ R'')
    (hX : IsCastIso (sinkBottomPast F X)) :
    CastConj ((𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ X)) ◁ (sinkBottomPast F E).hom) (sinkBottomPast F (X ≫ E)).hom := by
  rw [Cattrace.sinkBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerRightIso_hom]
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)).inv _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_right (CastConj.refl _) ?_
  exact IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight hX _) (IsCastIso.associator _ _ _))

/-- The mirror: a sink carried past `E ⊙ X` with the carry past `X` a cast is the carry past `E` whiskered by `X` on the right. -/
theorem CastConj.sinkBottomPast_comp_right {R R' R'' y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : R ⟶ R') (X : R' ⟶ R'')
    (hX : IsCastIso (sinkBottomPast F X)) :
    CastConj ((sinkBottomPast F E).hom ▷ X) (sinkBottomPast F (E ≫ X)).hom := by
  rw [Cattrace.sinkBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerRightIso_hom]
  refine CastConj.comp_left (IsCast.whiskerRight (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)).inv _) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
  refine CastConj.comp_left (IsCast.whiskerLeft _ hX) ?_
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  exact CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)

/-! ## §3 The two κ-square shapes -/

/-- **Shape S (the jump at the pair, sink version).** κ(w) carries the sink `F` (under the strand `x`) past the slid partner `E`, the
crossing `X` of the slide standing as its own letter before the pair; the side carries `F` past the unslid partner `E' = X ⊙ E`. The two
engine splices are conjugate when the carry past `X` is a cast. -/
theorem CastConj.sinkBottomPast_slide_left (x : B) {R R' R'' y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {X : R ⟶ R'} {E : R' ⟶ R''} {E' : R ⟶ R''} (hE : E' = X ≫ E) (hX : IsCastIso (sinkBottomPast F X))
    (Sa : x ⊗ R'' ⟶ T) :
    CastConj ((𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ X))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E)).hom ▷ Sa ≫ (α_ _ _ _).hom))
      ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E')).hom ▷ Sa ≫ (α_ _ _ _).hom) := by
  subst hE
  exact (CastConj.inner_lift _ Sa (CastConj.tlComp₂₂_whiskerLeft x (CastConj.sinkBottomPast_comp_left F X E hX)).symm).symm

/-- **Shape T (a transposition straddles the pair, sink version).** κ(w) carries `F` past `E₁` with the crossing `Xr` before the pair;
the side carries `F` past `E₂` with the crossing `Xt` after the pair, where `Xr ⊙ E₁ = E₂ ⊙ Xt` (the far interchange) and both carries
past the crossings are casts. -/
theorem CastConj.sinkBottomPast_straddle (x : B) {R₀ R₁ R₂ R₃ y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B)
    {Xr : R₀ ⟶ R₁} {E₁ : R₁ ⟶ R₂} {E₂ : R₀ ⟶ R₃} {Xt : R₃ ⟶ R₂} (hfar : Xr ≫ E₁ = E₂ ≫ Xt)
    (hXr : IsCastIso (sinkBottomPast F Xr)) (hXt : IsCastIso (sinkBottomPast F Xt))
    (tail : x ⊗ R₂ ⟶ T) {rest₀ : x ⊗ R₃ ⟶ T} (hr : rest₀ = (𝟙 x ⊗ₘ Xt) ≫ tail) :
    CastConj ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₂)).hom ▷ rest₀ ≫ (α_ _ _ _).hom)
      ((𝟙 x ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ Xr))) ◁
        ((α_ _ _ _).inv ≫ (tlComp₂₂ x (sinkBottomPast F E₁)).hom ▷ tail ≫ (α_ _ _ _).hom)) := by
  refine CastConj.splice_chain tail rest₀ hr (CastConj.tlComp₂₂_whisker x ?_).symm
  exact (CastConj.sinkBottomPast_comp_right F E₂ Xt hXt).symm.trans
    ((CastConj.sinkBottomPast_congr F hfar).trans (CastConj.sinkBottomPast_comp_left F Xr E₁ hXr))

end SinkCarry

namespace MonoidalBicategory

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ## §4 The crossing exchange -/

/-- The strict objects: an equality of tensor words. -/
macro "sps_objeq" : tactic => `(tactic| first | rfl | simp only [tensorObj_assoc, tensorObj_unit, unit_tensorObj])

/-- The braiding of a block over a tensor product as a rewrite rule (QS.1 `hexR_src_eq_tgt`, the associators casts). -/
theorem braid_tensor_eq (P a b : B) :
    braid P (a ⊗ b) = eqToHom (tensorObj_assoc P a b).symm ≫ (braid P a ⊗ₘ 𝟙 b) ≫ eqToHom (tensorObj_assoc a P b) ≫
      (𝟙 a ⊗ₘ braid P b) ≫ eqToHom (tensorObj_assoc a b P).symm := by
  have h := hexR_src_eq_tgt P a b
  simp only [hexRSrc, hexRTgt, assoc_eqToHom] at h
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at h
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h

/-- **Hexagon merge of two crossing letters**: the block `p₁ ⊗ p₂` crossing `a` and then `b` (rest `T`) is the block crossing `a ⊗ b`. -/
theorem slideBlock_merge (p₁ p₂ a b T : B) :
    slideBlock p₁ p₂ a (b ⊗ T) ≫ (𝟙 a ⊗ₘ slideBlock p₁ p₂ b T) =
      eqToHom (by sps_objeq) ≫ slideBlock p₁ p₂ (a ⊗ b) T ≫ eqToHom (by sps_objeq) := by
  simp only [slideBlock, braid_tensor_eq (p₁ ⊗ p₂) a b, comp_tensorHom_id, id_tensorHom_comp, eqToHom_tensorHom_id,
    id_tensorHom_eqToHom, tensorHom_id_id_assoc, id_tensorHom_id_assoc, assoc_eqToHom, assocInv_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

/-- Three crossing letters of the block `p₁ ⊗ p₂` over `Z`, `y₁`, `y₂` (rest `T`) merge into its crossing over `Z ⊗ (y₁ ⊗ y₂)`. -/
theorem slideBlock_merge₃ (p₁ p₂ Z y₁ y₂ T : B) :
    slideBlock p₁ p₂ Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ (y₂ ⊗ T)) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ T)) =
      eqToHom (by sps_objeq) ≫ slideBlock p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) T ≫ eqToHom (by sps_objeq) := by
  simp only [slideBlock, braid_tensor_eq (p₁ ⊗ p₂) Z (y₁ ⊗ y₂), braid_tensor_eq (p₁ ⊗ p₂) y₁ y₂, comp_tensorHom_id,
    id_tensorHom_comp, eqToHom_tensorHom_id, id_tensorHom_eqToHom, tensorHom_id_id_assoc, id_tensorHom_id_assoc, assoc_eqToHom,
    assocInv_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    DualPair.tensorHom_id_cast (braid (p₁ ⊗ p₂) Z) (show (y₁ ⊗ y₂) ⊗ T = y₁ ⊗ (y₂ ⊗ T) by simp only [tensorObj_assoc])]

/-- `slideBlock_merge₃` with a tail `W` (the rewrite form inside a word). -/
theorem slideBlock_merge₃_tail (p₁ p₂ Z y₁ y₂ T : B) {Q : B} (W : Z ⊗ (y₁ ⊗ (y₂ ⊗ (p₁ ⊗ (p₂ ⊗ T)))) ⟶ Q) :
    slideBlock p₁ p₂ Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ (y₂ ⊗ T)) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ T)) ≫ W =
      eqToHom (by sps_objeq) ≫ slideBlock p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) T ≫ eqToHom (by sps_objeq) ≫ W := by
  simp only [slideBlock, braid_tensor_eq (p₁ ⊗ p₂) Z (y₁ ⊗ y₂), braid_tensor_eq (p₁ ⊗ p₂) y₁ y₂, comp_tensorHom_id,
    id_tensorHom_comp, eqToHom_tensorHom_id, id_tensorHom_eqToHom, tensorHom_id_id_assoc, id_tensorHom_id_assoc, assoc_eqToHom,
    assocInv_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
    DualPair.tensorHom_id_cast (braid (p₁ ⊗ p₂) Z) (show (y₁ ⊗ y₂) ⊗ T = y₁ ⊗ (y₂ ⊗ T) by sps_objeq)]

/-- The block `p₁ ⊗ p₂` over `y₁ ⊗ (y₂ ⊗ Z)` with the crossing of `y₁ ⊗ y₂` over `Z` AFTER it, against the crossing BEFORE the block over
`Z ⊗ (y₁ ⊗ y₂)` (QS.2, `braid_natural_id_fst` at the crossing), all with the rest `T` and in the engine's letters. -/
theorem slideBlock_natural_cross (p₁ p₂ y₁ y₂ Z T : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ slideBlock y₁ y₂ Z T)) ≫ eqToHom (by sps_objeq) ≫
        slideBlock p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) T ≫ eqToHom (by sps_objeq) =
      eqToHom (by sps_objeq) ≫ slideBlock p₁ p₂ (y₁ ⊗ (y₂ ⊗ Z)) T ≫
        eqToHom (by sps_objeq) ≫ slideBlock y₁ y₂ Z (p₁ ⊗ (p₂ ⊗ T)) := by
  set u : y₁ ⊗ (y₂ ⊗ Z) ⟶ Z ⊗ (y₁ ⊗ y₂) := assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z with hu
  have hn := congrArg (fun f => f ⊗ₘ 𝟙 T) (braid_natural_id_fst (X := p₁ ⊗ p₂) u)
  simp only [comp_tensorHom_id] at hn
  have hub : HEq u (braid (y₁ ⊗ y₂) Z) := by rw [hu, assocInv_eqToHom]; exact eqToHom_comp_heq _ _
  have e₁ : p₁ ⊗ (p₂ ⊗ (Z ⊗ (y₁ ⊗ (y₂ ⊗ T)))) = p₁ ⊗ (p₂ ⊗ ((Z ⊗ (y₁ ⊗ y₂)) ⊗ T)) := by sps_objeq
  have e₂ : (Z ⊗ (y₁ ⊗ y₂)) ⊗ (p₁ ⊗ (p₂ ⊗ T)) = Z ⊗ (y₁ ⊗ (y₂ ⊗ (p₁ ⊗ (p₂ ⊗ T)))) := by sps_objeq
  have e₃ : p₁ ⊗ (p₂ ⊗ (y₁ ⊗ (y₂ ⊗ (Z ⊗ T)))) = p₁ ⊗ (p₂ ⊗ ((y₁ ⊗ (y₂ ⊗ Z)) ⊗ T)) := by sps_objeq
  have e₄ : (y₁ ⊗ (y₂ ⊗ Z)) ⊗ (p₁ ⊗ (p₂ ⊗ T)) = y₁ ⊗ (y₂ ⊗ (Z ⊗ (p₁ ⊗ (p₂ ⊗ T)))) := by sps_objeq
  have hL : HEq ((𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ slideBlock y₁ y₂ Z T)) ≫ eqToHom e₁ ≫ slideBlock p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) T ≫ eqToHom e₂)
      (((𝟙 (p₁ ⊗ p₂) ⊗ₘ u) ⊗ₘ 𝟙 T) ≫ (braid (p₁ ⊗ p₂) (Z ⊗ (y₁ ⊗ y₂)) ⊗ₘ 𝟙 T)) :=
    heq_comp_congr (by sps_objeq) (by sps_objeq) (by sps_objeq)
      ((((heq_id_tensorHom_congr p₁ (by sps_objeq) (by sps_objeq)
          (heq_id_tensorHom_congr p₂ (by sps_objeq) (by sps_objeq)
            (heq_slideBlock y₁ y₂ Z T))).trans (heq_id_id_tensorHom p₁ p₂ (braid (y₁ ⊗ y₂) Z ⊗ₘ 𝟙 T)).symm).trans
          (heq_tensorHom_assoc (𝟙 (p₁ ⊗ p₂)) (braid (y₁ ⊗ y₂) Z) (𝟙 T)).symm).trans
        (heq_tensorHom_id_congr (by sps_objeq) (by sps_objeq)
          (heq_id_tensorHom_congr (p₁ ⊗ p₂) (by sps_objeq) (by sps_objeq) hub.symm) T))
      ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (heq_slideBlock p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) T)))
  have hR : HEq (eqToHom e₃ ≫ slideBlock p₁ p₂ (y₁ ⊗ (y₂ ⊗ Z)) T ≫ eqToHom e₄ ≫ slideBlock y₁ y₂ Z (p₁ ⊗ (p₂ ⊗ T)))
      ((braid (p₁ ⊗ p₂) (y₁ ⊗ (y₂ ⊗ Z)) ⊗ₘ 𝟙 T) ≫ ((u ⊗ₘ 𝟙 (p₁ ⊗ p₂)) ⊗ₘ 𝟙 T)) := by
    refine (eqToHom_comp_heq _ _).trans ?_
    refine heq_comp_congr (by sps_objeq) (by sps_objeq) (by sps_objeq)
      (heq_slideBlock p₁ p₂ (y₁ ⊗ (y₂ ⊗ Z)) T) ?_
    refine (eqToHom_comp_heq _ _).trans ?_
    refine (heq_slideBlock y₁ y₂ Z (p₁ ⊗ (p₂ ⊗ T))).trans ?_
    refine HEq.trans ?_ (heq_tensorHom_id_id u (p₁ ⊗ p₂) T).symm
    exact (heq_tensorHom_congr (braid (y₁ ⊗ y₂) Z) (tensorObj_assoc p₁ p₂ T).symm (tensorObj_assoc p₁ p₂ T).symm
      (heq_id (tensorObj_assoc p₁ p₂ T).symm)).trans
      (heq_tensorHom_id_congr (by sps_objeq) (by sps_objeq) hub.symm ((p₁ ⊗ p₂) ⊗ T))
  exact eq_of_heq (hL.trans ((heq_of_eq hn).trans hR.symm))

/-- **Two crossings exchange**: the crossing of `y₁ ⊗ y₂` over `Z` followed by the block `p₁ ⊗ p₂` crossing `Z`, `y₁`, `y₂`, against the
block crossing `y₁`, `y₂`, `Z` followed by the crossing of `y₁ ⊗ y₂` over `Z` (two hexagon merges each side and QS.2). -/
theorem slideBlock_exchange (p₁ p₂ y₁ y₂ Z T : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ slideBlock y₁ y₂ Z T)) ≫ slideBlock p₁ p₂ Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ (y₂ ⊗ T)) ≫
        (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ T)) =
      slideBlock p₁ p₂ y₁ (y₂ ⊗ (Z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ (Z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ slideBlock p₁ p₂ Z T)) ≫
        slideBlock y₁ y₂ Z (p₁ ⊗ (p₂ ⊗ T)) := by
  rw [slideBlock_merge₃ p₁ p₂ Z y₁ y₂ T, slideBlock_merge₃_tail p₁ p₂ y₁ y₂ Z T]
  exact slideBlock_natural_cross p₁ p₂ y₁ y₂ Z T

/-- `slideBlock_exchange` with a tail `W`. -/
theorem slideBlock_exchange_tail (p₁ p₂ y₁ y₂ Z T : B) {Q : B} (W : Z ⊗ (y₁ ⊗ (y₂ ⊗ (p₁ ⊗ (p₂ ⊗ T)))) ⟶ Q) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ slideBlock y₁ y₂ Z T)) ≫ slideBlock p₁ p₂ Z (y₁ ⊗ (y₂ ⊗ T)) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ (y₂ ⊗ T)) ≫
        (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ T)) ≫ W =
      slideBlock p₁ p₂ y₁ (y₂ ⊗ (Z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ (Z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ slideBlock p₁ p₂ Z T)) ≫
        slideBlock y₁ y₂ Z (p₁ ⊗ (p₂ ⊗ T)) ≫ W := by
  have h := congrArg (fun f => f ≫ W) (slideBlock_exchange p₁ p₂ y₁ y₂ Z T)
  simpa only [Category.assoc] using h

/-- `slideBlock_exchange` left-nested (the shape of a merged prefix). -/
theorem slideBlock_exchange_left (p₁ p₂ y₁ y₂ Z T : B) :
    (((𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ slideBlock y₁ y₂ Z T)) ≫ slideBlock p₁ p₂ Z (y₁ ⊗ (y₂ ⊗ T))) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ (y₂ ⊗ T))) ≫
        (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ T)) =
      ((slideBlock p₁ p₂ y₁ (y₂ ⊗ (Z ⊗ T)) ≫ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ (Z ⊗ T))) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ slideBlock p₁ p₂ Z T))) ≫
        slideBlock y₁ y₂ Z (p₁ ⊗ (p₂ ⊗ T)) := by
  simpa only [Category.assoc] using slideBlock_exchange p₁ p₂ y₁ y₂ Z T

/-! ## §5 The exchange at the top of the word, and the pair's jump over a crossed block -/

/-- **Hexagon merge of three crossing letters, the last at the top**: the block `p₁ ⊗ p₂` crossing `Z`, `y₁`, `y₂` with nothing below
is the top crossing `a^• ⊙ b` of the block over `Z ⊗ (y₁ ⊗ y₂)` (the associators casts); `slideBlock_merge₃` with an empty rest. -/
theorem slideBlock_merge₃_top (p₁ p₂ Z y₁ y₂ : B) :
    slideBlock p₁ p₂ Z (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ y₂) ≫
        (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (assocInv p₁ p₂ y₂ ≫ braid (p₁ ⊗ p₂) y₂))) =
      assocInv p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) ≫ braid (p₁ ⊗ p₂) (Z ⊗ (y₁ ⊗ y₂)) ≫ eqToHom (by sps_objeq) := by
  simp only [slideBlock, braid_tensor_eq (p₁ ⊗ p₂) Z (y₁ ⊗ y₂), braid_tensor_eq (p₁ ⊗ p₂) y₁ y₂, id_tensorHom_comp,
    id_tensorHom_eqToHom, assoc_eqToHom, assocInv_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id]

/-- `slideBlock_merge₃_top` with a tail `W`. -/
theorem slideBlock_merge₃_top_tail (p₁ p₂ Z y₁ y₂ : B) {Q : B} (W : Z ⊗ (y₁ ⊗ (y₂ ⊗ (p₁ ⊗ p₂))) ⟶ Q) :
    slideBlock p₁ p₂ Z (y₁ ⊗ y₂) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ y₂) ≫
        (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (assocInv p₁ p₂ y₂ ≫ braid (p₁ ⊗ p₂) y₂))) ≫ W =
      assocInv p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) ≫ braid (p₁ ⊗ p₂) (Z ⊗ (y₁ ⊗ y₂)) ≫ eqToHom (by sps_objeq) ≫ W := by
  have h := congrArg (fun f => f ≫ W) (slideBlock_merge₃_top p₁ p₂ Z y₁ y₂)
  simpa only [Category.assoc] using h

/-- The block `p₁ ⊗ p₂` over `y₁ ⊗ (y₂ ⊗ Z)` with the crossing of `y₁ ⊗ y₂` over `Z` AFTER it, against the crossing BEFORE the block
over `Z ⊗ (y₁ ⊗ y₂)`, with nothing below the three strands (QS.2 `braid_natural_id_fst` at the top crossing `a^• ⊙ b`); the top twin of
`slideBlock_natural_cross`. -/
theorem slideBlock_natural_cross_top (p₁ p₂ y₁ y₂ Z : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z))) ≫ assocInv p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)) ≫
        braid (p₁ ⊗ p₂) (Z ⊗ (y₁ ⊗ y₂)) ≫ eqToHom (by sps_objeq) =
      assocInv p₁ p₂ (y₁ ⊗ (y₂ ⊗ Z)) ≫ braid (p₁ ⊗ p₂) (y₁ ⊗ (y₂ ⊗ Z)) ≫ eqToHom (by sps_objeq) ≫
        slideBlock y₁ y₂ Z (p₁ ⊗ p₂) := by
  set u : y₁ ⊗ (y₂ ⊗ Z) ⟶ Z ⊗ (y₁ ⊗ y₂) := assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z with hu
  have hn := braid_natural_id_fst (X := p₁ ⊗ p₂) u
  have hub : HEq u (braid (y₁ ⊗ y₂) Z) := by rw [hu, assocInv_eqToHom]; exact eqToHom_comp_heq _ _
  have e₂ : (Z ⊗ (y₁ ⊗ y₂)) ⊗ (p₁ ⊗ p₂) = Z ⊗ (y₁ ⊗ (y₂ ⊗ (p₁ ⊗ p₂))) := by sps_objeq
  have e₄ : (y₁ ⊗ (y₂ ⊗ Z)) ⊗ (p₁ ⊗ p₂) = y₁ ⊗ (y₂ ⊗ (Z ⊗ (p₁ ⊗ p₂))) := by sps_objeq
  rw [assocInv_eqToHom p₁ p₂ (Z ⊗ (y₁ ⊗ y₂)), assocInv_eqToHom p₁ p₂ (y₁ ⊗ (y₂ ⊗ Z))]
  have hL : HEq ((𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ u)) ≫ eqToHom (tensorObj_assoc p₁ p₂ (Z ⊗ (y₁ ⊗ y₂))).symm ≫
        braid (p₁ ⊗ p₂) (Z ⊗ (y₁ ⊗ y₂)) ≫ eqToHom e₂)
      ((𝟙 (p₁ ⊗ p₂) ⊗ₘ u) ≫ braid (p₁ ⊗ p₂) (Z ⊗ (y₁ ⊗ y₂))) :=
    heq_comp_congr (by sps_objeq) (by sps_objeq) (by sps_objeq) (heq_id_id_tensorHom p₁ p₂ u).symm
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have hR : HEq (eqToHom (tensorObj_assoc p₁ p₂ (y₁ ⊗ (y₂ ⊗ Z))).symm ≫ braid (p₁ ⊗ p₂) (y₁ ⊗ (y₂ ⊗ Z)) ≫ eqToHom e₄ ≫
        slideBlock y₁ y₂ Z (p₁ ⊗ p₂))
      (braid (p₁ ⊗ p₂) (y₁ ⊗ (y₂ ⊗ Z)) ≫ (u ⊗ₘ 𝟙 (p₁ ⊗ p₂))) :=
    (eqToHom_comp_heq _ _).trans (heq_comp_congr rfl rfl (by sps_objeq) HEq.rfl
      ((eqToHom_comp_heq _ _).trans ((heq_slideBlock y₁ y₂ Z (p₁ ⊗ p₂)).trans
        (heq_tensorHom_id_congr (by sps_objeq) rfl hub.symm (p₁ ⊗ p₂)))))
  exact eq_of_heq (hL.trans ((heq_of_eq hn).trans hR.symm))

/-- **Two crossings exchange at the top**: the top crossing of `y₁ ⊗ y₂` over `Z` followed by the block `p₁ ⊗ p₂` crossing `Z`, `y₁`,
`y₂`, against the block crossing `y₁`, `y₂`, `Z` followed by the crossing of `y₁ ⊗ y₂` over `Z` (now with the block below), with nothing
below the five strands: `slideBlock_exchange` at the top of the word (two top hexagon merges and QS.2). -/
theorem slideBlock_exchange_top (p₁ p₂ y₁ y₂ Z : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (assocInv y₁ y₂ Z ≫ braid (y₁ ⊗ y₂) Z))) ≫ slideBlock p₁ p₂ Z (y₁ ⊗ y₂) ≫
        (𝟙 Z ⊗ₘ slideBlock p₁ p₂ y₁ y₂) ≫ (𝟙 Z ⊗ₘ (𝟙 y₁ ⊗ₘ (assocInv p₁ p₂ y₂ ≫ braid (p₁ ⊗ p₂) y₂))) =
      slideBlock p₁ p₂ y₁ (y₂ ⊗ Z) ≫ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ Z) ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (assocInv p₁ p₂ Z ≫ braid (p₁ ⊗ p₂) Z))) ≫ slideBlock y₁ y₂ Z (p₁ ⊗ p₂) := by
  rw [slideBlock_merge₃_top p₁ p₂ Z y₁ y₂, slideBlock_merge₃_top_tail p₁ p₂ y₁ y₂ Z]
  exact slideBlock_natural_cross_top p₁ p₂ y₁ y₂ Z

/-- **The pair's jump over a crossed block**: the pair `p₁ ⊗ p₂` crossing `Z`, `V`, `y₁`, `y₂` after the pair `y₁ ⊗ y₂` has crossed `Z`
and `V` (the last crossing at the top), against the pair crossing `y₁`, `y₂`, `Z`, `V` first and `y₁ ⊗ y₂` crossing `Z`, `V` after it
(now with the pair below). The exchanges `slideBlock_exchange_top`, `slideBlock_exchange` and the far interchanges, read in the flat
spelling of the letters. -/
theorem slideBlock_exchange_block (p₁ p₂ y₁ y₂ Z V : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ slideBlock y₁ y₂ Z V)) ≫ (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ V ≫ braid (y₁ ⊗ y₂) V)))) ≫
        slideBlock p₁ p₂ Z (V ⊗ (y₁ ⊗ y₂)) ≫ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ V (y₁ ⊗ y₂)) ≫
        (𝟙 Z ⊗ₘ (𝟙 V ⊗ₘ slideBlock p₁ p₂ y₁ y₂)) ≫ (𝟙 Z ⊗ₘ (𝟙 V ⊗ₘ (𝟙 y₁ ⊗ₘ (assocInv p₁ p₂ y₂ ≫ braid (p₁ ⊗ p₂) y₂)))) =
      slideBlock p₁ p₂ y₁ (y₂ ⊗ (Z ⊗ V)) ≫ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ (Z ⊗ V)) ≫ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ slideBlock p₁ p₂ Z V)) ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ (assocInv p₁ p₂ V ≫ braid (p₁ ⊗ p₂) V)))) ≫ slideBlock y₁ y₂ Z (V ⊗ (p₁ ⊗ p₂)) ≫
        (𝟙 Z ⊗ₘ slideBlock y₁ y₂ V (p₁ ⊗ p₂)) := by
  -- the top crossing `y₁ y₂ ∣ V` past the pair's crossing of `Z` (far), the top exchange under `Z`, the exchange with the rest `V`,
  -- the pair's top crossing of `V` past the crossing `y₁ y₂ ∣ Z` (far)
  have e₁ := @slideBlock_far_tail _ _ _ p₁ p₂ Z _ _ (assocInv y₁ y₂ V ≫ braid (y₁ ⊗ y₂) V)
  have e₂ := congrArg (𝟙 Z ⊗ₘ ·) (slideBlock_exchange_top p₁ p₂ y₁ y₂ V)
  have e₃ := @slideBlock_exchange_tail _ _ _ p₁ p₂ y₁ y₂ Z V
  have e₄ := @slideBlock_far_tail _ _ _ y₁ y₂ Z _ _ (assocInv p₁ p₂ V ≫ braid (p₁ ⊗ p₂) V)
  simp only [slideBlock, id_tensorHom_comp, Category.assoc] at e₁ e₂ e₃ e₄ ⊢
  rw [← e₁, e₂, e₃, e₄]

/-- `slideBlock_exchange_block` after the pair's jump over one more strand `w` above the block: the pair `p₁ ⊗ p₂` crossing `w`, `Z`,
`V`, `y₁`, `y₂` after `y₁ ⊗ y₂` has crossed `Z` and `V` (at the top), against the pair crossing `w`, `y₁`, `y₂`, `Z`, `V` first and
`y₁ ⊗ y₂` crossing `Z`, `V` after it (the KIND-DIFF prefix of J1's S2 `Lcj1w2Step81`, head 3). -/
theorem slideBlock_exchange_block_jump (p₁ p₂ w y₁ y₂ Z V : B) :
    (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 w ⊗ₘ slideBlock y₁ y₂ Z V))) ≫
        (𝟙 p₁ ⊗ₘ (𝟙 p₂ ⊗ₘ (𝟙 w ⊗ₘ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ V ≫ braid (y₁ ⊗ y₂) V))))) ≫
        slideBlock p₁ p₂ w (Z ⊗ (V ⊗ (y₁ ⊗ y₂))) ≫ (𝟙 w ⊗ₘ slideBlock p₁ p₂ Z (V ⊗ (y₁ ⊗ y₂))) ≫
        (𝟙 w ⊗ₘ (𝟙 Z ⊗ₘ slideBlock p₁ p₂ V (y₁ ⊗ y₂))) ≫ (𝟙 w ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 V ⊗ₘ slideBlock p₁ p₂ y₁ y₂))) ≫
        (𝟙 w ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 V ⊗ₘ (𝟙 y₁ ⊗ₘ (assocInv p₁ p₂ y₂ ≫ braid (p₁ ⊗ p₂) y₂))))) =
      slideBlock p₁ p₂ w (y₁ ⊗ (y₂ ⊗ (Z ⊗ V))) ≫ (𝟙 w ⊗ₘ slideBlock p₁ p₂ y₁ (y₂ ⊗ (Z ⊗ V))) ≫
        (𝟙 w ⊗ₘ (𝟙 y₁ ⊗ₘ slideBlock p₁ p₂ y₂ (Z ⊗ V))) ≫ (𝟙 w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ slideBlock p₁ p₂ Z V))) ≫
        (𝟙 w ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ (assocInv p₁ p₂ V ≫ braid (p₁ ⊗ p₂) V))))) ≫
        (𝟙 w ⊗ₘ slideBlock y₁ y₂ Z (V ⊗ (p₁ ⊗ p₂))) ≫ (𝟙 w ⊗ₘ (𝟙 Z ⊗ₘ slideBlock y₁ y₂ V (p₁ ⊗ p₂))) := by
  have e₁ := @slideBlock_far_tail _ _ _ p₁ p₂ w _ _ (𝟙 Z ⊗ₘ (assocInv y₁ y₂ V ≫ braid (y₁ ⊗ y₂) V))
  have e₂ := @slideBlock_far_tail _ _ _ p₁ p₂ w _ _ (slideBlock y₁ y₂ Z V)
  have e₃ := congrArg (𝟙 w ⊗ₘ ·) (slideBlock_exchange_block p₁ p₂ y₁ y₂ Z V)
  simp only [slideBlock, id_tensorHom_comp, Category.assoc] at e₁ e₂ e₃ ⊢
  rw [← e₁, ← e₂, e₃]

end MonoidalBicategory

end Cattrace
