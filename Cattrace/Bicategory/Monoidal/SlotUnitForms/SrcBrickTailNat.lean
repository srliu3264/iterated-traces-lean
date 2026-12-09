import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkBrickStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# The W-bundle source brick is natural in its tail (part `SlotUnitForms.SrcBrickTailNat`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G2, 2026-10-26, for the side-B walk block `g1eBSq36Blk331`:
the source brick `E*_8` crossing `s6` with the long tail against the tail events `E_6 ⊙ E_d` below it). The W-bundle source
brick `srcAcrossWg S Z₁ Zr W T` (BrickSlideNat; G4's `srcAcrossW d Z₁ Zr W T` at `S := d.evDual`) carries the source `S`,
right-inserted beside the strand `W`, across the crossing of the pair `Z₁ Zr` over `W`. Here it is shown natural in **its
tail `T`**, along `e : T ⟶ T'`: its two instances satisfy the modification axiom from the transport of `e` through the five
letters of the plain crossing pasted with the carry of `U_{Z₁} ⊗ (U_{Zr} ⊗ e)` past the source under `U_W ⊗ −`, to the carry
of `e` past the source under `U_{Z₁} ⊗ (U_{Zr} ⊗ (U_W ⊗ −))` pasted with the transport through the seven letters of the
bundle crossing `bundleCrossW Z₁ Zr W z₁ z₂ T` — the `Word.transport`-shaped pastings of G4's walk (letterwise identities
on the pair `Z₁ Zr` and on the bundle `W z₁ z₂`, the tail event `e`). The twin of `SinkBrickStrandNat` for the source
brick, restricted to the tail: the strand `W` is idle (its square is the swap `(srcSwapR S W)⁻¹` of the right-inserted
source with `U_W`), since the regroupings of the source onto `W` have only their tail naturality in the library
(`srcRegroupR_isModif_rest`, `srcRegroupRInv_isModif_rest`). Letter by letter with `IsModif.compNatPaste`, as there.

* `srcSwapR_sq_symm`: the inverted swap square of `srcRegroupRInv_isModif_rest` is `⊗` at `((srcSwapR S W)⁻¹, idNat e)`;
* `tlComp₂₁₂_hom_eq`: `tlComp₂₁` twice as the inverse of `tlComp₁₂` twice;
* `srcBottomPast_isModif_square`: the source carry is natural in the passed event along a square (the twin of
  `sinkBottomPast_isModif_square`);
* `srcAcrossW1g_isModif_tail`, `srcAcrossW7g_isModif_tail`: the two end cells of the brick;
* `srcAcrossWg_isModif_tail`: **the brick is natural in its tail**.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Letters

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The swap square of the right-inserted source along a tail event, inverted, is `⊗` at the squares
`(srcSwapR S W)⁻¹` and `idNat t`. -/
theorem srcSwapR_sq_symm {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (W : B) {T T' : B} (t : T ⟶ T') :
    (postNat (tensorFun B) (Iso.prod (srcSwapR S W) (λ_ t ≪≫ (ρ_ t).symm) :
        (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t) ≅ (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T'))).symm =
      postNat (tensorFun B) (Iso.prod (srcSwapR S W).symm (idNat t) :
        (𝟙 W ×ₘ t) ≫ (srcAtR S W ×ₘ 𝟙 T') ≅ (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ t)) := by
  rw [postNat_symm']
  rfl

/-- `tlComp₂₁` twice on a two-into-one rewriting, as the inverse of `tlComp₁₂` twice on its inverse. -/
theorem tlComp₂₁₂_hom_eq (X Y : B) {P Q R : B} {a : P ⟶ Q} {b : Q ⟶ R} {c : P ⟶ R} (k : a ≫ b ≅ c) :
    (tlComp₂₁ X (tlComp₂₁ Y k)).hom = (tlComp₁₂ X (tlComp₁₂ Y k.symm)).inv := by
  simp only [tlComp₂₁, tlComp₁₂, tlWhisk_symm, tlWhisk_trans, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv]

end Letters

section EndCells

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **Letter 1 of the W-bundle source brick is natural in its tail**: along `e : T ⟶ T'`, the instances of `srcAcrossW1g`
satisfy the axiom from the transport of `(U ⊗ (U ⊗ (U_W ⊗ srcAt S T))) ⊙ ((U ⊗ (U ⊗ Φ•)) ⊙ a•)` (the source's carry under
`U_{Z₁} ⊗ (U_{Zr} ⊗ (U_W ⊗ −))`, the letterwise naturality of `Φ•` under the pair, `a•_{(U,U,(U_W⊗(U⊗U))⊗e)}`) to the
transport of `a• ⊙ ((U_{Z₁} ⊗ U_{Zr}) ⊗ (srcAtR S W ⊗ U_T))` (`a•_{(U,U,U_W⊗e)}`, then the pair square `pairNat` beside
the swap `(srcSwapR S W)⁻¹` and `idNat e`). Factor by factor: `srcRegroupRInv_isModif_rest` under the two whiskers
(`IsModif.tlComp₁₂`, read backwards), the associator, the letter `a•` at `(idNat U, idNat U, swap ⊗ idNat e)`
(`assocInvNat_interchange₃`). -/
theorem srcAcrossW1g_isModif_tail {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W : B) {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Zr) (whiskerNatLeft (𝟙 W) (srcBottomPast S e))))
        (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Zr)
            (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) e)) (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) e))))
          (assocInvNat (𝟙 Z₁) (𝟙 Zr) ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ⊗ₘ e))))
      (compNat (assocInvNat (𝟙 Z₁) (𝟙 Zr) (𝟙 W ⊗ₘ e))
        (postNat (tensorFun B) (Iso.prod (pairNat Z₁ Zr)
          (postNat (tensorFun B) (Iso.prod (srcSwapR S W).symm (idNat e))))))
      (srcAcrossW1g S Z₁ Zr W T').hom (srcAcrossW1g S Z₁ Zr W T).hom := by
  have hReg := srcRegroupRInv_isModif_rest S W e
  rw [srcSwapR_sq_symm] at hReg
  have hL := IsModif.tlComp₁₂ Z₁ (IsModif.tlComp₁₂ Zr hReg)
  simp only [tlComp₂₂_eq_whiskerNatLeft] at hL
  have hL' := IsModif.symm (θ := tlComp₁₂ Z₁ (tlComp₁₂ Zr (srcRegroupRInv S W T')))
    (θ' := tlComp₁₂ Z₁ (tlComp₁₂ Zr (srcRegroupRInv S W T))) hL
  have hA := assocInvNat_interchange₃ (idNat (𝟙 Z₁)) (idNat (𝟙 Zr))
    (postNat (tensorFun B) (Iso.prod (srcSwapR S W).symm (idNat e) :
      (𝟙 W ×ₘ e) ≫ (srcAtR S W ×ₘ 𝟙 T') ≅ (srcAtR S W ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ e)))
  unfold srcAcrossW1g
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, tlComp₂₁₂_hom_eq, Iso.symm_symm_eq]
  exact (IsModif.associator_inv _ _ _).comp ((hL'.whiskerRight _).comp hA)

end EndCells

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- **The source carry is natural in the passed event along a square** (the twin of `sinkBottomPast_isModif_square`):
for a square `m : x ⊙ E₂ ≅ E₁ ⊙ y` of events on the rest, the inverse carries satisfy the modification axiom from the
pasting of the carry past `x` with `m` under the pair to the pasting of `m` with the carry past `y`
(`srcBottomPast_swap` read as an axiom). -/
theorem srcBottomPast_isModif_square {z₁ z₂ R R₁ R₂ R₂' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {x : R ⟶ R₁}
    {E₂ : R₁ ⟶ R₂'} {E₁ : R ⟶ R₂} {y : R₂ ⟶ R₂'} (m : x ≫ E₂ ≅ E₁ ≫ y) :
    IsModif (compNat (srcBottomPast S x) (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) m)))
      (compNat m (srcBottomPast S y))
      (srcBottomPast S E₂).inv (srcBottomPast S E₁).inv := by
  have h := srcBottomPast_swap S m
  simp only [tlComp₂₂_eq_whiskerNatLeft, squarePaste_hom, Category.assoc] at h
  have h' := congrArg (fun z => (α_ _ _ _).inv ≫ z ≫ (α_ _ _ _).inv) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  unfold IsModif
  simp only [compNat_hom, Category.assoc]
  rw [← cancel_epi (x ◁ (srcBottomPast S E₂).hom),
    ← cancel_mono ((srcBottomPast S E₁).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ y)))]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight, Category.comp_id]
  exact h'

/-- **The last letter of the W-bundle source brick is natural in its tail**: along `e`, the instances of `srcAcrossW7g`
satisfy the axiom from the transport of `(srcAtR S W ⊗ (UU ⊗ U_T)) ⊙ a ⊙ (U_W ⊗ (a ⊙ (U ⊗ (U ⊗ a))))` (the swap
`(srcSwapR S W)⁻¹` beside the pair square and `idNat e`, then the letters `a` of the re-nesting at the idle bundle) to the
transport of `(U_W ⊗ a) ⊙ (U_W ⊗ srcAt S (Z₁ ⊗ (Zr ⊗ T)))` (`U_W ⊗ a_{(U,U,e)}`, then the source's carry past
`U ⊗ (U ⊗ e)` under `U_W ⊗ −`). Factor by factor: the unit constraint (`pairNat_mapId_isModif`, `IsModif.mapId`), the
tensorator (`tensorLeftComp_inv_isModif`), the associators, `srcRegroupR_isModif_rest` read backwards (its squares in the
letterwise form of `srcRegroupR_hex_src_eq`, `nestNat_conj`), `srcBottomPast_isModif_square` under `U_W ⊗ −`
(`IsModif.tlComp₂₂`). -/
theorem srcAcrossW7g_isModif_tail {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W : B) {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (srcSwapR S W).symm
          (postNat (tensorFun B) (Iso.prod (pairNat Z₁ Zr) (idNat e)))))
        (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
          (whiskerNatLeft (𝟙 W) (compNat (assocNat (𝟙 z₁) (𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
            (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) (assocNat (𝟙 Z₁) (𝟙 Zr) e)))))))
      (compNat (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Zr) e))
        (whiskerNatLeft (𝟙 W) (srcBottomPast S (𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ e)))))
      (srcAcrossW7g S Z₁ Zr W T').hom (srcAcrossW7g S Z₁ Zr W T).hom := by
  -- the unit constraint `(U_{Z₁} ⊗ U_{Zr}) ⊗ U_T ≅ U_{(Z₁⊗Zr)⊗T}` on the pair square and the tail event
  have hU : IsModif (postNat (tensorFun B) (Iso.prod (pairNat Z₁ Zr) (idNat e))) (idNat ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
      (tensorIdLeft Z₁ Zr (𝟙 T') ≪≫ (tensorFun B).mapId (Z₁ ⊗ Zr, T')).hom
      (tensorIdLeft Z₁ Zr (𝟙 T) ≪≫ (tensorFun B).mapId (Z₁ ⊗ Zr, T)).hom := by
    have h₂ := IsModif.mapId (tensorFun B) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ×ₘ e)
    rw [idNat_prod] at h₂
    exact (IsModif.map₂ (tensorFun B) ((pairNat_mapId_isModif Z₁ Zr).prod (IsModif.id (idNat e)))).comp h₂
  have hF1 := (IsModif.map₂ (tensorFun B) ((IsModif.id (srcSwapR S W).symm).prod hU)).whiskerRight
    (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
      (whiskerNatLeft (𝟙 W) (compNat (assocNat (𝟙 z₁) (𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
        (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) (assocNat (𝟙 Z₁) (𝟙 Zr) e))))))
  have hF2 := IsModif.whiskerLeft
    (postNat (tensorFun B) (Iso.prod (srcSwapR S W).symm (idNat ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e)) :
      (𝟙 W ×ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e)) ≫ (srcAtR S W ×ₘ 𝟙 ((Z₁ ⊗ Zr) ⊗ T')) ≅
        (srcAtR S W ×ₘ 𝟙 ((Z₁ ⊗ Zr) ⊗ T)) ≫ ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ×ₘ ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))))
    ((IsModif.whiskerLeft (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
      (tensorLeftComp_inv_isModif W (assocNat (𝟙 z₁) (𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
        (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) (assocNat (𝟙 Z₁) (𝟙 Zr) e))))).comp
      (IsModif.associator_inv _ _ _))
  have hReg := srcRegroupR_isModif_rest S W ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e)
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroupR_hex_src_eq, srcSwapR_sq_symm] at hReg
  have hF4 := (IsModif.symm (θ := srcRegroupR S W ((Z₁ ⊗ Zr) ⊗ T')) (θ' := srcRegroupR S W ((Z₁ ⊗ Zr) ⊗ T))
    hReg).whiskerRight
    (whiskerNatLeft (𝟙 W) (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) (assocNat (𝟙 Z₁) (𝟙 Zr) e))))
  have hF5 := IsModif.tlComp₂₂ W (θ := (srcBottomPast S (assoc Z₁ Zr T')).symm)
    (θ' := (srcBottomPast S (assoc Z₁ Zr T)).symm) (srcBottomPast_isModif_square S (assocNat (𝟙 Z₁) (𝟙 Zr) e))
  simp only [tlComp₂₂_eq_whiskerNatLeft] at hF5
  unfold srcAcrossW7g
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, tlComp₂₂_eq_whiskerNatLeft]
  exact hF1.comp (hF2.comp ((IsModif.associator_inv _ _ _).comp (hF4.comp hF5)))


/-- **The W-bundle source brick is a modification in its tail.** Along `e : T ⟶ T'`, the instances of `srcAcrossWg S Z₁ Zr W`
satisfy the modification axiom from the transport of the crossing-first word (the transports of the five letters of the
plain crossing `slideCrossW Z₁ Zr W T`, pasted as the word is bracketed, then the source's carry past `U ⊗ (U ⊗ e)` under
`U_W ⊗ −`) to the transport of the source-first word (the source's carry past `e` under `U_{Z₁} ⊗ (U_{Zr} ⊗ (U_W ⊗ −))`,
then the transports of the seven letters of the bundle crossing `bundleCrossW Z₁ Zr W z₁ z₂ T`) — the `Word.transport`-shaped
pastings G4's walk generates, the pair `Z₁ Zr` and the bundle `W z₁ z₂` idle. Letter by letter (`IsModif.compNatPaste`):
`srcAcrossW1g_isModif_tail`, the letters `a•`, `b ⊗ U`, `a` at the pair square, the swap of the right-inserted source and
the tail (`assocInvNat_interchange₃`, `braidNat_interchange₃`, `assocNat_interchange₃`), `srcAcrossW7g_isModif_tail`; the
brick is `srcAcrossCore` of its end cells, read backwards. -/
theorem srcAcrossWg_isModif_tail {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (Z₁ Zr W : B) {T T' : B} (e : T ⟶ T') :
    IsModif
      (compNat
        (compNat (compNat (compNat (assocInvNat (𝟙 Z₁) (𝟙 Zr) (𝟙 W ⊗ₘ e)) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (𝟙 W) e))
            (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (𝟙 W)) e))
          (compNat (assocNat (𝟙 W) (𝟙 Z₁ ⊗ₘ 𝟙 Zr) e) (whiskerNatLeft (𝟙 W) (assocNat (𝟙 Z₁) (𝟙 Zr) e))))
        (whiskerNatLeft (𝟙 W) (srcBottomPast S (𝟙 Z₁ ⊗ₘ (𝟙 Zr ⊗ₘ e)))))
      (compNat (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Zr) (whiskerNatLeft (𝟙 W) (srcBottomPast S e))))
        (compNat (compNat (compNat (compNat
            (whiskerNatLeft (𝟙 Z₁) (whiskerNatLeft (𝟙 Zr)
              (compNat (whiskerNatLeft (𝟙 W) (assocInvNat (𝟙 z₁) (𝟙 z₂) e)) (assocInvNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) e))))
            (assocInvNat (𝟙 Z₁) (𝟙 Zr) ((𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) ⊗ₘ e)))
          (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) e))
          (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂))) e))
          (compNat (assocNat (𝟙 W ⊗ₘ (𝟙 z₁ ⊗ₘ 𝟙 z₂)) (𝟙 Z₁ ⊗ₘ 𝟙 Zr) e)
            (compNat (assocNat (𝟙 W) (𝟙 z₁ ⊗ₘ 𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
              (whiskerNatLeft (𝟙 W) (compNat (assocNat (𝟙 z₁) (𝟙 z₂) ((𝟙 Z₁ ⊗ₘ 𝟙 Zr) ⊗ₘ e))
                (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) (assocNat (𝟙 Z₁) (𝟙 Zr) e)))))))))
      (srcAcrossWg S Z₁ Zr W T').hom (srcAcrossWg S Z₁ Zr W T).hom := by
  have h := IsModif.compNatPaste
    (IsModif.compNatPaste
      (IsModif.compNatPaste (srcAcrossW1g_isModif_tail S Z₁ Zr W e)
        (assocInvNat_interchange₃ (pairNat Z₁ Zr) (srcSwapR S W).symm (idNat e)))
      (braidNat_interchange₃ (pairNat Z₁ Zr) (srcSwapR S W).symm e))
    (IsModif.compNatPaste (assocNat_interchange₃ (srcSwapR S W).symm (pairNat Z₁ Zr) (idNat e))
      (srcAcrossW7g_isModif_tail S Z₁ Zr W e))
  unfold srcAcrossWg srcAcrossCore
  simp only [Iso.symm_hom]
  exact IsModif.symm
    (θ := compNat
        (compNat (compNat (srcAcrossW1g S Z₁ Zr W T') (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (srcAtR S W) (𝟙 T')))
          (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (srcAtR S W)) (𝟙 T')))
        (compNat (assocNat (srcAtR S W) (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (𝟙 T')) (srcAcrossW7g S Z₁ Zr W T')))
    (θ' := compNat
        (compNat (compNat (srcAcrossW1g S Z₁ Zr W T) (assocInvNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (srcAtR S W) (𝟙 T)))
          (whiskerNatRight (braidNat (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (srcAtR S W)) (𝟙 T)))
        (compNat (assocNat (srcAtR S W) (𝟙 Z₁ ⊗ₘ 𝟙 Zr) (𝟙 T)) (srcAcrossW7g S Z₁ Zr W T))) h

end Braided

end MonoidalBicategory

end Cattrace
