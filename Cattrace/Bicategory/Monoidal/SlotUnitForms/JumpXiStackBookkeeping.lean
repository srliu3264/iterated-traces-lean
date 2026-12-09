import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStageIII
import Cattrace.Bicategory.Monoidal.SlotUnitForms.FuseLift

/-!
# Bookkeeping for the stacked Ξ-stretch core L1''₁(T): the bundle rebracketing in letters, the event through the split
identity and through `κ`, the three-strand stacked block, the left tensorator on a composite rewriting

G2's generic pieces for the stacked one-strand core L1''₁(T) (`jumpsUnderSource_eq_srcAcrossT₁`, G3's statement; the
frozen pieces are in `lean/.sandbox/G2/G3handoff/xicoreT/JumpXiCoreT_stmt.lean`), all free of the one-strand source.

* `bundleRebrCell`, `bundleRebr_rebr_eq`, `bundleRebr_eq_cells`: G3's `bundleRebr` (the crossing of the bundle `u ⊗ t`
  rebracketed to the stacked block, a `rebr`) in letters: the five letters of `crossUnder (u ⊗ t) T` re-associated and the
  last letter `U_{u⊗t} ⊗ a_{z₁,z₂,T}` carried through `a_{u,t,Z⊗T}` by `κ_{u,t}` (`slotKappa u t a`).
* `idSplit`, `whiskerNatLeft_slotKappa_id_eq` (κC): an event `G` passing `U_W ⊗ a_{X,Y,T}` through the split identity
  (`whiskerNatLeft G (slotKappa X Y U_T)`, the last square of the naturality of a stacked crossing) is the unit constraint
  `tensorIdRight`, the inverse block interchange and the identity split.
* `kappaA_hom` (κA): `assocNat_interchange_isModif` in hom form — `κ_{X,Y}` followed by the event `g` passing
  `a_{X,Y,Z}` and `U_X ⊗ (U_Y ⊗ S)` equals the event passing `U_{X⊗Y} ⊗ S` and `a_{X,Y',W}` followed by `κ_{X,Y'}`.
* `block₂₃T`: the stacked block crossing of `u` and `t ⊗ r` with the nesting letters `U_u ⊗ a•_{t,r,T}` before and
  `U_u ⊗ a_{t,r,Z'}` after is the three-strand stacked block crossing `crossBlock₃T` (tensorators and `κ_{t,r}`).
* `tlComp₂₂_trans'`: `U_W ⊗ −` on a composite of two rewritings of two events into two.

**Sorries.** None here. Inherited `sorryAx`: `bundleRebr_rebr_eq`, `bundleRebr_eq_cells` through `rebr_eq_cell`
(`Cell.eval_unique`, node `lem_3_fold_braid_compat_assoc_bookkeeping`) and `bundleRebr`'s `rebr`
(`threeFoldBraid_quasistrictBookkeeping`, same node). Every other declaration: `propext`, `Classical.choice`, `Quot.sound`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

/-- The split of the identity of `X ⊗ (Y ⊗ T)` under an event `G ⊗ −`: `G ⊗ U_{X⊗(Y⊗T)} ≅ G ⊗ (U_X ⊗ (U_Y ⊗ U_T))`. -/
def idSplit {W W' : B} (G : W ⟶ W') (X Y T : B) : G ⊗ₘ 𝟙 (X ⊗ (Y ⊗ T)) ≅ G ⊗ₘ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 T)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl G)
    (tlWhisk X ((tensorFun B).mapId (Y, T)) ≪≫ (tensorFun B).mapId (X, Y ⊗ T)).symm)

/-- **κC**: an event `G` passing `U_W ⊗ a_{X,Y,T}` through the split identity (`whiskerNatLeft G (slotKappa X Y U_T)`) is
the unit constraint `tensorIdRight`, the inverse block interchange and the identity split (`slotKappa_id`,
`whiskerNatLeft_unitSwapIso'`). -/
theorem whiskerNatLeft_slotKappa_id_eq {W W' : B} (G : W ⟶ W') (X Y T : B) :
    whiskerNatLeft G (slotKappa X Y (𝟙 T)) =
      whiskerRightIso (tensorIdRight G (X ⊗ Y) T) (𝟙 W' ⊗ₘ assoc X Y T) ≪≫
        (blockInterchange G (assoc X Y T)).symm ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ assoc X Y T) (idSplit G X Y T) := by
  rw [slotKappa_id, whiskerNatLeft_unitSwapIso']
  rfl

/-- **κA in hom form**: the rebracketing `κ_{X,Y}` (`slotKappa X Y S`) followed by the event `g : Y ⟶ Y'` passing
`a_{X,Y,Z}` and `U_X ⊗ (U_Y ⊗ S)` (the block's order) is the event passing `U_{X⊗Y} ⊗ S` and `a_{X,Y',W}` (the bundle's
order) followed by `κ_{X,Y'}` (`assocNat_interchange_isModif`). -/
theorem kappaA_hom (X : B) {Y Y' : B} (g : Y ⟶ Y') {Z W : B} (S : Z ⟶ W) :
    (slotKappa X Y S).hom ▷ (𝟙 X ⊗ₘ (g ⊗ₘ 𝟙 W)) ≫
        (compNat (assocNat (𝟙 X) g (𝟙 Z)) (whiskerNatLeft (𝟙 X) (blockInterchange g S).symm)).inv =
      (compNat (blockInterchange (𝟙 X ⊗ₘ g) S).symm (assocNat (𝟙 X) g (𝟙 W))).inv ≫
        ((𝟙 X ⊗ₘ g) ⊗ₘ 𝟙 Z) ◁ (slotKappa X Y' S).hom := by
  have h := IsModif.symm (assocNat_interchange_isModif X g S)
  unfold IsModif at h
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, slotKappa, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom] at h ⊢
  exact h.symm

end

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

/-- `U_W ⊗ −` on a composite of two rewritings of two events into two is the composite (the middle tensorator cancels). -/
theorem tlComp₂₂_trans' (W : B) {Y Z Z₁ Z₂ V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z₁} {b' : Z₁ ⟶ V}
    {a'' : Y ⟶ Z₂} {b'' : Z₂ ⟶ V} (h₁ : a ≫ b ≅ a' ≫ b') (h₂ : a' ≫ b' ≅ a'' ≫ b'') :
    tlComp₂₂ W (h₁ ≪≫ h₂) = tlComp₂₂ W h₁ ≪≫ tlComp₂₂ W h₂ := by
  ext
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  simp [CategoryTheory.prod_comp]


section BundleRebr

variable (z₁ z₂ u t : B) (Tw : Obj B)

/-- The formal bookkeeping cell of `bundleRebr`: the five letters of `crossUnder (u ⊗ t) T` re-associated, the last
letter `U_{u⊗t} ⊗ a_{z₁,z₂,T}` passed through `a_{u,t,Z⊗T}` (`Cell.assocNatR`, whose 2-cell is `slotKappa u t a`). -/
def bundleRebrCell :
    Cell (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) Tw)))
        (.comp (wCrossUnder (.atom z₁) (.atom z₂) ((Obj.atom u).tensor (.atom t)) Tw)
          (.assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw)))))
      (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
        (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)))) :=
  let A : Word _ _ := .whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) Tw))
  let b₁ : Word _ _ := .assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor Tw)
  let b₂ : Word _ _ := .assocInv ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)) Tw
  let b₃ : Word _ _ := .whiskerR (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t))) Tw
  let b₄ : Word _ _ := .assoc ((Obj.atom u).tensor (.atom t)) ((Obj.atom z₁).tensor (.atom z₂)) Tw
  let b₅ : Word _ _ := .whiskerL ((Obj.atom u).tensor (.atom t)) (.assoc (.atom z₁) (.atom z₂) Tw)
  let C : Word _ _ := .assoc (.atom u) (.atom t) ((Obj.atom z₁).tensor ((Obj.atom z₂).tensor Tw))
  let C' : Word _ _ := .assoc (.atom u) (.atom t) (((Obj.atom z₁).tensor (.atom z₂)).tensor Tw)
  let b₅' : Word _ _ := .whiskerL (.atom u) (.whiskerL (.atom t) (.assoc (.atom z₁) (.atom z₂) Tw))
  .trans (.compL A (.compAssoc b₁ (b₂.comp (b₃.comp (b₄.comp b₅))) C))
    (.trans (.compL A (.compL b₁ (.compAssoc b₂ (b₃.comp (b₄.comp b₅)) C)))
      (.trans (.compL A (.compL b₁ (.compL b₂ (.compAssoc b₃ (b₄.comp b₅) C))))
        (.trans (.compL A (.compL b₁ (.compL b₂ (.compL b₃ (.compAssoc b₄ b₅ C)))))
          (.trans (.compL A (.compL b₁ (.compL b₂ (.compL b₃ (.compL b₄
              (.assocNatR (.atom u) (.atom t) (.assoc (.atom z₁) (.atom z₂) Tw)))))))
            (.trans (.symm (.compAssoc A b₁ (b₂.comp (b₃.comp (b₄.comp (C'.comp b₅'))))))
              (.symm (.compAssoc (A.comp b₁) b₂ (b₃.comp (b₄.comp (C'.comp b₅'))))))))))

/-- `bundleRebr` is the 2-cell of `bundleRebrCell` (`rebr_eq_cell`). -/
theorem bundleRebr_rebr_eq : bundleRebr z₁ z₂ u t Tw = (bundleRebrCell z₁ z₂ u t Tw).eval :=
  rebr_eq_cell _ _

/-- **`bundleRebr` in letters**: the re-association of the bundle's crossing with `a_{u,t,Z⊗T}`, the last letter
`U_{u⊗t} ⊗ a_{z₁,z₂,T}` carried through `a_{u,t,Z⊗T}` by `slotKappa u t a` (`assocNat (U_u, U_t, a)` with the unit
constraint). -/
theorem bundleRebr_eq_cells :
    bundleRebr z₁ z₂ u t Tw =
      Iso.refl _ ≪⊗≫
        whiskerLeftIso ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ (assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval) ≫
            (assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval ≫ ((braid (z₁ ⊗ z₂) (u ⊗ t) ⊗ₘ 𝟙 Tw.eval) ≫
              assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval))))
          (slotKappa u t (assoc z₁ z₂ Tw.eval)) ≪⊗≫
        Iso.refl _ := by
  rw [bundleRebr_rebr_eq]
  ext
  dsimp only [bundleRebrCell, Cell.eval, Word.eval, Obj.eval, whiskerLeftIso, whiskerRightIso, Iso.trans, Iso.symm,
    Iso.refl, tensorIsoL, slotKappa, tensorIdLeft, PrelaxFunctor.map₂Iso, Functor.mapIso, PrelaxFunctor.mapFunctor,
    Iso.prod, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso]
  bicategory

end BundleRebr

/-- The stacked block crossing of `u` and `t ⊗ r`, with the nesting letter `U_u ⊗ a•_{t,r,T}` before and
`U_u ⊗ a_{t,r,Z'}` after, is the three-strand stacked block crossing: the two letters merged into the prefix by the
tensorator, the suffix rebracketed by `κ_{t,r}` (`slotKappa t r a` under `U_u ⊗ −`) and the tensorator. -/
def block₂₃T (z₁ z₂ u t r : B) (Tw : Obj B) :
    (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 u ⊗ₘ assocInv t r Tw.eval))) ≫
        (crossBlock₂T z₁ z₂ u (t ⊗ r) Tw.eval ≫ (𝟙 u ⊗ₘ assoc t r (z₁ ⊗ (z₂ ⊗ Tw.eval)))) ≅
      crossBlock₃T z₁ z₂ u t r Tw.eval :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tlComp₂₁ z₁ (tensorLeftComp z₂ (𝟙 u ⊗ₘ assocInv t r Tw.eval) (assocInv u (t ⊗ r) Tw.eval)))
      (assocInv z₁ z₂ ((u ⊗ (t ⊗ r)) ⊗ Tw.eval) ≫ (assocInv (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) Tw.eval ≫
        ((braid (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) ⊗ₘ 𝟙 Tw.eval) ≫ (assoc (u ⊗ (t ⊗ r)) (z₁ ⊗ z₂) Tw.eval ≫
          (assoc u (t ⊗ r) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
            ((𝟙 u ⊗ₘ (𝟙 (t ⊗ r) ⊗ₘ assoc z₁ z₂ Tw.eval)) ≫ (𝟙 u ⊗ₘ assoc t r (z₁ ⊗ (z₂ ⊗ Tw.eval))))))))) ≪⊗≫
    whiskerLeftIso ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 u ⊗ₘ assocInv t r Tw.eval) ≫ assocInv u (t ⊗ r) Tw.eval))) ≫
        (assocInv z₁ z₂ ((u ⊗ (t ⊗ r)) ⊗ Tw.eval) ≫ (assocInv (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) Tw.eval ≫
          ((braid (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) ⊗ₘ 𝟙 Tw.eval) ≫ (assoc (u ⊗ (t ⊗ r)) (z₁ ⊗ z₂) Tw.eval ≫
            assoc u (t ⊗ r) ((z₁ ⊗ z₂) ⊗ Tw.eval))))))
      (tlComp₂₂ u (slotKappa t r (assoc z₁ z₂ Tw.eval)) ≪≫
        tensorLeftComp u (assoc t r ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 t ⊗ₘ (𝟙 r ⊗ₘ assoc z₁ z₂ Tw.eval))) ≪⊗≫
    Iso.refl _


end

end BraidedMonoidalBicategory
end Cattrace
