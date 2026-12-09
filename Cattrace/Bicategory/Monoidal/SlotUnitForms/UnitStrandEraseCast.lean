import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandErase
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools

/-! # `UnitStrandEraseCast`: the unit removal is a cast (T27), and `rebr_eraseNat` modulo the cast of `rebr`

Part of `lem_rebr_erase_nat` (G2). Under the quasistrict fields (`coord/changes/quasistrict.md`, through `Quasistrict` and
`XiUnitCastTools`) every cell `Word.eraseNat` is built from is a cast: the unit-removal 1-cells `Obj.eraseHom`/`Obj.holeHom`/`Obj.glueHom`
(unitors and identities: `IsCastHom`), the squares `Word.eraseTensL/R`, `Word.eraseTriM/R/L` (tensorators at a cast, 2-unitors,
`assocCounit`), the per-flag squares `Word.braidENat` (`braidNat` at the cast 1-cells, QS.2; the braiding-unit cells `u`, `ζ`, T24),
`Word.assocENat`/`Word.assocInvENat` (`assocNat`/`assocInvNat`, 2-unitors), `Word.glueLNat`/`Word.glueRNat` (`whiskerNatLeft/Right` at
the cast `Obj.eraseHom`, `lunitNat`/`runitNat`), and the pasting `compNat`. Hence `Word.eraseNat_isCast` (T27, structural recursion on the
word) and `rebr_eraseNat_of`: the frozen `rebr_eraseNat` from `rebr`'s cast. The per-flag lemmas are public for the (F) leaf. -/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

theorem isCast_eraseTensL {X Y Z W W' : B} (c : W ⟶ W') (a : X ⟶ Y) (b : Y ⟶ Z) : IsCastIso (Word.eraseTensL c a b) :=
  (IsCastIso.tensor_map₂_prod (IsCastIso.rightUnitor _).symm (IsCastIso.refl _)).trans (isCast_tensor_mapComp_cubical_fst _ _ _)

theorem isCast_eraseTensR {X Y Z W W' : B} (a : X ⟶ Y) {b : Y ⟶ Z} (hb : IsCastHom b) (c : W ⟶ W') :
    IsCastIso (Word.eraseTensR a b c) := by
  obtain ⟨p, rfl⟩ := hb
  exact (IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (IsCastIso.rightUnitor _).symm).trans
    (isCast_mapComp_cubical_fst_eqToHom _ _ _ _)

theorem isCast_eraseTriM (X Y : B) : IsCastIso (Word.eraseTriM X Y) :=
  (IsCastIso.leftUnitor _).symm.trans (((isCast_assocCounit _ _ _).symm.whiskerRightIso _).trans
    ((IsCastIso.associator _ _ _).trans ((isCast_middleTwoUnitor X Y).symm.whiskerLeftIso _)))
theorem isCast_eraseTriR (X Y : B) : IsCastIso (Word.eraseTriR X Y) :=
  (IsCastIso.leftUnitor _).symm.trans (((isCast_assocCounit _ _ _).symm.whiskerRightIso _).trans
    ((IsCastIso.associator _ _ _).trans ((isCast_rightTwoUnitor X Y).symm.whiskerLeftIso _)))
theorem isCast_eraseTriL (X Y : B) : IsCastIso (Word.eraseTriL X Y) :=
  (IsCastIso.leftUnitor _).symm.trans (((isCast_assocCounit _ _ _).symm.whiskerRightIso _).trans
    ((IsCastIso.associator _ _ _).trans ((isCast_leftTwoUnitor X Y).symm.whiskerLeftIso _)))

/-- The lone hole filled by the unit is the identity, a cast. -/
theorem Obj.holeHom_isCast : ∀ (s : Obj (Option B)) (h : s.isHole = true), IsCastHom (Obj.holeHom s h)
  | .atom none, _ => IsCastHom.id _
  | .atom (some _), h => nomatch h
  | .tensor _ _, h => nomatch h

theorem Obj.glueHom_isCast {hs ht : Bool} {Xs Xt : B} {es et : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)} (hfs : IsCastHom fs) (hft : IsCastHom ft)
    (hus : ∀ e, IsCastHom (us e)) (hut : ∀ e, IsCastHom (ut e)) : IsCastHom (Obj.glueHom hs ht fs ft us ut) := by
  cases hs <;> cases ht
  · exact IsCastHom.tensorHom hfs hft
  · exact IsCastHom.comp (IsCastHom.tensorHom hfs (hut rfl)) (IsCastHom.runit _)
  · exact IsCastHom.comp (IsCastHom.tensorHom (hus rfl) hft) (IsCastHom.lunit _)
  · exact IsCastHom.comp (IsCastHom.tensorHom (hus rfl) hft) (IsCastHom.lunit _)

/-- The unit-removal 1-cell `ε_s` is a cast (unitors and identities). -/
theorem Obj.eraseHom_isCast : ∀ s : Obj (Option B), IsCastHom s.eraseHom
  | .atom none => IsCastHom.id _
  | .atom (some _) => IsCastHom.id _
  | .tensor s t =>
      Obj.glueHom_isCast (Obj.eraseHom_isCast s) (Obj.eraseHom_isCast t) (Obj.holeHom_isCast s) (Obj.holeHom_isCast t)

/-- The braiding's square at the unit removal is a cast (T24 for the lone-hole cases). -/
theorem isCast_braidENat {hs ht : Bool} {Xs Xt : B} {es et : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)} {h : hs.toNat + ht.toNat ≤ 1}
    (hfs : IsCastHom fs) (hft : IsCastHom ft) (hus : ∀ e, IsCastHom (us e)) (hut : ∀ e, IsCastHom (ut e)) :
    IsCastIso (Word.braidENat hs ht fs ft us ut h) := by
  cases hs <;> cases ht
  · exact isCast_braidNat_of_cast hfs hft
  · unfold Word.braidENat
    exact (IsCastIso.rightUnitor _).trans (((isCast_braidUnitZetaIso _).symm.whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_braidNat_of_cast hfs (hut rfl)).whiskerRightIso _).trans (IsCastIso.associator _ _ _))))
  · unfold Word.braidENat
    exact (IsCastIso.rightUnitor _).trans (((isCast_braidUnitUIso _).symm.whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_braidNat_of_cast (hus rfl) hft).whiskerRightIso _).trans (IsCastIso.associator _ _ _))))
  · exact absurd h (by decide)

/-- The associator's square at the unit removal is a cast. -/
theorem isCast_assocENat {hs ht hr : Bool} {Xs Xt Xr : B} {es et er : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {fr : Xr ⟶ er.eval} {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)}
    {ur : hr = true → (Xr ⟶ unitObj B)} {ust : false = true → (Xs ⊗ Xt ⟶ unitObj B)}
    {utr : false = true → (Xt ⊗ Xr ⟶ unitObj B)} {h : hs.toNat + ht.toNat + hr.toNat ≤ 1} :
    IsCastIso (Word.assocENat hs ht hr fs ft fr us ut ur ust utr h) := by
  cases hs <;> cases ht <;> cases hr
  · exact isCast_assocNat _ _ _
  · unfold Word.assocENat
    exact (IsCastIso.rightUnitor _).trans (((isCast_rightTwoUnitor _ _).whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_assocNat _ _ _).whiskerRightIso _).trans ((IsCastIso.associator _ _ _).trans ((isCast_eraseTensL _ _ _).symm.whiskerLeftIso _)))))
  · unfold Word.assocENat
    exact (IsCastIso.rightUnitor _).trans ((isCast_eraseTensR _ (IsCastHom.runit _) _).trans (((isCast_middleTwoUnitor _ _).whiskerLeftIso _).trans
      ((IsCastIso.associator _ _ _).symm.trans (((isCast_assocNat _ _ _).whiskerRightIso _).trans ((IsCastIso.associator _ _ _).trans
        ((isCast_eraseTensL _ _ _).symm.whiskerLeftIso _))))))
  · exact absurd h (by decide)
  · unfold Word.assocENat
    exact (IsCastIso.rightUnitor _).trans ((isCast_eraseTensR _ (IsCastHom.lunit _) _).trans (((isCast_leftTwoUnitor _ _).whiskerLeftIso _).trans
      ((IsCastIso.associator _ _ _).symm.trans (((isCast_assocNat _ _ _).whiskerRightIso _).trans (IsCastIso.associator _ _ _)))))
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The inverse associator's square at the unit removal is a cast. -/
theorem isCast_assocInvENat {hs ht hr : Bool} {Xs Xt Xr : B} {es et er : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {fr : Xr ⟶ er.eval} {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)}
    {ur : hr = true → (Xr ⟶ unitObj B)} {ust : false = true → (Xs ⊗ Xt ⟶ unitObj B)}
    {utr : false = true → (Xt ⊗ Xr ⟶ unitObj B)} {h : hs.toNat + ht.toNat + hr.toNat ≤ 1} :
    IsCastIso (Word.assocInvENat hs ht hr fs ft fr us ut ur ust utr h) := by
  cases hs <;> cases ht <;> cases hr
  · exact isCast_assocInvNat _ _ _
  · unfold Word.assocInvENat
    exact (IsCastIso.rightUnitor _).trans ((isCast_eraseTensL _ _ _).trans (((isCast_eraseTriR _ _).whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_assocInvNat _ _ _).whiskerRightIso _).trans (IsCastIso.associator _ _ _)))))
  · unfold Word.assocInvENat
    exact (IsCastIso.rightUnitor _).trans ((isCast_eraseTensL _ _ _).trans (((isCast_eraseTriM _ _).whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_assocInvNat _ _ _).whiskerRightIso _).trans ((IsCastIso.associator _ _ _).trans
        ((isCast_eraseTensR _ (IsCastHom.runit _) _).symm.whiskerLeftIso _))))))
  · exact absurd h (by decide)
  · unfold Word.assocInvENat
    exact (IsCastIso.rightUnitor _).trans (((isCast_eraseTriL _ _).whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_assocInvNat _ _ _).whiskerRightIso _).trans ((IsCastIso.associator _ _ _).trans
        ((isCast_eraseTensR _ (IsCastHom.lunit _) _).symm.whiskerLeftIso _)))))
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The square of `𝟙 p ⊗ −` at the unit removal is a cast. -/
theorem isCast_glueLNat {hp hs ht : Bool} {Xp Xs Xt : B} {ep es et : Obj B} {fp : Xp ⟶ ep.eval} {fs : Xs ⟶ es.eval}
    {ft : Xt ⟶ et.eval} {up : hp = true → (Xp ⟶ unitObj B)} {us : hs = true → (Xs ⟶ unitObj B)}
    {ut : ht = true → (Xt ⟶ unitObj B)} {G : Xs ⟶ Xt} {w : Word es et} {n : fs ≫ w.eval ≅ G ≫ ft}
    {h : hs = ht} {h0 : hs = false} (hfp : IsCastHom fp) (hup : ∀ e, IsCastHom (up e)) (hn : IsCastIso n) :
    IsCastIso (Word.glueLNat hp hs ht fp fs ft up us ut n h h0) := by
  cases hp <;> cases hs <;> cases ht
  · exact isCast_whiskerNatLeft hfp hn
  · exact absurd h (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · unfold Word.glueLNat
    exact (IsCastIso.associator _ _ _).trans (((isCast_lunitNat _).symm.whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_whiskerNatLeft (hup rfl) hn).whiskerRightIso _).trans (IsCastIso.associator _ _ _))))
  · exact absurd h (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

/-- The square of `− ⊗ 𝟙 q` at the unit removal is a cast. -/
theorem isCast_glueRNat {hs ht hq : Bool} {Xs Xt Xq : B} {es et eq : Obj B} {fs : Xs ⟶ es.eval} {ft : Xt ⟶ et.eval}
    {fq : Xq ⟶ eq.eval} {us : hs = true → (Xs ⟶ unitObj B)} {ut : ht = true → (Xt ⟶ unitObj B)}
    {uq : hq = true → (Xq ⟶ unitObj B)} {G : Xs ⟶ Xt} {w : Word es et} {n : fs ≫ w.eval ≅ G ≫ ft}
    {h : hs = ht} {h0 : hs = false} (hn : IsCastIso n) (hfq : IsCastHom fq) (huq : ∀ e, IsCastHom (uq e)) :
    IsCastIso (Word.glueRNat hs ht hq fs ft fq us ut uq n h h0) := by
  cases hs <;> cases ht <;> cases hq
  · exact isCast_whiskerNatRight hn hfq
  · unfold Word.glueRNat
    exact (IsCastIso.associator _ _ _).trans (((isCast_runitNat _).symm.whiskerLeftIso _).trans ((IsCastIso.associator _ _ _).symm.trans
      (((isCast_whiskerNatRight hn (huq rfl)).whiskerRightIso _).trans (IsCastIso.associator _ _ _))))
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

/-- **T27**: `Word.eraseNat` of a proper one-hole word is a cast. -/
theorem Word.eraseNat_isCast :
    ∀ {s t : Obj (Option B)} (w : Word s t) (hp : w.Proper) (h : s.holes ≤ 1), IsCastIso (Word.eraseNat w hp h)
  | _, _, .id s, _, _ => by unfold Word.eraseNat; exact (IsCastIso.rightUnitor _).trans (IsCastIso.leftUnitor _).symm
  | _, _, .assoc s t r, _, _ => isCast_assocENat
  | _, _, .assocInv s t r, _, _ => isCast_assocInvENat
  | _, _, .braid s t, _, _ =>
      isCast_braidENat (Obj.eraseHom_isCast s) (Obj.eraseHom_isCast t) (Obj.holeHom_isCast s) (Obj.holeHom_isCast t)
  | _, _, .comp g k, hp, h => isCast_compNat (Word.eraseNat_isCast g hp.1 h) (Word.eraseNat_isCast k hp.2 _)
  | _, _, .whiskerL p g, hp, _ =>
      isCast_glueLNat (Obj.eraseHom_isCast p) (Obj.holeHom_isCast p) (Word.eraseNat_isCast g hp.1 _)
  | _, _, .whiskerR g q, hp, _ =>
      isCast_glueRNat (Word.eraseNat_isCast g hp.1 _) (Obj.eraseHom_isCast q) (Obj.holeHom_isCast q)

/-- **`rebr_eraseNat` modulo the cast of `rebr`** (`lem_rebr_erase_nat`): with `rebr` a cast (G4's `rebr_isCast`, after the re-founding
`coord/changes/rebr_refounding.md`), both sides of the frozen statement are casts between the same 1-cells (`IsCast.ext`). The frozen
theorem `rebr_eraseNat` (UnitStrandEraseRebr) is `rebr_eraseNat_of rebr_isCast …`. -/
theorem rebr_eraseNat_of
    (hrebr : ∀ {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids), IsCastIso (rebr w₁ w₂ h))
    {s t : Obj (Option B)} (w₁ w₂ : Word s t) (hp₁ : w₁.Proper) (hp₂ : w₂.Proper) (h : s.holes ≤ 1)
    (hE : (w₁.erase hp₁ h).braids = (w₂.erase hp₂ h).braids)
    (hI : (w₁.fill (unitObj B)).braids = (w₂.fill (unitObj B)).braids) :
    s.eraseHom ◁ (rebr (w₁.erase hp₁ h) (w₂.erase hp₂ h) hE).hom ≫ (Word.eraseNat w₂ hp₂ h).hom =
      (Word.eraseNat w₁ hp₁ h).hom ≫ (rebr (w₁.fill (unitObj B)) (w₂.fill (unitObj B)) hI).hom ▷ t.eraseHom :=
  IsCast.ext (IsCast.comp (IsCast.whiskerLeft _ (hrebr _ _ hE)) (Word.eraseNat_isCast w₂ hp₂ h))
    (IsCast.comp (Word.eraseNat_isCast w₁ hp₁ h) (IsCast.whiskerRight (hrebr _ _ hI) _))

end Cattrace.BraidedMonoidalBicategory
