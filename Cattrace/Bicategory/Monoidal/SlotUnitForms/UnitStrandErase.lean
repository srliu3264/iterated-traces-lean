import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.Monoidal.BraidingUnit

/-! # `UnitStrandErase`: erasing the unit strand of a fired hole-word

DEFINITIONS MODULE (G2 worker a652, 2026-10-27 05:45Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandErase`; design reviewed by G3 (af404) before the freeze), the device
of the unit side of the s1 identity (`XiCoreL_S1Transport`, `XiCoreL_S1UnitSide`). A hole-word `w : Word s t` over `Option B` filled by the
unit, `w.fill (unitObj B)`, carries the unit object `I` as a strand (the FIRED words `xcLS1_HWZ d`, `xcLS1_HWPi d` at `unitObj B`:
degenerate letters `⟦(1 9)▷(𝟙 7)⟧`, …); G4's words after the sink has fired have no such strand (the unit is killed by `lunit` inside the
sink's letter `sinkAtF`). This module erases the strand:

* `Obj.erase s : Obj B` drops the hole from a tensor word (the lone hole becomes the unit atom), `Obj.eraseHom s : (s.fill I).eval ⟶ s.erase.eval`
  is the unit-removal 1-cell (`lunit`/`runit` at the hole, identities on the other strands, tensored);
* `Word.erase w : Word s.erase t.erase` drops the hole from a coherence word (a letter braiding or associating the lone hole becomes an
  identity), for a PROPER word (`Word.Proper`: no sub-word has the lone hole as an endpoint) with at most one hole;
* `Word.eraseNat w : s.eraseHom ≫ (w.erase).eval ≅ (w.fill I).eval ≫ t.eraseHom`, the pseudonaturality of the word at the unit removal: by
  recursion on the word, the naturality of `a`, `a•`, `b` at the unit-removal 1-cells (`assocNat`, `assocInvNat`, `braidNat`), the unitor
  naturalities `lunitNat`, `runitNat` where the hole is whiskered, the 2-unitors `λ`, `μ`, `ρ` (`leftTwoUnitor`, `middleTwoUnitor`,
  `rightTwoUnitor`) where an associator moves the hole, and the braiding-unit cells `braidUnitUIso`, `braidUnitZetaIso` where a braiding
  moves the lone hole; the composite and the whiskers are pasted as in `Word.transport`.

The hole-dependent cases are decided by the Booleans `Obj.isHole` of the factors (`Obj.glue`, `Obj.glueHom`, `Word.glueL`, `Word.glueR`,
`Word.braidE`, `Word.assocE`, …), so that every case reduces by `rfl` on a concrete word; the impossible cases (two holes, a hole as an
endpoint) are discharged by the hypotheses. No `sorry`. -/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

/-- Whether a tensor word is the lone hole. -/
def Obj.isHole : Obj (Option B) → Bool
  | .atom none => true
  | .atom (some _) => false
  | .tensor _ _ => false

omit [Bicategory B] [BraidedMonoidalBicategoryHexStruct B] in
theorem Obj.isHole_toNat_le : ∀ s : Obj (Option B), s.isHole.toNat ≤ s.holes
  | .atom none => le_refl _
  | .atom (some _) => le_refl _
  | .tensor _ _ => Nat.zero_le _

/-- The erased word of a tensor product from the erased factors: a factor that was the lone hole is dropped
(two lone holes: the unit atom). -/
def Obj.glue : Bool → Bool → Obj B → Obj B → Obj B
  | true, _, _, et => et
  | false, true, es, _ => es
  | false, false, es, et => .tensor es et

/-- Erase the hole of a tensor word: the lone hole becomes the unit atom, a hole among other strands is dropped. -/
def Obj.erase : Obj (Option B) → Obj B
  | .atom none => .atom (unitObj B)
  | .atom (some Y) => .atom Y
  | .tensor s t => Obj.glue s.isHole t.isHole s.erase t.erase

/-- The lone hole filled by the unit, as a 1-cell to the unit (the identity). -/
def Obj.holeHom : ∀ s : Obj (Option B), s.isHole = true → ((s.fill (unitObj B)).eval ⟶ unitObj B)
  | .atom none, _ => 𝟙 (unitObj B)
  | .atom (some _), h => nomatch h
  | .tensor _ _, h => nomatch h

/-- The unit-removal 1-cell of a tensor product from those of the factors: the tensor product, followed by the
unitor killing the factor that was the lone hole. -/
def Obj.glueHom (hs ht : Bool) {Xs Xt : B} {es et : Obj B} (fs : Xs ⟶ es.eval) (ft : Xt ⟶ et.eval)
    (us : hs = true → (Xs ⟶ unitObj B)) (ut : ht = true → (Xt ⟶ unitObj B)) :
    Xs ⊗ Xt ⟶ (Obj.glue hs ht es et).eval :=
  match hs, ht, us, ut with
  | true, _, us, _ => (us rfl ⊗ₘ ft) ≫ lunit et.eval
  | false, true, _, ut => (fs ⊗ₘ ut rfl) ≫ runit es.eval
  | false, false, _, _ => fs ⊗ₘ ft

/-- The unit-removal 1-cell `ε_s : s(I) ⟶ s.erase`: the unitors at the hole, identities on the other strands. -/
def Obj.eraseHom : ∀ s : Obj (Option B), (s.fill (unitObj B)).eval ⟶ s.erase.eval
  | .atom none => 𝟙 (unitObj B)
  | .atom (some Y) => 𝟙 Y
  | .tensor s t => Obj.glueHom s.isHole t.isHole s.eraseHom t.eraseHom (Obj.holeHom s) (Obj.holeHom t)

/-- The source of a coherence word. -/
abbrev Word.src {s t : Obj (Option B)} (_ : Word s t) : Obj (Option B) := s

/-- The target of a coherence word. -/
abbrev Word.tgt {s t : Obj (Option B)} (_ : Word s t) : Obj (Option B) := t

omit [Bicategory B] [BraidedMonoidalBicategoryHexStruct B] in
theorem Word.isHole_eq : ∀ {s t : Obj (Option B)}, Word s t → s.isHole = t.isHole
  | _, _, .id _ => rfl
  | _, _, .assoc _ _ _ => rfl
  | _, _, .assocInv _ _ _ => rfl
  | _, _, .braid _ _ => rfl
  | _, _, .comp g k => (Word.isHole_eq g).trans (Word.isHole_eq k)
  | _, _, .whiskerL _ _ => rfl
  | _, _, .whiskerR _ _ => rfl

/-- A coherence word is proper when no sub-word has the lone hole as an endpoint. -/
def Word.Proper : ∀ {s t : Obj (Option B)}, Word s t → Prop
  | _, _, .id s => s.isHole = false
  | _, _, .assoc _ _ _ => True
  | _, _, .assocInv _ _ _ => True
  | _, _, .braid _ _ => True
  | _, _, .comp g k => g.Proper ∧ k.Proper
  | _, _, .whiskerL _ g => g.Proper ∧ g.src.isHole = false
  | _, _, .whiskerR g _ => g.Proper ∧ g.src.isHole = false

/-- Properness is decidable (by recursion on the word). -/
def Word.properDec : ∀ {s t : Obj (Option B)} (w : Word s t), Decidable w.Proper
  | _, _, .id s => inferInstanceAs (Decidable (s.isHole = false))
  | _, _, .assoc _ _ _ => inferInstanceAs (Decidable True)
  | _, _, .assocInv _ _ _ => inferInstanceAs (Decidable True)
  | _, _, .braid _ _ => inferInstanceAs (Decidable True)
  | _, _, .comp g k => @instDecidableAnd _ _ (Word.properDec g) (Word.properDec k)
  | _, _, .whiskerL _ g => @instDecidableAnd _ _ (Word.properDec g) (inferInstanceAs (Decidable (g.src.isHole = false)))
  | _, _, .whiskerR g _ => @instDecidableAnd _ _ (Word.properDec g) (inferInstanceAs (Decidable (g.src.isHole = false)))

instance {s t : Obj (Option B)} (w : Word s t) : Decidable w.Proper := Word.properDec w

/-- Properness as a Boolean, so that it is `rfl` on a concrete word. -/
def Word.properB : ∀ {s t : Obj (Option B)}, Word s t → Bool
  | _, _, .id s => !s.isHole
  | _, _, .assoc _ _ _ => true
  | _, _, .assocInv _ _ _ => true
  | _, _, .braid _ _ => true
  | _, _, .comp g k => g.properB && k.properB
  | _, _, .whiskerL _ g => g.properB && !g.src.isHole
  | _, _, .whiskerR g _ => g.properB && !g.src.isHole

omit [Bicategory B] [BraidedMonoidalBicategoryHexStruct B] in
theorem Word.proper_of_properB : ∀ {s t : Obj (Option B)} (w : Word s t), w.properB = true → w.Proper
  | _, _, .id s, h => by simp only [Word.properB, Bool.not_eq_true'] at h; exact h
  | _, _, .assoc _ _ _, _ => trivial
  | _, _, .assocInv _ _ _, _ => trivial
  | _, _, .braid _ _, _ => trivial
  | _, _, .comp g k, h => by
      simp only [Word.properB, Bool.and_eq_true] at h
      exact ⟨Word.proper_of_properB g h.1, Word.proper_of_properB k h.2⟩
  | _, _, .whiskerL _ g, h => by
      simp only [Word.properB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨Word.proper_of_properB g h.1, h.2⟩
  | _, _, .whiskerR g _, h => by
      simp only [Word.properB, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨Word.proper_of_properB g h.1, h.2⟩

omit [Bicategory B] [BraidedMonoidalBicategoryHexStruct B] in
/-- `s.holes ≤ 1` from the Boolean test, `rfl` on a concrete word. -/
theorem Obj.holes_le_one (s : Obj (Option B)) (h : Nat.ble s.holes 1 = true) : s.holes ≤ 1 := Nat.le_of_ble_eq_true h

/-- `𝟙 p ⊗ −` on erased words: dropped when `p` was the lone hole. -/
def Word.glueL (hp hs ht : Bool) (ep : Obj B) {es et : Obj B} (w : Word es et) (h : hs = ht) (h0 : hs = false) :
    Word (Obj.glue hp hs ep es) (Obj.glue hp ht ep et) :=
  match hp, hs, ht, h, h0 with
  | true, _, _, _, _ => w
  | false, false, false, _, _ => .whiskerL ep w
  | false, true, _, _, h0 => nomatch h0
  | false, false, true, h, _ => nomatch h

/-- `− ⊗ 𝟙 q` on erased words: dropped when `q` was the lone hole. -/
def Word.glueR (hs ht hq : Bool) {es et : Obj B} (w : Word es et) (eq : Obj B) (h : hs = ht) (h0 : hs = false) :
    Word (Obj.glue hs hq es eq) (Obj.glue ht hq et eq) :=
  match hs, ht, hq, h, h0 with
  | false, false, false, _, _ => .whiskerR w eq
  | false, false, true, _, _ => w
  | true, _, _, _, h0 => nomatch h0
  | false, true, _, h, _ => nomatch h

/-- The braiding on erased words: the identity when one factor was the lone hole. -/
def Word.braidE (hs ht : Bool) (es et : Obj B) (h : hs.toNat + ht.toNat ≤ 1) :
    Word (Obj.glue hs ht es et) (Obj.glue ht hs et es) :=
  match hs, ht, h with
  | false, false, _ => .braid es et
  | true, false, _ => .id et
  | false, true, _ => .id es
  | true, true, h => absurd h (by decide)

/-- The associator on erased words: the identity when one factor was the lone hole. -/
def Word.assocE (hs ht hr : Bool) (es et er : Obj B) (h : hs.toNat + ht.toNat + hr.toNat ≤ 1) :
    Word (Obj.glue false hr (Obj.glue hs ht es et) er) (Obj.glue hs false es (Obj.glue ht hr et er)) :=
  match hs, ht, hr, h with
  | false, false, false, _ => .assoc es et er
  | true, false, false, _ => .id (et.tensor er)
  | false, true, false, _ => .id (es.tensor er)
  | false, false, true, _ => .id (es.tensor et)
  | true, true, false, h => absurd h (by decide)
  | true, false, true, h => absurd h (by decide)
  | false, true, true, h => absurd h (by decide)
  | true, true, true, h => absurd h (by decide)

/-- The inverse associator on erased words: the identity when one factor was the lone hole. -/
def Word.assocInvE (hs ht hr : Bool) (es et er : Obj B) (h : hs.toNat + ht.toNat + hr.toNat ≤ 1) :
    Word (Obj.glue hs false es (Obj.glue ht hr et er)) (Obj.glue false hr (Obj.glue hs ht es et) er) :=
  match hs, ht, hr, h with
  | false, false, false, _ => .assocInv es et er
  | true, false, false, _ => .id (et.tensor er)
  | false, true, false, _ => .id (es.tensor er)
  | false, false, true, _ => .id (es.tensor et)
  | true, true, false, h => absurd h (by decide)
  | true, false, true, h => absurd h (by decide)
  | false, true, true, h => absurd h (by decide)
  | true, true, true, h => absurd h (by decide)

/-- Erase the hole of a proper coherence word with at most one hole. -/
def Word.erase : ∀ {s t : Obj (Option B)} (w : Word s t), w.Proper → s.holes ≤ 1 → Word s.erase t.erase
  | _, _, .id s, _, _ => .id s.erase
  | _, _, .assoc s t r, _, h => Word.assocE s.isHole t.isHole r.isHole s.erase t.erase r.erase (by
      have := Obj.isHole_toNat_le s; have := Obj.isHole_toNat_le t; have := Obj.isHole_toNat_le r
      simp only [Obj.holes] at h; omega)
  | _, _, .assocInv s t r, _, h => Word.assocInvE s.isHole t.isHole r.isHole s.erase t.erase r.erase (by
      have := Obj.isHole_toNat_le s; have := Obj.isHole_toNat_le t; have := Obj.isHole_toNat_le r
      simp only [Obj.holes] at h; omega)
  | _, _, .braid s t, _, h => Word.braidE s.isHole t.isHole s.erase t.erase (by
      have := Obj.isHole_toNat_le s; have := Obj.isHole_toNat_le t
      simp only [Obj.holes] at h; omega)
  | _, _, .comp g k, hp, h => .comp (g.erase hp.1 h) (k.erase hp.2 (by rwa [← Word.holes_eq g]))
  | _, _, .whiskerL p g, hp, h =>
      Word.glueL p.isHole _ _ p.erase (g.erase hp.1 (by simp only [Obj.holes] at h; omega)) (Word.isHole_eq g) hp.2
  | _, _, .whiskerR g q, hp, h =>
      Word.glueR _ _ q.isHole (g.erase hp.1 (by simp only [Obj.holes] at h; omega)) q.erase (Word.isHole_eq g) hp.2

/-! ### The squares of the cases -/

/-- `𝟙 ⊗ lunit ≅ a• ⊙ (runit ⊗ 𝟙)`, the middle 2-unitor read at `a•`. -/
def Word.eraseTriM (X Y : B) : 𝟙 X ⊗ₘ lunit Y ≅ MonoidalBicategory.assocInv X (unitObj B) Y ≫ (runit X ⊗ₘ 𝟙 Y) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit X (unitObj B) Y).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (middleTwoUnitor X Y).symm

/-- `𝟙 ⊗ runit ≅ a• ⊙ runit`, the right 2-unitor read at `a•`. -/
def Word.eraseTriR (X Y : B) : 𝟙 X ⊗ₘ runit Y ≅ MonoidalBicategory.assocInv X Y (unitObj B) ≫ runit (X ⊗ Y) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit X Y (unitObj B)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (rightTwoUnitor X Y).symm

/-- `lunit ≅ a• ⊙ (lunit ⊗ 𝟙)`, the left 2-unitor read at `a•`. -/
def Word.eraseTriL (X Y : B) : lunit (X ⊗ Y) ≅ MonoidalBicategory.assocInv (unitObj B) X Y ≫ (lunit X ⊗ₘ 𝟙 Y) :=
  (λ_ _).symm ≪≫ whiskerRightIso (assocCounit (unitObj B) X Y).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (leftTwoUnitor X Y).symm

/-- `(a ⊙ b) ⊗ c ≅ (a ⊗ c) ⊙ (b ⊗ 𝟙)`: the tensorator with the right unit of `c`. -/
def Word.eraseTensR {X Y Z W W' : B} (a : X ⟶ Y) (b : Y ⟶ Z) (c : W ⟶ W') :
    (a ≫ b) ⊗ₘ c ≅ (a ⊗ₘ c) ≫ (b ⊗ₘ 𝟙 W') :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (a ≫ b)) (ρ_ c).symm) ≪≫ (tensorFun B).mapComp (a ×ₘ c) (b ×ₘ 𝟙 W')

/-- `c ⊗ (a ⊙ b) ≅ (c ⊗ a) ⊙ (𝟙 ⊗ b)`: the tensorator with the right unit of `c`. -/
def Word.eraseTensL {X Y Z W W' : B} (c : W ⟶ W') (a : X ⟶ Y) (b : Y ⟶ Z) :
    c ⊗ₘ (a ≫ b) ≅ (c ⊗ₘ a) ≫ (𝟙 W' ⊗ₘ b) :=
  (tensorFun B).map₂Iso (Iso.prod (ρ_ c).symm (Iso.refl (a ≫ b))) ≪≫ (tensorFun B).mapComp (c ×ₘ a) (𝟙 W' ×ₘ b)

/-- The square of `𝟙 p ⊗ −` at the unit removal. -/
def Word.glueLNat (hp hs ht : Bool) {Xp Xs Xt : B} {ep es et : Obj B} (fp : Xp ⟶ ep.eval) (fs : Xs ⟶ es.eval)
    (ft : Xt ⟶ et.eval) (up : hp = true → (Xp ⟶ unitObj B)) (us : hs = true → (Xs ⟶ unitObj B))
    (ut : ht = true → (Xt ⟶ unitObj B)) {G : Xs ⟶ Xt} {w : Word es et} (n : fs ≫ w.eval ≅ G ≫ ft)
    (h : hs = ht) (h0 : hs = false) :
    Obj.glueHom hp hs fp fs up us ≫ (Word.glueL hp hs ht ep w h h0).eval ≅
      (𝟙 Xp ⊗ₘ G) ≫ Obj.glueHom hp ht fp ft up ut :=
  match hp, hs, ht, h, h0, us, ut with
  | true, false, false, _, _, _, _ =>
      α_ _ _ _ ≪≫ whiskerLeftIso _ (lunitNat w.eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatLeft (up rfl) n) _ ≪≫ α_ _ _ _
  | false, false, false, _, _, _, _ => whiskerNatLeft fp n
  | true, true, _, _, h0, _, _ => nomatch h0
  | false, true, _, _, h0, _, _ => nomatch h0
  | true, false, true, h, _, _, _ => nomatch h
  | false, false, true, h, _, _, _ => nomatch h

/-- The square of `− ⊗ 𝟙 q` at the unit removal. -/
def Word.glueRNat (hs ht hq : Bool) {Xs Xt Xq : B} {es et eq : Obj B} (fs : Xs ⟶ es.eval) (ft : Xt ⟶ et.eval)
    (fq : Xq ⟶ eq.eval) (us : hs = true → (Xs ⟶ unitObj B)) (ut : ht = true → (Xt ⟶ unitObj B))
    (uq : hq = true → (Xq ⟶ unitObj B)) {G : Xs ⟶ Xt} {w : Word es et} (n : fs ≫ w.eval ≅ G ≫ ft)
    (h : hs = ht) (h0 : hs = false) :
    Obj.glueHom hs hq fs fq us uq ≫ (Word.glueR hs ht hq w eq h h0).eval ≅
      (G ⊗ₘ 𝟙 Xq) ≫ Obj.glueHom ht hq ft fq ut uq :=
  match hs, ht, hq, h, h0, us, ut with
  | false, false, false, _, _, _, _ => whiskerNatRight n fq
  | false, false, true, _, _, _, _ =>
      α_ _ _ _ ≪≫ whiskerLeftIso _ (runitNat w.eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerNatRight n (uq rfl)) _ ≪≫ α_ _ _ _
  | true, _, _, _, h0, _, _ => nomatch h0
  | false, true, _, h, _, _, _ => nomatch h

/-- The square of the braiding at the unit removal: `braidNat`, or the braiding-unit cell when a factor was the lone hole. -/
def Word.braidENat (hs ht : Bool) {Xs Xt : B} {es et : Obj B} (fs : Xs ⟶ es.eval) (ft : Xt ⟶ et.eval)
    (us : hs = true → (Xs ⟶ unitObj B)) (ut : ht = true → (Xt ⟶ unitObj B)) (h : hs.toNat + ht.toNat ≤ 1) :
    Obj.glueHom hs ht fs ft us ut ≫ (Word.braidE hs ht es et h).eval ≅
      BraidedMonoidalBicategory.braid Xs Xt ≫ Obj.glueHom ht hs ft fs ut us :=
  match hs, ht, h, us, ut with
  | false, false, _, _, _ => braidNat fs ft
  | true, false, _, us, _ =>
      ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitUIso et.eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (braidNat (us rfl) ft) _ ≪≫ α_ _ _ _
  | false, true, _, _, ut =>
      ρ_ _ ≪≫ whiskerLeftIso _ (braidUnitZetaIso es.eval).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (braidNat fs (ut rfl)) _ ≪≫ α_ _ _ _
  | true, true, h, _, _ => absurd h (by decide)

/-- The square of the associator at the unit removal: `assocNat`, or a 2-unitor when a factor was the lone hole. -/
def Word.assocENat (hs ht hr : Bool) {Xs Xt Xr : B} {es et er : Obj B} (fs : Xs ⟶ es.eval) (ft : Xt ⟶ et.eval)
    (fr : Xr ⟶ er.eval) (us : hs = true → (Xs ⟶ unitObj B)) (ut : ht = true → (Xt ⟶ unitObj B))
    (ur : hr = true → (Xr ⟶ unitObj B)) (ust : false = true → (Xs ⊗ Xt ⟶ unitObj B))
    (utr : false = true → (Xt ⊗ Xr ⟶ unitObj B)) (h : hs.toNat + ht.toNat + hr.toNat ≤ 1) :
    Obj.glueHom false hr (Obj.glueHom hs ht fs ft us ut) fr ust ur ≫ (Word.assocE hs ht hr es et er h).eval ≅
      MonoidalBicategory.assoc Xs Xt Xr ≫ Obj.glueHom hs false fs (Obj.glueHom ht hr ft fr ut ur) us utr :=
  match hs, ht, hr, h, us, ut, ur with
  | false, false, false, _, _, _, _ => assocNat fs ft fr
  | true, false, false, _, us, _, _ =>
      ρ_ _ ≪≫ Word.eraseTensR _ _ fr ≪≫ whiskerLeftIso _ (leftTwoUnitor et.eval er.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat (us rfl) ft fr) _ ≪≫ α_ _ _ _
  | false, true, false, _, _, ut, _ =>
      ρ_ _ ≪≫ Word.eraseTensR _ _ fr ≪≫ whiskerLeftIso _ (middleTwoUnitor es.eval er.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat fs (ut rfl) fr) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTensL fs _ _).symm
  | false, false, true, _, _, _, ur =>
      ρ_ _ ≪≫ whiskerLeftIso _ (rightTwoUnitor es.eval et.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocNat fs ft (ur rfl)) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTensL fs _ _).symm
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)
  | true, true, true, h, _, _, _ => absurd h (by decide)

/-- The square of the inverse associator at the unit removal: `assocInvNat`, or a 2-unitor when a factor was the lone hole. -/
def Word.assocInvENat (hs ht hr : Bool) {Xs Xt Xr : B} {es et er : Obj B} (fs : Xs ⟶ es.eval) (ft : Xt ⟶ et.eval)
    (fr : Xr ⟶ er.eval) (us : hs = true → (Xs ⟶ unitObj B)) (ut : ht = true → (Xt ⟶ unitObj B))
    (ur : hr = true → (Xr ⟶ unitObj B)) (ust : false = true → (Xs ⊗ Xt ⟶ unitObj B))
    (utr : false = true → (Xt ⊗ Xr ⟶ unitObj B)) (h : hs.toNat + ht.toNat + hr.toNat ≤ 1) :
    Obj.glueHom hs false fs (Obj.glueHom ht hr ft fr ut ur) us utr ≫ (Word.assocInvE hs ht hr es et er h).eval ≅
      MonoidalBicategory.assocInv Xs Xt Xr ≫ Obj.glueHom false hr (Obj.glueHom hs ht fs ft us ut) fr ust ur :=
  match hs, ht, hr, h, us, ut, ur with
  | false, false, false, _, _, _, _ => assocInvNat fs ft fr
  | true, false, false, _, us, _, _ =>
      ρ_ _ ≪≫ whiskerLeftIso _ (Word.eraseTriL et.eval er.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (us rfl) ft fr) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTensR _ _ fr).symm
  | false, true, false, _, _, ut, _ =>
      ρ_ _ ≪≫ Word.eraseTensL fs _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriM es.eval er.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat fs (ut rfl) fr) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (Word.eraseTensR _ _ fr).symm
  | false, false, true, _, _, _, ur =>
      ρ_ _ ≪≫ Word.eraseTensL fs _ _ ≪≫ whiskerLeftIso _ (Word.eraseTriR es.eval et.eval) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat fs ft (ur rfl)) _ ≪≫ α_ _ _ _
  | true, true, false, h, _, _, _ => absurd h (by decide)
  | true, false, true, h, _, _, _ => absurd h (by decide)
  | false, true, true, h, _, _, _ => absurd h (by decide)
  | true, true, true, h, _, _, _ => absurd h (by decide)

/-- **The pseudonaturality of a coherence word at the unit removal**: `ε_s ⊙ w.erase ≅ w(I) ⊙ ε_t`, by recursion on the
word (the naturality of `a`, `a•`, `b` at the unit-removal 1-cells, the unitors and 2-unitors where a letter moves the hole,
the braiding-unit cells where a braiding moves the lone hole; the composite and the whiskers pasted as in `Word.transport`). -/
def Word.eraseNat : ∀ {s t : Obj (Option B)} (w : Word s t) (hp : w.Proper) (h : s.holes ≤ 1),
    s.eraseHom ≫ (w.erase hp h).eval ≅ (w.fill (unitObj B)).eval ≫ t.eraseHom
  | _, _, .id s, _, _ => ρ_ _ ≪≫ (λ_ _).symm
  | _, _, .assoc s t r, _, _ =>
      Word.assocENat s.isHole t.isHole r.isHole s.eraseHom t.eraseHom r.eraseHom (Obj.holeHom s) (Obj.holeHom t)
        (Obj.holeHom r) (Obj.holeHom (s.tensor t)) (Obj.holeHom (t.tensor r)) _
  | _, _, .assocInv s t r, _, _ =>
      Word.assocInvENat s.isHole t.isHole r.isHole s.eraseHom t.eraseHom r.eraseHom (Obj.holeHom s) (Obj.holeHom t)
        (Obj.holeHom r) (Obj.holeHom (s.tensor t)) (Obj.holeHom (t.tensor r)) _
  | _, _, .braid s t, _, _ => Word.braidENat s.isHole t.isHole s.eraseHom t.eraseHom (Obj.holeHom s) (Obj.holeHom t) _
  | _, _, .comp g k, hp, h => compNat (Word.eraseNat g hp.1 h) (Word.eraseNat k hp.2 _)
  | _, _, .whiskerL p g, hp, _ =>
      Word.glueLNat p.isHole _ _ p.eraseHom _ _ (Obj.holeHom p) (Obj.holeHom _) (Obj.holeHom _)
        (Word.eraseNat g hp.1 _) (Word.isHole_eq g) hp.2
  | _, _, .whiskerR g q, hp, _ =>
      Word.glueRNat _ _ q.isHole _ _ q.eraseHom (Obj.holeHom _) (Obj.holeHom _) (Obj.holeHom q)
        (Word.eraseNat g hp.1 _) (Word.isHole_eq g) hp.2

end Cattrace.BraidedMonoidalBicategory
