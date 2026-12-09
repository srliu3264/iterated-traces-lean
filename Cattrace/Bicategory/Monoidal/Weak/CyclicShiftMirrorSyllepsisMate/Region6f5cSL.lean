import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20g
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocSlotComp2
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.KappaMirrorGenericCellsNatural
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeakMirror

/-!
# Region 6f₅c (mirror), M-half, Stage 3 (B) — SL-Raᵐ: the nested right-whiskered counit `(ε ⊗ U_Y) ⊗ U_X` is the block counit `ε ⊗ U_{Y⊗X}` through `a•`

Part module of `lem_cyclic_shift_braiding_syllepsis_compat_mirror` (G1 hand BB, 2026-12-02): the mirror of RB's
`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5cSL` (md5 5e5cde27; DESIGN57.md §7.6.P0 M-(B), block B1.1), generic in
`[MonoidalBicategoryWeak B]`, both statements the letterwise mirrors of RB's at the same argument lists (generator `BB/cs/s3/gen_region.py` on `gm.py`:
objects reversed, `assoc X Y Z ↔ assocInv Z Y X`, `assocNat f g h ↔ assocInvNat h g f`, `tensorIdLeft X Y s ↔ tensorIdRight s Y X`,
`whiskerLeftEquivCounit X ε ↔ whiskerRightEquivCounit ε X`):

* `whiskerRightEquivCounit_nested_assocInv_eq X Y ε` (SL-Raᵐ) — STATEMENT FROZEN, PROOF ON LOAN (text protocol, G3): the family is CR's SL-L
  `whiskerLeftEquivCounit_nested_eq` (left whisker through `a•`, lower Region6fT20f), CR's SL-R `whiskerRightEquivCounit_nested_eq` (right whisker through `a`,
  lower Region6fT20g), RB's SL-La `whiskerLeftEquivCounit_nested_assoc_eq` (left whisker through `a`, lower Region6f5cSL); this is the fourth member, the
  right whisker through `a•`. RB's proof is at the level of the tensorator (`(tensorFun B).map₂`, `mapComp`, `mapId`), which the letterwise mirror does not
  transcribe; the proof in words is in the declaration's docstring.
* `whiskerRightEquivCounit_block_assocInv_eq X Y ε` — the same fact with the cells of the first letter on the other side (the form in which a path meets
  it); from the first statement by one exchange and two cancellations, RB's proof mirrored.
Searched before writing (2026-12-02): `grep -rlE "whiskerRightEquivCounit_nested|nested_assocInv" lean/.sandbox/G2 G3 G4` finds no statement of this kind
(the hits are uses of nested right whiskers in G2's F2 blocks); the library has SL-L, SL-R, SL-La only.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **SL-Raᵐ** (the letterwise mirror of RB's `whiskerLeftEquivCounit_nested_assoc_eq X Y ε`, lower Region6f5cSL, at the same arguments). For an equivalence
counit `ε : s' ≫ s ≅ 𝟙 Z`: the nested right-whiskered counit `(ε ⊗ U_Y) ⊗ U_X` under `a•_{Z,Y,X}` is the `a•`-naturality squares of the two letters
(inverted), the two unit constraints `tensorIdRight` and the block counit `ε ⊗ U_{Y⊗X}` — an equality of isomorphisms
`a• ⊙ (((s' ⊗ U_Y) ⊗ U_X) ⊙ ((s ⊗ U_Y) ⊗ U_X)) ≅ a•`.

**Source.** RB's SL-La (lower Region6f5cSL l. 40–143), itself "the `a`-twin of CR's SL-L with the same proof"; CR's SL-R
`whiskerRightEquivCounit_nested_eq` (lower Region6fT20g) is the right-whisker proof through `a` and shows the right-slot bookkeeping.

**Proof (in words; RB's six steps in the first slot).** After `ext` and unfolding `≪⊗≫`:
(1) `hN`: the nested counit `(whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X).hom` expanded — unfold `whiskerRightEquivCounit` twice: the
tensorator junk `tensorRightComp`⁻¹, `(tensorFun B).map₂` of the pair `(ε.hom ⊗ 𝟙) ×ₘ 𝟙`, the unit of `⊗`; merge with `← PrelaxFunctor.map₂_comp_assoc`,
close by `Prod.ext`.
(2) `hι`, `hι'`: `assocInvNat_id_id_id` (SlotRemovalSteps l. 554; primed form SlotUnitForms l. 1066) — the `a•`-naturality at three identities is the
unit swap past `a•`.
(3) the naturality of `a•_{(−, U_Y, U_X)}` at the 2-cell `ε.hom` in the FIRST slot (`assocInvNat_natural₁`, ThreeBlockCells/KappaGenericCellsNatural
l. 104) and its composition law in the first slot at `(s', s)` — the `a•`-twin of `assocNat_comp_id_id_hom` (ThreeBlockCells/AssocSlotComp l. 154); if
it is not in the library, derive it from the `a`-form by `assocInvNat_symm_eq_vmate_weak_mirror` (G2 hand o5) or prove it as AssocSlotComp proves
`assocInvNat_id_id_comp` (l. 221) with the slots exchanged.
(4) `hJ`: the identity-slot junk of the composition law cancels (`(tensorFun B).map₂ i.hom ≫ (tensorFun B).map₂ i.inv = 𝟙`).
(5) `TE`: the tail — the remaining pseudofunctor junk of `⊗` on `(s' ⊙ s) ⊗ (U_Y ⊗ U_X)` — is the two unit constraints `tensorIdRight s' Y X`,
`tensorIdRight s Y X` and the block counit `whiskerRightEquivCounit ε (Y ⊗ X)` (RB's `TE`, with `mapComp_hom_whiskerRight` /
`map₂_whiskerLeft_mapComp_inv` in place of the left forms, and `tensorRightComp_id_id_mapId`).
(6) `key`, `key'`: assemble as RB does (`← TE`, `hι'`, the naturality and the composition law of (3), `hJ`, `hN`), then cancel the inverses. -/
theorem whiskerRightEquivCounit_nested_assocInv_eq (X Y : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) :
    whiskerLeftIso (assocInv Z Y X) (whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X) ≪≫ ρ_ (assocInv Z Y X) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (assocInvNat s' (𝟙 Y) (𝟙 X)).symm ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≪⊗≫
      whiskerLeftIso (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (assocInvNat s (𝟙 Y) (𝟙 X)).symm ≪⊗≫
      whiskerRightIso (whiskerRightIso (tensorIdRight s' Y X) (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≪≫ whiskerLeftIso (s' ⊗ₘ 𝟙 (Y ⊗ X)) (tensorIdRight s Y X)) (assocInv Z Y X) ≪⊗≫
      whiskerRightIso (whiskerRightEquivCounit ε (Y ⊗ X)) (assocInv Z Y X) ≪⊗≫
      Iso.refl _ := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  -- (1) the nested counit expanded (CR's `hN` of SL-R, lower Region6fT20g, at `(Y, X)`)
  have hN : (whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X).hom =
      (tensorRightComp (s' ⊗ₘ 𝟙 Y) (s ⊗ₘ 𝟙 Y) X).hom ≫
        (tensorFun B).map₂ (Prod.mkHom (tensorRightComp s' s Y).hom (𝟙 (𝟙 X))) ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 Y)))) (𝟙 (𝟙 X))) ≫
        (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).mapId (Z, Y)).hom (𝟙 (𝟙 X))) ≫ ((tensorFun B).mapId (Z ⊗ Y, X)).hom := by
    simp only [whiskerRightEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    exact Prod.ext (by simp) (by simp)
  -- (2) the unit axiom of `a•` at `(Z, Y, X)`: `a•_{(U_Z, U_Y, U_X)}` is the unit swap past `a•` (`assocInvNat_id_id_id`)
  have hι : (assocInvNat (𝟙 Z) (𝟙 Y) (𝟙 X)).hom ≫
      assocInv Z Y X ◁ (tensorIdLeft Z Y (𝟙 X)).hom ≫
      assocInv Z Y X ◁ ((tensorFun B).mapId (Z ⊗ Y, X)).hom ≫ (ρ_ (assocInv Z Y X)).hom =
      ((tlWhisk Z ((tensorFun B).mapId (Y, X))).hom ≫ ((tensorFun B).mapId (Z, Y ⊗ X)).hom) ▷ assocInv Z Y X ≫ (λ_ (assocInv Z Y X)).hom := by
    rw [assocInvNat_id_id_id]
    simp only [unitSwapIso_hom, Iso.trans_hom, Iso.trans_inv, Category.assoc, whiskerLeft_comp, whiskerLeft_inv_hom_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hι' : (assocInvNat (𝟙 Z) (𝟙 Y) (𝟙 X)).hom ≫
      assocInv Z Y X ◁ (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).mapId (Z, Y)).hom (𝟙 (𝟙 X))) ≫
      assocInv Z Y X ◁ ((tensorFun B).mapId (Z ⊗ Y, X)).hom ≫ (ρ_ (assocInv Z Y X)).hom =
      ((tlWhisk Z ((tensorFun B).mapId (Y, X))).hom ≫ ((tensorFun B).mapId (Z, Y ⊗ X)).hom) ▷ assocInv Z Y X ≫ (λ_ (assocInv Z Y X)).hom := hι
  -- (4) cancellation of the identity-slot junk of `assocInvNat_comp_id_id` (it sits in the SECOND factor of `⊗`)
  have hmap : ∀ {a b : B × B} {f g : a ⟶ b} (i : f ≅ g), (tensorFun B).map₂ i.hom ≫ (tensorFun B).map₂ i.inv = 𝟙 _ := fun i => by
    rw [← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id]
  have hJ : (((tensorFun B).mapComp (Prod.mkHom s' (𝟙 Y ⊗ₘ 𝟙 X)) (Prod.mkHom s (𝟙 Y ⊗ₘ 𝟙 X))).inv ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (s' ≫ s)) ((tensorRightComp (𝟙 Y) (𝟙 Y) X).hom ≫ (tensorFun B).map₂ (Prod.mkHom (λ_ (𝟙 Y)).hom (𝟙 (𝟙 X)))))) ≫
      ((tensorFun B).map₂ (Prod.mkHom (𝟙 (s' ≫ s)) ((tensorFun B).map₂ (Prod.mkHom (λ_ (𝟙 Y)).inv (𝟙 (𝟙 X))) ≫ (tensorRightComp (𝟙 Y) (𝟙 Y) X).inv)) ≫
        ((tensorFun B).mapComp (Prod.mkHom s' (𝟙 Y ⊗ₘ 𝟙 X)) (Prod.mkHom s (𝟙 Y ⊗ₘ 𝟙 X))).hom) = 𝟙 _ := by
    have e := hmap (a := (Z, Y ⊗ X)) (b := (Z, Y ⊗ X)) (Iso.prod (Iso.refl (s' ≫ s)) (tensorRightComp (𝟙 Y) (𝟙 Y) X ≪≫ (tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Y)) (Iso.refl (𝟙 X)))))
    simp only [Iso.prod_hom, Iso.prod_inv, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      Iso.refl_hom, Iso.refl_inv] at e
    simp only [Category.assoc]
    rw [reassoc_of% e, Iso.inv_hom_id]
  -- (5) the tail: the junk of `⊗` on `(s' ≫ s) ⊗ (U_Y ⊗ U_X)` is the two `tensorIdRight` and the block counit (CR's `TE` of SL-R at `(Y, X)`)
  have TE : ((tensorFun B).mapComp (Prod.mkHom s' (𝟙 Y ⊗ₘ 𝟙 X)) (Prod.mkHom s (𝟙 Y ⊗ₘ 𝟙 X))).inv ≫
        (tensorFun B).map₂ (Prod.mkHom (𝟙 (s' ≫ s)) ((tensorRightComp (𝟙 Y) (𝟙 Y) X).hom ≫ (tensorFun B).map₂ (Prod.mkHom (λ_ (𝟙 Y)).hom (𝟙 (𝟙 X))))) ≫
        (tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 Y ⊗ₘ 𝟙 X))) ≫ (tlWhisk Z ((tensorFun B).mapId (Y, X))).hom ≫ ((tensorFun B).mapId (Z, Y ⊗ X)).hom =
      (tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom ≫
        (whiskerRightEquivCounit ε (Y ⊗ X)).hom := by
    simp only [whiskerRightEquivCounit, tensorRightComp, tensorIdRight, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc]
    have wl : ∀ {a b c : B × B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) {d : (tensorFun B).obj a ⟶ (tensorFun B).obj c}
        (k : (tensorFun B).map (f ≫ h) ⟶ d),
        (tensorFun B).map f ◁ (tensorFun B).map₂ η ≫ ((tensorFun B).mapComp f h).inv ≫ k =
          ((tensorFun B).mapComp f g).inv ≫ (tensorFun B).map₂ (f ◁ η) ≫ k := by
      intro a b c f g h η d k
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, ← BraidedMonoidalBicategory.mapComp_hom_whiskerLeft, Iso.inv_hom_id_assoc]
    erw [wl, BraidedMonoidalBicategory.map₂_whiskerRight_mapComp_inv_assoc (tensorFun B)]
    simp only [← PrelaxFunctor.map₂_comp_assoc]
    congr 3
    refine Prod.ext ?_ ?_
    · simp
    · simp
      rw [← PrelaxFunctor.map₂_comp_assoc]
      have e : Prod.mkHom (𝟙 (𝟙 Y ≫ 𝟙 Y)) (ρ_ (𝟙 X)).hom ≫ Prod.mkHom (ρ_ (𝟙 Y)).hom (𝟙 (𝟙 X)) =
          Prod.mkHom (ρ_ (𝟙 Y)).hom (ρ_ (𝟙 X)).hom :=
        Prod.ext (by simp) (by simp)
      rw [e, ← Category.assoc, tensorLeftComp_id_id_mapId, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
        ← unitors_equal, leftUnitor_naturality]
      rfl
  -- (6) the inverse-free core: the two `a•`-naturalities, then the nested counit under `a•`, is the block counit whiskered by `a•`
  have key : (α_ (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) (assocInv Z Y X)).hom ≫
        (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).hom ≫ (α_ _ _ _).inv ≫
        (assocInvNat s' (𝟙 Y) (𝟙 X)).hom ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫
        assocInv Z Y X ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X).hom ≫ (ρ_ (assocInv Z Y X)).hom =
      ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom ≫
        (whiskerRightEquivCounit ε (Y ⊗ X)).hom) ▷ assocInv Z Y X ≫ (λ_ (assocInv Z Y X)).hom := by
    symm
    calc ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom ≫
            (whiskerRightEquivCounit ε (Y ⊗ X)).hom) ▷ assocInv Z Y X ≫ (λ_ (assocInv Z Y X)).hom
        = (((tensorFun B).mapComp (Prod.mkHom s' (𝟙 Y ⊗ₘ 𝟙 X)) (Prod.mkHom s (𝟙 Y ⊗ₘ 𝟙 X))).inv ≫
            (tensorFun B).map₂ (Prod.mkHom (𝟙 (s' ≫ s)) ((tensorRightComp (𝟙 Y) (𝟙 Y) X).hom ≫ (tensorFun B).map₂ (Prod.mkHom (λ_ (𝟙 Y)).hom (𝟙 (𝟙 X)))))) ▷ assocInv Z Y X ≫
          ((tensorFun B).map₂ (Prod.mkHom ε.hom (𝟙 (𝟙 Y ⊗ₘ 𝟙 X))) ▷ assocInv Z Y X ≫ (assocInvNat (𝟙 Z) (𝟙 Y) (𝟙 X)).hom) ≫
          assocInv Z Y X ◁ (tensorFun B).map₂ (Prod.mkHom ((tensorFun B).mapId (Z, Y)).hom (𝟙 (𝟙 X))) ≫
          assocInv Z Y X ◁ ((tensorFun B).mapId (Z ⊗ Y, X)).hom ≫ (ρ_ (assocInv Z Y X)).hom := by
          rw [← TE]
          simp only [comp_whiskerRight, Category.assoc]
          rw [hι']
          simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by
          -- (3) the naturality of `a•_{(−, U_Y, U_X)}` at `ε` in the first slot and its composition law at `(s', s)`
          rw [assocInvNat_natural₁ ε.hom (𝟙 Y) (𝟙 X), assocInvNat_comp_id_id]
          simp only [Category.assoc]
          rw [← comp_whiskerRight_assoc, hJ, id_whiskerRight, Category.id_comp, hN]
          simp only [whiskerLeft_comp, Category.assoc]
  have key' : assocInv Z Y X ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X).hom ≫ (ρ_ (assocInv Z Y X)).hom =
      (α_ _ _ _).inv ≫ (assocInvNat s' (𝟙 Y) (𝟙 X)).inv ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (α_ _ _ _).hom ≫
        (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).inv ≫ (α_ _ _ _).inv ≫
        ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom ≫
          (whiskerRightEquivCounit ε (Y ⊗ X)).hom) ▷ assocInv Z Y X ≫ (λ_ (assocInv Z Y X)).hom := by
    rw [← key]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  rw [key']
  bicategory

/-- The letterwise mirror of `whiskerLeftEquivCounit_block_assoc_eq` (lower module Region6f5cSL). -/
theorem whiskerRightEquivCounit_block_assocInv_eq (X Y : B) {Z Y₀ : B} {s : Y₀ ⟶ Z} {s' : Z ⟶ Y₀} (ε : s' ≫ s ≅ 𝟙 Z) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (s' ⊗ₘ 𝟙 (Y ⊗ X)) (assocInvNat s (𝟙 Y) (𝟙 X)).symm ≪⊗≫
      whiskerLeftIso (s' ⊗ₘ 𝟙 (Y ⊗ X)) (whiskerRightIso (tensorIdRight s Y X) (assocInv Z Y X)) ≪⊗≫
      whiskerRightIso (whiskerRightEquivCounit ε (Y ⊗ X)) (assocInv Z Y X) ≪⊗≫
      Iso.refl _ : (s' ⊗ₘ 𝟙 (Y ⊗ X)) ≫ assocInv Y₀ Y X ≫ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≅
      assocInv Z Y X) = Iso.refl _ ≪⊗≫ whiskerRightIso (tensorIdRight s' Y X).symm (assocInv Y₀ Y X ≫ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ≪⊗≫
      whiskerRightIso (assocInvNat s' (𝟙 Y) (𝟙 X)) ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≪⊗≫
      whiskerLeftIso (assocInv Z Y X) (whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X) ≪⊗≫
      Iso.refl _ := by
  have hSL := congrArg Iso.hom (whiskerRightEquivCounit_nested_assocInv_eq X Y ε)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hSL
  have hN : assocInv Z Y X ◁ (whiskerRightEquivCounit (whiskerRightEquivCounit ε Y) X).hom = (𝟙 _ ⊗≫ (assocInvNat s' (𝟙 Y) (𝟙 X)).inv ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ⊗≫ (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).inv ⊗≫ ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom) ▷ assocInv Z Y X ⊗≫ (whiskerRightEquivCounit ε (Y ⊗ X)).hom ▷ assocInv Z Y X ⊗≫ 𝟙 _) ≫ (ρ_ (assocInv Z Y X)).inv := by
    rw [← cancel_mono (ρ_ (assocInv Z Y X)).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hSL
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [hN]
  symm
  calc _ = 𝟙 _ ⊗≫ (tensorIdRight s' Y X).inv ▷ (assocInv Y₀ Y X ≫ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        ((assocInvNat s' (𝟙 Y) (𝟙 X)).hom ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X) ≫ (assocInvNat s' (𝟙 Y) (𝟙 X)).inv ▷ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ⊗≫
        (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).inv ⊗≫
        ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom) ▷ assocInv Z Y X ⊗≫
        (whiskerRightEquivCounit ε (Y ⊗ X)).hom ▷ assocInv Z Y X ⊗≫
        𝟙 _ := by
          bicategory
    _ = 𝟙 _ ⊗≫ ((tensorIdRight s' Y X).inv ▷ (assocInv Y₀ Y X ≫ ((s ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).inv) ⊗≫
          ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom) ▷ assocInv Z Y X ⊗≫
          (whiskerRightEquivCounit ε (Y ⊗ X)).hom ▷ assocInv Z Y X ⊗≫
          𝟙 _ := by
          rw [hom_inv_whiskerRight]
          bicategory
    _ = 𝟙 _ ⊗≫ ((s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).inv ≫ (tensorIdRight s' Y X).inv ▷ ((s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ assocInv Z Y X)) ⊗≫
          ((tensorIdRight s' Y X).hom ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X)) ≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (tensorIdRight s Y X).hom) ▷ assocInv Z Y X ⊗≫
          (whiskerRightEquivCounit ε (Y ⊗ X)).hom ▷ assocInv Z Y X ⊗≫
          𝟙 _ := by
          rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ (assocInvNat s (𝟙 Y) (𝟙 X)).inv ⊗≫
          (((tensorIdRight s' Y X).inv ≫ (tensorIdRight s' Y X).hom) ▷ (s ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 X))) ▷ assocInv Z Y X ⊗≫
          (s' ⊗ₘ 𝟙 (Y ⊗ X)) ◁ ((tensorIdRight s Y X).hom ▷ assocInv Z Y X) ⊗≫
          (whiskerRightEquivCounit ε (Y ⊗ X)).hom ▷ assocInv Z Y X ⊗≫
          𝟙 _ := by
          bicategory
    _ = _ := by
          rw [Iso.inv_hom_id]
          bicategory

end MonoidalBicategory
end Cattrace

