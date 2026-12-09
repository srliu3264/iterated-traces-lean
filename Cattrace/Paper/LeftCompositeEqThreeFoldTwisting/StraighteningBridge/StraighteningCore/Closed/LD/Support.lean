import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.DualTriangle1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.MergeAssoc
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.MN.Exch

/-!
# The generic laws of the insertion ladder (source: G2, 2026-10-26, lean/.sandbox/G2/G4handoff/ldbricks/BODIES.md (md5 cc198d54a14f922cb0b4780b4ffa2adb); slide laws: G2, 2026-10-26, lean/.sandbox/G2/G4handoff/ldbricks/BODIES.md (md5 59db47855bcae861b3b31cc7cce980fe; batches 2-3, batch 1 unchanged on top))
`section LdSwapGeneric`, over any bicategory: `ldExchMove`, `ldExchIns`, `ldExchOpen` (interchanges of a two-event swap, a one-event
insertion and an opening with a later cell), `ldSwapMoveLayer` (the swap law at the move's depth) and `ldSwapTStarLayer`, `ldSwapTStarLayer₃` (the anchor
layer: the pair inserted and opened at an earlier position rides along); then `ldSlideCore` (the core of the slide law: the unit box carried across the
crossing, `braidNat_natural` and `braidNat_id_id_inv`) and `section LdSlideGeneric` (`ldExchIns_chain`, `ldExchMove_chain`, `ldSlideMoveLayer`: the slide law
with the fixed pair below the move). Used by the ladder bricks `lcl<k>LDt` of the special moves whose bodies G2 delivered (core_ladder.LD_BODIES);
G2's texts verbatim (md5 2f7d5582f823a3a9c7d5823ec759edaa and 16e65327da49bd9b7f71a9a0c2e03afc).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### The swap law of a ladder, generically (any bicategory): the inserted unit box rides with its anchor past a swap -/

section LdSwapGeneric

variable {C : Type*} [Bicategory C]

/-- A swap `m : E ≫ Nb ≅ Nb' ≫ E'` of two events interchanges with a cell `θ` on the later factors. -/
theorem ldExchMove {p p' q q' z : C} {E : p ⟶ q} {Nb : q ⟶ q'} {Nb' : p ⟶ p'} {E' : p' ⟶ q'} (m : E ≫ Nb ≅ Nb' ≫ E')
    {Y Y' : q' ⟶ z} (θ : Y ⟶ Y') :
    E ◁ (Nb ◁ θ) ≫ (α_ E Nb Y').inv ≫ m.hom ▷ Y' ≫ (α_ Nb' E' Y').hom =
      (α_ E Nb Y).inv ≫ m.hom ▷ Y ≫ (α_ Nb' E' Y).hom ≫ Nb' ◁ (E' ◁ θ) := by
  calc _ = (α_ E Nb Y).inv ≫ ((E ≫ Nb) ◁ θ ≫ m.hom ▷ Y') ≫ (α_ Nb' E' Y').hom := by bicategory
    _ = (α_ E Nb Y).inv ≫ (m.hom ▷ Y ≫ (Nb' ≫ E') ◁ θ) ≫ (α_ Nb' E' Y').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- A one-event insertion from the identity interchanges with a cell on the later factors. -/
theorem ldExchIns {a z : C} {U : a ⟶ a} (υ : U ≅ 𝟙 a) {S S' : a ⟶ z} (θ : S ⟶ S') :
    θ ≫ (λ_ S').inv ≫ υ.inv ▷ S' = (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ θ := by
  calc _ = (λ_ S).inv ≫ (𝟙 a ◁ θ ≫ υ.inv ▷ S') := by bicategory
    _ = (λ_ S).inv ≫ (υ.inv ▷ S ≫ U ◁ θ) := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The opening of one event into two interchanges with a cell on the later factors. -/
theorem ldExchOpen {a e z : C} {U : a ⟶ a} {Eb : a ⟶ e} {Ca : e ⟶ a} (ω : U ≅ Eb ≫ Ca) {S S' : a ⟶ z} (θ : S ⟶ S') :
    U ◁ θ ≫ ω.hom ▷ S' ≫ (α_ Eb Ca S').hom = ω.hom ▷ S ≫ (α_ Eb Ca S).hom ≫ Eb ◁ (Ca ◁ θ) := by
  calc _ = (U ◁ θ ≫ ω.hom ▷ S') ≫ (α_ Eb Ca S').hom := by bicategory
    _ = (ω.hom ▷ S ≫ (Eb ≫ Ca) ◁ θ) ≫ (α_ Eb Ca S').hom := by rw [whisker_exchange]
    _ = _ := by bicategory

/-- **The move layer of the swap law.** Events `E`, `Nb` swapped by `m` into `Nb'`, `E'`; the unit box `T` (removed by `ι`,
opened by `o`) inserted after `Nb`, or its twin `T'` inserted after `Nb'`; `s` swaps `T` past `E'`. Given the core
`E' ◁ ι⁻¹ ≫ s = ρ ≫ λ⁻¹ ≫ ι'⁻¹ ▷ E'`, the swap followed by the insertion and opening of `T'` is the insertion and opening of
`T`, the swap, the closing of `T`, its swap past `E'` and the opening of `T'`. -/
theorem ldSwapMoveLayer {p p' q q' c c' z : C} {E : p ⟶ q} {Nb : q ⟶ q'} {Nb' : p ⟶ p'} {E' : p' ⟶ q'}
    (m : E ≫ Nb ≅ Nb' ≫ E') {T : q' ⟶ q'} {T' : p' ⟶ p'} (ι : T ≅ 𝟙 q') (ι' : T' ≅ 𝟙 p') (s : E' ≫ T ≅ T' ≫ E')
    {Cc : q' ⟶ c} {Ed : c ⟶ q'} (o : T ≅ Cc ≫ Ed) {Cc' : p' ⟶ c'} {Ed' : c' ⟶ p'} (o' : T' ≅ Cc' ≫ Ed') (R : q' ⟶ z)
    (core : E' ◁ ι.inv ≫ s.hom = (ρ_ E').hom ≫ (λ_ E').inv ≫ ι'.inv ▷ E') :
    (α_ E Nb R).inv ≫ m.hom ▷ R ≫ (α_ Nb' E' R).hom ≫
      Nb' ◁ ((λ_ (E' ≫ R)).inv ≫ ι'.inv ▷ (E' ≫ R)) ≫ Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) =
    E ◁ (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R)) ≫ E ◁ (Nb ◁ (o.hom ▷ R ≫ (α_ Cc Ed R).hom)) ≫
      (α_ E Nb (Cc ≫ Ed ≫ R)).inv ≫ m.hom ▷ (Cc ≫ Ed ≫ R) ≫ (α_ Nb' E' (Cc ≫ Ed ≫ R)).hom ≫
      Nb' ◁ (E' ◁ ((α_ Cc Ed R).inv ≫ o.inv ▷ R)) ≫ Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
      Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) := by
  have h1 := ldExchMove m (o.hom ▷ R ≫ (α_ Cc Ed R).hom)
  have h2 := ldExchMove m ((λ_ R).inv ≫ ι.inv ▷ R)
  have hoc : (o.hom ▷ R ≫ (α_ Cc Ed R).hom) ≫ (α_ Cc Ed R).inv ≫ o.inv ▷ R = 𝟙 _ := by simp
  have h3 : E' ◁ ((λ_ R).inv ≫ ι.inv ▷ R) ≫ (α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom =
      (λ_ (E' ≫ R)).inv ≫ ι'.inv ▷ (E' ≫ R) := by
    calc _ = 𝟙 _ ⊗≫ (E' ◁ ι.inv ≫ s.hom) ▷ R ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((ρ_ E').hom ≫ (λ_ E').inv ≫ ι'.inv ▷ E') ▷ R ⊗≫ 𝟙 _ := by rw [core]
      _ = _ := by bicategory
  symm
  calc E ◁ (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R)) ≫ E ◁ (Nb ◁ (o.hom ▷ R ≫ (α_ Cc Ed R).hom)) ≫
        (α_ E Nb (Cc ≫ Ed ≫ R)).inv ≫ m.hom ▷ (Cc ≫ Ed ≫ R) ≫ (α_ Nb' E' (Cc ≫ Ed ≫ R)).hom ≫
        Nb' ◁ (E' ◁ ((α_ Cc Ed R).inv ≫ o.inv ▷ R)) ≫ Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
        Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom)
      = E ◁ (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R)) ≫
        (E ◁ (Nb ◁ (o.hom ▷ R ≫ (α_ Cc Ed R).hom)) ≫
          (α_ E Nb (Cc ≫ Ed ≫ R)).inv ≫ m.hom ▷ (Cc ≫ Ed ≫ R) ≫ (α_ Nb' E' (Cc ≫ Ed ≫ R)).hom) ≫
        Nb' ◁ (E' ◁ ((α_ Cc Ed R).inv ≫ o.inv ▷ R)) ≫ Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
        Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) := by simp only [Category.assoc]
    _ = E ◁ (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R)) ≫
        ((α_ E Nb (T ≫ R)).inv ≫ m.hom ▷ (T ≫ R) ≫ (α_ Nb' E' (T ≫ R)).hom ≫ Nb' ◁ (E' ◁ (o.hom ▷ R ≫ (α_ Cc Ed R).hom))) ≫
        Nb' ◁ (E' ◁ ((α_ Cc Ed R).inv ≫ o.inv ▷ R)) ≫ Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
        Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) := by rw [h1]
    _ = (E ◁ (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R)) ≫
        (α_ E Nb (T ≫ R)).inv ≫ m.hom ▷ (T ≫ R) ≫ (α_ Nb' E' (T ≫ R)).hom) ≫
        Nb' ◁ (E' ◁ ((o.hom ▷ R ≫ (α_ Cc Ed R).hom) ≫ (α_ Cc Ed R).inv ≫ o.inv ▷ R)) ≫
        Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
        Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) := by
          simp only [Category.assoc, whiskerLeft_comp]
    _ = ((α_ E Nb R).inv ≫ m.hom ▷ R ≫ (α_ Nb' E' R).hom ≫ Nb' ◁ (E' ◁ ((λ_ R).inv ≫ ι.inv ▷ R))) ≫
        Nb' ◁ (E' ◁ (𝟙 _)) ≫
        Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
        Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) := by rw [h2, hoc]
    _ = (α_ E Nb R).inv ≫ m.hom ▷ R ≫ (α_ Nb' E' R).hom ≫
        Nb' ◁ (E' ◁ ((λ_ R).inv ≫ ι.inv ▷ R) ≫ (α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom) ≫
        Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom) := by
          simp only [Category.assoc, whiskerLeft_comp, whiskerLeft_id, Category.id_comp]
    _ = _ := by rw [h3]

/-- **The anchor layer of the swap law.** The pair `TStar` (box `U`, removed by `υ`, opened by `ω`) inserted at a fixed
earlier position rides along: the brick reduces to the identity of the deeper cells. -/
theorem ldSwapTStarLayer {a e z : C} {U : a ⟶ a} (υ : U ≅ 𝟙 a) {Eb : a ⟶ e} {Ca : e ⟶ a} (ω : U ≅ Eb ≫ Ca)
    {S S' S'' S₂ Z : a ⟶ z} (hs : S ⟶ S') (β₂ : S' ⟶ S'') (β₄ : S'' ⟶ Z) (α₂ : S ⟶ S₂) (γ : S₂ ⟶ Z)
    (h : hs ≫ β₂ ≫ β₄ = α₂ ≫ γ) :
    hs ≫ (λ_ S').inv ≫ υ.inv ▷ S' ≫ U ◁ β₂ ≫ ω.hom ▷ S'' ≫ (α_ Eb Ca S'').hom ≫ Eb ◁ (Ca ◁ β₄) =
      (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ α₂ ≫ ω.hom ▷ S₂ ≫ (α_ Eb Ca S₂).hom ≫ Eb ◁ (Ca ◁ γ) := by
  calc hs ≫ (λ_ S').inv ≫ υ.inv ▷ S' ≫ U ◁ β₂ ≫ ω.hom ▷ S'' ≫ (α_ Eb Ca S'').hom ≫ Eb ◁ (Ca ◁ β₄)
      = (hs ≫ (λ_ S').inv ≫ υ.inv ▷ S') ≫ U ◁ β₂ ≫ ω.hom ▷ S'' ≫ (α_ Eb Ca S'').hom ≫ Eb ◁ (Ca ◁ β₄) := by
          simp only [Category.assoc]
    _ = ((λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ hs) ≫ U ◁ β₂ ≫ (ω.hom ▷ S'' ≫ (α_ Eb Ca S'').hom ≫ Eb ◁ (Ca ◁ β₄)) := by
          rw [ldExchIns]
    _ = (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ hs ≫ U ◁ β₂ ≫ (U ◁ β₄ ≫ ω.hom ▷ Z ≫ (α_ Eb Ca Z).hom) := by
          rw [← ldExchOpen]; simp only [Category.assoc]
    _ = (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ (hs ≫ β₂ ≫ β₄) ≫ ω.hom ▷ Z ≫ (α_ Eb Ca Z).hom := by
          simp only [Category.assoc, whiskerLeft_comp]
    _ = (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ (α₂ ≫ γ) ≫ ω.hom ▷ Z ≫ (α_ Eb Ca Z).hom := by rw [h]
    _ = (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ α₂ ≫ (U ◁ γ ≫ ω.hom ▷ Z ≫ (α_ Eb Ca Z).hom) := by
          simp only [Category.assoc, whiskerLeft_comp]
    _ = _ := by rw [ldExchOpen]

/-- `ldSwapTStarLayer` with the hand cell given as a composite of three factors (a swap `α⁻¹ ≫ m ▷ R ≫ α` at the anchor's
own depth). -/
theorem ldSwapTStarLayer₃ {a e z : C} {U : a ⟶ a} (υ : U ≅ 𝟙 a) {Eb : a ⟶ e} {Ca : e ⟶ a} (ω : U ≅ Eb ≫ Ca)
    {S S₁ S₃ S' S'' S₂ Z : a ⟶ z} (hs₁ : S ⟶ S₁) (hs₂ : S₁ ⟶ S₃) (hs₃ : S₃ ⟶ S') (β₂ : S' ⟶ S'') (β₄ : S'' ⟶ Z)
    (α₂ : S ⟶ S₂) (γ : S₂ ⟶ Z) (h : hs₁ ≫ hs₂ ≫ hs₃ ≫ β₂ ≫ β₄ = α₂ ≫ γ) :
    hs₁ ≫ hs₂ ≫ hs₃ ≫ (λ_ S').inv ≫ υ.inv ▷ S' ≫ U ◁ β₂ ≫ ω.hom ▷ S'' ≫ (α_ Eb Ca S'').hom ≫ Eb ◁ (Ca ◁ β₄) =
      (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ α₂ ≫ ω.hom ▷ S₂ ≫ (α_ Eb Ca S₂).hom ≫ Eb ◁ (Ca ◁ γ) := by
  have := ldSwapTStarLayer υ ω (hs₁ ≫ hs₂ ≫ hs₃) β₂ β₄ α₂ γ (by simpa only [Category.assoc] using h)
  simpa only [Category.assoc] using this

end LdSwapGeneric

/-- **The core of the slide law** (`(braidNat (𝟙 X) f).symm`, the unit box `f ≅ 𝟙 Y` on the strand `Y` carried across
`b_{X,Y}`; inserted by `trIso φ.symm X ≪≫ ι` after the crossing, by `tlIso X φ.symm ≪≫ ι` before it):
`braidNat_natural` at `φ` (inverse form) and the unit case `braidNat_id_id_inv`. -/
theorem ldSlideCore {X Y : B} {f : Y ⟶ Y} (φ : 𝟙 Y ≅ f) :
    braid X Y ◁ (trIso φ.symm X ≪≫ (tensorFun B).mapId (Y, X)).inv ≫ (braidNat (𝟙 X) f).inv =
      (ρ_ (braid X Y)).hom ≫ (λ_ (braid X Y)).inv ≫
        (tlIso X φ.symm ≪≫ (tensorFun B).mapId (X, Y)).inv ▷ braid X Y := by
  have e1 : (trIso φ.symm X ≪≫ (tensorFun B).mapId (Y, X)).inv =
      ((tensorFun B).mapId (Y, X)).inv ≫ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 X)) := rfl
  have e2 : (tlIso X φ.symm ≪≫ (tensorFun B).mapId (X, Y)).inv =
      ((tensorFun B).mapId (X, Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ.hom) := rfl
  have hinv : braid X Y ◁ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 X)) ≫ (braidNat (𝟙 X) f).inv =
      (braidNat (𝟙 X) (𝟙 Y)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ.hom) ▷ braid X Y := by
    rw [Iso.comp_inv_eq, Category.assoc, braidNat_natural, Iso.inv_hom_id_assoc]
  rw [e1, e2, whiskerLeft_comp, Category.assoc, hinv, braidNat_id_id_inv, comp_whiskerRight]
  simp only [Category.assoc, whiskerLeft_inv_hom_assoc]


/-! ### The slide law with the riding pair at the move's own depth and the fixed pair deeper (generic) -/

section LdSlideGeneric

variable {C : Type*} [Bicategory C]

/-- `ldExchIns` in a chain. -/
theorem ldExchIns_chain {a z : C} {U : a ⟶ a} (υ : U ≅ 𝟙 a) {S S' : a ⟶ z} (θ : S ⟶ S') {Z : a ⟶ z}
    (h : U ≫ S' ⟶ Z) :
    (λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ θ ≫ h = θ ≫ (λ_ S').inv ≫ υ.inv ▷ S' ≫ h := by
  calc _ = ((λ_ S).inv ≫ υ.inv ▷ S ≫ U ◁ θ) ≫ h := by simp only [Category.assoc]
    _ = (θ ≫ (λ_ S').inv ≫ υ.inv ▷ S') ≫ h := by rw [ldExchIns]
    _ = _ := by simp only [Category.assoc]

/-- `ldExchMove` in a chain. -/
theorem ldExchMove_chain {p p' q q' z : C} {E : p ⟶ q} {Nb : q ⟶ q'} {Nb' : p ⟶ p'} {E' : p' ⟶ q'}
    (m : E ≫ Nb ≅ Nb' ≫ E') {Y Y' : q' ⟶ z} (θ : Y ⟶ Y') {Z : p ⟶ z} (h : Nb' ≫ E' ≫ Y' ⟶ Z) :
    (α_ E Nb Y).inv ≫ m.hom ▷ Y ≫ (α_ Nb' E' Y).hom ≫ Nb' ◁ (E' ◁ θ) ≫ h =
      E ◁ (Nb ◁ θ) ≫ (α_ E Nb Y').inv ≫ m.hom ▷ Y' ≫ (α_ Nb' E' Y').hom ≫ h := by
  calc _ = ((α_ E Nb Y).inv ≫ m.hom ▷ Y ≫ (α_ Nb' E' Y).hom ≫ Nb' ◁ (E' ◁ θ)) ≫ h := by simp only [Category.assoc]
    _ = (E ◁ (Nb ◁ θ) ≫ (α_ E Nb Y').inv ≫ m.hom ▷ Y' ≫ (α_ Nb' E' Y').hom) ≫ h := by rw [ldExchMove]
    _ = _ := by simp only [Category.assoc]

/-- **The slide law with the fixed pair below the move**: as `ldSwapMoveLayer`, with the cells `θ₁`, `θ₂` of the fixed
pair's insertion and opening acting on the rest `R₀ → R₁ → R₂` below everything (they commute to the front; the two
runs then differ by `ldSwapMoveLayer` at `R₂`). -/
theorem ldSlideMoveLayer {p p' q q' c c' z : C} {E : p ⟶ q} {Nb : q ⟶ q'} {Nb' : p ⟶ p'} {E' : p' ⟶ q'}
    (m : E ≫ Nb ≅ Nb' ≫ E') {T : q' ⟶ q'} {T' : p' ⟶ p'} (ι : T ≅ 𝟙 q') (ι' : T' ≅ 𝟙 p') (s : E' ≫ T ≅ T' ≫ E')
    {Cc : q' ⟶ c} {Ed : c ⟶ q'} (o : T ≅ Cc ≫ Ed) {Cc' : p' ⟶ c'} {Ed' : c' ⟶ p'} (o' : T' ≅ Cc' ≫ Ed')
    {R₀ R₁ R₂ : q' ⟶ z} (θ₁ : R₀ ⟶ R₁) (θ₂ : R₁ ⟶ R₂)
    (core : E' ◁ ι.inv ≫ s.hom = (ρ_ E').hom ≫ (λ_ E').inv ≫ ι'.inv ▷ E') :
    (α_ E Nb R₀).inv ≫ m.hom ▷ R₀ ≫ (α_ Nb' E' R₀).hom ≫
      Nb' ◁ ((λ_ (E' ≫ R₀)).inv ≫ ι'.inv ▷ (E' ≫ R₀)) ≫ Nb' ◁ (T' ◁ (E' ◁ θ₁)) ≫
      Nb' ◁ (o'.hom ▷ (E' ≫ R₁) ≫ (α_ Cc' Ed' (E' ≫ R₁)).hom) ≫ Nb' ◁ (Cc' ◁ (Ed' ◁ (E' ◁ θ₂))) =
    E ◁ (Nb ◁ ((λ_ R₀).inv ≫ ι.inv ▷ R₀)) ≫ E ◁ (Nb ◁ (T ◁ θ₁)) ≫
      E ◁ (Nb ◁ (o.hom ▷ R₁ ≫ (α_ Cc Ed R₁).hom)) ≫ E ◁ (Nb ◁ (Cc ◁ (Ed ◁ θ₂))) ≫
      (α_ E Nb (Cc ≫ Ed ≫ R₂)).inv ≫ m.hom ▷ (Cc ≫ Ed ≫ R₂) ≫ (α_ Nb' E' (Cc ≫ Ed ≫ R₂)).hom ≫
      Nb' ◁ (E' ◁ ((α_ Cc Ed R₂).inv ≫ o.inv ▷ R₂)) ≫ Nb' ◁ ((α_ E' T R₂).inv ≫ s.hom ▷ R₂ ≫ (α_ T' E' R₂).hom) ≫
      Nb' ◁ (o'.hom ▷ (E' ≫ R₂) ≫ (α_ Cc' Ed' (E' ≫ R₂)).hom) := by
  have hswap := ldSwapMoveLayer m ι ι' s o o' R₂ core
  simp only [whiskerLeft_comp, Category.assoc] at hswap
  conv_lhs => simp only [← whiskerLeft_comp, Category.assoc]
  rw [ldExchIns_chain ι' (E' ◁ θ₁), ← ldExchOpen o' (E' ◁ θ₂), ldExchIns_chain ι' (E' ◁ θ₂)]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [ldExchMove_chain m θ₁, ldExchMove_chain m θ₂]
  conv_rhs => simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Category.assoc]
  rw [ldExchIns_chain ι θ₁, ← ldExchOpen o θ₂, ldExchIns_chain ι θ₂]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hswap]

end LdSlideGeneric

end

end TwoDualizableData

end Cattrace
