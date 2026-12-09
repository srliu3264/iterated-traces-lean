import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.Support
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.Closed.LD.L9
import Cattrace.Bicategory.Monoidal.SlotGenericCellsGamma2
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# The generic laws of the right insertion ladder (W2 worker; RL_PLAN.md §3, RL_ANSWERS Q3/Q4)

1. `ldCarryTwoPairs`, over any bicategory: the carry law of a ladder rung whose anchor `Nb` rides with BOTH its pairs — the pair `Ts` (opened
   into `Eb, Ca`) inserted right before it and the pair `T` (opened into `Cc, Ed`) right after it — past an event `E` that moves from before
   the anchor to after it (`m : E ≫ Nb ≅ Nb' ≫ E'`). The lifted move closes the two pairs, carries the three boxes (`ss : E ≫ Ts ≅ Ts' ≫ E`,
   `m`, `s : E' ≫ T ≅ T' ≫ E'`) and reopens them; given the two cores (each unit box carried past `E` is the unit-inserted box on the other
   side, as in the left's `ldSwapMoveLayer`), the move followed by the four insertion steps on the new word is the four steps on the old word
   followed by the lifted move. The proof is the left's interchange laws `ldExchIns`, `ldExchOpen`, `ldExchMove` (`…LeftComposite…Closed.LD.Support`,
   G2) at the two layers; no new coherence.
2. `ldCoreInsFirst`, `ldCarryTwoPairsFirst`: the anchor-FIRST twin (`Nb ≫ E ≫ R` becomes `E' ≫ Nb' ≫ R`; right rungs 22, 23 under the
   close–carry–open spelling, RL_ANSWERS Q2 (ii)), and `ldCoreOfUnitSwap`, `rl22_core`, `rl23_core`: their cores (the unit box past `P`, resp.
   past the sink `C2`, under the `tlComp₂₂ d.dual` layer, from `blockInterchange_id_right_box`/`sinkBottomPast_id_box` and `tlComp₂₂_unitSwapIso`).
3. The cores of right move 4 (`N` with both pairs across `bs = ⟦(e8A* pA) ▷ (eyA* eyA)⟧`): the hole template `rl4W`, the typed transport `rl4Tr`,
   the two dictionaries `rl4_dictT`/`rl4_dictS` (the emitted `tlIso`/`trIso`/`mapId` insertion isos as `Obj.homIdIso`/`Obj.homMap`) and `rl4_core`
   from the left's `ldTransportCore` (`LD/L9`, word-free). `LD/R4` proves its brick `rcl4LDt` from 1 and 3; `LD/R22`, `LD/R23` theirs from 2.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

section LdTwoPairs

variable {C : Type*} [Bicategory C]

/-- The unit-inserted box carried past `E` is the box inserted on the other side of `E` (the left's `h3` of `ldSwapMoveLayer`). -/
theorem ldCoreIns {p q z : C} {E : p ⟶ q} {T : q ⟶ q} {T' : p ⟶ p} (ι : T ≅ 𝟙 q) (ι' : T' ≅ 𝟙 p) (s : E ≫ T ≅ T' ≫ E)
    (core : E ◁ ι.inv ≫ s.hom = (ρ_ E).hom ≫ (λ_ E).inv ≫ ι'.inv ▷ E) (R : q ⟶ z) :
    E ◁ ((λ_ R).inv ≫ ι.inv ▷ R) ≫ (α_ E T R).inv ≫ s.hom ▷ R ≫ (α_ T' E R).hom =
      (λ_ (E ≫ R)).inv ≫ ι'.inv ▷ (E ≫ R) := by
  calc _ = 𝟙 _ ⊗≫ (E ◁ ι.inv ≫ s.hom) ▷ R ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((ρ_ E).hom ≫ (λ_ E).inv ≫ ι'.inv ▷ E) ▷ R ⊗≫ 𝟙 _ := by rw [core]
    _ = _ := by bicategory

/-- Opening a box, acting under the pair, and closing it again is acting under the box. -/
theorem ldOpenConj {a e z : C} {U : a ⟶ a} {Eb : a ⟶ e} {Ca : e ⟶ a} (ω : U ≅ Eb ≫ Ca) {S S' : a ⟶ z} (θ : S ⟶ S') :
    (ω.hom ▷ S ≫ (α_ Eb Ca S).hom) ≫ Eb ◁ (Ca ◁ θ) ≫ ((α_ Eb Ca S').inv ≫ ω.inv ▷ S') = U ◁ θ := by
  calc _ = (ω.hom ▷ S ≫ (α_ Eb Ca S).hom ≫ Eb ◁ (Ca ◁ θ)) ≫ ((α_ Eb Ca S').inv ≫ ω.inv ▷ S') := by
        simp only [Category.assoc]
    _ = (U ◁ θ ≫ ω.hom ▷ S' ≫ (α_ Eb Ca S').hom) ≫ ((α_ Eb Ca S').inv ≫ ω.inv ▷ S') := by rw [ldExchOpen]
    _ = _ := by simp

/-- Inserting a unit box, opening it and closing it again is inserting it. -/
theorem ldInsOpenClose {a c z : C} {T : a ⟶ a} (ι : T ≅ 𝟙 a) {Cc : a ⟶ c} {Ed : c ⟶ a} (o : T ≅ Cc ≫ Ed) (R : a ⟶ z) :
    ((λ_ R).inv ≫ ι.inv ▷ R) ≫ (o.hom ▷ R ≫ (α_ Cc Ed R).hom) ≫ ((α_ Cc Ed R).inv ≫ o.inv ▷ R) =
      (λ_ R).inv ≫ ι.inv ▷ R := by
  simp

/-- **The carry law with both pairs riding** (anchor second: `E ≫ Nb ≫ R` becomes `Nb' ≫ E' ≫ R`). -/
theorem ldCarryTwoPairs {p p' q q' e e' c c' z : C}
    {E : p ⟶ q} {Nb : q ⟶ q'} {Nb' : p ⟶ p'} {E' : p' ⟶ q'} (m : E ≫ Nb ≅ Nb' ≫ E')
    {Ts : q ⟶ q} {Ts' : p ⟶ p} (ιs : Ts ≅ 𝟙 q) (ιs' : Ts' ≅ 𝟙 p) (ss : E ≫ Ts ≅ Ts' ≫ E)
    {Eb : q ⟶ e} {Ca : e ⟶ q} (os : Ts ≅ Eb ≫ Ca) {Eb' : p ⟶ e'} {Ca' : e' ⟶ p} (os' : Ts' ≅ Eb' ≫ Ca')
    {T : q' ⟶ q'} {T' : p' ⟶ p'} (ι : T ≅ 𝟙 q') (ι' : T' ≅ 𝟙 p') (s : E' ≫ T ≅ T' ≫ E')
    {Cc : q' ⟶ c} {Ed : c ⟶ q'} (o : T ≅ Cc ≫ Ed) {Cc' : p' ⟶ c'} {Ed' : c' ⟶ p'} (o' : T' ≅ Cc' ≫ Ed')
    (R : q' ⟶ z)
    (cores : E ◁ ιs.inv ≫ ss.hom = (ρ_ E).hom ≫ (λ_ E).inv ≫ ιs'.inv ▷ E)
    (core : E' ◁ ι.inv ≫ s.hom = (ρ_ E').hom ≫ (λ_ E').inv ≫ ι'.inv ▷ E') :
    (α_ E Nb R).inv ≫ m.hom ▷ R ≫ (α_ Nb' E' R).hom ≫
      ((λ_ (Nb' ≫ E' ≫ R)).inv ≫ ιs'.inv ▷ (Nb' ≫ E' ≫ R)) ≫
      Ts' ◁ (Nb' ◁ ((λ_ (E' ≫ R)).inv ≫ ι'.inv ▷ (E' ≫ R))) ≫
      (os'.hom ▷ (Nb' ≫ T' ≫ E' ≫ R) ≫ (α_ Eb' Ca' (Nb' ≫ T' ≫ E' ≫ R)).hom) ≫
      Eb' ◁ (Ca' ◁ (Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom))) =
    E ◁ ((λ_ (Nb ≫ R)).inv ≫ ιs.inv ▷ (Nb ≫ R)) ≫
      E ◁ (Ts ◁ (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R))) ≫
      E ◁ (os.hom ▷ (Nb ≫ T ≫ R) ≫ (α_ Eb Ca (Nb ≫ T ≫ R)).hom) ≫
      E ◁ (Eb ◁ (Ca ◁ (Nb ◁ (o.hom ▷ R ≫ (α_ Cc Ed R).hom)))) ≫
      E ◁ ((α_ Eb Ca (Nb ≫ Cc ≫ Ed ≫ R)).inv ≫ os.inv ▷ (Nb ≫ Cc ≫ Ed ≫ R)) ≫
      E ◁ (Ts ◁ (Nb ◁ ((α_ Cc Ed R).inv ≫ o.inv ▷ R))) ≫
      ((α_ E Ts (Nb ≫ T ≫ R)).inv ≫ ss.hom ▷ (Nb ≫ T ≫ R) ≫ (α_ Ts' E (Nb ≫ T ≫ R)).hom) ≫
      Ts' ◁ ((α_ E Nb (T ≫ R)).inv ≫ m.hom ▷ (T ≫ R) ≫ (α_ Nb' E' (T ≫ R)).hom) ≫
      Ts' ◁ (Nb' ◁ ((α_ E' T R).inv ≫ s.hom ▷ R ≫ (α_ T' E' R).hom)) ≫
      (os'.hom ▷ (Nb' ≫ T' ≫ E' ≫ R) ≫ (α_ Eb' Ca' (Nb' ≫ T' ≫ E' ≫ R)).hom) ≫
      Eb' ◁ (Ca' ◁ (Nb' ◁ (o'.hom ▷ (E' ≫ R) ≫ (α_ Cc' Ed' (E' ≫ R)).hom))) := by
  -- (1) the Ts opening conjugates the T opening: open Ts, open T under the pair, close Ts = open T under the box Ts
  have h1 := congrArg (whiskerLeft E) (ldOpenConj os (Nb ◁ (o.hom ▷ R ≫ (α_ Cc Ed R).hom)))
  -- (2) under E ◁ Ts ◁ Nb: insert T, open T, close T = insert T
  have h2 := congrArg (whiskerLeft E) (congrArg (whiskerLeft Ts) (congrArg (whiskerLeft Nb) (ldInsOpenClose ι o R)))
  -- (3) the box Ts with the T insertion under it carried past E
  have h3 := ldExchMove ss (Nb ◁ ((λ_ R).inv ≫ ι.inv ▷ R))
  -- (4) the Ts core: inserted after E and carried past it = inserted before E
  have h4 := ldCoreIns ιs ιs' ss cores (Nb ≫ R)
  -- (5) under Ts': the T insertion past the move m
  have h5 := congrArg (whiskerLeft Ts') (ldExchMove m ((λ_ R).inv ≫ ι.inv ▷ R))
  -- (6) under Ts' ◁ Nb': the T core after E'
  have h6 := congrArg (whiskerLeft Ts') (congrArg (whiskerLeft Nb') (ldCoreIns ι ι' s core R))
  -- (7) the Ts' insertion past the move
  have h7 := ldExchIns ιs' ((α_ E Nb R).inv ≫ m.hom ▷ R ≫ (α_ Nb' E' R).hom)
  simp only [whiskerLeft_comp, Category.assoc] at h1 h2 h3 h4 h5 h6 h7 ⊢
  symm
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5, reassoc_of% h6, ← reassoc_of% h7]

/-- The unit box inserted BEFORE `E` and carried past it is the box inserted after `E` (the mirror of `ldCoreIns`). -/
theorem ldCoreInsFirst {p q z : C} {E : p ⟶ q} {T : p ⟶ p} {T' : q ⟶ q} (ι : T ≅ 𝟙 p) (ι' : T' ≅ 𝟙 q) (s : T ≫ E ≅ E ≫ T')
    (core : ι.inv ▷ E ≫ s.hom = (λ_ E).hom ≫ (ρ_ E).inv ≫ E ◁ ι'.inv) (S : q ⟶ z) :
    ((λ_ (E ≫ S)).inv ≫ ι.inv ▷ (E ≫ S)) ≫ (α_ T E S).inv ≫ s.hom ▷ S ≫ (α_ E T' S).hom =
      E ◁ ((λ_ S).inv ≫ ι'.inv ▷ S) := by
  calc _ = 𝟙 _ ⊗≫ (ι.inv ▷ E ≫ s.hom) ▷ S ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((λ_ E).hom ≫ (ρ_ E).inv ≫ E ◁ ι'.inv) ▷ S ⊗≫ 𝟙 _ := by rw [core]
    _ = _ := by bicategory

/-- **The carry law with both pairs riding, anchor first** (`Nb ≫ E ≫ R` becomes `E' ≫ Nb' ≫ R`). The pair `Ts` sits before `Nb` (at the
front of the old word, after `E'` in the new one), the pair `T` after `Nb`; the lifted move closes both, carries `T` past `E` (`s`), the anchor
past `E` (`m`), `Ts` past `E'` (`ss`), and reopens them. -/
theorem ldCarryTwoPairsFirst {p p' q q' e e' c c' z : C}
    {Nb : p ⟶ q} {E : q ⟶ q'} {E' : p ⟶ p'} {Nb' : p' ⟶ q'} (m : Nb ≫ E ≅ E' ≫ Nb')
    {Ts : p ⟶ p} {Ts' : p' ⟶ p'} (ιs : Ts ≅ 𝟙 p) (ιs' : Ts' ≅ 𝟙 p') (ss : Ts ≫ E' ≅ E' ≫ Ts')
    {Eb : p ⟶ e} {Ca : e ⟶ p} (os : Ts ≅ Eb ≫ Ca) {Eb' : p' ⟶ e'} {Ca' : e' ⟶ p'} (os' : Ts' ≅ Eb' ≫ Ca')
    {T : q ⟶ q} {T' : q' ⟶ q'} (ι : T ≅ 𝟙 q) (ι' : T' ≅ 𝟙 q') (s : T ≫ E ≅ E ≫ T')
    {Cc : q ⟶ c} {Ed : c ⟶ q} (o : T ≅ Cc ≫ Ed) {Cc' : q' ⟶ c'} {Ed' : c' ⟶ q'} (o' : T' ≅ Cc' ≫ Ed')
    (R : q' ⟶ z)
    (cores : ιs.inv ▷ E' ≫ ss.hom = (λ_ E').hom ≫ (ρ_ E').inv ≫ E' ◁ ιs'.inv)
    (core : ι.inv ▷ E ≫ s.hom = (λ_ E).hom ≫ (ρ_ E).inv ≫ E ◁ ι'.inv) :
    (α_ Nb E R).inv ≫ m.hom ▷ R ≫ (α_ E' Nb' R).hom ≫
      E' ◁ ((λ_ (Nb' ≫ R)).inv ≫ ιs'.inv ▷ (Nb' ≫ R)) ≫
      E' ◁ (Ts' ◁ (Nb' ◁ ((λ_ R).inv ≫ ι'.inv ▷ R))) ≫
      E' ◁ (os'.hom ▷ (Nb' ≫ T' ≫ R) ≫ (α_ Eb' Ca' (Nb' ≫ T' ≫ R)).hom) ≫
      E' ◁ (Eb' ◁ (Ca' ◁ (Nb' ◁ (o'.hom ▷ R ≫ (α_ Cc' Ed' R).hom)))) =
    ((λ_ (Nb ≫ E ≫ R)).inv ≫ ιs.inv ▷ (Nb ≫ E ≫ R)) ≫
      Ts ◁ (Nb ◁ ((λ_ (E ≫ R)).inv ≫ ι.inv ▷ (E ≫ R))) ≫
      (os.hom ▷ (Nb ≫ T ≫ E ≫ R) ≫ (α_ Eb Ca (Nb ≫ T ≫ E ≫ R)).hom) ≫
      Eb ◁ (Ca ◁ (Nb ◁ (o.hom ▷ (E ≫ R) ≫ (α_ Cc Ed (E ≫ R)).hom))) ≫
      ((α_ Eb Ca (Nb ≫ Cc ≫ Ed ≫ E ≫ R)).inv ≫ os.inv ▷ (Nb ≫ Cc ≫ Ed ≫ E ≫ R)) ≫
      Ts ◁ (Nb ◁ ((α_ Cc Ed (E ≫ R)).inv ≫ o.inv ▷ (E ≫ R))) ≫
      Ts ◁ (Nb ◁ ((α_ T E R).inv ≫ s.hom ▷ R ≫ (α_ E T' R).hom)) ≫
      Ts ◁ ((α_ Nb E (T' ≫ R)).inv ≫ m.hom ▷ (T' ≫ R) ≫ (α_ E' Nb' (T' ≫ R)).hom) ≫
      ((α_ Ts E' (Nb' ≫ T' ≫ R)).inv ≫ ss.hom ▷ (Nb' ≫ T' ≫ R) ≫ (α_ E' Ts' (Nb' ≫ T' ≫ R)).hom) ≫
      E' ◁ (os'.hom ▷ (Nb' ≫ T' ≫ R) ≫ (α_ Eb' Ca' (Nb' ≫ T' ≫ R)).hom) ≫
      E' ◁ (Eb' ◁ (Ca' ◁ (Nb' ◁ (o'.hom ▷ R ≫ (α_ Cc' Ed' R).hom)))) := by
  -- (1) the Ts opening conjugates the T opening
  have h1 := ldOpenConj os (Nb ◁ (o.hom ▷ (E ≫ R) ≫ (α_ Cc Ed (E ≫ R)).hom))
  -- (2) under Ts ◁ Nb: insert T, open T, close T = insert T
  have h2 := congrArg (whiskerLeft Ts) (congrArg (whiskerLeft Nb) (ldInsOpenClose ι o (E ≫ R)))
  -- (3) under Ts ◁ Nb: the T core, box before E carried past E
  have h3 := congrArg (whiskerLeft Ts) (congrArg (whiskerLeft Nb) (ldCoreInsFirst ι ι' s core R))
  -- (4) under Ts: the T' insertion past the move m
  have h4 := congrArg (whiskerLeft Ts) (ldExchMove m ((λ_ R).inv ≫ ι'.inv ▷ R))
  -- (5) the Ts insertion past the move
  have h5 := ldExchIns ιs ((α_ Nb E R).inv ≫ m.hom ▷ R ≫ (α_ E' Nb' R).hom)
  -- (6) the Ts box with the T' insertion under it carried past E'
  have h6 := ldExchMove ss (Nb' ◁ ((λ_ R).inv ≫ ι'.inv ▷ R))
  -- (7) the Ts core, box before E' carried past E'
  have h7 := ldCoreInsFirst ιs ιs' ss cores (Nb' ≫ R)
  simp only [whiskerLeft_comp, Category.assoc] at h1 h2 h3 h4 h5 h6 h7 ⊢
  symm
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, ← reassoc_of% h5, reassoc_of% h6, reassoc_of% h7]

end LdTwoPairs

/-- The hole template of the crossing `bs = ⟦(e8A* pA) ▷ (eyA* eyA)⟧` of right move 4, the hole on `eyA` (the last strand before, the second after). -/
abbrev rl4W (d : TwoDualizableData A) : Word (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))))
    (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) :=
  Word.comp (Word.assocInv (Obj.atom (some d.dual)) (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.comp (Word.braid (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))) (Word.assoc (Obj.atom (some d.dual)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))

/-- The dictionary after the crossing: the insertion on the second strand, converted to the hole template's form. -/
theorem rl4_dictT (d : TwoDualizableData A) {f : A ⟶ A} (φ : 𝟙 A ≅ f) :
    (tlIso d.dual (trIso φ.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ≫
        (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (d.dual, A)).symm)))).hom =
      (Obj.homIdIso A (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A)))))).inv ≫
        Obj.homMap φ.hom (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (some A))))) := by
  show (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (d.dual ⊗ A)))))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (d.dual, A)).inv)) =
    (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A))))))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (φ.hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A))))
  have h1 : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A)) = 𝟙 ((tensorFun B).map (𝟙 (d.dual, A))) := (tensorFun B).map₂_id (𝟙 (d.dual, A))
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · show 𝟙 (𝟙 d.dual) ≫ 𝟙 (𝟙 d.dual) = 𝟙 (𝟙 d.dual) ≫ 𝟙 (𝟙 d.dual)
    rfl
  · show (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫ (tensorFun B).map₂ (φ.hom ×ₘ 𝟙 (𝟙 (d.dual ⊗ A)))) ≫ (tensorFun B).map₂ (𝟙 f ×ₘ ((tensorFun B).mapId (d.dual, A)).inv) =
      (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A))))) ≫
        (tensorFun B).map₂ (φ.hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A)))
    rw [h1]
    simp only [Category.comp_id, Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · show φ.hom ≫ 𝟙 f = 𝟙 (𝟙 A) ≫ φ.hom
      simp
    · show 𝟙 (𝟙 (d.dual ⊗ A)) ≫ ((tensorFun B).mapId (d.dual, A)).inv = ((tensorFun B).mapId (d.dual, A)).inv ≫ 𝟙 _
      simp

/-- The dictionary before the crossing: the nested insertion on the last strand is the hole template's insertion. -/
theorem rl4_dictS (d : TwoDualizableData A) {f : A ⟶ A} (φ : 𝟙 A ≅ f) :
    (tlIso d.dual (tlIso A (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv =
      (Obj.homIdIso A (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B)))))).inv ≫
        Obj.homMap φ.hom (Obj.tensor (Obj.atom (some d.dual)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (some d.dual)) (Obj.atom (none : Option B))))) := by
  show ((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ φ.hom))))) =
    (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫
      (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A))))))) ≫
      (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ φ.hom)))
  have h1 : (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A)) = 𝟙 ((tensorFun B).map (𝟙 (d.dual, A))) := (tensorFun B).map₂_id (𝟙 (d.dual, A))
  simp only [Category.assoc, ← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · show 𝟙 (𝟙 d.dual) = 𝟙 (𝟙 d.dual) ≫ 𝟙 (𝟙 d.dual)
    simp
  · show ((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ φ.hom))) =
      (((tensorFun B).mapId (A, (d.dual ⊗ A))).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ 𝟙 (𝟙 A))))) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ φ.hom))
    rw [h1, Category.comp_id, Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    refine Prod.ext ?_ ?_
    · show 𝟙 (𝟙 A) = 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A)
      simp
    · rfl

/-- The transport of a box `f` on `N`'s strand across the crossing `bs` of right move 4, typed as the emitted cells type it
(`rcl4PAux1`, `rcl4PAux2`, `rcl4PAux3` at `f = d.TStar, N, d.T`). -/
noncomputable def rl4Tr (d : TwoDualizableData A) (f : A ⟶ A) :
    (((𝟙 d.dual) ⊗ₘ ((𝟙 A) ⊗ₘ ((𝟙 d.dual) ⊗ₘ f))) ≫ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))) ≅ (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ≫ ((𝟙 d.dual) ⊗ₘ (f ⊗ₘ ((𝟙 d.dual) ⊗ₘ (𝟙 A))))) :=
  Word.transport f (rl4W d)

/-- **The core of the carry law of right move 4** for a unit box `f ≅ 𝟙 A` on `N`'s strand `eyA`: inserted after the crossing `bs` (second
strand) and carried across it (`rl4Tr` read backwards, with the box converted to the hole template's form) is the box inserted before the
crossing (last strand). `rl4_dictT`, `rl4_dictS`, then the left's `ldTransportCore` (`LD/L9`). -/
theorem rl4_core (d : TwoDualizableData A) {f : A ⟶ A} (φ : 𝟙 A ≅ f) :
    ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ◁ (tlIso d.dual (trIso φ.symm (d.dual ⊗ A) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ≫
      (((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) ◁ (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (((tensorFun B).mapId (d.dual, A)).symm)))).hom ≫ (rl4Tr d f).inv) =
    (ρ_ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))).hom ≫ (λ_ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A))))).inv ≫
      (tlIso d.dual (tlIso A (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ▷ ((assocInv d.dual A (d.dual ⊗ A)) ≫ ((braid (d.dual ⊗ A) (d.dual ⊗ A)) ≫ (assoc d.dual A (d.dual ⊗ A)))) := by
  rw [← whiskerLeft_comp_assoc, rl4_dictT, rl4_dictS]
  exact ldTransportCore φ (rl4W d)


/-! ### The cores of right rungs 22 and 23 under the `tlComp₂₂ d.dual` layer (RL_ANSWERS Q2 (ii)) -/

omit [SymmetricMonoidalBicategory B] in
/-- A unit swap in the core's form: the box inserted before `E` and carried past it is the box inserted after `E`. -/
theorem ldCoreOfUnitSwap {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X')
    {s : e ≫ g ≅ g ≫ e'} (h : s = unitSwapIso ι ι' g) :
    ι.inv ▷ g ≫ s.hom = (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ ι'.inv := by
  rw [h, unitSwapIso_hom, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- **The core of right rung 22**: the unit box `f ≅ 𝟙 A` on `N`'s strand `eyA` (position 3 of the stack `e8A* pA eyA* eyA`) swapped past
the box `P` on `pA` (`blockInterchange P (𝟙 d.dual ⊗ₘ f)` under the strand `e8A*`) is the unit-inserted box on the other side of `P`:
`blockInterchange_id_right_box` and `tlComp₂₂_unitSwapIso`. -/
theorem rl22_core (d : TwoDualizableData A) (P : A ⟶ A) {f : A ⟶ A} (φ : 𝟙 A ≅ f) :
    (tlIso d.dual (tlIso A (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ▷
        (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
      (tlComp₂₂ d.dual (blockInterchange P (𝟙 d.dual ⊗ₘ f))).hom =
    (λ_ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))).hom ≫ (ρ_ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A)))).inv ≫
      (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁
        (tlIso d.dual (tlIso A (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv := by
  refine ldCoreOfUnitSwap _ _ _ ?_
  rw [blockInterchange_id_right_box P (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)), tlComp₂₂_unitSwapIso]

/-- **The core of right rung 23**: the unit box `f ≅ 𝟙 A` on `N`'s strand `eyA` (position 3 of the stack `e8A* pA eyA* eyA`) carried past the
sink `C2 = d.coevDual` on `pA, eyA*` (`sinkBottomPast d.coevDual f` under the strand `e8A*`) is the box inserted after the sink (stack
`e8A* eyA`): `sinkBottomPast_id_box` and `tlComp₂₂_unitSwapIso`. -/
theorem rl23_core (d : TwoDualizableData A) {f : A ⟶ A} (φ : 𝟙 A ≅ f) :
    (tlIso d.dual (tlIso A (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)) ≪≫ (tensorFun B).mapId (A, (d.dual ⊗ A))) ≪≫ (tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ A)))).inv ▷
        (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ≫
      (tlComp₂₂ d.dual (sinkBottomPast d.coevDual f)).hom =
    (λ_ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).hom ≫
      (ρ_ (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A))).inv ≫
      (𝟙 d.dual ⊗ₘ (assocInv A d.dual A ≫ (d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A)) ◁ (tlIso d.dual φ.symm ≪≫ (tensorFun B).mapId (d.dual, A)).inv := by
  refine ldCoreOfUnitSwap _ _ _ ?_
  rw [sinkBottomPast_id_box d.coevDual φ.symm, tlComp₂₂_unitSwapIso]
  rfl

end

end TwoDualizableData

end Cattrace
