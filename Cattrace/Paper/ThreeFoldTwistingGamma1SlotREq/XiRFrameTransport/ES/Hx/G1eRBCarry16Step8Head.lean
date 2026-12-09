import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.K.P35
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.BridgeRB16
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.NecklaceCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SigmaPastCross
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Bicategory.Monoidal.StrictBraidedFunctor
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiRebrConjCastIc2

/-!
# The head of the B8 square of F1 (c′) C1q: κ(w8)'s first brick against `g1eRBCarry16Step8` (UGROUP4, G3; 2026-10-31)

Under the C1q convention κ(w8)'s first move `kR9Step1` carries `C5` below `C2`'s pair (text-identical to the route's `g1eRBCarry16Step9`),
while the step `g1eRBCarry16Step8` carries `C5` from above the pair past `C2`. The two are conjugate by casts: the pair-local
Eckmann–Hilton cell of the sink–source pair `(C2, C5)` — `sinkBottomPast d.coevDual (C5-letter) ≪≫ srcBottomPast d.coev (C2-letter)`,
i.e. `B8 ≫ B9` — is a CAST (`xrs_isCast_EH_C2C5`): `sigma_past_cross_bundles F S` for the sink `F = d.coevDual` and the source
`S = d.coev` has both its braids on the unit (`braid_unit_fst/snd`, casts), so `Σ(F,S) ≫ cast ≫ Σ(S,F)` is a cast; the bricks are the
interchangers of the letters up to casts (`heq_sinkBottomPast_hom`, `heq_srcBottomPast_hom`), the letters' structural factors come off by
the cocycle `blockInterchange_comp_right_castConj`, and the rest strand `Z = A ⊗ d.dual` by the Gray law (D-i,
`heq_map₂_interchanger_inv_tensorHom_id`); everything is transported heterogeneously (`IsCast`/`CastConj` along `HEq`).

* `castSq_g1eRBCarry16Step8_head : CastConj (kR9Step1 d M N P).inv (g1eRBCarry16Step8 d M N P).hom` — the frozen head (G4's designer,
  the lead's 10:0xZ message), cited by the assembler's Hx module `…ES.Hx.G1eRBCarry16Step8`.
* `xrs_EH_C2C5`, `xrs_EH_C2C5_word`, `xrs_eh_B8B9_eq` — the EH cell of `(C2,C5)` and `B8 ≫ B9 = EH` (UGROUP4's `XiRF1EHCells`).
* `xrs_isCast_EH_C2C5`, `xrs_isCast_EH_C2C5_word` — the cell is a cast, pair-locally and on the words.
No `sorry`; no `set_option`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- **EH(C2,C5)**, pair-local, on the landed spellings: `Word7`'s pair (`C5` inserted above `C2`'s pair `(A, d.dual)`, then `C2`) to
`Word9`'s pair (`C5` inserted below, then `C2`), through `Word8`'s sequential form. Bare pair `(d.coevDual, d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))`
(B8) / `(d.coev, d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))` (B9); the two bricks are `Σ_{coevDual, C5-letter}` and `Σ_{coev, C2-letter}` up to casts
(`sinkBottomPast_hom_eq_sigma`, `srcBottomPast_hom_eq_sigma`). -/
def xrs_EH_C2C5 (d : TwoDualizableData A) :
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)))) ≫
        (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
          lunit (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≅
      (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
          assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))) :=
  sinkBottomPast d.coevDual (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≪≫
    srcBottomPast d.coev (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))

/-- The EH cell of `(C2,C5)` placed on the words: under the twelve prefix letters of `Word7` (= those of `Word9`) and the engine's α-splice. -/
def xrs_EH_C2C5_word (d : TwoDualizableData A) (M N P : A ⟶ A) : g1eRBCarry16Word7 d M N P ≅ g1eRBCarry16Word9 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (((α_ _ _ _).symm ≪≫ whiskerRightIso (xrs_EH_C2C5 d) _ ≪≫ α_ _ _ _)))))))))))))

/-- `B8 ≫ B9` IS the EH cell of `(C2,C5)` on the words (an equality of 2-cells `Word7 ⟶ Word9`). -/
theorem xrs_eh_B8B9_eq (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRBCarry16Step8 d M N P ≪≫ g1eRBCarry16Step9 d M N P).hom = (xrs_EH_C2C5_word d M N P).hom := by
  simp only [g1eRBCarry16Step8, g1eRBCarry16Step9, xrs_EH_C2C5_word, xrs_EH_C2C5, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp]


section EHCast

/-- The 2-cell `θ ⊗ U_{U_Z}` of `B × B`, its endpoints spelled (the elaborator needs them for whiskered 2-cells). -/
abbrev xrs_pr {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) (Z : B) : (f ×ₘ 𝟙 Z) ⟶ (g ×ₘ 𝟙 Z) := θ ×ₘ 𝟙 (𝟙 Z)

omit [SymmetricMonoidalBicategory B] in
/-- `W ≫ cast ≫ θ⁻¹` is a cast when `W` is conjugate to `θ`. -/
theorem xrs_isCast_W_cast_inv {X Y : B} {s t s' t' : X ⟶ Y} {W : s ⟶ t} {θ : s' ≅ t'} (h : CastConj W θ.hom) (m : t = t') :
    IsCast (W ≫ eqToHom m ≫ θ.inv) := by
  obtain ⟨p, q, e⟩ := h
  subst p; subst q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  simp only [eqToHom_refl, Category.id_comp]
  rw [← e, Iso.hom_inv_id]
  exact IsCast.id _

omit [SymmetricMonoidalBicategory B] in
theorem xrs_heq_prod_id [MonoidalBicategory B] {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g')
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : HEq θ θ') (Z : B) : HEq (xrs_pr θ Z) (xrs_pr θ' Z) := by
  subst hX hY; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq h; rfl

omit [SymmetricMonoidalBicategory B] in
theorem xrs_heq_prod_hom_id [MonoidalBicategory B] {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : HEq f f') (Z : B) :
    HEq (f ×ₘ 𝟙 Z) (f' ×ₘ 𝟙 Z) := by
  subst hX hY; cases eq_of_heq h; rfl

omit [SymmetricMonoidalBicategory B] in
theorem xrs_heq_id_of_eq {X X' : B} (p : X = X') : HEq (𝟙 X) (𝟙 X') := by subst p; rfl

omit [SymmetricMonoidalBicategory B] in
theorem xrs_heq_comp_eqToHom [Bicategory.Strict B] {X Y Y' : B} (f : X ⟶ Y) (p : Y = Y') : HEq (f ≫ eqToHom p) f := by
  subst p; rw [eqToHom_refl, Bicategory.Strict.comp_id]

omit [SymmetricMonoidalBicategory B] in
theorem xrs_heq_eqToHom_comp [Bicategory.Strict B] {X X' Y : B} (p : X' = X) (f : X ⟶ Y) : HEq (eqToHom p ≫ f) f := by
  subst p; rw [eqToHom_refl, Bicategory.Strict.id_comp]

omit [SymmetricMonoidalBicategory B] in
/-- Transport of `IsCast` along heterogeneous equalities of the factors, the middle factor a cast. -/
theorem xrs_isCast_comp_of_heq {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {a b c d : X ⟶ Y} {a' b' d' : X' ⟶ Y'}
    {α : a ⟶ b} {β : b ⟶ c} {γ : c ⟶ d} {α' : a' ⟶ b'} {γ' : b' ⟶ d'}
    (ha : HEq a a') (hb : HEq b b') (hd : HEq d d') (hβ : IsCast β) (hα : HEq α α') (hγ : HEq γ γ')
    (h : IsCast (α ≫ β ≫ γ)) : IsCast (α' ≫ γ') := by
  subst hX hY
  cases eq_of_heq ha; cases eq_of_heq hb; cases eq_of_heq hd
  obtain ⟨hbc, rfl⟩ := hβ
  subst hbc
  cases eq_of_heq hα; cases eq_of_heq hγ
  simpa only [eqToHom_refl, Category.id_comp] using h

/-- **The pair-local EH cell of the sink–source pair `(coevDual, coev)` over any rest `R` is a cast** (the lead / the assembler, 2026-10-31 12:xxZ:
the cell depends only on the rest). `B8 ≫ B9`-shaped: `sinkBottomPast d.coevDual (C5-letter_R) ≪≫ srcBottomPast d.coev (C2-letter_R)`. Proof: the bricks
are the interchangers of the letters (`heq_sinkBottomPast_hom`, `heq_srcBottomPast_hom`), the letters' structural factors come off by the cocycle, the
rest `R` by the Gray law D-i, and `sigma_past_cross_bundles d.coevDual d.coev` has both braids on the unit (casts). -/
theorem xrs_isCast_EH_pair (d : TwoDualizableData A) (R : B) :
    IsCastIso (sinkBottomPast d.coevDual (lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R) ≪≫
      srcBottomPast d.coev (assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)) := by
  -- Z := A ⊗ d.dual the pair, R the rest; the letters E₅ (C5, source) and E₂ (C2, sink) on R
  show IsCast ((sinkBottomPast d.coevDual (lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)).hom ≫
    (srcBottomPast d.coev (assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)).hom)
  -- the (F,S)-core: Σ(F,S) ≫ cast ≫ Σ(S,F) around the unit braids is a cast
  have hx := CastConj.sigma_past_cross_bundles d.coevDual d.coev
  obtain ⟨_, q₀, _⟩ := id hx
  have core : IsCast ((Bicategory.whiskerRight (blockInterchange d.coevDual d.coev).hom (braid (unitObj B) (A ⊗ d.dual))) ≫ eqToHom q₀ ≫
      (Bicategory.whiskerLeft (braid (A ⊗ d.dual) (unitObj B)) (blockInterchange d.coev d.coevDual).hom)) :=
    xrs_isCast_W_cast_inv (θ := whiskerLeftIso (braid (A ⊗ d.dual) (unitObj B)) (blockInterchange d.coev d.coevDual).symm) hx q₀
  -- tensored with the rest strand Z
  have coreZ : IsCast ((tensorFun B).map₂ (xrs_pr (Bicategory.whiskerRight (blockInterchange d.coevDual d.coev).hom (braid (unitObj B) (A ⊗ d.dual))) R) ≫
      (tensorFun B).map₂ (xrs_pr (eqToHom q₀) R) ≫
      (tensorFun B).map₂ (xrs_pr (Bicategory.whiskerLeft (braid (A ⊗ d.dual) (unitObj B)) (blockInterchange d.coev d.coevDual).hom) R)) := by
    obtain ⟨r, hr⟩ := core
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    have e : ∀ {P Q : B} {u v w x : P ⟶ Q} (a : u ⟶ v) (b : v ⟶ w) (c : w ⟶ x) (T : B),
        xrs_pr a T ≫ xrs_pr b T ≫ xrs_pr c T = xrs_pr (a ≫ b ≫ c) T := by
      intros; exact Prod.ext rfl (by simp)
    rw [e, hr]
    exact IsCast.map₂ _ (isCast_prod_eqToHom_id r _)
  have hβ : IsCast ((tensorFun B).map₂ (xrs_pr (eqToHom q₀) R)) := IsCast.map₂ _ (isCast_prod_eqToHom_id q₀ _)
  -- object equalities
  have hZ1 : (A ⊗ d.dual) ⊗ unitObj B = unitObj B ⊗ (A ⊗ d.dual) := (tensorObj_unit _).trans (unit_tensorObj _).symm
  have hU : unitObj B ⊗ R = R := unit_tensorObj _
  have hAs : (A ⊗ d.dual) ⊗ R = A ⊗ (d.dual ⊗ R) := tensorObj_assoc A d.dual _
  have hXY : ((A ⊗ d.dual) ⊗ unitObj B) ⊗ R = A ⊗ (d.dual ⊗ R) := by rw [tensorObj_unit, tensorObj_assoc]
  -- the unit braids are casts
  have hbr1 : HEq (Bicategory.whiskerRight (blockInterchange d.coevDual d.coev).hom (braid (unitObj B) (A ⊗ d.dual))) (blockInterchange d.coevDual d.coev).hom := by
    have := heq_whiskerRight_eqToHom (blockInterchange d.coevDual d.coev).hom ((unit_tensorObj (A ⊗ d.dual)).trans (tensorObj_unit (A ⊗ d.dual)).symm)
    rwa [← braid_unit_fst] at this
  have hbr2 : HEq (Bicategory.whiskerLeft (braid (A ⊗ d.dual) (unitObj B)) (blockInterchange d.coev d.coevDual).hom) (blockInterchange d.coev d.coevDual).hom := by
    have := heq_eqToHom_whiskerLeft ((tensorObj_unit (A ⊗ d.dual)).trans (unit_tensorObj (A ⊗ d.dual)).symm) (blockInterchange d.coev d.coevDual).hom
    rwa [← braid_unit_snd] at this
  have hbr1s : ∀ f : (A ⊗ d.dual) ⊗ unitObj B ⟶ unitObj B ⊗ (A ⊗ d.dual), HEq (f ≫ braid (unitObj B) (A ⊗ d.dual)) f := by
    intro f; have := xrs_heq_comp_eqToHom f ((unit_tensorObj (A ⊗ d.dual)).trans (tensorObj_unit (A ⊗ d.dual)).symm)
    rwa [← braid_unit_fst] at this
  have hbr2s : ∀ f : unitObj B ⊗ (A ⊗ d.dual) ⟶ (A ⊗ d.dual) ⊗ unitObj B, HEq (braid (A ⊗ d.dual) (unitObj B) ≫ f) f := by
    intro f; have := xrs_heq_eqToHom_comp ((tensorObj_unit (A ⊗ d.dual)).trans (unit_tensorObj (A ⊗ d.dual)).symm) f
    rwa [← braid_unit_snd] at this
  -- α ~ θ₁
  have ha1 : HEq ((tensorFun B).map₂ (xrs_pr (Bicategory.whiskerRight (blockInterchange d.coevDual d.coev).hom (braid (unitObj B) (A ⊗ d.dual))) R))
      ((tensorFun B).map₂ (xrs_pr (blockInterchange d.coevDual d.coev).hom R)) :=
    heq_map₂ (tensorFun B).toPrelaxFunctor rfl (by rw [tensorObj_unit, unit_tensorObj])
      (xrs_heq_prod_hom_id rfl hZ1 (hbr1s _) _) (xrs_heq_prod_hom_id rfl hZ1 (hbr1s _) _)
      (xrs_heq_prod_id rfl hZ1 (hbr1s _) (hbr1s _) hbr1 _)
  have ha2 : HEq ((tensorFun B).map₂ (xrs_pr (blockInterchange d.coevDual d.coev).hom R))
      (blockInterchange d.coevDual (d.coev ⊗ₘ 𝟙 R)).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
    exact heq_map₂_interchanger_inv_tensorHom_id d.coevDual d.coev R
  have ha3 : HEq (blockInterchange d.coevDual (d.coev ⊗ₘ 𝟙 R)).hom
      (blockInterchange d.coevDual ((d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)).hom := by
    refine HEq.trans ?_ (heq_of_castConj
      (CastConj.blockInterchange_comp_right_castConj d.coevDual (d.coev ⊗ₘ 𝟙 R) (assoc A d.dual R))).symm
    refine HEq.trans ?_ (heq_cast_comp (IsCast.whiskerLeft _ (isCast_blockInterchange_assoc_snd d.coevDual A d.dual R)) _).symm
    refine HEq.trans ?_ (heq_cast_comp (IsCastIso.associator _ _ _).inv _).symm
    have := heq_whiskerRight_eqToHom (blockInterchange d.coevDual (d.coev ⊗ₘ 𝟙 R)).hom
      (congrArg (unitObj B ⊗ ·) (tensorObj_assoc A d.dual R))
    rw [← id_tensorHom_eqToHom (unitObj B) (tensorObj_assoc A d.dual R), ← assoc_eqToHom] at this
    exact this.symm
  have ha4 : HEq (blockInterchange d.coevDual ((d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)).hom
      (blockInterchange d.coevDual (lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)).hom := by
    refine HEq.trans ?_ (heq_of_castConj (CastConj.blockInterchange_comp_right_castConj d.coevDual (lunitInv R)
      ((d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R))).symm
    refine HEq.trans ?_ (heq_comp_cast _ (IsCast.comp (IsCastIso.associator _ _ _).inv
      (IsCast.whiskerRight (isCast_blockInterchange_lunitInv_snd d.coevDual R) _))).symm
    have := heq_eqToHom_whiskerLeft (congrArg ((A ⊗ d.dual) ⊗ ·) (unit_tensorObj R).symm)
      (blockInterchange d.coevDual ((d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)).hom
    rw [← id_tensorHom_eqToHom (A ⊗ d.dual) (unit_tensorObj R).symm, ← lunitInv_eqToHom] at this
    exact this.symm
  have hα := ha1.trans (ha2.trans (ha3.trans (ha4.trans (heq_sinkBottomPast_hom d.coevDual _).symm)))
  -- γ ~ θ₂
  have hg1 : HEq ((tensorFun B).map₂ (xrs_pr (Bicategory.whiskerLeft (braid (A ⊗ d.dual) (unitObj B)) (blockInterchange d.coev d.coevDual).hom) R))
      ((tensorFun B).map₂ (xrs_pr (blockInterchange d.coev d.coevDual).hom R)) :=
    heq_map₂ (tensorFun B).toPrelaxFunctor (by rw [tensorObj_unit, unit_tensorObj]) rfl
      (xrs_heq_prod_hom_id hZ1 rfl (hbr2s _) _) (xrs_heq_prod_hom_id hZ1 rfl (hbr2s _) _)
      (xrs_heq_prod_id hZ1 rfl (hbr2s _) (hbr2s _) hbr2 _)
  have hg2 : HEq ((tensorFun B).map₂ (xrs_pr (blockInterchange d.coev d.coevDual).hom R))
      (blockInterchange d.coev (d.coevDual ⊗ₘ 𝟙 R)).hom := by
    rw [blockInterchange_hom_eq_interchanger_inv, blockInterchange_hom_eq_interchanger_inv]
    exact heq_map₂_interchanger_inv_tensorHom_id d.coev d.coevDual R
  have hg3 : HEq (blockInterchange d.coev (d.coevDual ⊗ₘ 𝟙 R)).hom
      (blockInterchange d.coev ((d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)).hom := by
    refine HEq.trans ?_ (heq_of_castConj
      (CastConj.blockInterchange_comp_right_castConj d.coev (d.coevDual ⊗ₘ 𝟙 R) (lunit R))).symm
    refine HEq.trans ?_ (heq_cast_comp (IsCast.whiskerLeft _ (isCast_blockInterchange_lunit_snd d.coev R)) _).symm
    refine HEq.trans ?_ (heq_cast_comp (IsCastIso.associator _ _ _).inv _).symm
    have := heq_whiskerRight_eqToHom (blockInterchange d.coev (d.coevDual ⊗ₘ 𝟙 R)).hom
      (congrArg ((A ⊗ d.dual) ⊗ ·) (unit_tensorObj R))
    rw [← id_tensorHom_eqToHom (A ⊗ d.dual) (unit_tensorObj R), ← lunit_eqToHom] at this
    exact this.symm
  have hg4 : HEq (blockInterchange d.coev ((d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)).hom
      (blockInterchange d.coev (assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)).hom := by
    refine HEq.trans ?_ (heq_of_castConj (CastConj.blockInterchange_comp_right_castConj d.coev (assocInv A d.dual R)
      ((d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R))).symm
    refine HEq.trans ?_ (heq_comp_cast _ (IsCast.comp (IsCastIso.associator _ _ _).inv
      (IsCast.whiskerRight (isCast_blockInterchange_assocInv_snd d.coev A d.dual R) _))).symm
    have := heq_eqToHom_whiskerLeft (congrArg (unitObj B ⊗ ·) (tensorObj_assoc A d.dual R).symm)
      (blockInterchange d.coev ((d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)).hom
    rw [← id_tensorHom_eqToHom (unitObj B) (tensorObj_assoc A d.dual R).symm, ← assocInv_eqToHom] at this
    exact this.symm
  have hγ := hg1.trans (hg2.trans (hg3.trans (hg4.trans (heq_srcBottomPast_hom d.coev _).symm)))
  -- the 1-cell endpoints
  have ha : HEq ((((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ braid (unitObj B) (A ⊗ d.dual)) ⊗ₘ 𝟙 R)
      ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R))) ≫
        (assocInv A d.dual (A ⊗ (d.dual ⊗ R)) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫
          lunit (A ⊗ (d.dual ⊗ R)))) := by
    refine HEq.trans (heq_tensorHom_id_congr rfl hZ1 (hbr1s _) _) ?_
    refine HEq.trans (heq_tgt_interchanger_tensorHom_id d.coevDual d.coev R) ?_
    refine HEq.trans ?_ (heq_sink_tgt d.coevDual _)
    exact heq_comp_congr (congrArg ((A ⊗ d.dual) ⊗ ·) hU) (congrArg ((A ⊗ d.dual) ⊗ ·) hAs) (congrArg (unitObj B ⊗ ·) hAs)
      (heq_id_tensorHom_congr _ hU hAs (heq_srcLetter d.coev _).symm) (heq_tensorHom_congr _ hAs hAs (xrs_heq_id_of_eq hAs))
  have hb : HEq ((((d.coevDual ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev)) ≫ braid (unitObj B) (A ⊗ d.dual)) ⊗ₘ 𝟙 R)
      ((assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R) ≫
        (lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)) := by
    refine HEq.trans (heq_tensorHom_id_congr rfl hZ1 (hbr1s _) _) ?_
    refine HEq.trans (heq_src_interchanger_tensorHom_id d.coevDual d.coev R) ?_
    refine HEq.trans ?_ (heq_sink_src d.coevDual _)
    exact heq_comp_congr (congrArg ((A ⊗ d.dual) ⊗ ·) hU) (congrArg (unitObj B ⊗ ·) hU) (congrArg (unitObj B ⊗ ·) hAs)
      (heq_tensorHom_congr _ hU hU (xrs_heq_id_of_eq hU)) (heq_id_tensorHom_congr _ hU hAs (heq_srcLetter d.coev _).symm)
  have hd : HEq ((braid (A ⊗ d.dual) (unitObj B) ≫ ((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual))) ⊗ₘ 𝟙 R)
      ((lunitInv (A ⊗ (d.dual ⊗ R)) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ R))) ≫
          assoc A d.dual (A ⊗ (d.dual ⊗ R))) ≫
        (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)))) := by
    refine HEq.trans (heq_tensorHom_id_congr hZ1 rfl (hbr2s _) _) ?_
    refine HEq.trans (heq_src_interchanger_tensorHom_id d.coev d.coevDual R) ?_
    refine HEq.trans ?_ (heq_srcBottom_tgt d.coev _)
    exact heq_comp_congr (congrArg (unitObj B ⊗ ·) hAs) (congrArg ((A ⊗ d.dual) ⊗ ·) hAs) (congrArg ((A ⊗ d.dual) ⊗ ·) hU)
      (heq_tensorHom_congr _ hAs hAs (xrs_heq_id_of_eq hAs)) (heq_id_tensorHom_congr _ hAs hU (heq_sinkLetter d.coevDual _).symm)
  exact xrs_isCast_comp_of_heq hXY hXY ha hb hd hβ hα hγ coreZ

/-- **The pair-local EH cell `xrs_EH_C2C5` is a cast**: the instance `R := A ⊗ d.dual` of `xrs_isCast_EH_pair` (`B8 ≫ B9` is a cast, so κ's swap
(`B8⁻¹`-shaped) and `B9` agree up to casts — the content of the frozen head `castSq_g1eRBCarry16Step8_head`). -/
theorem xrs_isCast_EH_C2C5 (d : TwoDualizableData A) : IsCastIso (xrs_EH_C2C5 d) := xrs_isCast_EH_pair d (A ⊗ d.dual)

end EHCast


/-- The EH cell of `(C2,C5)` on the words is a cast: the twelve prefix letters and the α-splice are whiskerings and associators. -/
theorem xrs_isCast_EH_C2C5_word (d : TwoDualizableData A) (M N P : A ⟶ A) : IsCastIso (xrs_EH_C2C5_word d M N P) := by
  have h := xrs_isCast_EH_C2C5 d
  exact IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _
    (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.whiskerLeft _
    (IsCast.whiskerLeft _ (IsCast.whiskerLeft _ (IsCast.comp (IsCastIso.associator _ _ _).inv
      (IsCast.comp (IsCast.whiskerRight h _) (IsCastIso.associator _ _ _))))))))))))))

/-- **The head of the B8 square (C1q).** κ(w8)'s first brick `kR9Step1` (text-identical to `g1eRBCarry16Step9`) read backwards is
conjugate by casts to the step `g1eRBCarry16Step8`: `B8 = cast ≫ B9⁻¹`, since `B8 ≫ B9` is the EH cell of `(C2,C5)`, a cast. -/
theorem castSq_g1eRBCarry16Step8_head (d : TwoDualizableData A) (M N P : A ⟶ A) :
    CastConj (kR9Step1 d M N P).inv (g1eRBCarry16Step8 d M N P).hom := by
  obtain ⟨p, hp⟩ := xrs_isCast_EH_C2C5_word d M N P
  have e : kR9Step1 d M N P = g1eRBCarry16Step9 d M N P := rfl
  refine ⟨p, rfl, ?_⟩
  rw [e, eqToHom_refl, Category.comp_id, ← hp, ← xrs_eh_B8B9_eq, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
