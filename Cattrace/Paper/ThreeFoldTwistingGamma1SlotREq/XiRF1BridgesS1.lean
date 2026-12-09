import Cattrace.Paper.ThreeFoldTwistingGamma1.Stage4Part4
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreK5bOpen
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1SigmaBricks
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsR
import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRF1CastsRLetters

/-!
# `XiRF1BridgesS1`: F1 module 10, first statement — the cancelling pair (S35, S38) across the enclosed slide S36 and the cast S37

`bridge/SCOPE_F1_DIRECT.md` §10 item 4 (the F1 assembler, 06:3xZ): `xrs_f1_S1 : IsCastIso (S35 ≪≫ S36 ≪≫ S37 ≪≫ S38)` on the landed cells.
S35 = Σ(C2, Ed) with the strand `d*` (Ca's partner) between C2's pair and Ed's pair (`sinkBottomPast d.coevDual ((𝟙 d* ⊗ d.ev) ≫ runit d*)`
under `tlComp₂₂ A`), S36 = the enclosed slide of that strand over the block (C2's pair enclosing E6's pair: `enclosedSlideOverT`, a cast),
S37 = C7 past the created letter s4 (a cast), S38 = Σ(C2, Ed)⁻¹ with the pairs now adjacent, in the top form
(`(sinkTopEmptyPast d.coevDual d.ev).symm` under `tlComp₂₂ A (tlComp₂₂Top d* ·)`). SLIDE class, the sink's own letter re-spelled.

* `xrs_castConj_sinkTopEmptyPast_slide` — the generic square of the class: the sink `F` past the letter `(𝟙 Z ⊗ₘ g) ≫ runit Z` (the strand
  `Z` between the pair and the sink `g`) is conjugate to the slide block `slideBlock` followed by the top swap under `Z`
  (`tlComp₂₂Top Z (sinkTopEmptyPast F g)`). Proof: `sinkBottomPast_comp` peels `runit Z` (a cast swap), the landed `slideOverT_core`
  slides the strand, and the top form is the bottom form by the two Σ-bricks of `XiRF1SigmaBricks`.
* `xrs_s1_E6_slide` — the 1-cell equation of the enclosed strand: E6's letter slides along s4 (`Word.transport_isCast` at the one-hole
  word of s4, the letters' spellings reconciled by the Gray-monoid casts). It changes the frame of S35's prefix (C7, E6) to S38's
  (s4, C7, E6) together with the 1-cell equation of S37's brick.
* `xrs_f1_S1` — the statement: under the fourteen common letters, S35 is conjugate to `s4 ◁ C7 ◁ E6 ◁ (B ▷ Ca)` with `B` the hom of S38's brick
  read forwards, S36 and S37 are casts, S38 is `s4 ◁ C7 ◁ E6 ◁ (B⁻¹ ▷ Ca)`; the composite is conjugate to the identity.

G3 right-residue worker, 2026-10-31.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The sink carried past `runit Z` is a cast (the Σ-brick with `isCast_blockInterchange_runit_snd`). -/
theorem xrs_isCast_sinkBottomPast_runit {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) :
    IsCastIso (sinkBottomPast F (runit Z)) :=
  isCast_of_castConj (xrs_castConj_sinkBottomPast F (runit Z))
    (IsCast.whiskerLeft _ (IsCast.whiskerRight (isCast_blockInterchange_runit_snd F Z) _))

/-- `tlComp₂₂Top` of the inverse brick is the inverse. -/
theorem xrs_tlComp₂₂Top_symm (X : B) {Y Z Z' : B} {a : Y ⟶ Z} {b : Z ⟶ unitObj B} {a' : Y ⟶ Z'} {b' : Z' ⟶ unitObj B}
    (h : a ≫ b ≅ a' ≫ b') : tlComp₂₂Top X h.symm = (tlComp₂₂Top X h).symm := by
  ext
  simp only [tlComp₂₂Top, tlComp₂₂_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Category.assoc]

/-- `f ◁ (η ▷ h)` and `(f ◁ η) ▷ h` are conjugate (the associator casts of `whisker_assoc`). -/
theorem xrs_castConj_whisker_assoc {a b c e : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ e) :
    CastConj (f ◁ (η ▷ h)) ((f ◁ η) ▷ h) := by
  rw [whisker_assoc]
  exact CastConj.comp_left (IsCastIso.associator _ _ _) (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _).inv)

/-- **The generic square of S1's class (the sink's letter slid).** The sink `F` past the letter `(𝟙 Z ⊗ₘ g) ≫ runit Z` — the sink `g`
under the strand `Z`, which stands between `F`'s pair and `g`'s — is conjugate to the slide block `slideBlock y₁ y₂ Z T` (the strand
`Z` to the front over `F`'s pair) followed by the top swap under `Z`, `tlComp₂₂Top Z (sinkTopEmptyPast F g)`. -/
theorem xrs_castConj_sinkTopEmptyPast_slide {y₁ y₂ T : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) (g : T ⟶ unitObj B) :
    CastConj (slideBlock y₁ y₂ Z T ◁ (tlComp₂₂Top Z (sinkTopEmptyPast F g)).hom)
      (sinkBottomPast F ((𝟙 Z ⊗ₘ g) ≫ runit Z)).hom := by
  have h1 : CastConj ((sinkBottomPast F (𝟙 Z ⊗ₘ g)).hom ▷ runit Z) (sinkBottomPast F ((𝟙 Z ⊗ₘ g) ≫ runit Z)).hom := by
    rw [Cattrace.sinkBottomPast_comp, Iso.trans_hom, squarePaste_hom, whiskerRightIso_hom, Iso.symm_hom]
    refine CastConj.comp_left (IsCast.whiskerRight (isCast_tlComp₂₁_of _ _ (isCast_tensorLeftComp _ _ _)).inv _) ?_
    refine CastConj.comp_left (IsCastIso.associator _ _ _) ?_
    refine CastConj.comp_left (IsCast.whiskerLeft _ (xrs_isCast_sinkBottomPast_runit F Z)) ?_
    refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
    exact CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _)
  have h2 : CastConj (slideBlock y₁ y₂ Z T ◁ (tlComp₂₂ Z (sinkBottomPast F g)).hom) (sinkBottomPast F (𝟙 Z ⊗ₘ g)).hom := by
    have := CastConj.inv (W := whiskerLeftIso (slideBlock y₁ y₂ Z T) (tlComp₂₂ Z (sinkBottomPast F g).symm))
      (e := (sinkBottomPast F (𝟙 Z ⊗ₘ g)).symm) (slideOverT_core F Z g)
    rw [tlComp₂₂_symm] at this
    exact this
  have h3 : CastConj (slideBlock y₁ y₂ Z T ◁ ((tlComp₂₂ Z (sinkBottomPast F g)).hom ▷ runit Z))
      ((sinkBottomPast F (𝟙 Z ⊗ₘ g)).hom ▷ runit Z) := by
    have := h2.whiskerRight (runit Z)
    rw [whisker_assoc] at this
    exact CastConj.trans this (CastConj.comp_left (IsCastIso.associator _ _ _)
      (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator _ _ _).inv))
  have h4 : CastConj (sinkBottomPast F g).hom (sinkTopEmptyPast F g).hom :=
    (xrs_castConj_sinkTopEmptyPast F g).trans (xrs_castConj_sinkBottomPast F g).symm
  have h6 : CastConj ((tlComp₂₂ Z (sinkBottomPast F g)).hom ▷ runit Z) (tlComp₂₂Top Z (sinkTopEmptyPast F g)).hom := by
    unfold tlComp₂₂Top
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    exact CastConj.comp_left (IsCastIso.associator _ _ _).inv
      (CastConj.comp_right ((CastConj.tlComp₂₂_congr Z h4).whiskerRight _) (IsCastIso.associator _ _ _))
  exact (h1.trans h3).trans (h6.whiskerLeft (slideBlock y₁ y₂ Z T)).symm

end Generic

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- E6's letter before the slide (Word34's letter 16 without its outer `𝟙 A ⊗ₘ`). -/
abbrev xrs_s1_E6 (d : TwoDualizableData A) :=
  𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))) ≫
    lunit (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))

/-- s4's letter (Word36's letter 16 without its outer `𝟙 A ⊗ₘ`): the block `A (d* A) d*` over `d*`, rest `d* ⊗ A`. -/
abbrev xrs_s1_s4 (d : TwoDualizableData A) :=
  (((((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ (d.dual ⊗ A))))) ≫
    (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual (d.dual ⊗ A))) ≫
    ((braid (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) d.dual) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
    ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫
    (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))

/-- E6's letter after the slide (Word36/37's letter 17 without its outer `𝟙 A ⊗ₘ`). -/
abbrev xrs_s1_E6' (d : TwoDualizableData A) :=
  𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A (d.dual ⊗ (d.dual ⊗ A)) ≫ (d.ev ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))) ≫ lunit (d.dual ⊗ (d.dual ⊗ A))))

/-- The one-hole word of s4: the block `A ⊗ hole` over `Z`, rest `T`, in `slideBlock`'s bracketing (the hole filled by E6's bundle
`d* ⊗ (A ⊗ d*)` gives s4's crossing, by `d*` the slide block). -/
abbrev xrs_s1_wS4hole (A Z T : B) :
    Word (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (some T)))))
      (Obj.tensor (Obj.atom (some Z)) (Obj.tensor (Obj.atom (some A)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some T))))) :=
  Word.comp (Word.comp (Word.comp
    (Word.assocInv (Obj.atom (some A)) (Obj.atom none) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (some T))))
    (Word.assocInv (Obj.tensor (Obj.atom (some A)) (Obj.atom none)) (Obj.atom (some Z)) (Obj.atom (some T))))
    (Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some A)) (Obj.atom none)) (Obj.atom (some Z))) (Obj.atom (some T))))
    (Word.comp (Word.assoc (Obj.atom (some Z)) (Obj.tensor (Obj.atom (some A)) (Obj.atom none)) (Obj.atom (some T)))
      (Word.whiskerL (Obj.atom (some Z)) (Word.assoc (Obj.atom (some A)) (Obj.atom none) (Obj.atom (some T)))))

/-- E6 slides along s4 (the enclosed strand): E6 then the slide block of `d*` over C2's pair equals s4 then E6 under `d*`
(`Word.transport_isCast` at the one-hole word of s4 with E6's bundle in the hole; the spellings reconciled by the Gray casts). -/
theorem xrs_s1_E6_slide (d : TwoDualizableData A) :
    xrs_s1_E6 d ≫ slideBlock A d.dual d.dual (d.dual ⊗ A) = xrs_s1_s4 d ≫ xrs_s1_E6' d := by
  have h := (Word.transport_isCast (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)
    (xrs_s1_wS4hole A d.dual (d.dual ⊗ A))).choose
  have hX : A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))) = A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ (d.dual ⊗ A))) := by
    simp only [tensorObj_assoc]
  have h' := congrArg (fun φ => eqToHom hX ≫ φ) h
  simp only [xrs_s1_E6, xrs_s1_s4, xrs_s1_E6', Obj.hom, Word.fill, Word.eval, Obj.eval, Obj.fill, slideBlock, id_tensorHom_id,
    comp_tensorHom_id, id_tensorHom_comp, assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    tensorHom_id_id_assoc, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at h' ⊢
  exact h'

/-- C7's letter before S37 (Word34–36's letter 15). -/
abbrev xrs_s1_C7 (d : TwoDualizableData A) :=
  assocInv A d.dual (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (d.coevDual ⊗ₘ 𝟙 (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    lunit (A ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))

/-- C7's letter after S37 (Word37/38's letter 16). -/
abbrev xrs_s1_C7' (d : TwoDualizableData A) :=
  assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫
    (d.coevDual ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    lunit (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))

/-- S37's brick, C7 past s4, is a cast (the braid-word row at K5B's word of s4). -/
theorem xrs_s1_isCast_C7_s4 (d : TwoDualizableData A) :
    IsCastIso (sinkBottomPast d.coevDual (𝟙 A ⊗ₘ xrs_s1_s4 d)) :=
  isCast_sinkBottomPast_braid d.coevDual (Word.whiskerL (Obj.atom A)
    (xcK5bO_s4W (Obj.atom A) (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual) (Obj.atom d.dual) (Obj.tensor (Obj.atom d.dual) (Obj.atom A))))

set_option maxHeartbeats 4000000 in
/-- **S1 (module 10, `SCOPE_F1_DIRECT.md` §10 item 4).** The cancelling pair (S35, S38) with the enclosed slide S36 and the cast S37
between is a cast. Under the fourteen common letters: S35 is conjugate (the generic square, then E6's slide `xrs_s1_E6_slide` and S37's
brick equation change C7 ◁ E6 ◁ _ into s4 ◁ C7' ◁ E6' ◁ _) to `s4 ◁ C7' ◁ E6' ◁ (B ▷ Ca)` with `B` S38's brick read forwards; S36, S37 are
casts; S38 is `s4 ◁ C7' ◁ E6' ◁ (B⁻¹ ▷ Ca)`. -/
theorem xrs_f1_S1 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    IsCastIso (gamma1S4Step35 d M N P ≪≫ gamma1S4Step36 d M N P ≪≫ gamma1S4Step37 d M N P ≪≫ gamma1S4Step38 d M N P) := by
  show IsCast _
  unfold gamma1S4Step35 gamma1S4Step36 gamma1S4Step37 gamma1S4Step38
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  iterate 14 (rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]; refine IsCast.whiskerLeft _ ?_)
  -- S35, read in S38's frame
  have hb := CastConj.tlComp₂₂_whiskerLeft A (xrs_castConj_sinkTopEmptyPast_slide d.coevDual d.dual d.ev)
  have h3 := (hb.whiskerRight d.coevDual).trans (xrs_castConj_whisker_assoc _ _ _)
  have h4 := CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right h3 (IsCastIso.associator _ _ _))
  have h6 := (h4.whiskerLeft (𝟙 A ⊗ₘ xrs_s1_E6 d)).trans (CastConj.whiskerLeft_whiskerLeft _ _ _)
  have hb1 : (𝟙 A ⊗ₘ xrs_s1_E6 d) ≫ (𝟙 A ⊗ₘ slideBlock A d.dual d.dual (d.dual ⊗ A)) =
      (𝟙 A ⊗ₘ xrs_s1_s4 d) ≫ (𝟙 A ⊗ₘ xrs_s1_E6' d) := by
    rw [← id_tensorHom_comp, ← id_tensorHom_comp, xrs_s1_E6_slide]
  have h8 := (h6.trans (CastConj.whiskerLeft_congr hb1 (CastConj.refl _)).symm).trans (CastConj.whiskerLeft_whiskerLeft _ _ _).symm
  have hb2 := (xrs_s1_isCast_C7_s4 d).choose.symm
  have h9 := (h8.whiskerLeft (xrs_s1_C7 d)).trans (CastConj.whiskerLeft_whiskerLeft _ _ _)
  have h35 := (h9.trans (CastConj.whiskerLeft_congr hb2 (CastConj.refl _)).symm).trans (CastConj.whiskerLeft_whiskerLeft _ _ _).symm
  -- S38, its brick as it stands
  have h38 := CastConj.whiskerLeft (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ xrs_s1_s4 d))) (CastConj.whiskerLeft (xrs_s1_C7' d)
    (CastConj.whiskerLeft (𝟙 A ⊗ₘ xrs_s1_E6' d) (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.comp_right
      (CastConj.refl ((tlComp₂₂ A (tlComp₂₂Top d.dual (sinkTopEmptyPast d.coevDual d.ev).symm)).hom ▷ d.coevDual))
      (IsCastIso.associator _ _ _)))))
  refine isCast_of_castConj (CastConj.comp h35 (CastConj.comp_left ?hc36 (CastConj.comp_left ?hc37 h38))) ?hW
  · -- S36 (the enclosed slide) is a cast
    kit_closure
  · -- S37 (C7 past s4) is a cast
    exact IsCast.comp (IsCastIso.associator _ _ _).inv
      (IsCast.comp (IsCast.whiskerRight (xrs_s1_isCast_C7_s4 d).inv _) (IsCastIso.associator _ _ _))
  · -- the two bricks cancel
    rw [xrs_tlComp₂₂Top_symm, tlComp₂₂_symm]
    simp only [← whiskerLeft_comp, ← comp_whiskerRight, Iso.symm_hom, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id]
    exact IsCast.id _

end TwoDualizableData
end Cattrace
