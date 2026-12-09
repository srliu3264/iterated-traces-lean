import Cattrace.Paper.PairSwapStrandTransportMirrorDefs
import Cattrace.Bicategory.Monoidal.Quasistrict
import Cattrace.Bicategory.Monoidal.QuasistrictCastsG3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiUnitCastTools
import Cattrace.Bicategory.Monoidal.QuasistrictInterchanger
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws
import Cattrace.Paper.PairSwapWordEquationCastsB
import Cattrace.Paper.PairSwapWordEquationCastsK
import Cattrace.Paper.PairSwapWordEquationCastsKMirror
import Cattrace.Paper.PairSwapCastWordAlgebra
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Paper.ShadowThreeBlockOpeningUpper.Dictionary
import Cattrace.Paper.ThreeBlockCyclicShiftCompatMirrorCasts

/-! # `PairSwapWordEquationMirrorCasts`: the mirror pair-swap word equation reduced to its interchanger letters (`lem_pair_swap_word_equation_mirror`, G2)

G2 helper module for the mirror claims (a°^m), (b°^m) of `Cattrace.Paper.PairSwapWordEquationMirror` (the mirror hand; no node of its own). Under the
quasistrict ruling (`coord/changes/quasistrict.md`) every structure cell of the two words is a cast and the words are words in the
interchangers `Σ_{f,g} = interchanger f g` (`QuasistrictInterchanger`, SP Lemma 2.29) between casts. The module reduces both sides to such words and
closes the residue; the proof-only re-land of the statement module assembles the equation from the lemmas here.

* **Cast-word algebra** (generic, `CastWord₁/₂/₃` of `CastsB`, `PairSwapCastWordAlgebra`): the equality of words (`CastWord₂.ext`), the three-letter
  congruences, the whisker exchanges of two adjacent letters acting on consecutive segments (`CastWord₃.exchange₁₂`, `…exchange₁₂'`,
  `CastWord₂.exchange'`), the cancellation of `e⁻¹ ; e` (`CastWord₃.cancel₂₃_inv_hom`), the casts inserted around a letter for the transport laws
  (`CastWord₁.insert_casts`), and three strict 1-cell facts (`tensorHom_id_comp_eqToHom`, `id_tensorHom_comp_eqToHom`, `tensorHom_assoc_rev`).
* **The words.** LHS: `sigmaMirror_hom_castWord` (`Σ_{C',C'}` after `b_{I,I}`, `Σ_{E',E'}` after `b_{Aa,Aa}`). RHS: `kappaCoreMirror_inv_castWord₁`
  (`U_a ⊗ Σ_{M,C'}⁻¹`, k3°⁻¹), `strandTransportMirror_castWord₃` (t3°, t5°, t6°), `kappaCoreMirror_hom_castWord₁` (`U_a ⊗ Σ_{E',M}`, k10°), the zigzag
  exchanges opened to `Σ_{E',E'}`, `Σ_{C',C'}⁻¹` (`zigzagExchangeEvMirror_castWord₁`, `zigzagExchangeCoevMirror_castWord₁`), t5° slid through `b`
  (`t5Mirror_slid_castWord₁`) and split by (C) into `Σ_{M,C'⊗U_a}`, `Σ_{M,U_a⊗E'}` (`interchanger_M_TDual_hom_castWord₂`, `t5Mirror_split_castWord₂`).
* **The residue**, three groups of frame equations and letter transports: group A (`kappaInvMirror_slid_castWord₁` by (F) and (D-i), `t3Mirror_castWord₁`,
  `t5aMirror_castWord₁`; `groupA_castWord₁`: k3°⁻¹ passes t3° and cancels t5°a), group B (`t5bMirror_castWord₁` by SP 2.29, `t6Mirror_castWord₁`,
  `kappaMirror_hom_slid_castWord₁` by (D-ii); `groupB_castWord₁`: t5°b passes t6° and cancels k10°), group C (`r2'_castWord₁`, `r4'_castWord₁`,
  `lhsC_castWord₁`, `lhsE_castWord₁`; `groupC_castWord₂`: the two surviving letters pass each other and are the LHS letters in the LHS frames, with
  `Θ^m_L`, `Θ^m_R` of the mirror three-block helper for the cyclic shift).
* **Involutivity** `sigmaMirror_swap_eq_symm : σ°(U,M) = σ°(M,U)⁻¹` (two SP 2.29 slides, one `whisker_exchange`, two cancellations), which gives (b°^m)
  from (a°^m).

Strictness is activated per section by `attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid`, never globally. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace


namespace MonoidalBicategory

section InterchangerCasts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- `a_{X,Y,Z}` is a cast 1-cell (GM2). -/
theorem IsCastHom.assoc (X Y Z : B) : IsCastHom (assoc X Y Z) := ⟨_, assoc_eqToHom X Y Z⟩

/-- `a•_{X,Y,Z}` is a cast 1-cell (GM2). -/
theorem IsCastHom.assocInv (X Y Z : B) : IsCastHom (assocInv X Y Z) := ⟨_, assocInv_eqToHom X Y Z⟩

/-- `Σ_{f,k}` at a cast 1-cell `f` is a cast (GM3 at an identity, transported). -/
theorem isCast_interchanger_castHom_fst {X X' Y Y' : B} {f : X ⟶ X'} (hf : IsCastHom f) (k : Y ⟶ Y') :
    IsCastIso (interchanger f k) := by
  obtain ⟨p, rfl⟩ := hf
  exact isCast_interchanger_eqToHom_fst p k

/-- `Σ_{f,k}` at a cast 1-cell `k` is a cast. -/
theorem isCast_interchanger_castHom_snd {X X' Y Y' : B} (f : X ⟶ X') {k : Y ⟶ Y'} (hk : IsCastHom k) :
    IsCastIso (interchanger f k) := by
  obtain ⟨q, rfl⟩ := hk
  exact isCast_interchanger_eqToHom_snd f q

end InterchangerCasts

end MonoidalBicategory

section CastWordMore

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cast before a one-letter word. -/
theorem CastWord₁.eqToHom_comp {X Y : B} {f f' g : X ⟶ Y} {θ : f' ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} (p : f = f') (h : CastWord₁ θ L) :
    CastWord₁ (eqToHom p ≫ θ) L := by
  obtain ⟨p', q', rfl⟩ := h
  exact ⟨p.trans p', q', by simp only [eqToHom_trans_assoc]⟩

/-- Three letters between two casts form a three-letter word. -/
theorem CastWord₃.of_letters {X Y : B} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} (L₁ : a₁ ⟶ b₁) (L₂ : a₂ ⟶ b₂) (L₃ : a₃ ⟶ b₃) (q : b₁ = a₂)
    (r : b₂ = a₃) : CastWord₃ (L₁ ≫ eqToHom q ≫ L₂ ≫ eqToHom r ≫ L₃) L₁ L₂ L₃ :=
  ⟨rfl, q, r, rfl, by simp only [eqToHom_refl, Category.id_comp, Category.comp_id]⟩

/-- The one-letter relation is symmetric. -/
theorem CastWord₁.symm {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a b : X ⟶ Y} {L : a ⟶ b} (h : CastWord₁ θ L) : CastWord₁ L θ := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p.symm, q.symm, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]⟩

/-- A three-letter word, the first letter rewritten as a one-letter word. -/
theorem CastWord₃.congr₁ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃}
    {a₁' b₁' : X ⟶ Y} {L₁' : a₁' ⟶ b₁'} (h : CastWord₃ θ L₁ L₂ L₃) (h₁ : CastWord₁ L₁ L₁') : CastWord₃ θ L₁' L₂ L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₁
  exact ⟨p.trans p', q'.trans q, r, s, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A three-letter word, the second letter rewritten as a one-letter word. -/
theorem CastWord₃.congr₂ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃}
    {a₂' b₂' : X ⟶ Y} {L₂' : a₂' ⟶ b₂'} (h : CastWord₃ θ L₁ L₂ L₃) (h₂ : CastWord₁ L₂ L₂') : CastWord₃ θ L₁ L₂' L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₂
  exact ⟨p, q.trans p', q'.trans r, s, by simp only [Category.assoc, eqToHom_trans_assoc]⟩

/-- A three-letter word, the third letter rewritten as a one-letter word. -/
theorem CastWord₃.congr₃ {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃}
    {a₃' b₃' : X ⟶ Y} {L₃' : a₃' ⟶ b₃'} (h : CastWord₃ θ L₁ L₂ L₃) (h₃ : CastWord₁ L₃ L₃') : CastWord₃ θ L₁ L₂ L₃' := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  obtain ⟨p', q', rfl⟩ := h₃
  exact ⟨p, q, r.trans p', q'.trans s, by simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]⟩

/-- **Whisker exchange of the first two letters**: `θ` acts on the segment `X` and `η` on the following segment `Y` of the
1-cell `P ⊙ X ⊙ Y ⊙ S`; the two letters pass each other. -/
theorem CastWord₃.exchange₁₂ {W Z U V T : B} {φ ψ : W ⟶ Z} {ω : φ ⟶ ψ} (P : W ⟶ U) {X X' : U ⟶ V} (θ : X ⟶ X') {Y Y' : V ⟶ T}
    (η : Y ⟶ Y') (S : T ⟶ Z) {a₃ b₃ : W ⟶ Z} {L₃ : a₃ ⟶ b₃}
    (h : CastWord₃ ω (P ◁ ((θ ▷ Y) ▷ S)) (P ◁ ((X' ◁ η) ▷ S)) L₃) :
    CastWord₃ ω (P ◁ ((X ◁ η) ▷ S)) (P ◁ ((θ ▷ Y') ▷ S)) L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  refine ⟨p, rfl, r, s, ?_⟩
  have key : P ◁ ((θ ▷ Y) ▷ S) ≫ P ◁ ((X' ◁ η) ▷ S) = P ◁ ((X ◁ η) ▷ S) ≫ P ◁ ((θ ▷ Y') ▷ S) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, ← whisker_exchange, comp_whiskerRight, whiskerLeft_comp]
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (P ◁ ((θ ▷ Y) ▷ S)), key, Category.assoc]

/-- **Whisker exchange of the first two letters, the other way**: `η` on the segment `Y` first, then `θ` on the preceding segment `X`. -/
theorem CastWord₃.exchange₁₂' {W Z U V T : B} {φ ψ : W ⟶ Z} {ω : φ ⟶ ψ} (P : W ⟶ U) {X X' : U ⟶ V} (θ : X ⟶ X') {Y Y' : V ⟶ T}
    (η : Y ⟶ Y') (S : T ⟶ Z) {a₃ b₃ : W ⟶ Z} {L₃ : a₃ ⟶ b₃}
    (h : CastWord₃ ω (P ◁ ((X ◁ η) ▷ S)) (P ◁ ((θ ▷ Y') ▷ S)) L₃) :
    CastWord₃ ω (P ◁ ((θ ▷ Y) ▷ S)) (P ◁ ((X' ◁ η) ▷ S)) L₃ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  refine ⟨p, rfl, r, s, ?_⟩
  have key : P ◁ ((X ◁ η) ▷ S) ≫ P ◁ ((θ ▷ Y') ▷ S) = P ◁ ((θ ▷ Y) ▷ S) ≫ P ◁ ((X' ◁ η) ▷ S) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, whisker_exchange, comp_whiskerRight, whiskerLeft_comp]
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (P ◁ ((X ◁ η) ▷ S)), key, Category.assoc]

/-- The two-letter exchange, the other way (`η` first, then `θ` on the preceding segment). -/
theorem CastWord₂.exchange' {W Z U V T : B} {φ ψ : W ⟶ Z} {ω : φ ⟶ ψ} (P : W ⟶ U) {X X' : U ⟶ V} (θ : X ⟶ X') {Y Y' : V ⟶ T}
    (η : Y ⟶ Y') (S : T ⟶ Z) (h : CastWord₂ ω (P ◁ ((X ◁ η) ▷ S)) (P ◁ ((θ ▷ Y') ▷ S))) :
    CastWord₂ ω (P ◁ ((θ ▷ Y) ▷ S)) (P ◁ ((X' ◁ η) ▷ S)) := by
  obtain ⟨p, q, r, rfl⟩ := h
  refine ⟨p, rfl, r, ?_⟩
  have key : P ◁ ((X ◁ η) ▷ S) ≫ P ◁ ((θ ▷ Y') ▷ S) = P ◁ ((θ ▷ Y) ▷ S) ≫ P ◁ ((X' ◁ η) ▷ S) := by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, whisker_exchange, comp_whiskerRight, whiskerLeft_comp]
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (P ◁ ((X ◁ η) ▷ S)), key, Category.assoc]

/-- **Cancellation**: a three-letter word whose last two letters are `e⁻¹ ; e` is the one-letter word of its first letter. -/
theorem CastWord₃.cancel₂₃_inv_hom {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a b : X ⟶ Y} {L₁ : a₁ ⟶ b₁} (e : a ≅ b)
    (h : CastWord₃ θ L₁ e.inv e.hom) : CastWord₁ θ L₁ := by
  obtain ⟨p, q, r, s, rfl⟩ := h
  exact ⟨p, q.trans s, by rw [eqToHom_refl _ r, Category.id_comp, Iso.inv_hom_id_assoc, eqToHom_trans]⟩

end CastWordMore

section CastWordStrict

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Casts inserted around a letter: `W ◁ (θ ▷ S)` is `(W ⊙ c⁻¹) ◁ (((c ◁ θ) ▷ c') ▷ (c'⁻¹ ⊙ S))` up to casts, for cast 1-cells `c`, `c'`
(the shape of the transport laws (D)). -/
theorem CastWord₁.insert_casts {W Z P P' Q Q' : B} (hP : P' = P) (hQ : Q = Q') (Wp : W ⟶ P) {a b : P ⟶ Q} (θ : a ⟶ b) (Sq : Q ⟶ Z) :
    CastWord₁ (Wp ◁ (θ ▷ Sq)) ((Wp ≫ eqToHom hP.symm) ◁ (((eqToHom hP ◁ θ) ▷ eqToHom hQ) ▷ (eqToHom hQ.symm ≫ Sq))) := by
  subst hP; subst hQ
  have h2 := whiskerLeft_whiskerRight_eqToHom_of_heq rfl rfl (HEq.refl θ) (by simp)
    (by simp)
  have s1 := (CastWord₁.of_eq h2).symm
  have s2 := s1.whiskerRight Sq
  have e3 : Sq = eqToHom (rfl : _ = _) ≫ Sq := by simp
  have s3 := s2.trans (CastWord₁.whiskerRight_congr _ e3)
  have s4 := s3.whiskerLeft Wp
  have e5 : Wp = Wp ≫ eqToHom (rfl : _ = _) := by simp
  exact s4.trans (CastWord₁.whiskerLeft_congr e5 _)

end CastWordStrict

section StrictCasts

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A box on the left factor commutes with a cast on the right factor (GM0/GM1). -/
theorem tensorHom_id_comp_eqToHom {X X' W W' : B} (f : X ⟶ X') (q : W = W') :
    (f ⊗ₘ 𝟙 W) ≫ eqToHom (congrArg (X' ⊗ ·) q) = eqToHom (congrArg (X ⊗ ·) q) ≫ (f ⊗ₘ 𝟙 W') := by
  subst q; simp

/-- A box on the right factor commutes with a cast on the left factor (GM0/GM1). -/
theorem id_tensorHom_comp_eqToHom {X X' W W' : B} (p : W = W') (f : X ⟶ X') :
    (𝟙 W ⊗ₘ f) ≫ eqToHom (congrArg (· ⊗ X') p) = eqToHom (congrArg (· ⊗ X) p) ≫ (𝟙 W' ⊗ₘ f) := by
  subst p; simp

/-- `f ⊗ (g ⊗ h) = (f ⊗ g) ⊗ h` up to the casts along `tensorObj_assoc` (GM1, the other reading). -/
theorem tensorHom_assoc_rev {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    f ⊗ₘ (g ⊗ₘ h) =
      eqToHom (tensorObj_assoc X Y Z).symm ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ eqToHom (tensorObj_assoc X' Y' Z') := by
  rw [tensorHom_assoc]; simp

end MonoidalBicategory

end StrictCasts

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory


end ShadowDatum

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section SlideR3

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The letter `t5°` slid through the braid `b_{a,A}` (SP 2.29): `Σ_{T',M}⁻¹ ▷ b = cast ≫ b ◁ Σ_{M,T'} ≫ cast`, so the letter becomes
`Σ_{M,T'}` after the braid, with `M` on the left factor `A`. -/
theorem t5Mirror_slid_castWord₁ :
    CastWord₁ (d.coev ◁ ((interchanger d.TDual M).inv ▷ (braid d.dual A ≫ d.ev)))
      (d.coev ◁ (braid d.dual A ◁ ((interchanger M d.TDual).hom ▷ d.ev))) :=
  CastWord₁.whiskerLeft _ (((CastWord₁.whiskerRight_comp _ _ _).trans
    ((CastWord₁.of_eq (interchanger_inv_whiskerRight_braid d.TDual M)).whiskerRight _)).trans
    (CastWord₁.whiskerLeft_whiskerRight _ _ _))

end SlideR3

section MirrorLeft

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The LHS Σ-word (mirror).** `σ°_{A,A}(M, U)` is, up to casts, the two interchanger letters `Σ_{C',C'}` (in the frame
`R•_I ◁ b_{I,I} ◁ -`, whiskered by the rest of the mirror necklace) and `Σ_{E',E'}` (in the frame `… ◁ P^{mir}_{A,A} ◁ (b_{Aa,Aa} ◁ -) ▷ R_I`):
`s2°`, `Θ^{mir}` and the unit crossings are casts, the two-sided `braidNat`s are the interchangers by Schommer-Pries's Lemma 2.29
(`braidNat_eq_interchanger`). -/
theorem sigmaMirror_hom_castWord :
    CastWord₂ (sigmaMirror d d M (𝟙 A)).hom
      ((runitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ◁ (cyclicShiftMirror A d.dual A d.dual ◁
        ((braid (A ⊗ d.dual) (A ⊗ d.dual) ◁ (interchanger d.ev d.ev).hom) ▷ runit (unitObj B)))))) := by
  refine ⟨?p, ?q, ?r, ?main⟩
  case main =>
    conv_lhs =>
      unfold sigmaMirror s1Mirror s4Mirror
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        braidNat_eq_interchanger,
        IsCast.eq_eqToHom (isCast_cyclicShiftMirrorBraid _ _ _ _), IsCast.eq_eqToHom (isCast_s2Mirror_snd_id d d M),
        IsCast.eq_eqToHom isCast_braidUnitRunitInvIso, IsCast.eq_eqToHom isCast_braidUnitRunitIso,
        IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitRunitInvIso), IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitRunitIso),
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

end MirrorLeft

section MirrorRight

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The inverse of the mirror opening `κ°°(M, U)` as a Σ-word**: the single letter `𝟙 ⊗ Σ_{M,C'}⁻¹` (k3°⁻¹) in its frame; every other
cell of `kappaCoreMirror d d M (𝟙 A)` is a cast (`CastsKMirror`, `CastsB`, the kit; on the mirror side k7°, k13°, k19° are the cubical
`V`-merges). -/
theorem kappaCoreMirror_inv_castWord₁ :
    CastWord₁ (kappaCoreMirror d d M (𝟙 A)).inv
      (d.coev ◁ ((𝟙 d.dual ⊗ₘ runitInv A) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (interchanger M d.coev).inv) ▷
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.ev ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ 𝟙 A) ≫
          braid d.dual A ≫ d.ev)))) := by
  refine ⟨?p, ?q, ?main⟩
  case main =>
    conv_lhs =>
      unfold kappaCoreMirror
      simp only [castIso_eq_eqToIso_choose (isCast_k2Mirror _ _), castIso_eq_eqToIso_choose (isCast_k5Mirror _),
        castIso_eq_eqToIso_choose (isCast_k6Mirror _ _), castIso_eq_eqToIso_choose (isCast_k8Mirror _ _ _),
        castIso_eq_eqToIso_choose (isCast_k9Mirror _ _), castIso_eq_eqToIso_choose (isCast_k11Mirror _ _ _),
        castIso_eq_eqToIso_choose (isCast_k12Mirror _ _ _), castIso_eq_eqToIso_choose (isCast_k14Mirror _ _),
        castIso_eq_eqToIso_choose (isCast_k16Mirror _ _), castIso_eq_eqToIso_choose (isCast_k18Mirror _),
        castIso_eq_eqToIso_choose (isCast_runitInvTensor _ _), castIso_eq_eqToIso_choose (isCast_pentagonInvPairMirror _ _ _ _),
        castIso_eq_eqToIso_choose (isCast_leftTwoUnitorAssocInv _ _), castIso_eq_eqToIso_choose isCast_unitorsAgreeIso,
        castIso_eq_eqToIso_choose (isCast_blockUnitMerge _ _), castIso_eq_eqToIso_choose (isCast_k3Mirror_id d d),
        castIso_eq_eqToIso_choose (isCast_k10Mirror_id d d), blockInterchange_eq_interchanger_symm]
      unfold k3Mirror
      simp only [blockInterchange_eq_interchanger_symm, castIso_eq_eqToIso_choose (isCast_tensorLeftComp _ _ _)]
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Iso.symm_symm_eq,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod,
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The mirror opening `κ°°(U, M)` as a Σ-word**: the single letter `𝟙 ⊗ Σ_{E',M}` (k10°) in its frame. -/
theorem kappaCoreMirror_hom_castWord₁ :
    CastWord₁ (kappaCoreMirror d d (𝟙 A) M).hom
      (runitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ◁ (assoc d.dual A (d.dual ⊗ A) ◁
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (interchanger d.ev M).hom) ▷
          ((𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.ev))))))) := by
  refine ⟨?p, ?q, ?main⟩
  case main =>
    conv_lhs =>
      unfold kappaCoreMirror
      simp only [castIso_eq_eqToIso_choose (isCast_k2Mirror _ _), castIso_eq_eqToIso_choose (isCast_k5Mirror _),
        castIso_eq_eqToIso_choose (isCast_k6Mirror _ _), castIso_eq_eqToIso_choose (isCast_k8Mirror _ _ _),
        castIso_eq_eqToIso_choose (isCast_k9Mirror _ _), castIso_eq_eqToIso_choose (isCast_k11Mirror _ _ _),
        castIso_eq_eqToIso_choose (isCast_k12Mirror _ _ _), castIso_eq_eqToIso_choose (isCast_k14Mirror _ _),
        castIso_eq_eqToIso_choose (isCast_k16Mirror _ _), castIso_eq_eqToIso_choose (isCast_k18Mirror _),
        castIso_eq_eqToIso_choose (isCast_runitInvTensor _ _), castIso_eq_eqToIso_choose (isCast_pentagonInvPairMirror _ _ _ _),
        castIso_eq_eqToIso_choose (isCast_leftTwoUnitorAssocInv _ _), castIso_eq_eqToIso_choose isCast_unitorsAgreeIso,
        castIso_eq_eqToIso_choose (isCast_blockUnitMerge _ _), castIso_eq_eqToIso_choose (isCast_k3Mirror_id d d),
        castIso_eq_eqToIso_choose (isCast_k10Mirror_id d d), blockInterchange_eq_interchanger_symm]
      unfold k10Mirror
      simp only [blockInterchange_eq_interchanger_symm, castIso_eq_eqToIso_choose (isCast_tensorLeftComp _ _ _)]
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Iso.symm_symm_eq,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod,
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The mirror strand transport with its unit boxes as a Σ-word**: `(Σ°⁺_M)⁻¹ ; τ°_M ; Σ°⁻_M` is, up to casts, the zigzag exchange at `E'`
(t3°, in its frame), the interchanger `Σ_{T',M}⁻¹` (t5°, `blockInterchange T' M = Σ_{T',M}⁻¹` by (i)) and the zigzag exchange at `C'` (t6°);
`Σ°±`, t2°, t4° are casts. -/
theorem strandTransportMirror_castWord₃ :
    CastWord₃ ((sigmaPlusMirror d M).inv ≫ (strandTransportMirror d M).hom ≫ (sigmaMinusMirror d M).hom)
      (d.coev ◁ ((𝟙 d.dual ⊗ₘ M) ◁ (braid d.dual A ◁ (zigzagExchangeEvMirror d).hom)))
      (d.coev ◁ ((interchanger d.TDual M).inv ▷ (braid d.dual A ≫ d.ev)))
      ((zigzagExchangeCoevMirror d).hom ▷ ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev)) := by
  refine ⟨?p, ?q, ?r, ?s, ?main⟩
  case main =>
    conv_lhs =>
      unfold strandTransportMirror
      simp only [castIso_eq_eqToIso_choose (isCast_sigmaPlusMirror _ _), castIso_eq_eqToIso_choose (isCast_sigmaMinusMirror _ _),
        castIso_eq_eqToIso_choose (isCast_braidNat_id_snd _), castIso_eq_eqToIso_choose (isCast_braidNat_id_fst _),
        blockInterchange_eq_interchanger_symm]
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv, Iso.symm_symm_eq,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod,
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **(t3°) as a Σ-word**: the mirror zigzag exchange at `E'` is `Σ_{E',E'}` in the frame of the zigzag word (`CastsB` (v); the five-fold
splittings are casts). -/
theorem zigzagExchangeEvMirror_castWord₁ :
    CastWord₁ (zigzagExchangeEvMirror d).hom
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ (𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁ (𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ assocInv A d.dual (A ⊗ d.dual) ◁
        ((interchanger d.ev d.ev).hom ▷ lunit (unitObj B))) :=
  CastWord₁.conj₂ (IsCastIso.whiskerRightIso (isCast_tensorRightFivefold _ _ _ _ _ _) _)
    ⟨_, _, d.upperToOneDualizableData.toDualPair.pswB_zetaEvL_trans_zetaEvR_symm_hom⟩
    (IsCastIso.whiskerRightIso (isCast_tensorLeftFivefold _ _ _ _ _ _).symm _)

/-- **(t6°) as a Σ-word**: the mirror zigzag exchange at `C'` is `Σ_{C',C'}⁻¹` in the frame of the zigzag word (`CastsB` (v)). -/
theorem zigzagExchangeCoevMirror_castWord₁ :
    CastWord₁ (zigzagExchangeCoevMirror d).hom
      (runitInv (unitObj B) ◁ ((interchanger d.coev d.coev).inv ▷
        (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.ev ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)))) :=
  CastWord₁.conj₂ (IsCastIso.whiskerLeftIso _ (isCast_tensorRightFivefold _ _ _ _ _ _))
    ⟨_, _, d.upperToOneDualizableData.toDualPair.pswB_zetaCoevR_trans_zetaCoevL_symm_hom⟩
    (IsCastIso.whiskerLeftIso _ (isCast_tensorLeftFivefold _ _ _ _ _ _).symm)

end MirrorRight

section Involutive

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The LHS Σ-word with the box on the other factor**: `σ°_{A,A}(U, M)` is `Σ_{C',C'}` then `Σ_{E',E'}` in the frames of
`sigmaMirror d d (𝟙 A) M` (the mirror of `sigmaMirror_hom_castWord`; `s2°` is the cast `isCast_s2Mirror_fst_id`). -/
theorem sigmaMirror_swap_hom_castWord :
    CastWord₂ (sigmaMirror d d (𝟙 A) M).hom
      ((runitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ◁ (cyclicShiftMirror A d.dual A d.dual ◁
        ((braid (A ⊗ d.dual) (A ⊗ d.dual) ◁ (interchanger d.ev d.ev).hom) ▷ runit (unitObj B)))))) := by
  refine ⟨?p, ?q, ?r, ?main⟩
  case main =>
    conv_lhs =>
      unfold sigmaMirror s1Mirror s4Mirror
      simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, eqToIso.hom, eqToIso.inv,
        BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
        BicategoricalCoherence.tensorRight_iso, BicategoricalCoherence.tensorRight'_iso, BicategoricalCoherence.left_iso,
        BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
        BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
        braidNat_eq_interchanger,
        IsCast.eq_eqToHom (isCast_cyclicShiftMirrorBraid _ _ _ _), IsCast.eq_eqToHom (isCast_s2Mirror_fst_id d d M),
        IsCast.eq_eqToHom isCast_braidUnitRunitInvIso, IsCast.eq_eqToHom isCast_braidUnitRunitIso,
        IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitRunitInvIso), IsCast.eq_eqToHom (IsCastIso.inv isCast_braidUnitRunitIso),
        whiskerLeft_comp, comp_whiskerRight, whiskerLeft_id, id_whiskerRight, MonoidalBicategory.DualPair.whiskerLeft_eqToHom',
        MonoidalBicategory.DualPair.eqToHom_whiskerRight',
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

/-! #### The 1-cell equations between the frames of the four letters -/

/-- `β ≫ boxes_M ≫ P ≫ (E' ⊗ E') ≫ R_I = boxes' ≫ P ≫ ((U ⊗ E') ≫ (E' ⊗ U)) ≫ R_I` (`s2°`, `Θ^{mir}`, the QS.2 equation of `b_{(E',E')}`). -/
theorem frameMirror_E1 :
    braid (d.dual ⊗ A) (d.dual ⊗ A) ≫ ((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
        (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B) =
      ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
        ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) := by
  have s2eq := (isCast_s2Mirror_snd_id d d M).choose
  have th := (isCast_cyclicShiftMirrorBraid A d.dual A d.dual).choose
  have hcaps := braid_comp_interchanger_target d.ev d.ev
  rw [braid_unit_unit, Category.comp_id] at hcaps
  set P := cyclicShiftMirror A d.dual A d.dual with hP
  rw [tensorHom_eq_comp d.ev d.ev, reassoc_of% s2eq, reassoc_of% th]
  simp only [Category.assoc]
  rw [reassoc_of% hcaps]

/-- `(E' ⊗ E') = (E' ⊗ U) ≫ (U ⊗ E')` in the tail (GM1). -/
theorem frameMirror_E3 :
    ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B) =
      ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
        ((d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B) := by
  rw [tensorHom_eq_comp d.ev d.ev]

/-- The frame of the exchanged `Σ_{E',E'}⁻¹` letter equals the frame of the `Σ_{E',E'}` letter of `σ°(U, M)` (QS.2 at `b_{(C',C')}`, `s2°`,
`Θ^{mir}`). -/
theorem frameMirror_E4 :
    ((runitInv (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A)))) ≫ ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M))) ≫
        cyclicShiftMirror A d.dual A d.dual =
      (((runitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev)) ≫ ((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A))) ≫ cyclicShiftMirror A d.dual A d.dual) ≫
        braid (A ⊗ d.dual) (A ⊗ d.dual) := by
  have s2eq := (isCast_s2Mirror_fst_id d d M).choose
  have th := (isCast_cyclicShiftMirrorBraid A d.dual A d.dual).choose
  have hcups := interchanger_source_comp_braid d.coev d.coev
  rw [braid_unit_unit, Category.id_comp] at hcups
  set P := cyclicShiftMirror A d.dual A d.dual with hP
  rw [tensorHom_eq_comp d.coev d.coev]
  simp only [Category.assoc]
  rw [← reassoc_of% hcups, reassoc_of% s2eq, th]

/-- **Involutivity of the mirror swap**: `σ°_{A,A}(U, M) = σ°_{A,A}(M, U)⁻¹`. Under the quasistrict fields both words are the two letters
`Σ_{C',C'}`, `Σ_{E',E'}` between casts; sliding the letters of `σ°(M, U)` through the braidings (`braid_whiskerLeft_interchanger`, SP 2.29)
turns them into `Σ_{C',C'}⁻¹`, `Σ_{E',E'}⁻¹`, one `whisker_exchange` puts the two `Σ_{C',C'}` letters side by side in one frame (`frameMirror_E1`,
`frameMirror_E3`) and the two `Σ_{E',E'}` letters likewise (`frameMirror_E4`), and both pairs cancel: the composite `σ°(M, U) ≫ σ°(U, M)` is a cast from
`Φ^{mir}(M, U)` to itself, hence the identity. -/
theorem sigmaMirror_hom_comp_swap_hom_isCast :
    IsCast ((sigmaMirror d d M (𝟙 A)).hom ≫ (sigmaMirror d d (𝟙 A) M).hom) := by
  -- the slid first letter of `σ°(M, U)`
  have ha : CastWord₁
      ((runitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((interchanger d.coev d.coev).inv ▷
        (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B)))) :=
    ((((CastWord₁.of_eq (braid_whiskerLeft_interchanger d.coev d.coev)).whiskerLeft (runitInv (unitObj B))).whiskerRight _).trans
      (CastWord₁.whiskerLeft_whiskerRight _ _ _)).trans
      ((CastWord₁.whiskerLeft _ (CastWord₁.whiskerRight_comp' _ _ _)).trans
        (CastWord₁.whiskerLeft _ (CastWord₁.whiskerRight_congr _ (frameMirror_E1 d M))))
  -- the slid second letter of `σ°(M, U)`, with the frame split after the cups
  have hb : CastWord₁
      (runitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ◁ (cyclicShiftMirror A d.dual A d.dual ◁
        ((braid (A ⊗ d.dual) (A ⊗ d.dual) ◁ (interchanger d.ev d.ev).hom) ▷ runit (unitObj B))))))
      ((runitInv (unitObj B) ≫ ((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev))) ◁
        (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ◁ (cyclicShiftMirror A d.dual A d.dual ◁
          ((interchanger d.ev d.ev).inv ▷ runit (unitObj B))))) :=
    ((CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _
      (((CastWord₁.of_eq (braid_whiskerLeft_interchanger d.ev d.ev)).trans
        (CastWord₁.whiskerRight_id _ braid_unit_unit)).whiskerRight _))))).trans
      (CastWord₁.comp_whiskerLeft' _ _ _)).trans
      (CastWord₁.whiskerLeft_congr (by rw [tensorHom_eq_comp d.coev d.coev]) _)
  -- the first letter of `σ°(U, M)`, with `b_{I,I}` removed and the tail in the exchange form
  have hc : CastWord₁
      ((runitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B)))
      ((runitInv (unitObj B) ◁ (interchanger d.coev d.coev).hom) ▷
        (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
          ((d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)) ≫ runit (unitObj B))) :=
    (((CastWord₁.whiskerLeft_id braid_unit_unit _).whiskerLeft _).whiskerRight _).trans
      (CastWord₁.whiskerRight_congr _ (frameMirror_E3 d M))
  have hw := CastWord₄.of_comp ((sigmaMirror_hom_castWord d M).congr_left ha |>.congr_right hb)
    ((sigmaMirror_swap_hom_castWord d M).congr_left hc)
  have hx := hw.exchange_mid
  -- the two `Σ_{C',C'}` letters in one frame
  have hy := hx.congr₂ (CastWord₁.whiskerLeft_whiskerRight _ _ _)
  -- the two `Σ_{E',E'}` letters in one frame
  have hz := (hy.congr₃ (((CastWord₁.comp_whiskerLeft' _ _ _).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
      (CastWord₁.whiskerLeft_congr (frameMirror_E4 d M) _))).congr₄
    (((((CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _ (CastWord₁.whiskerLeft _
      (CastWord₁.whiskerLeft_whiskerRight _ _ _))))).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
        (CastWord₁.comp_whiskerLeft' _ _ _)).trans (CastWord₁.comp_whiskerLeft' _ _ _)).trans
          (CastWord₁.comp_whiskerLeft' _ _ _))
  exact CastWord₄.isCast_of_inv_inv (e₁ := whiskerLeftIso (runitInv (unitObj B)) (whiskerRightIso (interchanger d.coev d.coev).symm _))
    (e₂ := whiskerLeftIso _ (whiskerRightIso (interchanger d.ev d.ev).symm (runit (unitObj B)))) hz

/-- **(b°^m) from (a°^m): the mirror swap is involutive**, `sigmaMirror d d (𝟙 A) M = (sigmaMirror d d M (𝟙 A)).symm` (the hypothesis of
`necklaceRouteInvMirror_eq_symm_of_sigma_involutive`). -/
theorem sigmaMirror_swap_eq_symm : sigmaMirror d d (𝟙 A) M = (sigmaMirror d d M (𝟙 A)).symm := by
  ext
  rw [Iso.symm_hom, ← cancel_epi (sigmaMirror d d M (𝟙 A)).hom, Iso.hom_inv_id,
    (sigmaMirror_hom_comp_swap_hom_isCast d M).eq_of rfl, eqToHom_refl]

end Involutive

section SplitTDualRight

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **The (C)-split of `Σ_{M,T'}`** (the letter `t5°` slid through `b`), along `T' = l•_a ⊙ (C' ⊗ U_a) ⊙ a ⊙ (U_a ⊗ E') ⊙ r_a`: the box
`M` passes the cup `C' ⊗ U_a` first (letter `Σ_{M,C'⊗U_a}`, whiskered by the later factors), then the cap `U_a ⊗ E'` (letter
`Σ_{M,U_a⊗E'}`, in the frame of the three earlier factors); the interchangers at the unitors and the associator are casts. -/
theorem interchanger_M_TDual_hom_castWord₂ :
    CastWord₂ (interchanger M d.TDual).hom
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷
        (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))))
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁
        ((interchanger M (𝟙 d.dual ⊗ₘ d.ev)).hom ▷ (𝟙 A ⊗ₘ runit d.dual))))) := by
  have h1 : CastWord₂ (interchanger M d.TDual).hom
      ((interchanger M (lunitInv d.dual)).hom ▷
        (𝟙 A ⊗ₘ ((d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))
      ((𝟙 A ⊗ₘ lunitInv d.dual) ◁
        (interchanger M ((d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom) :=
    ⟨_, _, _, interchanger_comp_right_eqToHom M (lunitInv d.dual) _⟩
  have h1' := h1.castWord₁_of_isCast_left
    (IsCastIso.whiskerRightIso (isCast_interchanger_castHom_snd M (IsCastHom.lunitInv _)) _)
  have h2 : CastWord₂ (interchanger M ((d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom
      ((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷ (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))
      ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁ (interchanger M (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom) :=
    ⟨_, _, _, interchanger_comp_right_eqToHom M (d.coev ⊗ₘ 𝟙 d.dual) _⟩
  have h3 : CastWord₂ (interchanger M (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom
      ((interchanger M (assoc d.dual A d.dual)).hom ▷ (𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))
      ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ (interchanger M ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom) :=
    ⟨_, _, _, interchanger_comp_right_eqToHom M (assoc d.dual A d.dual) _⟩
  have h3' := h3.castWord₁_of_isCast_left
    (IsCastIso.whiskerRightIso (isCast_interchanger_castHom_snd M (IsCastHom.assoc _ _ _)) _)
  have h4 : CastWord₂ (interchanger M ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)).hom
      ((interchanger M (𝟙 d.dual ⊗ₘ d.ev)).hom ▷ (𝟙 A ⊗ₘ runit d.dual))
      ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ d.ev)) ◁ (interchanger M (runit d.dual)).hom) :=
    ⟨_, _, _, interchanger_comp_right_eqToHom M (𝟙 d.dual ⊗ₘ d.ev) _⟩
  have h4' := h4.castWord₁_of_isCast_right
    (IsCastIso.whiskerLeftIso _ (isCast_interchanger_castHom_snd M (IsCastHom.runit _)))
  exact h1'.trans_castWord₂ ((h2.congr_right ((h3'.trans (h4'.whiskerLeft _)).whiskerLeft _)).whiskerLeft _)

end SplitTDualRight

section ResidueA

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The tail of the letter `k3°⁻¹`: the braid `b_{a,A}` pulled before the cap by QS.2. -/
theorem frameA1 :
    (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.ev ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ (𝟙 d.dual ⊗ₘ 𝟙 A) ≫
        braid d.dual A ≫ d.ev =
      braid d.dual (A ⊗ (d.dual ⊗ A)) ≫ ((assocInv A d.dual A ≫ (d.ev ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ d.ev := by
  rw [id_tensorHom_id, Category.id_comp,
    ← reassoc_of% braid_natural_id_fst (X := d.dual) (assocInv A d.dual A ≫ (d.ev ⊗ₘ 𝟙 A) ≫ lunit A), id_tensorHom_comp,
    id_tensorHom_comp]
  simp only [Category.assoc]

/-- The prefix of the slid `k3°⁻¹` letter is the prefix of the `t5°` letters: `C' ⊙ (U_a ⊗ R•_A) ⊙ b_{a,A⊗I} ⊙ a = C' ⊙ b ⊙ (U_A ⊗ L•_a)`. -/
theorem frameA_P1 :
    d.coev ≫ ((𝟙 d.dual ⊗ₘ runitInv A) ≫ (braid d.dual (A ⊗ unitObj B) ≫ eqToHom (tensorObj_assoc A (unitObj B) d.dual))) =
      d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual) := by
  rw [reassoc_of% braid_natural_id_fst (X := d.dual) (runitInv A), runitInv_eqToHom, lunitInv_eqToHom, eqToHom_tensorHom_id,
    id_tensorHom_eqToHom]
  simp only [eqToHom_trans]

/-- The tail after the cup, in the `t3°` frame: the cap of `T` then `E'`, as `(E' ⊗ U) ⊙ (U ⊗ E') ⊙ L_I` after the associators. -/
theorem frameA_Y :
    eqToHom (tensorObj_assoc A (d.dual ⊗ A) d.dual).symm ≫
        ((assocInv A d.dual A ≫ (d.ev ⊗ₘ 𝟙 A) ≫ lunit A) ⊗ₘ 𝟙 d.dual) ≫ d.ev =
      (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev))) ≫ lunit (unitObj B) := by
  rw [comp_tensorHom_id, comp_tensorHom_id, tensorHom_id_id_assoc]
  simp only [Category.assoc]
  rw [id_tensorHom_comp_lunit]
  simp only [assocInv_eqToHom, assoc_eqToHom, lunit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, 
    eqToHom_trans_assoc]

/-- **The letter `k3°⁻¹` in the frame after the braid**: `κ°°(M,U)⁻¹` is, up to casts, `U_a ⊗ Σ_{M,C'}⁻¹` slid through `b_{a,A}` by (F) and
reassociated by (D-i): the letter `Σ_{M,C'⊗U_a}⁻¹` in the frame `C' ⊙ b ⊙ (U_A ⊗ L•_a)`, whiskered by the caps `(E' ⊗ U) ⊙ (U ⊗ E')` and `L_I`. -/
theorem kappaInvMirror_slid_castWord₁ :
    CastWord₁ (kappaCoreMirror d d M (𝟙 A)).inv
      ((d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ◁
        (((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).inv ▷
          (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫ ((d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷
          lunit (unitObj B))) := by
  have s0 := kappaCoreMirror_inv_castWord₁ d M
  have s1 := s0.trans ((((CastWord₁.whiskerRight_congr _ (frameA1 d)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _).whiskerLeft _)
  have s2 := s1.trans ((((CastWord₁.of_eq (id_tensor_map₂_whiskerRight_braid (interchanger M d.coev).inv)).whiskerRight _).whiskerLeft _).whiskerLeft _)
  have s3 := s2.trans ((((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans
    (CastWord₁.insert_casts (tensorObj_assoc A (unitObj B) d.dual).symm (tensorObj_assoc A (d.dual ⊗ A) d.dual) _ _ _)).whiskerLeft _).whiskerLeft _)
  have hC : (eqToHom (tensorObj_assoc A (unitObj B) d.dual).symm ◁
        ((tensorFun B).map₂Iso (Iso.prod (interchanger M d.coev) (Iso.refl (𝟙 d.dual)))).hom) ▷
          eqToHom (tensorObj_assoc A (d.dual ⊗ A) d.dual) =
      eqToHom (interchanger_tensorHom_id_src_eq M d.coev d.dual) ≫ (interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ≫
        eqToHom (interchanger_tensorHom_id_tgt_eq M d.coev d.dual).symm :=
    interchanger_tensorHom_id_eqToHom_conj M d.coev d.dual
  have hD := whiskerLeft_whiskerRight_inv_of_hom (pa := interchanger_tensorHom_id_src_eq M d.coev d.dual)
    (pb := interchanger_tensorHom_id_tgt_eq M d.coev d.dual) hC
  have s4 := s3.trans (((((CastWord₁.of_eq hD).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _)
  have s5 := s4.trans (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft d.coev).trans (CastWord₁.comp_whiskerLeft' _ _ _))
  have s6 := s5.trans (CastWord₁.whiskerLeft_congr (frameA_P1 d) _)
  have s7 := s6.trans (((CastWord₁.whiskerRight_congr _ (frameA_Y d)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _)
  exact s7

/-- The prefix of `t3°` in the after-braid frame: the box `U_a ⊗ M` slid through `b` (QS.2) and past the cast `U_A ⊗ L•_a`. -/
theorem frameA_P2 :
    d.coev ≫ (𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫
        (𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual) =
      (d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ≫
        (((M ⊗ₘ 𝟙 (unitObj B ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual))) ≫
          ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) := by
  rw [reassoc_of% braid_natural_id_fst (X := d.dual) M, lunitInv_eqToHom, id_tensorHom_eqToHom,
    reassoc_of% tensorHom_id_comp_eqToHom M (unit_tensorObj d.dual).symm]
  simp only [Category.assoc]

/-- The tail after the cup, in the `t5°` frame: the cap of `T'` then `E'`, as `(U ⊗ E') ⊙ (E' ⊗ U) ⊙ L_I` after the associators. -/
theorem frameA_Y' :
    (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)) ≫ d.ev =
      (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B)))) ≫ lunit (unitObj B) := by
  rw [id_tensorHom_comp, id_tensorHom_comp, tensorHom_assoc_rev (𝟙 A) (𝟙 d.dual) d.ev, id_tensorHom_id, tensorHom_id d.ev]
  simp only [assoc_eqToHom, assocInv_eqToHom, runit_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- **The letter `t3°` in the after-braid frame**: the zigzag exchange at `E'` is `Σ_{E',E'}` on the caps, in the frame
`C' ⊙ b ⊙ (U_A ⊗ L•_a)`, after the segment `(M ⊗ U) ⊙ (U_A ⊗ (C' ⊗ U_a))` (the box before the cup) and the two associators. -/
theorem t3Mirror_castWord₁ :
    CastWord₁ (d.coev ◁ ((𝟙 d.dual ⊗ₘ M) ◁ (braid d.dual A ◁ (zigzagExchangeEvMirror d).hom)))
      ((d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ◁
        ((((M ⊗ₘ 𝟙 (unitObj B ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual))) ◁
          (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ (interchanger d.ev d.ev).hom)) ▷
          lunit (unitObj B))) := by
  have z0 := zigzagExchangeEvMirror_castWord₁ d
  have s1 := ((z0.whiskerLeft (braid d.dual A)).whiskerLeft (𝟙 d.dual ⊗ₘ M)).whiskerLeft d.coev
  have s2 := s1.trans (((((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _)
  have s3 := s2.trans ((((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _)
  have s4 := s3.trans (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _)
  have s5 := s4.trans ((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _ |>.whiskerLeft _)
  have s6 := s5.trans ((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _)
  have s7 := s6.trans (CastWord₁.comp_whiskerLeft' _ _ _)
  have s8 := s7.trans (CastWord₁.whiskerLeft_congr (frameA_P2 d M) _)
  have s9 := s8.trans ((CastWord₁.comp_whiskerLeft _ _ _).trans ((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _))
  have s10 := s9.trans (((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _).whiskerLeft _)
  exact s10.trans ((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _)

/-- **The two halves of the slid `t5°`**: `Σ_{M,T'}` splits into `Σ_{M,C'⊗U_a}` then `Σ_{M,U_a⊗E'}` (`interchanger_M_TDual_hom_castWord₂`),
in the frame `C' ◁ b ◁ (- ▷ E')`. -/
theorem t5Mirror_split_castWord₂ :
    CastWord₂ (d.coev ◁ (braid d.dual A ◁ ((interchanger M d.TDual).hom ▷ d.ev)))
      (d.coev ◁ (braid d.dual A ◁ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷
        (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ▷ d.ev)))
      (d.coev ◁ (braid d.dual A ◁ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁
        ((interchanger M (𝟙 d.dual ⊗ₘ d.ev)).hom ▷ (𝟙 A ⊗ₘ runit d.dual))))) ▷ d.ev))) :=
  (((interchanger_M_TDual_hom_castWord₂ d M).whiskerRight d.ev).whiskerLeft _).whiskerLeft _

/-- **The letter `t5°a` in the after-braid frame**: `Σ_{M,C'⊗U_a}` in the frame `C' ⊙ b ⊙ (U_A ⊗ L•_a)`, whiskered by the caps of `T'` and `E'`
as `(U ⊗ E') ⊙ (E' ⊗ U)` and `L_I`. -/
theorem t5aMirror_castWord₁ :
    CastWord₁ (d.coev ◁ (braid d.dual A ◁ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷
        (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ▷ d.ev)))
      ((d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ◁
        (((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷
          (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))))) ▷
          lunit (unitObj B))) := by
  have s1 := ((CastWord₁.whiskerLeft_whiskerRight (𝟙 A ⊗ₘ lunitInv d.dual) ((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷
      (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual))) d.ev).trans
    ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft (braid d.dual A) |>.whiskerLeft d.coev
  have s2 := s1.trans (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))
  exact s2.trans (((CastWord₁.whiskerRight_congr _ (frameA_Y' d)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _)

/-- **Group A: the first cancellation.** `κ°°(M,U)⁻¹ ; t3° ; t5°a` is, up to casts, the single letter `Σ_{E',E'}` in the frame with the box
after the cup: the slid `k3°⁻¹` (`Σ_{M,C'⊗U_a}⁻¹` on the cup segment) passes `t3°` (on the caps) by `whisker_exchange` and cancels `t5°a`. -/
theorem groupA_castWord₁ (q₁ : _ = _) (q₂ : _ = _) :
    CastWord₁ ((kappaCoreMirror d d M (𝟙 A)).inv ≫ eqToHom q₁ ≫
        (d.coev ◁ ((𝟙 d.dual ⊗ₘ M) ◁ (braid d.dual A ◁ (zigzagExchangeEvMirror d).hom))) ≫ eqToHom q₂ ≫
        (d.coev ◁ (braid d.dual A ◁ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).hom ▷
          (𝟙 A ⊗ₘ (assoc d.dual A d.dual ≫ (𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual)))) ▷ d.ev))))
      ((d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ◁
        ((((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 ((d.dual ⊗ A) ⊗ d.dual))) ◁
          (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ (interchanger d.ev d.ev).hom)) ▷
          lunit (unitObj B))) := by
  have w := (((CastWord₃.of_letters _ _ _ q₁ q₂).congr₁ (kappaInvMirror_slid_castWord₁ d M)).congr₂ (t3Mirror_castWord₁ d M)).congr₃
    (t5aMirror_castWord₁ d M)
  have w' := w.exchange₁₂ _ (interchanger M (d.coev ⊗ₘ 𝟙 d.dual)).inv _ _
  exact w'.cancel₂₃_inv_hom (whiskerLeftIso _ (whiskerRightIso (whiskerRightIso (interchanger M (d.coev ⊗ₘ 𝟙 d.dual)) _) _))

end ResidueA

section ResidueB

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The cup of `T'` pulled before the braid (QS.2). -/
theorem frameB1 :
    braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual) ≫ (𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual) =
      ((lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 A) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A := by
  rw [← id_tensorHom_comp, ← id_tensorHom_comp, braid_natural_id_snd]

/-- The braid at `a ⊗ I` is the braid at `a` up to the unit casts (QS.2 at `r_a`). -/
theorem frameB2 :
    braid (d.dual ⊗ unitObj B) A ≫ (𝟙 A ⊗ₘ runit d.dual) ≫ d.ev = (runit d.dual ⊗ₘ 𝟙 A) ≫ (braid d.dual A ≫ d.ev) := by
  rw [reassoc_of% braid_natural_id_snd (runit d.dual)]

/-- The prefix `C' ⊙ ((L•_a ⊙ (C' ⊗ U_a) ⊙ a) ⊗ U_A)` is the two cups in the `T'` order, reassociated: `R•_I ⊙ (U_I ⊗ C') ⊙ (C' ⊗ U) ⊙ e₄`. -/
theorem frameB3 :
    d.coev ≫ ((lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual) ⊗ₘ 𝟙 A) =
      runitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
          eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm)) := by
  rw [comp_tensorHom_id, comp_tensorHom_id, tensorHom_id_id_assoc, id_tensorHom d.coev]
  simp only [lunitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom, runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The tail of `t6°` with the box: the cap of `T` and the box `U_a ⊗ M`, reassociated to the `T'` form `((U_a ⊗ E') ⊗ U_A) ⊙ (U ⊗ M) ⊙ (r_a ⊗ U_A)`. -/
theorem frameB4 :
    (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ (𝟙 d.dual ⊗ₘ (d.ev ⊗ₘ 𝟙 A)) ≫ (𝟙 d.dual ⊗ₘ lunit A)) ≫
        ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev) =
      ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
        ((((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A) ≫ (𝟙 (d.dual ⊗ unitObj B) ⊗ₘ M)) ≫ (runit d.dual ⊗ₘ 𝟙 A))) ≫ (braid d.dual A ≫ d.ev) := by
  rw [tensorHom_assoc (𝟙 d.dual) d.ev (𝟙 A), ← id_tensorHom_id d.dual (unitObj B), tensorHom_assoc (𝟙 d.dual) (𝟙 (unitObj B)) M,
    id_tensorHom M, id_tensorHom_comp, id_tensorHom_comp]
  simp only [assoc_eqToHom, assocInv_eqToHom, lunit_eqToHom, runit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The prefix of `k10°`: the two cups in the `T` order, reassociated: `(C' ⊗ C') ⊙ U ⊙ a ⊙ (U ⊗ a•) ⊙ cast = (C' ⊗ U) ⊙ (U ⊗ C') ⊙ e₄`. -/
theorem frameB5 :
    (d.coev ⊗ₘ d.coev) ≫ ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ assoc d.dual A (d.dual ⊗ A) ≫
        ((𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) =
      ((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev)) ≫
        (assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫
          eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) := by
  rw [tensorHom_eq_comp d.coev d.coev, id_tensorHom_id, id_tensorHom_id, Category.id_comp]

/-- The tail of `k10°`: `cast ⊙ (U_a ⊗ L_A) = r_a ⊗ U_A`. -/
theorem frameB6 :
    eqToHom (tensorObj_assoc d.dual (unitObj B) A) ≫ (𝟙 d.dual ⊗ₘ lunit A) ≫ braid d.dual A ≫ d.ev =
      (runit d.dual ⊗ₘ 𝟙 A) ≫ (braid d.dual A ≫ d.ev) := by
  simp only [lunit_eqToHom, runit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id, eqToHom_trans_assoc]

/-- **The letter `t5°b` before the braid**: `Σ_{M,U_a⊗E'}` slid back through `b` (SP 2.29) is `Σ_{U_a⊗E',M}⁻¹` in the frame of the two cups
in the `T'` order, on the segment `(U ⊗ M) ⊙ ((U_a ⊗ E') ⊗ U_A)` (the box passes the cap of `T'`), whiskered by `r_a ⊗ U_A` and `b ⊙ E'`. -/
theorem t5bMirror_castWord₁ :
    CastWord₁ (d.coev ◁ (braid d.dual A ◁ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁
        ((interchanger M (𝟙 d.dual ⊗ₘ d.ev)).hom ▷ (𝟙 A ⊗ₘ runit d.dual))))) ▷ d.ev)))
      (runitInv (unitObj B) ◁
        ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁
          ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ◁
            ((interchanger (𝟙 d.dual ⊗ₘ d.ev) M).inv ▷ (runit d.dual ⊗ₘ 𝟙 A)))) ▷ (braid d.dual A ≫ d.ev))) := by
  have s1 := ((CastWord₁.whiskerLeft_whiskerRight (𝟙 A ⊗ₘ lunitInv d.dual) ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁
      ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁ ((interchanger M (𝟙 d.dual ⊗ₘ d.ev)).hom ▷ (𝟙 A ⊗ₘ runit d.dual)))) d.ev).trans
    (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans
      ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _)).whiskerLeft _)).whiskerLeft _)).whiskerLeft (braid d.dual A) |>.whiskerLeft d.coev
  have s2 := s1.trans (((((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).whiskerLeft _).trans
    ((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _)).trans (CastWord₁.comp_whiskerLeft' _ _ _) |>.whiskerLeft d.coev)
  have s3 := s2.trans ((CastWord₁.whiskerLeft_congr (frameB1 d) _).whiskerLeft d.coev)
  have s4 := s3.trans (((CastWord₁.comp_whiskerLeft _ _ _).trans ((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _)).whiskerLeft d.coev)
  have s5 := s4.trans ((((CastWord₁.of_eq (braid_whiskerLeft_interchanger (𝟙 d.dual ⊗ₘ d.ev) M)).whiskerRight _).trans
    ((CastWord₁.whiskerRight_comp' _ _ _).trans ((CastWord₁.whiskerRight_congr _ (frameB2 d)).trans
      (CastWord₁.whiskerRight_comp _ _ _)))).whiskerLeft _ |>.whiskerLeft d.coev)
  have s6 := s5.trans ((CastWord₁.comp_whiskerLeft' _ _ _).trans (CastWord₁.whiskerLeft_congr (frameB3 d) _))
  have s7 := s6.trans ((CastWord₁.comp_whiskerLeft _ _ _).trans ((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _))
  exact s7.trans ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _)).whiskerLeft _)

/-- **The letter `t6°` with the box**: the zigzag exchange at `C'` is `Σ_{C',C'}⁻¹` on the two cups, whiskered by the reassociated tail
`e₄ ⊙ ((U_a ⊗ E') ⊗ U_A) ⊙ (U ⊗ M) ⊙ (r_a ⊗ U_A)` (the cap of `T` then the box) and `b ⊙ E'`. -/
theorem t6Mirror_castWord₁ :
    CastWord₁ ((zigzagExchangeCoevMirror d).hom ▷ ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev))
      (runitInv (unitObj B) ◁ (((interchanger d.coev d.coev).inv ▷
        ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          ((((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A) ≫ (𝟙 (d.dual ⊗ unitObj B) ⊗ₘ M)) ≫ (runit d.dual ⊗ₘ 𝟙 A)))) ▷ (braid d.dual A ≫ d.ev))) := by
  have s1 := (zigzagExchangeCoevMirror_castWord₁ d).whiskerRight ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev)
  have s2 := s1.trans ((CastWord₁.whiskerLeft_whiskerRight _ _ _).trans ((CastWord₁.whiskerRight_comp' _ _ _).whiskerLeft _))
  exact s2.trans (((CastWord₁.whiskerRight_congr _ (frameB4 d M)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _)

/-- **The letter `k10°` reassociated**: `κ°°(U,M)` is, up to casts, `Σ_{U_a⊗E',M}` (by (D-ii)) in the frame of the two cups in the `T` order, on the
segment `((U_a ⊗ E') ⊗ U_A) ⊙ (U ⊗ M)` (the box passes the cap of `T` backwards), whiskered by `r_a ⊗ U_A` and `b ⊙ E'`. -/
theorem kappaMirror_hom_slid_castWord₁ :
    CastWord₁ (kappaCoreMirror d d (𝟙 A) M).hom
      (runitInv (unitObj B) ◁
        ((((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev)) ◁
          ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ◁
            ((interchanger (𝟙 d.dual ⊗ₘ d.ev) M).hom ▷ (runit d.dual ⊗ₘ 𝟙 A)))) ▷ (braid d.dual A ≫ d.ev))) := by
  have s0 := kappaCoreMirror_hom_castWord₁ d M
  have s1 := s0.trans (((((CastWord₁.insert_casts (tensorObj_assoc d.dual (A ⊗ d.dual) A) (tensorObj_assoc d.dual (unitObj B) A).symm
    _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _)
  have s2 := s1.trans ((((((CastWord₁.of_eq (id_tensorHom_interchanger_eqToHom_conj d.dual d.ev M)).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _ |>.whiskerLeft _)
  have s3 := s2.trans (((((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).whiskerLeft _).trans
    (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))).whiskerLeft _)
  have s4 := s3.trans ((CastWord₁.whiskerLeft_congr (frameB5 d) _).whiskerLeft _)
  have s5 := s4.trans ((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _)
  have s6 := s5.trans (((((CastWord₁.whiskerRight_congr _ (frameB6 d)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _).whiskerLeft _).whiskerLeft _)
  exact s6.trans ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _)).whiskerLeft _)

/-- **Group B: the second cancellation.** `t5°b ; t6° ; κ°°(U,M)` is, up to casts, the single letter `Σ_{C',C'}⁻¹` on the two cups, in the frame
with the box before the cap of `T`: the slid `t5°b` (`Σ_{U_a⊗E',M}⁻¹` on the cap segment) passes `t6°` (on the cups) by `whisker_exchange` and
cancels `k10°`. -/
theorem groupB_castWord₁ (q₄ : _ = _) (q₅ : _ = _) :
    CastWord₁ ((d.coev ◁ (braid d.dual A ◁ (((𝟙 A ⊗ₘ lunitInv d.dual) ◁ ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ◁ ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ◁
          ((interchanger M (𝟙 d.dual ⊗ₘ d.ev)).hom ▷ (𝟙 A ⊗ₘ runit d.dual))))) ▷ d.ev))) ≫ eqToHom q₄ ≫
        ((zigzagExchangeCoevMirror d).hom ▷ ((𝟙 d.dual ⊗ₘ M) ≫ braid d.dual A ≫ d.ev)) ≫ eqToHom q₅ ≫
        (kappaCoreMirror d d (𝟙 A) M).hom)
      (runitInv (unitObj B) ◁ (((interchanger d.coev d.coev).inv ▷
        ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A)) ≫ (runit d.dual ⊗ₘ 𝟙 A)))) ▷ (braid d.dual A ≫ d.ev))) := by
  have w := (((CastWord₃.of_letters _ _ _ q₄ q₅).congr₁ (t5bMirror_castWord₁ d M)).congr₂ (t6Mirror_castWord₁ d M)).congr₃
    (kappaMirror_hom_slid_castWord₁ d M)
  have w' := w.exchange₁₂' _ (interchanger d.coev d.coev).inv _ _
  exact w'.cancel₂₃_inv_hom (whiskerLeftIso _ (whiskerRightIso (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerRightIso (interchanger (𝟙 d.dual ⊗ₘ d.ev) M) _))) _))

end ResidueB

section ResidueC

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B} (d : ShadowDatum .upper A) (M : A ⟶ A)

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The frame of the surviving `Σ_{E',E'}` letter (box after the cup, after the braid) rewritten with the two cups in the `T'` order and
the big braid `b_{a⊗(A⊗a),A}` (the box before the braid). -/
theorem frameC2 :
    (d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ≫
        (((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 ((d.dual ⊗ A) ⊗ d.dual))) ≫
          ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual))) =
      runitInv (unitObj B) ≫ (((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫
        (((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual))) := by
  have h3 := frameB3 d
  simp only [Category.assoc] at h3 ⊢
  rw [← reassoc_of% h3, reassoc_of% braid_natural_id_fst (X := d.dual ⊗ (A ⊗ d.dual)) M,
    reassoc_of% braid_natural_id_snd (lunitInv d.dual ≫ (d.coev ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual), id_tensorHom_comp,
    id_tensorHom_comp]
  simp only [Category.assoc, assoc_eqToHom, id_tensorHom_eqToHom]
  rw [reassoc_of% tensorHom_id_comp_eqToHom M (tensorObj_assoc d.dual A d.dual)]

/-- The tail of the surviving `Σ_{C',C'}⁻¹` letter (box before the cap of `T`, then `b ⊙ E'`) rewritten with the big braid and the two caps
`(E' ⊗ U) ⊙ (U ⊗ E')` after `a•`. -/
theorem frameC4 :
    ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
        (((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A)) ≫ (runit d.dual ⊗ₘ 𝟙 A))) ≫ (braid d.dual A ≫ d.ev) =
      ((((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫
        ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B)))) ≫ lunit (unitObj B) := by
  simp only [Category.assoc]
  rw [← reassoc_of% comp_tensorHom_id (𝟙 d.dual ⊗ₘ d.ev) (runit d.dual) A,
    reassoc_of% braid_natural_id_snd ((𝟙 d.dual ⊗ₘ d.ev) ≫ runit d.dual), id_tensorHom_comp,
    tensorHom_assoc_rev (𝟙 A) (𝟙 d.dual) d.ev, id_tensorHom_id, tensorHom_id d.ev]
  simp only [assocInv_eqToHom, runit_eqToHom, lunit_eqToHom, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- **The frame of `L_C`**: the LHS tail after `b_{I,I}` is slid, `b_{aA,aA} ⊙ boxes_M ⊙ P^{mir} ⊙ (E' ⊗ E') ⊙ R_I`, equals the tail of the
surviving `Σ_{C',C'}⁻¹` letter (`s2°`, `Θ^m_L`, the braid at the reassociated object, `E' ⊗ E' = (E' ⊗ U) ⊙ (U ⊗ E')`). -/
theorem frameLC :
    braid (d.dual ⊗ A) (d.dual ⊗ A) ≫ ((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
        (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B) =
      ((((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫
        ((d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev))) ≫ lunit (unitObj B) := by
  have s2eq := (isCast_s2Mirror_snd_id d d M).choose
  have thL := (isCast_cyclicShiftMirrorBraidL A d.dual A d.dual).choose
  set P := cyclicShiftMirror A d.dual A d.dual with hP
  rw [reassoc_of% s2eq, reassoc_of% thL, tensorHom_eq_comp d.ev d.ev]
  simp only [Category.assoc]
  rw [id_tensorHom_id, tensorHom_assoc_rev (𝟙 (d.dual ⊗ A)) (𝟙 d.dual) M, id_tensorHom_id,
    ← reassoc_of% braid_natural_id_snd (assoc d.dual A d.dual)]
  simp only [Category.assoc, assoc_eqToHom, assocInv_eqToHom, runit_eqToHom, lunit_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    eqToHom_trans_assoc]
  rw [reassoc_of% id_tensorHom_comp_eqToHom (tensorObj_assoc d.dual A d.dual) M]
  simp only [eqToHom_trans_assoc]

/-- **The frame of `L_E`**: `(C' ⊗ C') ⊙ boxes'_M ⊙ P^{mir} ⊙ b_{Aa,Aa}` equals the prefix of the surviving `Σ_{E',E'}` letter in the `T` order of
the cups (`Θ^m_R`, the braid at the reassociated object). -/
theorem frameLE :
    (d.coev ⊗ₘ d.coev) ≫ ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ≫ cyclicShiftMirror A d.dual A d.dual ≫
        braid (A ⊗ d.dual) (A ⊗ d.dual) =
      ((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev)) ≫
        (((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) := by
  have thR := (isCast_cyclicShiftMirrorBraidR A d.dual A d.dual).choose
  set P := cyclicShiftMirror A d.dual A d.dual with hP
  rw [thR, tensorHom_eq_comp d.coev d.coev]
  simp only [cyclicShiftMirrorMid, Category.assoc]
  rw [id_tensorHom_id, tensorHom_assoc_rev (𝟙 (d.dual ⊗ A)) (𝟙 d.dual) M, id_tensorHom_id,
    ← reassoc_of% braid_natural_id_snd (assoc d.dual A d.dual)]
  simp only [Category.assoc, assoc_eqToHom, assocInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, 
    eqToHom_trans_assoc]
  rw [reassoc_of% id_tensorHom_comp_eqToHom (tensorObj_assoc d.dual A d.dual) M]
  simp only [eqToHom_trans_assoc]

/-- The surviving `Σ_{E',E'}` letter (group A) in the frame of the two cups in the `T'` order and the big braid. -/
theorem r2'_castWord₁ :
    CastWord₁ ((d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ◁
        ((((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 ((d.dual ⊗ A) ⊗ d.dual))) ◁
          (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ (interchanger d.ev d.ev).hom)) ▷
          lunit (unitObj B)))
      (runitInv (unitObj B) ◁ ((((𝟙 (unitObj B) ⊗ₘ d.coev) ≫ (d.coev ⊗ₘ 𝟙 (d.dual ⊗ A))) ◁
        ((((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁
            (interchanger d.ev d.ev).hom)) ▷ lunit (unitObj B))) := by
  have s1 := ((CastWord₁.comp_whiskerLeft' ((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 ((d.dual ⊗ A) ⊗ d.dual)))
    ((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) (interchanger d.ev d.ev).hom).whiskerRight
    (lunit (unitObj B))).whiskerLeft (d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual))
  have s2 := s1.trans (((CastWord₁.whiskerLeft_whiskerRight _ _ _).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))
  have s3 := s2.trans ((CastWord₁.whiskerLeft_congr (frameC2 d M) _).trans
    ((CastWord₁.comp_whiskerLeft _ _ _).trans ((CastWord₁.comp_whiskerLeft _ _ _).whiskerLeft _)))
  exact s3.trans ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _)).whiskerLeft _)

/-- The surviving `Σ_{C',C'}⁻¹` letter (group B) with its tail rewritten through the big braid and the caps `(U ⊗ E') ⊙ (E' ⊗ U)`. -/
theorem r4'_castWord₁ :
    CastWord₁ (runitInv (unitObj B) ◁ (((interchanger d.coev d.coev).inv ▷
        ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A)) ≫ (runit d.dual ⊗ₘ 𝟙 A)))) ▷ (braid d.dual A ≫ d.ev)))
      (runitInv (unitObj B) ◁ (((interchanger d.coev d.coev).inv ▷
        ((((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫
          ((𝟙 (A ⊗ d.dual) ⊗ₘ d.ev) ≫ (d.ev ⊗ₘ 𝟙 (unitObj B))))) ▷ lunit (unitObj B))) := by
  have s1 := (CastWord₁.whiskerRight_comp' (interchanger d.coev d.coev).inv
    ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
      (((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A)) ≫ (runit d.dual ⊗ₘ 𝟙 A))) (braid d.dual A ≫ d.ev)).whiskerLeft
    (runitInv (unitObj B))
  exact s1.trans (((CastWord₁.whiskerRight_congr _ (frameC4 d M)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _)

/-- **The LHS letter `L_C`** slid through `b_{I,I}` (SP 2.29) is the surviving `Σ_{C',C'}⁻¹` letter of the RHS, with the caps in the order before
`Σ_{E',E'}` (`frameLC`). -/
theorem lhsC_castWord₁ :
    CastWord₁ ((runitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ (((interchanger d.coev d.coev).inv ▷
        ((((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) ≫
          ((d.ev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (unitObj B) ⊗ₘ d.ev)))) ▷ lunit (unitObj B))) := by
  have s1 := CastWord₁.whiskerLeft_whiskerRight (runitInv (unitObj B)) (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)
    (((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B))
  have s2 := s1.trans ((((CastWord₁.of_eq (braid_whiskerLeft_interchanger d.coev d.coev)).whiskerRight _).trans
    (CastWord₁.whiskerRight_comp' _ _ _)).whiskerLeft _)
  exact s2.trans (((CastWord₁.whiskerRight_congr _ (frameLC d M)).trans (CastWord₁.whiskerRight_comp _ _ _)).whiskerLeft _)

/-- **The LHS letter `L_E`** is the surviving `Σ_{E',E'}` letter of the RHS, in the frame of the two cups in the `T` order (`frameLE`). -/
theorem lhsE_castWord₁ :
    CastWord₁ (runitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ◁ (cyclicShiftMirror A d.dual A d.dual ◁
        ((braid (A ⊗ d.dual) (A ⊗ d.dual) ◁ (interchanger d.ev d.ev).hom) ▷ runit (unitObj B))))))
      (runitInv (unitObj B) ◁ ((((d.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (d.dual ⊗ A) ⊗ₘ d.coev)) ◁
        ((((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
          (𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ braid (d.dual ⊗ (A ⊗ d.dual)) A) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁
            (interchanger d.ev d.ev).hom)) ▷ lunit (unitObj B))) := by
  have hu : runit (unitObj B) = lunit (unitObj B) := by rw [runit_eqToHom, lunit_eqToHom]
  have s1 := ((((CastWord₁.whiskerLeft_whiskerRight (braid (A ⊗ d.dual) (A ⊗ d.dual)) (interchanger d.ev d.ev).hom
    (runit (unitObj B))).whiskerLeft (cyclicShiftMirror A d.dual A d.dual)).whiskerLeft ((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M))).whiskerLeft
    (d.coev ⊗ₘ d.coev)).whiskerLeft (runitInv (unitObj B))
  have s2 := s1.trans (((((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).whiskerLeft _).trans
    (((CastWord₁.comp_whiskerLeft' _ _ _).whiskerLeft _).trans (CastWord₁.comp_whiskerLeft' _ _ _))).whiskerLeft _)
  have s3 := s2.trans (((CastWord₁.whiskerLeft_congr (frameLE d M) _).trans (CastWord₁.comp_whiskerLeft _ _ _)).whiskerLeft _)
  have s4 := s3.trans ((((CastWord₁.whiskerRight_congr _ hu).whiskerLeft _).whiskerLeft _).whiskerLeft _)
  exact s4.trans ((((CastWord₁.whiskerLeft_whiskerRight' _ _ _).whiskerLeft _).trans (CastWord₁.whiskerLeft_whiskerRight' _ _ _)).whiskerLeft _)

/-- **Group C: the two surviving letters exchanged and matched with the LHS.** `Σ_{E',E'} ; Σ_{C',C'}⁻¹` (the residue of the RHS after the two
cancellations) is, up to casts, `L_C ; L_E`: the two letters act on the caps and on the cups, pass each other by `whisker_exchange`, and are the
LHS letters in the LHS frames (`lhsC_castWord₁`, `lhsE_castWord₁`). -/
theorem groupC_castWord₂ (q : _ = _) :
    CastWord₂ (((d.coev ≫ braid d.dual A ≫ (𝟙 A ⊗ₘ lunitInv d.dual)) ◁
        ((((𝟙 A ⊗ₘ (d.coev ⊗ₘ 𝟙 d.dual)) ≫ (M ⊗ₘ 𝟙 ((d.dual ⊗ A) ⊗ d.dual))) ◁
          (((𝟙 A ⊗ₘ assoc d.dual A d.dual) ≫ assocInv A d.dual (A ⊗ d.dual)) ◁ (interchanger d.ev d.ev).hom)) ▷
          lunit (unitObj B))) ≫ eqToHom q ≫
        (runitInv (unitObj B) ◁ (((interchanger d.coev d.coev).inv ▷
          ((assoc d.dual A (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assocInv A d.dual A) ≫ eqToHom (tensorObj_assoc d.dual (A ⊗ d.dual) A).symm) ≫
            (((𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⊗ₘ M) ≫ ((𝟙 d.dual ⊗ₘ d.ev) ⊗ₘ 𝟙 A)) ≫ (runit d.dual ⊗ₘ 𝟙 A)))) ▷ (braid d.dual A ≫ d.ev))))
      ((runitInv (unitObj B) ◁ (braid (unitObj B) (unitObj B) ◁ (interchanger d.coev d.coev).hom)) ▷
        (((𝟙 d.dual ⊗ₘ M) ⊗ₘ (𝟙 d.dual ⊗ₘ 𝟙 A)) ≫ cyclicShiftMirror A d.dual A d.dual ≫ (d.ev ⊗ₘ d.ev) ≫ runit (unitObj B)))
      (runitInv (unitObj B) ◁ ((d.coev ⊗ₘ d.coev) ◁ (((𝟙 d.dual ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 d.dual ⊗ₘ M)) ◁ (cyclicShiftMirror A d.dual A d.dual ◁
        ((braid (A ⊗ d.dual) (A ⊗ d.dual) ◁ (interchanger d.ev d.ev).hom) ▷ runit (unitObj B)))))) := by
  have w := CastWord₂.of_comp (r2'_castWord₁ d M) (CastWord₁.eqToHom_comp q (r4'_castWord₁ d M))
  have w' := w.exchange' _ (interchanger d.coev d.coev).inv _ _
  exact (w'.congr_left (lhsC_castWord₁ d M).symm).congr_right (lhsE_castWord₁ d M).symm

end ResidueC

end ShadowDatum

end Cattrace
