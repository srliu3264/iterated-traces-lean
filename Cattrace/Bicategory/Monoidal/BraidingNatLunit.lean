import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangementUpper
import Cattrace.Bicategory.Monoidal.BraidingNatLunitInv
import Cattrace.Bicategory.Monoidal.BraidNatMate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitLoop

/-!
# The pseudonaturality of the braiding at the left unitor: `b_{(U_Z, L_T)}` through `ζ_Z`

DAG node `lem_braiding_naturality_lunit`, the left-unitor sibling of `lem_braiding_naturality_runit` and the hom form of
`lem_braiding_naturality_lunit_inv`. Let `B` be a braided monoidal bicategory (`BraidedMonoidalBicategoryHexStruct`; no
axiom is used). The pseudonaturality 2-cell of the braiding `b_{Z,−}` at the left unitor `L_T : I ⊗ T → T`,
`braidNat (𝟙 Z) (lunit T) : (U_Z ⊗ L_T) ⊙ b_{Z,T} ≅ b_{Z,I⊗T} ⊙ (L_T ⊗ U_Z)`, equals `braidNatLunitSplit Z T`: the counit of
`a_{Z,I,T}` inserted before `U_Z ⊗ L_T`, Stay's `μ_{Z,T}⁻¹` (`middleTwoUnitor Z T : R_Z ⊗ U_T ≅ a_{Z,I,T} ⊙ (U_Z ⊗ L_T)`)
turning `a ⊙ (U_Z ⊗ L_T)` into `R_Z ⊗ U_T`, `ζ_Z⁻¹ ⊗ U_T` (`trComp₁₂ (braidUnitZetaIso Z).symm T`, splitting `R_Z` into
`b_{Z,I} ⊙ L_Z`), `λ_{Z,T}` (`leftTwoUnitor Z T : L_Z ⊗ U_T ≅ a_{I,Z,T} ⊙ L_{Z⊗T}`), the pseudonaturality of `L` at `b_{Z,T}`
(`(lunitNat (braid Z T)).symm`), `λ'_{T,Z}⁻¹` (`(leftTwoUnitorAssocInv T Z).symm : L_{T⊗Z} ≅ a•_{I,T,Z} ⊙ (L_T ⊗ U_Z)`)
and the hexagon `R̂(Z,I,T)⁻¹` (`(hexRVar₁ Z (unitObj B) T).symm`), merging
`a•_{Z,I,T} ⊙ (b_{Z,I} ⊗ U_T) ⊙ a_{I,Z,T} ⊙ (U_I ⊗ b_{Z,T}) ⊙ a•_{I,T,Z}` into `b_{Z,I⊗T}`. Consumer: G4's hand-stage lemma
`hsRAfGen_sinkBackCross` (row k14⁻¹, rung `hsR_Ck14` of `lem_right_composite_closed_core`, node
`lem_right_hand_sink_back_cross`): the hand's `braidNat (𝟙 Z) (a• ≫ (F ⊗ U_T) ≫ L_T)` splits (`braidNat_two_events'`) into
the letters `a•` (bookkeeping), `F ⊗ U_T` (`braidNat_tensor_snd_right`) and `L_T`, and only this statement relates the
`L_T`-letter to the engine's `ζ_Z`, `μ_{Z,T}`, `λ_{Z,T}`, `lunitNat (braid Z T)`, `λ'_{T,Z}` and `R̂(Z,I,T)`.

**Proof (from `lem_braiding_naturality_lunit_inv` by mates).** By `braidNat_lunitInv_eq_vmate` (`BraidNatMate`),
`b_{(U_Z, L•_T)}` is the vertical mate of `b_{(U_Z, L_T)}` along `U_Z ⊗ L_T ⊣ U_Z ⊗ L•_T` and `L_T ⊗ U_Z ⊣ L•_T ⊗ U_Z`, and the
vertical mate is injective (`vmate_injective`); so it suffices that `braidNatLunitInvSplit Z T` is the vertical mate of
`braidNatLunitSplit Z T` (`braidNatLunitInvSplit_eq_vmate`), i.e. (`eq_vmate_of_whiskerRight`) the pasting identity
`braidNatLunitSplit_paste`: `braidNatLunitInvSplit` pasted on `braidNatLunitSplit` and closed by the whiskered counit of
`L_T ⊗ U_Z` is the whiskered counit of `U_Z ⊗ L_T`. The hexagon `R̂(Z,I,T)` cancels against its inverse, and the five
remaining letter pairs are de-mated from the inside out (`paste_reduce_letter`, `paste_reduce_square`), each pair in counit
form: `λ'_{T,Z}` against `λ•_{T,Z}` (`braidNatLunit_demate_lambda'`, from `lunitInvTensor_demate'`), `L_{b_{Z,T}}` against
`L•_{b_{Z,T}}` (`braidNatLunit_demate_lunitNat`, from `lunitInvNaturality_symm_eq_vmate`), `λ_{Z,T}` against `λ•'_{Z,T}`
(`braidNatLunit_demate_lambda`, from `lunitInvTensor'_demate`), `ζ_Z ⊗ U_T` against `ζ•_Z ⊗ U_T`
(`braidNatLunit_demate_zeta`, from the Φ-shape `braidUnitInvZeta_demate` of `ζ•` carried by `− ⊗ T`), and `μ_{Z,T}` with the
counit of `a` against `μ•'_{Z,T}` with the unit of `a` (`braidNatLunit_demate_mu`, from `middleTwoUnitorRev'_demate`). No
axiom of Stay's definition is used beyond the hexagon structure; the only `sorry` reached is that of `braidNat_lunitInv`
(`lem_braiding_naturality_lunit_inv`, whose node records the coherence reduction to Gurski's Corollary 26).

Stated by G2 (text protocol for G4's `hsRAfGen_sinkBackCross`) as the runit twin, taking over G4 worker af6f's draft of
2026-10-26 (SINKBACK_HANDOVER.md, landset_rc2, md5 d1149929293595b5fe8d7d9bba6b7944) unchanged in statement and definition;
proved by G2 on 2026-10-26 from `braidNat_lunitInv` by the mates above (proof-only re-landing: the statement, the definition
`braidNatLunitSplit` and the module's public names are unchanged).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

noncomputable section

/-- `b_{(U_Z, L_T)}` written through the unit: the counit of `a_{Z,I,T}` inserted; `μ_{Z,T}⁻¹` turns `a ⊙ (U_Z ⊗ L_T)` into
`R_Z ⊗ U_T`; `ζ_Z⁻¹ ⊗ U_T` splits `R_Z` into `b_{Z,I} ⊙ L_Z`; `λ_{Z,T}` turns `L_Z ⊗ U_T` into `a ⊙ L_{Z⊗T}`; `L_{b_{Z,T}}⁻¹`
moves `L` past the crossing; `λ'_{T,Z}⁻¹` splits `L_{T⊗Z}` into `a• ⊙ (L_T ⊗ U_Z)`; `R̂(Z,I,T)⁻¹` merges the five letters
into `b_{Z,I⊗T}`. Bookkeeping only. -/
def braidNatLunitSplit (Z T : B) :
    (𝟙 Z ⊗ₘ lunit T) ≫ braid Z T ≅ braid Z (unitObj B ⊗ T) ≫ (lunit T ⊗ₘ 𝟙 Z) :=
  whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (assocCounit Z (unitObj B) T).symm (𝟙 Z ⊗ₘ lunit T) ≪≫ α_ _ _ _)
      (braid Z T) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T) (whiskerRightIso (middleTwoUnitor Z T).symm (braid Z T)) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T)
      (whiskerRightIso (trComp₁₂ (braidUnitZetaIso Z).symm T) (braid Z T)) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T))
      (whiskerRightIso (leftTwoUnitor Z T) (braid Z T)) ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T)
      (lunitNat (braid Z T)).symm ≪⊗≫
    whiskerLeftIso (assocInv Z (unitObj B) T ≫ (braid Z (unitObj B) ⊗ₘ 𝟙 T) ≫ assoc (unitObj B) Z T ≫
        (𝟙 (unitObj B) ⊗ₘ braid Z T))
      (leftTwoUnitorAssocInv T Z).symm ≪⊗≫
    whiskerRightIso (hexRVar₁ Z (unitObj B) T).symm (lunit T ⊗ₘ 𝟙 Z)

/-- **`ζ•_Z` de-mated (Φ shape).** `ζ•_Z : R•_Z ⊙ b_{Z,I} ⟶ L•_Z` whiskered by `L_Z`, closed by the counit of `L_Z`, conjugated by
`R_Z` with its unit, is `ζ_Z : b_{Z,I} ⊙ L_Z ⟶ R_Z` (the definition of `ζ•` through `varTgtFirst`/`varSrcLast`, the left
triangles of `R_Z` and `L_Z`, one interchange). -/
theorem braidUnitInvZeta_demate (Z : B) :
    (λ_ (braid Z (unitObj B) ≫ lunit Z)).inv ≫ (runitUnit Z).hom ▷ (braid Z (unitObj B) ≫ lunit Z) ≫
        (α_ (runit Z) (runitInv Z) (braid Z (unitObj B) ≫ lunit Z)).hom ≫
        runit Z ◁ ((α_ (runitInv Z) (braid Z (unitObj B)) (lunit Z)).inv ≫ (braidUnitInvZeta Z).hom ▷ lunit Z ≫
          (lunitCounit Z).hom) ≫ (ρ_ (runit Z)).hom =
      (braidUnitZetaIso Z).hom := by
  have triL := lunit_left_triangle Z
  have triR := runit_left_triangle Z
  have hζ : (braidUnitInvZeta Z).hom =
      runitInv Z ◁ ((ρ_ (braid Z (unitObj B))).inv ≫ braid Z (unitObj B) ◁ (lunitUnit Z).hom ≫
          (α_ (braid Z (unitObj B)) (lunit Z) (lunitInv Z)).inv ≫ (braidUnitZetaIso Z).hom ▷ lunitInv Z) ≫
        (α_ (runitInv Z) (runit Z) (lunitInv Z)).inv ≫ (runitCounit Z).hom ▷ lunitInv Z ≫ (λ_ (lunitInv Z)).hom := rfl
  rw [hζ]
  calc _ = 𝟙 _ ⊗≫ ((runitUnit Z).hom ▷ (braid Z (unitObj B) ≫ lunit Z) ≫
            (runit Z ≫ runitInv Z) ◁ (((ρ_ (braid Z (unitObj B))).inv ≫ braid Z (unitObj B) ◁ (lunitUnit Z).hom ⊗≫
              (braidUnitZetaIso Z).hom ▷ lunitInv Z) ▷ lunit Z)) ⊗≫
          runit Z ◁ ((runitCounit Z).hom ▷ (lunitInv Z ≫ lunit Z)) ⊗≫ runit Z ◁ (lunitCounit Z).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (((ρ_ (braid Z (unitObj B))).inv ≫ braid Z (unitObj B) ◁ (lunitUnit Z).hom ⊗≫
              (braidUnitZetaIso Z).hom ▷ lunitInv Z) ▷ lunit Z) ≫
            (runitUnit Z).hom ▷ ((runit Z ≫ lunitInv Z) ≫ lunit Z)) ⊗≫
          runit Z ◁ ((runitCounit Z).hom ▷ (lunitInv Z ≫ lunit Z)) ⊗≫ runit Z ◁ (lunitCounit Z).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (braid Z (unitObj B) ◁ (lunitUnit Z).hom) ▷ lunit Z ⊗≫
          ((braidUnitZetaIso Z).hom ▷ (lunitInv Z ≫ lunit Z) ⊗≫
            ((runitUnit Z).hom ▷ runit Z ≫ (α_ _ _ _).hom ≫ runit Z ◁ (runitCounit Z).hom) ▷ (lunitInv Z ≫ lunit Z)) ⊗≫
          runit Z ◁ (lunitCounit Z).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (braid Z (unitObj B) ◁ (lunitUnit Z).hom) ▷ lunit Z ⊗≫
          ((braidUnitZetaIso Z).hom ▷ (lunitInv Z ≫ lunit Z) ≫ runit Z ◁ (lunitCounit Z).hom) ⊗≫ 𝟙 _ := by
        rw [triR]; bicategory
    _ = 𝟙 _ ⊗≫ (braid Z (unitObj B) ◁ (lunitUnit Z).hom) ▷ lunit Z ⊗≫
          ((braid Z (unitObj B) ≫ lunit Z) ◁ (lunitCounit Z).hom ≫ (braidUnitZetaIso Z).hom ▷ 𝟙 Z) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ braid Z (unitObj B) ◁ ((lunitUnit Z).hom ▷ lunit Z ≫ (α_ _ _ _).hom ≫ lunit Z ◁ (lunitCounit Z).hom) ⊗≫
          (braidUnitZetaIso Z).hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [triL]; bicategory

section Letters

variable (Z T : B)

set_option hygiene false in
local notation "I" => (unitObj B)
set_option hygiene false in
local notation "e" => (𝟙 Z ⊗ₘ lunit T)
set_option hygiene false in
local notation "e'" => (𝟙 Z ⊗ₘ lunitInv T)
set_option hygiene false in
local notation "bb" => (braid Z T)
set_option hygiene false in
local notation "yy" => (lunit T ⊗ₘ 𝟙 Z)
set_option hygiene false in
local notation "yy'" => (lunitInv T ⊗ₘ 𝟙 Z)
set_option hygiene false in
local notation "aZ" => (assoc Z (unitObj B) T)
set_option hygiene false in
local notation "aZi" => (assocInv Z (unitObj B) T)
set_option hygiene false in
local notation "pR" => (runit Z ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "pRi" => (runitInv Z ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "bI" => (braid Z (unitObj B) ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "qZ" => (lunit Z ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "qZi" => (lunitInv Z ⊗ₘ 𝟙 T)
set_option hygiene false in
local notation "aI" => (assoc (unitObj B) Z T)
set_option hygiene false in
local notation "LZT" => (lunit (Z ⊗ T))
set_option hygiene false in
local notation "LZTi" => (lunitInv (Z ⊗ T))
set_option hygiene false in
local notation "Ub" => (𝟙 (unitObj B) ⊗ₘ braid Z T)
set_option hygiene false in
local notation "LTZ" => (lunit (T ⊗ Z))
set_option hygiene false in
local notation "LTZi" => (lunitInv (T ⊗ Z))
set_option hygiene false in
local notation "aTi" => (assocInv (unitObj B) T Z)
set_option hygiene false in
local notation "εL" => (whiskerLeftEquivCounit Z (lunitCounit T))
set_option hygiene false in
local notation "εP" => (whiskerRightEquivCounit (runitCounit Z) T)
set_option hygiene false in
local notation "ηR" => (whiskerRightEquivUnit (runitUnit Z) T)
set_option hygiene false in
local notation "εQ" => (whiskerRightEquivCounit (lunitCounit Z) T)
set_option hygiene false in
local notation "ηQ" => (whiskerRightEquivUnit (lunitUnit Z) T)
set_option hygiene false in
local notation "εy" => (whiskerRightEquivCounit (lunitCounit T) Z)
set_option hygiene false in
local notation "μ" => (middleTwoUnitor Z T)
set_option hygiene false in
local notation "μRev" => (middleTwoUnitorRev' Z T)
set_option hygiene false in
local notation "ζ" => (braidUnitZetaIso Z)
set_option hygiene false in
local notation "ζ•" => (braidUnitInvZeta Z)
set_option hygiene false in
local notation "λZT" => (leftTwoUnitor Z T)
set_option hygiene false in
local notation "λ•'" => (lunitInvTensor' Z T)
set_option hygiene false in
local notation "Lb" => (lunitNat (braid Z T))
set_option hygiene false in
local notation "L•b" => (lunitInvNaturality (braid Z T))
set_option hygiene false in
local notation "λ'TZ" => (leftTwoUnitorAssocInv T Z)
set_option hygiene false in
local notation "λ•TZ" => (lunitInvTensor T Z)

/-- **(μ) de-mated, counit form.** The first two letters of `braidNatLunitSplit` (`(ε^a)⁻¹` inserted, `μ⁻¹`) against the
second and third of `braidNatLunitInvSplit` (`μ•'`, `(η^a)⁻¹`): closed by the counit of `R_Z ⊗ U_T` they are the counit of
`U_Z ⊗ L_T`. -/
theorem braidNatLunit_demate_mu :
    e' ◁ ((λ_ e).inv ≫ (assocCounit Z I T).inv ▷ e ≫ (α_ aZi aZ e).hom ≫ aZi ◁ (μ).inv) ≫ (α_ e' aZi pR).inv ≫
        ((μRev).hom ▷ aZi ≫ (α_ pRi aZ aZi).hom ≫ pRi ◁ (assocUnit Z I T).inv ≫ (ρ_ pRi).hom) ▷ pR ≫ (εP).hom =
      (εL).hom := by
  have triP : pRi ◁ (ηR).hom ≫ (α_ pRi pR pRi).inv ≫ (εP).hom ▷ pRi = (ρ_ pRi).hom ≫ (λ_ pRi).inv :=
    Bicategory.Adjunction.right_triangle_explicit
      (adjOfTriangle (ηR) (εP) (whiskerRightEquiv_left_triangle (runitUnit Z) (runitCounit Z) (runit_left_triangle Z) T))
  have C := demate_counit_form (ηR) (εP) triP (εL) (μRev).inv (μ).inv (middleTwoUnitorRev'_demate Z T)
  have hz := zigzag_inv_of_left_triangle (assocUnit Z I T) (assocCounit Z I T)
    ((assocEquiv B).app (Z, I, T)).adj.left_triangle_explicit
  calc _ = 𝟙 _ ⊗≫ (e' ◁ ((λ_ e).inv ≫ (assocCounit Z I T).inv ▷ e ⊗≫ aZi ◁ (μ).inv) ≫ (μRev).hom ▷ (aZi ≫ pR)) ⊗≫
          pRi ◁ ((assocUnit Z I T).inv ▷ pR) ⊗≫ (εP).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((μRev).hom ▷ e ≫ (pRi ≫ aZ) ◁ ((λ_ e).inv ≫ (assocCounit Z I T).inv ▷ e ⊗≫ aZi ◁ (μ).inv)) ⊗≫
          pRi ◁ ((assocUnit Z I T).inv ▷ pR) ⊗≫ (εP).hom := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (μRev).hom ▷ e ⊗≫
          pRi ◁ (aZ ◁ ((assocCounit Z I T).inv ▷ e) ⊗≫ ((aZ ≫ aZi) ◁ (μ).inv ≫ (assocUnit Z I T).inv ▷ pR)) ⊗≫
          (εP).hom := by
        bicategory
    _ = 𝟙 _ ⊗≫ (μRev).hom ▷ e ⊗≫
          pRi ◁ (aZ ◁ ((assocCounit Z I T).inv ▷ e) ⊗≫ ((assocUnit Z I T).inv ▷ (aZ ≫ e) ≫ 𝟙 _ ◁ (μ).inv)) ⊗≫
          (εP).hom := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (μRev).hom ▷ e ⊗≫
          pRi ◁ ((aZ ◁ (assocCounit Z I T).inv ≫ (α_ aZ aZi aZ).inv ≫ (assocUnit Z I T).inv ▷ aZ) ▷ e) ⊗≫
          (pRi ◁ (μ).inv ≫ (εP).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (μRev).hom ▷ e ⊗≫ pRi ◁ (((ρ_ aZ).hom ≫ (λ_ aZ).inv) ▷ e) ⊗≫
          ((α_ pRi aZ e).inv ≫ (μRev).inv ▷ e ≫ (εL).hom) := by
        rw [hz, C]
    _ = 𝟙 _ ⊗≫ ((μRev).hom ▷ e ≫ (μRev).inv ▷ e) ⊗≫ (εL).hom := by
        bicategory
    _ = _ := by rw [hom_inv_whiskerRight]; bicategory

/-- **(ζ) de-mated, counit form.** `ζ_Z⁻¹ ⊗ U_T` against `ζ•_Z ⊗ U_T`: closed by the counit of `L_Z ⊗ U_T` they are the
counit of `R_Z ⊗ U_T` (`braidUnitInvZeta_demate` carried by `− ⊗ T`, `Pseudofunctor.map₂_demate`). -/
theorem braidNatLunit_demate_zeta :
    pRi ◁ (trComp₁₂ (ζ).symm T).hom ≫ (α_ pRi bI qZ).inv ≫ (trComp₂₁ (ζ•) T).hom ▷ qZ ≫ (εQ).hom = (εP).hom := by
  have Φ := Pseudofunctor.map₂_demate (tensorRight T) (runitUnit Z) (lunitCounit Z) (ζ•).hom (ζ).hom
    (braidUnitInvZeta_demate Z)
  simp only [tensorRight_map, tensorRight_map₂, tensorRight_mapId, tensorRight_mapComp_eq, Iso.symm_hom,
    Iso.symm_inv] at Φ
  have Φ' : (λ_ (bI ≫ qZ)).inv ≫ (ηR).hom ▷ (bI ≫ qZ) ≫ (α_ pR pRi (bI ≫ qZ)).hom ≫
      pR ◁ ((α_ pRi bI qZ).inv ≫ (trComp₂₁ (ζ•) T).hom ▷ qZ ≫ (εQ).hom) ≫ (ρ_ pR).hom = (trComp₂₁ (ζ) T).hom := Φ
  have triP : pRi ◁ (ηR).hom ≫ (α_ pRi pR pRi).inv ≫ (εP).hom ▷ pRi = (ρ_ pRi).hom ≫ (λ_ pRi).inv :=
    Bicategory.Adjunction.right_triangle_explicit
      (adjOfTriangle (ηR) (εP) (whiskerRightEquiv_left_triangle (runitUnit Z) (runitCounit Z) (runit_left_triangle Z) T))
  have C := demate_counit_form (ηR) (εP) triP (εQ) (trComp₂₁ (ζ•) T).hom (trComp₂₁ (ζ) T).hom Φ'
  have hSD : (trComp₁₂ (ζ).symm T).hom ≫ (trComp₂₁ (ζ) T).hom = 𝟙 pR := by
    have hζ : ((ζ).inv ×ₘ 𝟙 (𝟙 T)) ≫ ((ζ).hom ×ₘ 𝟙 (𝟙 T)) = 𝟙 (runit Z ×ₘ 𝟙 T) := Prod.ext (by simp) (by simp)
    simp only [trComp₁₂, trComp₂₁, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Category.assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp, hζ, PrelaxFunctor.map₂_id]
  exact counit_form_inv (εP) (εQ) _ hSD C

/-- **(λ) de-mated, counit form.** `λ_{Z,T}` against `(λ•'_{Z,T})⁻¹`: closed by the counit of `L_{Z⊗T}` they are the counit
of `L_Z ⊗ U_T` (`lunitInvTensor'_demate`). -/
theorem braidNatLunit_demate_lambda :
    qZi ◁ (λZT).hom ≫ (α_ qZi aI LZT).inv ≫ (λ•').inv ▷ LZT ≫ (lunitCounit (Z ⊗ T)).hom = (εQ).hom := by
  have triQ : qZi ◁ (ηQ).hom ≫ (α_ qZi qZ qZi).inv ≫ (εQ).hom ▷ qZi = (ρ_ qZi).hom ≫ (λ_ qZi).inv :=
    Bicategory.Adjunction.right_triangle_explicit
      (adjOfTriangle (ηQ) (εQ) (whiskerRightEquiv_left_triangle (lunitUnit Z) (lunitCounit Z) (lunit_left_triangle Z) T))
  have C := demate_counit_form (ηQ) (εQ) triQ (lunitCounit (Z ⊗ T)) (λ•').inv (λZT).inv
    (lunitInvTensor'_demate Z T)
  exact counit_form_inv (εQ) (lunitCounit (Z ⊗ T)) _ (λZT).hom_inv_id C

/-- **(L_b) de-mated, square form.** `(L_{b_{Z,T}})⁻¹` against `(L•_{b_{Z,T}})⁻¹`: the counit of `L_{T⊗Z}` behind `b` becomes
the counit of `L_{Z⊗T}` before `b` (`lunitInvNaturality_symm_eq_vmate`, the left triangle of `L_{T⊗Z}`). -/
theorem braidNatLunit_demate_lunitNat :
    LZTi ◁ (Lb).inv ≫ (α_ LZTi Ub LTZ).inv ≫ (L•b).inv ▷ LTZ ≫ (α_ bb LTZi LTZ).hom ≫
        bb ◁ (lunitCounit (T ⊗ Z)).hom ≫ (ρ_ bb).hom =
      (α_ LZTi LZT bb).inv ≫ (lunitCounit (Z ⊗ T)).hom ▷ bb ≫ (λ_ bb).hom := by
  have hV : (L•b).inv = (vmate (lunitCounit (Z ⊗ T)) (lunitUnitIso' (T ⊗ Z)) (Lb).symm).hom := by
    rw [← lunitInvNaturality_symm_eq_vmate]; rfl
  have triL : (lunitUnitIso' (T ⊗ Z)).hom ▷ LTZ ≫ (α_ _ _ _).hom ≫ LTZ ◁ (lunitCounit (T ⊗ Z)).hom =
      (λ_ LTZ).hom ≫ (ρ_ LTZ).inv := lunit_left_triangle (T ⊗ Z)
  rw [hV, vmate_hom]
  simp only [Iso.symm_inv]
  calc _ = 𝟙 _ ⊗≫ LZTi ◁ (Lb).inv ⊗≫ (LZTi ≫ Ub) ◁ ((lunitUnitIso' (T ⊗ Z)).hom ▷ LTZ) ⊗≫
          ((LZTi ◁ (Lb).hom ≫ (α_ LZTi LZT bb).inv ≫ (lunitCounit (Z ⊗ T)).hom ▷ bb ≫ (λ_ bb).hom) ▷ (LTZi ≫ LTZ) ≫
            bb ◁ (lunitCounit (T ⊗ Z)).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ LZTi ◁ (Lb).inv ⊗≫ (LZTi ≫ Ub) ◁ ((lunitUnitIso' (T ⊗ Z)).hom ▷ LTZ) ⊗≫
          ((LZTi ≫ Ub ≫ LTZ) ◁ (lunitCounit (T ⊗ Z)).hom ≫
            (LZTi ◁ (Lb).hom ≫ (α_ LZTi LZT bb).inv ≫ (lunitCounit (Z ⊗ T)).hom ▷ bb ≫ (λ_ bb).hom) ▷ 𝟙 _) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ LZTi ◁ (Lb).inv ⊗≫
          (LZTi ≫ Ub) ◁ ((lunitUnitIso' (T ⊗ Z)).hom ▷ LTZ ≫ (α_ _ _ _).hom ≫ LTZ ◁ (lunitCounit (T ⊗ Z)).hom) ⊗≫
          (LZTi ◁ (Lb).hom ≫ (α_ LZTi LZT bb).inv ≫ (lunitCounit (Z ⊗ T)).hom ▷ bb ≫ (λ_ bb).hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (LZTi ◁ (Lb).inv ≫ LZTi ◁ (Lb).hom) ⊗≫ (lunitCounit (Z ⊗ T)).hom ▷ bb ⊗≫ 𝟙 _ := by
        rw [triL]; bicategory
    _ = _ := by rw [whiskerLeft_inv_hom]; bicategory

/-- **(λ') de-mated, counit form.** `(λ'_{T,Z})⁻¹` against `(λ•_{T,Z})⁻¹`: closed by the counit of `L_T ⊗ U_Z` they are the
counit of `L_{T⊗Z}` (`lunitInvTensor_demate'`). -/
theorem braidNatLunit_demate_lambda' :
    LTZi ◁ (λ'TZ).inv ≫ (α_ LTZi aTi yy).inv ≫ (λ•TZ).inv ▷ yy ≫ (εy).hom = (lunitCounit (T ⊗ Z)).hom := by
  have D := lunitInvTensor_demate' T Z
  rw [← D]
  calc _ = 𝟙 _ ⊗≫ LTZi ◁ ((assocCounit I T Z).inv ▷ LTZ) ⊗≫ LTZi ◁ (aTi ◁ (leftTwoUnitor T Z).inv) ⊗≫
          ((λ•TZ).inv ▷ yy ≫ (λ•TZ).hom ▷ yy) ⊗≫ LTZi ◁ (aTi ◁ (leftTwoUnitor T Z).hom) ⊗≫
          LTZi ◁ ((assocCounit I T Z).hom ▷ LTZ) ⊗≫ (lunitCounit (T ⊗ Z)).hom := by
        simp only [leftTwoUnitorAssocInv, compCounit₂, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ LTZi ◁ ((assocCounit I T Z).inv ▷ LTZ) ⊗≫
          (LTZi ◁ (aTi ◁ (leftTwoUnitor T Z).inv) ≫ LTZi ◁ (aTi ◁ (leftTwoUnitor T Z).hom)) ⊗≫
          LTZi ◁ ((assocCounit I T Z).hom ▷ LTZ) ⊗≫ (lunitCounit (T ⊗ Z)).hom := by
        rw [inv_hom_whiskerRight]; bicategory
    _ = 𝟙 _ ⊗≫ (LTZi ◁ ((assocCounit I T Z).inv ▷ LTZ) ≫ LTZi ◁ ((assocCounit I T Z).hom ▷ LTZ)) ⊗≫
          (lunitCounit (T ⊗ Z)).hom := by
        rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]; bicategory
    _ = _ := by rw [← whiskerLeft_comp, inv_hom_whiskerRight, whiskerLeft_id]; bicategory

end Letters

/-- **The pasting identity**: `braidNatLunitInvSplit` pasted on `braidNatLunitSplit` and closed by the whiskered counit
`(L•_T ⊗ U_Z) ⊙ (L_T ⊗ U_Z) ≅ U` is the whiskered counit `(U_Z ⊗ L•_T) ⊙ (U_Z ⊗ L_T) ≅ U`: the hexagon `R̂(Z,I,T)` cancels
against its inverse, and the remaining five letter pairs are de-mated from the inside out by `paste_reduce_letter` /
`paste_reduce_square` with `braidNatLunit_demate_lambda'`, `_lunitNat`, `_lambda`, `_zeta`, `_mu`. -/
theorem braidNatLunitSplit_paste (Z T : B) :
    (squarePaste (braidNatLunitInvSplit Z T) (braidNatLunitSplit Z T)).hom ≫
        braid Z T ◁ (whiskerRightEquivCounit (lunitCounit T) Z).hom =
      (whiskerLeftEquivCounit Z (lunitCounit T)).hom ▷ braid Z T ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have P := paste_reduce_letter (braidNatLunit_demate_mu Z T) (paste_reduce_letter (braidNatLunit_demate_zeta Z T)
    (paste_reduce_letter (braidNatLunit_demate_lambda Z T) (paste_reduce_square (braidNatLunit_demate_lunitNat Z T)
      (braidNatLunit_demate_lambda' Z T))))
  rw [← cancel_mono (ρ_ (braid Z T)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← P, squarePaste_hom]
  simp only [braidNatLunitSplit, braidNatLunitInvSplit, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [whisker_assoc (𝟙 Z ⊗ₘ lunitInv T) (hexRVar₁ Z (unitObj B) T).hom (lunit T ⊗ₘ 𝟙 Z)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight, whiskerLeft_id,
    Category.id_comp]
  bicategory

/-- `braidNatLunitInvSplit` is the vertical mate of `braidNatLunitSplit` (`eq_vmate_of_whiskerRight` with the pasting identity). -/
theorem braidNatLunitInvSplit_eq_vmate (Z T : B) :
    braidNatLunitInvSplit Z T =
      vmate (whiskerLeftEquivCounit Z (lunitCounit T)) (whiskerRightEquivUnit (lunitUnit T) Z)
        (braidNatLunitSplit Z T) := by
  apply eq_vmate_of_whiskerRight (whiskerLeftEquivCounit Z (lunitCounit T)) (whiskerRightEquivUnit (lunitUnit T) Z)
    (whiskerRightEquivCounit (lunitCounit T) Z)
  · exact (adjOfTriangle (whiskerRightEquivUnit (lunitUnit T) Z) (whiskerRightEquivCounit (lunitCounit T) Z)
      (whiskerRightEquiv_left_triangle (lunitUnit T) (lunitCounit T) (lunit_left_triangle T) Z)).right_triangle
  · have H := braidNatLunitSplit_paste Z T
    rw [squarePaste_hom] at H
    simp only [Category.assoc] at H
    rw [← cancel_epi ((α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ lunitInv T) ◁ (braidNatLunitSplit Z T).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
    exact H

/-- **The pseudonaturality of the braiding at the left unitor** (DAG node `lem_braiding_naturality_lunit`; the
left-unitor sibling of `lem_braiding_naturality_runit`, the hom form of `lem_braiding_naturality_lunit_inv`):
`b_{(U_Z, L_T)}` is the unit cell `ζ_Z` through the hexagon at the unit, as written out in `braidNatLunitSplit Z T`.
Consumer: `hsRAfGen_sinkBackCross` (row k14⁻¹, rung `hsR_Ck14`; the `L_T`-letter of the hand's crossing). Proof: the vertical
mate is injective (`vmate_injective`), `b_{(U_Z, L•_T)}` is the mate of `b_{(U_Z, L_T)}` (`braidNat_lunitInv_eq_vmate`), it
equals `braidNatLunitInvSplit Z T` (`braidNat_lunitInv`, `lem_braiding_naturality_lunit_inv`), which is the mate of
`braidNatLunitSplit Z T` (`braidNatLunitInvSplit_eq_vmate`). -/
theorem braidNat_lunit (Z T : B) : braidNat (𝟙 Z) (lunit T) = braidNatLunitSplit Z T := by
  apply vmate_injective (whiskerLeftEquivCounit Z (lunitCounit T)) (whiskerLeftEquivUnit Z (lunitUnit T))
    (whiskerRightEquivUnit (lunitUnit T) Z) (whiskerRightEquivCounit (lunitCounit T) Z)
  rw [← braidNat_lunitInv_eq_vmate, braidNat_lunitInv, braidNatLunitInvSplit_eq_vmate]

end

end Cattrace.BraidedMonoidalBicategory
