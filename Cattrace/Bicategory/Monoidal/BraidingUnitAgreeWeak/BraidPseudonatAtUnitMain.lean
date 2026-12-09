import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.BraidPseudonatAtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassTransport
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.Shuffle22AtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.HexagonClassesAtUnit
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassAbel
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.ContextIsos

/-!
# Region C1, main part: (W) in class form, its ledger, and `braidUnitAgree_W_of_M`

DAG node `lem_braiding_unit_agree_weak_braid_pseudonat_at_unit` (G3), the additive reading of `lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md`
§11.4: every equation of invertible 2-cells between invertible 1-cells is read in the abelian group `Aut(𝟙 X)` through the class map
`autClass` (`lem_braiding_unit_agree_weak_aut_class_conj_invariant`), where classes of composites add (`relClass_trans`) and transport along
whiskering and under the unit pseudofunctors (`lem_braiding_unit_agree_weak_aut_class_transport`).

* `braidUnitAgreeWLeft`, `braidUnitAgreeWRight`: the two sides of (W) (`braidUnitAgreeW`, region A) as isomorphisms
  `R_{I⊗I} ⊙ (b ⊙ R_I) ≅ R_{I⊗I} ⊙ R_I`; `braidUnitAgreeW_iff_iso`: (W) is their equality.
* `wCounit`, `wUnit`: inverse data of the word `R_{I⊗I} ⊙ (b ⊙ R_I)` (composite of the adjoint equivalences `R_{I⊗I}`, `b`, `R_I`, by
  `compCounit`/`compUnit`).
* `braidUnitAgreeW_iff_class`: **(W) in class form** — (W) holds iff the class of the defect `wR⁻¹ ; wL ∈ Aut(R_{I⊗I} ⊙ b ⊙ R_I)` vanishes in
  `Aut(𝟙 ((I⊗I)⊗I))`. This is the entry point of region C1: the defect's class is the sum of the classes of the named cells of (W) (the ledger),
  in which the hexagon cells `S_{I,I,I}` (Φ3 of `Ψ_I`) and `R_{I,I,I}` (Φ'3 of `Ψ'_I`) enter once each; (H) in class form
  (`Shuffle22.H_class`) relates the two hexagon classes through the dressing `D`; what remains is (M).

## Convention of the ledger (NL, 2026-11-17 21:2xZ, after BU's answer of 21:17Z; shared with BL's B3c)

The class of a loop is reference-independent; the class of an individual letter `θ : w ⇒ w'` depends on the references `ρ_w, ρ_{w'}`. Rule:
every named letter has its class defined ONCE, at its own words, with references fixed there (`ŝ := cl (ρ_src⁻¹ ; S_{I,I,I} ; ρ_tgt)` on
`hexSSrc/hexSTgt I I I`; likewise `R_{I,I,I}`, `λ_{I,I}`, `μ_{I,I}`, `ρ_{I,I}`, `θ₁`, `υ_I`, `β`, the `L_f`, `R_f`, `b_{(f,g)}`), and every occurrence
in a context is read by the transport brick (the class of a whiskered or tensored cell is the transport of its class); the references of compound
words are whiskerings/composites of the letter-level references — the B1/B3a connecting cells (`braidTensorUnit*Triv β`, `tauIsoAssoc`,
`θ₂ = υ ⊗ U`, `Ω_I`) and structural glue (re-bracketings of one letter sequence have class 0 by coherence). The SAME reference is used for the
same word wherever it occurs (in (W), in (H), in the bricks); references are never chosen per occurrence. Bases: `R_{I⊗I} ⊙ (b ⊙ R_I)` for (W)'s
hom-category, `wP` for (H)'s. The ledger lemmas below take the references of the intermediate words as PARAMETERS (the total being
reference-independent), so that the shared choice is plugged in once it is fixed.

The ledger and `braidUnitAgree_W_of_M` follow in this module.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.Bicategory

section ClassForm

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The left side of (W) as an isomorphism: `(Ω_I ▷ (b ⊙ R_I)) ; a° ; (a ◁ Ψ_I) ; a°⁻¹ ; (Ω_I⁻¹ ▷ L_I) ; θ₃`. -/
def braidUnitAgreeWLeft :
    runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) :=
  whiskerRightIso (omegaI (B := B)) (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≪≫
    α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
      (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≪≫
    whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) (braidUnitUPsiIso (unitObj B)) ≪≫
    (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).symm ≪≫
    whiskerRightIso (omegaI (B := B)).symm (lunit (unitObj B)) ≪≫
    unitorsAgreeStep₃

/-- The right side of (W) as an isomorphism: `a°⁻¹ ; (R_b⁻¹ ▷ R_I) ; a° ; ((b ⊗ U_I) ◁ θ₃⁻¹) ; a°⁻¹ ; (R_b ▷ L_I) ; a° ; Ψ'_I`. -/
def braidUnitAgreeWRight :
    runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) :=
  (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).symm ≪≫
    whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))).symm (runit (unitObj B)) ≪≫
    α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (runit (unitObj B)) ≪≫
    whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (unitorsAgreeStep₃ (B := B)).symm ≪≫
    (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).symm ≪≫
    whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))) (lunit (unitObj B)) ≪≫
    α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B)) ≪≫
    braidUnitZetaPsiIso (unitObj B)

theorem braidUnitAgreeWLeft_hom :
    (braidUnitAgreeWLeft (B := B)).hom =
      (omegaI (B := B)).hom ▷ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≫
        (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
          (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).hom ≫
        assoc (unitObj B) (unitObj B) (unitObj B) ◁ braidUnitUPsi (unitObj B) ≫
        (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).inv ≫
        (omegaI (B := B)).inv ▷ lunit (unitObj B) ≫
        (unitorsAgreeStep₃ (B := B)).hom := by
  simp [braidUnitAgreeWLeft, braidUnitUPsi]

theorem braidUnitAgreeWRight_hom :
    (braidUnitAgreeWRight (B := B)).hom =
      (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).inv ≫
        (runitNat (braid (unitObj B) (unitObj B))).inv ▷ runit (unitObj B) ≫
        (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (runit (unitObj B))).hom ≫
        (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ◁ (unitorsAgreeStep₃ (B := B)).inv ≫
        (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).inv ≫
        (runitNat (braid (unitObj B) (unitObj B))).hom ▷ lunit (unitObj B) ≫
        (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).hom ≫
        braidUnitZetaPsi (unitObj B) := by
  simp [braidUnitAgreeWRight, braidUnitZetaPsi]

/-- (W) is the equality of the two isomorphisms. -/
theorem braidUnitAgreeW_iff_iso :
    braidUnitAgreeW B ↔ braidUnitAgreeWLeft (B := B) = braidUnitAgreeWRight := by
  unfold braidUnitAgreeW
  rw [← braidUnitAgreeWLeft_hom, ← braidUnitAgreeWRight_hom]
  exact ⟨fun h => Iso.ext h, fun h => by rw [h]⟩

/-- Inverse data of the word `R_{I⊗I} ⊙ (b ⊙ R_I) : (I⊗I)⊗I ⟶ I` of (W): the composite counit of the adjoint equivalences
`R_{I⊗I}` (counit `(η^R_{I⊗I})⁻¹`), `b` (`(η^b)⁻¹`), `R_I` (`(η^R_I)⁻¹`). -/
def wCounit :
    (runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ≫
        ((runitInv (unitObj B) ≫ braidInv (unitObj B) (unitObj B)) ≫ runitInv (unitObj B ⊗ unitObj B)) ≅
      𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  compCounit (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B ⊗ unitObj B)).symm
    (compCounit (braidUnit (unitObj B) (unitObj B)).symm (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).symm)

/-- The unit of the same word's inverse data (`compUnit` of the counits `(ε^R_{I⊗I})⁻¹`, `(ε^b)⁻¹`, `(ε^R_I)⁻¹`). -/
def wUnit :
    𝟙 (unitObj B) ≅
      ((runitInv (unitObj B) ≫ braidInv (unitObj B) (unitObj B)) ≫ runitInv (unitObj B ⊗ unitObj B)) ≫
        (runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :=
  compUnit (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B)).symm
    (compUnit (braidCounit (unitObj B) (unitObj B)).symm (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm)

/-- **(W) in class form**: (W) holds iff the class of its defect `wL ; wR⁻¹` vanishes in `Aut(𝟙 ((I⊗I)⊗I))`. (`⟹`: the defect is the identity;
`⟸`: `autClass` is injective, `autClass_injective` with the unit `wUnit`.) -/
theorem braidUnitAgreeW_iff_class :
    braidUnitAgreeW B ↔
      autClass (wCounit (B := B)) (braidUnitAgreeWLeft (B := B) ≪≫ (braidUnitAgreeWRight (B := B)).symm) =
        Iso.refl (𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B)) := by
  rw [braidUnitAgreeW_iff_iso]
  constructor
  · intro h
    rw [h, Iso.self_symm_id, autClass_refl]
  · intro h
    have h1 := autClass_injective (wCounit (B := B)) wUnit (h.trans (autClass_refl _).symm)
    have h2 := congrArg Iso.hom h1
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom] at h2
    exact Iso.ext (((Iso.comp_inv_eq _).mp h2).trans (Category.id_comp _))

/-- `autClass` is the relative class with trivial references. -/
theorem autClass_eq_relClass_refl {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) (φ : V ≅ V) : autClass ε φ = relClass ε (Iso.refl V) (Iso.refl V) φ := by
  simp [relClass]

/-- The relative class of an inverse is the inverse of the relative class (references swapped). -/
theorem relClass_symm {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ : X ⟶ Y} (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε ρ₂ ρ₁ θ.symm = (relClass ε ρ₁ ρ₂ θ).symm := by
  have h := relClass_trans ε ρ₁ ρ₂ ρ₁ θ θ.symm
  rw [Iso.self_symm_id, relClass_refl] at h
  have h' := congrArg Iso.hom h.symm
  simp only [Iso.trans_hom, Iso.refl_hom] at h'
  ext
  exact (Iso.hom_comp_eq_id _).mp h'

/-- **Base change**: the relative class does not depend on the base `V` — for an iso `κ : V ≅ V'` and inverse data `ε` of `V`, `ε'` of `V'`
(with a unit `η` for `V`), reading `θ` through `ρᵢ ≪≫ κ` into `V'` gives the same class as reading it through `ρᵢ` into `V`
(`autClass_conj` along `κ⁻¹`). This is what lets a letter whiskered inside (W), `T ◁ θ`, be read by `relClass_whiskerLeft` over the base `T ⊙ V`
and then compared in (W)'s ledger over its own base. -/
theorem relClass_base_change {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V V' : X ⟶ Y}
    {Vi Vi' : Y ⟶ X} (ε : V ≫ Vi ≅ 𝟙 X) (ε' : V' ≫ Vi' ≅ 𝟙 X) (η : 𝟙 Y ≅ Vi ≫ V) (κ : V ≅ V')
    {w₁ w₂ : X ⟶ Y} (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε' (ρ₁ ≪≫ κ) (ρ₂ ≪≫ κ) θ = relClass ε ρ₁ ρ₂ θ := by
  unfold relClass
  rw [← autClass_conj ε ε' η κ ((ρ₁ ≪≫ κ).symm ≪≫ θ ≪≫ (ρ₂ ≪≫ κ))]
  congr 1
  ext
  simp

/-- **The top-level ledger of (W)**, with the references `ρ₁ … ρ₆` (left) and `σ₁ … σ₇` (right) of the intermediate words to the base
`R_{I⊗I} ⊙ (b ⊙ R_I)` as parameters: the class of the defect `wL ; wR⁻¹` is the sum of the relative classes of the six letters of `wL`
minus the sum of those of the eight letters of `wR` (`relClass_trans`, `relClass_symm`). The letters: `Ω_I ▷ (b ⊙ R_I)`, `a°`, `a ◁ Ψ_I`, `a°⁻¹`,
`Ω_I⁻¹ ▷ L_I`, `θ₃` on the left; `a°⁻¹`, `R_b⁻¹ ▷ R_I`, `a°`, `(b ⊗ U) ◁ θ₃⁻¹`, `a°⁻¹`, `R_b ▷ L_I`, `a°`, `Ψ'_I` on the right. -/
theorem braidUnitAgreeW_ledger
    (ρ₁ : (assoc (unitObj B) (unitObj B) (unitObj B) ≫ lunit (unitObj B ⊗ unitObj B)) ≫
        (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B ⊗ unitObj B) ≫
        (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₃ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₄ : (assoc (unitObj B) (unitObj B) (unitObj B) ≫ lunit (unitObj B ⊗ unitObj B)) ≫ lunit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₅ : runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₆ : runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₁ : (runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₂ : ((braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B)) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₃ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₄ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₅ : ((braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B)) ≫ lunit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₆ : (runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B)) ≫ lunit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₇ : runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :
    autClass (wCounit (B := B)) (braidUnitAgreeWLeft (B := B) ≪≫ (braidUnitAgreeWRight (B := B)).symm) =
      (relClass wCounit (Iso.refl _) ρ₁ (whiskerRightIso (omegaI (B := B)) (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ≪≫
        relClass wCounit ρ₁ ρ₂ (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
          (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ≪≫
        relClass wCounit ρ₂ ρ₃ (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) (braidUnitUPsiIso (unitObj B))) ≪≫
        relClass wCounit ρ₃ ρ₄ (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).symm ≪≫
        relClass wCounit ρ₄ ρ₅ (whiskerRightIso (omegaI (B := B)).symm (lunit (unitObj B))) ≪≫
        relClass wCounit ρ₅ ρ₆ unitorsAgreeStep₃) ≪≫
      (relClass wCounit (Iso.refl _) σ₁ (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).symm ≪≫
        relClass wCounit σ₁ σ₂ (whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))).symm (runit (unitObj B))) ≪≫
        relClass wCounit σ₂ σ₃ (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (runit (unitObj B))) ≪≫
        relClass wCounit σ₃ σ₄ (whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (unitorsAgreeStep₃ (B := B)).symm) ≪≫
        relClass wCounit σ₄ σ₅ (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).symm ≪≫
        relClass wCounit σ₅ σ₆ (whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))) (lunit (unitObj B))) ≪≫
        relClass wCounit σ₆ σ₇ (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))) ≪≫
        relClass wCounit σ₇ ρ₆ (braidUnitZetaPsiIso (unitObj B))).symm := by
  rw [autClass_eq_relClass_refl, relClass_trans wCounit (Iso.refl _) ρ₆ (Iso.refl _), relClass_symm wCounit (Iso.refl _) ρ₆]
  unfold braidUnitAgreeWLeft braidUnitAgreeWRight
  rw [relClass_trans wCounit (Iso.refl _) ρ₁ ρ₆, relClass_trans wCounit ρ₁ ρ₂ ρ₆, relClass_trans wCounit ρ₂ ρ₃ ρ₆,
    relClass_trans wCounit ρ₃ ρ₄ ρ₆, relClass_trans wCounit ρ₄ ρ₅ ρ₆,
    relClass_trans wCounit (Iso.refl _) σ₁ ρ₆, relClass_trans wCounit σ₁ σ₂ ρ₆, relClass_trans wCounit σ₂ σ₃ ρ₆,
    relClass_trans wCounit σ₃ σ₄ ρ₆, relClass_trans wCounit σ₄ σ₅ ρ₆, relClass_trans wCounit σ₅ σ₆ ρ₆,
    relClass_trans wCounit σ₆ σ₇ ρ₆]

/-! ### Second level: the letters `Ψ_I`, `Ψ'_I` opened -/

/-- `Ψ_I` as the plain chain of its four letters `L⁻¹_{b⊙R_I} ; (χ ▷ L_I) ; (Φ_I ▷ L_I) ; L_{L_I}` (`braidUnitUPsi_eq`). -/
theorem braidUnitUPsiIso_eq_chain :
    braidUnitUPsiIso (unitObj B) =
      (lunitNat (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).symm ≪≫
        whiskerRightIso (braidUnitUChi (unitObj B)) (lunit (unitObj B)) ≪≫
        whiskerRightIso (braidUnitUPhiIso (unitObj B)) (lunit (unitObj B)) ≪≫ lunitNat (lunit (unitObj B)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  exact braidUnitUPsi_eq (unitObj B)

/-- `Ψ'_I` as the plain chain `R⁻¹_{b⊙L_I} ; (χ' ▷ R_I) ; (Φ'_I ▷ R_I) ; R_{R_I}` (`braidUnitZetaPsi_eq`). -/
theorem braidUnitZetaPsiIso_eq_chain :
    braidUnitZetaPsiIso (unitObj B) =
      (runitNat (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B))).symm ≪≫
        whiskerRightIso (braidUnitZetaChi (unitObj B)) (runit (unitObj B)) ≪≫
        whiskerRightIso (braidUnitZetaPhiIso (unitObj B)) (runit (unitObj B)) ≪≫ runitNat (runit (unitObj B)) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  exact braidUnitZetaPsi_eq (unitObj B)

/-- Whiskering on the left distributes over `≪≫` (iso form of `whiskerLeft_comp`). PROTECTED: the quasistrict
`SlotUnitForms` states the same lemma as `Cattrace.MonoidalBicategory.whiskerLeftIso_trans'`, and its users open both namespaces;
once this module enters their closure (through the parent `BraidingUnitAgreeWeak`) the bare name would be ambiguous. -/
protected theorem whiskerLeftIso_trans' {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {a b c : C} (f : a ⟶ b) {g h i : b ⟶ c}
    (η : g ≅ h) (θ : h ≅ i) : whiskerLeftIso f (η ≪≫ θ) = whiskerLeftIso f η ≪≫ whiskerLeftIso f θ := by
  ext
  simp

/-- **The ledger of the letter `a ◁ Ψ_I`** (letter L3 of `braidUnitAgreeW_ledger`): with references `τ₁ τ₂ τ₃` of the three words of `Ψ_I`
whiskered by `a`, its relative class is the sum of the relative classes of `a ◁ L⁻¹_{b⊙R_I}`, `a ◁ (χ ▷ L_I)`, `a ◁ (Φ_I ▷ L_I)`, `a ◁ L_{L_I}`. -/
theorem braidUnitAgreeW_ledger_psi
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B ⊗ unitObj B) ≫
        (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₃ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (τ₁ : assoc (unitObj B) (unitObj B) (unitObj B) ≫
        ((𝟙 (unitObj B) ⊗ₘ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (τ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫
        (((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (τ₃ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ ((𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :
    relClass (wCounit (B := B)) ρ₂ ρ₃
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) (braidUnitUPsiIso (unitObj B))) =
      relClass wCounit ρ₂ τ₁ (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
          (lunitNat (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).symm) ≪≫
        relClass wCounit τ₁ τ₂ (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
          (whiskerRightIso (braidUnitUChi (unitObj B)) (lunit (unitObj B)))) ≪≫
        relClass wCounit τ₂ τ₃ (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
          (whiskerRightIso (braidUnitUPhiIso (unitObj B)) (lunit (unitObj B)))) ≪≫
        relClass wCounit τ₃ ρ₃ (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
          (lunitNat (lunit (unitObj B)))) := by
  rw [braidUnitUPsiIso_eq_chain, BraidedMonoidalBicategory.whiskerLeftIso_trans', BraidedMonoidalBicategory.whiskerLeftIso_trans',
    BraidedMonoidalBicategory.whiskerLeftIso_trans',
    relClass_trans wCounit ρ₂ τ₁ ρ₃, relClass_trans wCounit τ₁ τ₂ ρ₃, relClass_trans wCounit τ₂ τ₃ ρ₃]

/-- **The ledger of the letter `Ψ'_I`** (letter R8 of `braidUnitAgreeW_ledger`): with references `τ'₁ τ'₂ τ'₃` of the three words of `Ψ'_I`,
its relative class is the sum of the relative classes of `R⁻¹_{b⊙L_I}`, `χ' ▷ R_I`, `Φ'_I ▷ R_I`, `R_{R_I}`. -/
theorem braidUnitAgreeW_ledger_psi'
    (σ₇ : runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₆ : runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (τ'₁ : ((braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (τ'₂ : ((braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (τ'₃ : (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :
    relClass (wCounit (B := B)) σ₇ ρ₆ (braidUnitZetaPsiIso (unitObj B)) =
      relClass wCounit σ₇ τ'₁ (runitNat (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B))).symm ≪≫
        relClass wCounit τ'₁ τ'₂ (whiskerRightIso (braidUnitZetaChi (unitObj B)) (runit (unitObj B))) ≪≫
        relClass wCounit τ'₂ τ'₃ (whiskerRightIso (braidUnitZetaPhiIso (unitObj B)) (runit (unitObj B))) ≪≫
        relClass wCounit τ'₃ ρ₆ (runitNat (runit (unitObj B))) := by
  rw [braidUnitZetaPsiIso_eq_chain, relClass_trans wCounit σ₇ τ'₁ ρ₆, relClass_trans wCounit τ'₁ τ'₂ ρ₆,
    relClass_trans wCounit τ'₂ τ'₃ ρ₆]

/-! ### Third level: `Φ_I` opened — the `≪⊗≫` glue costs nothing when the post-glue word's reference is `γ⁻¹ ≪≫ ρ` -/

/-- A structural glue `γ : w ≅ w'` has class 0 when the reference of `w'` is `γ⁻¹ ≪≫ ρ_w` (no hypothesis on `ρ`). -/
theorem relClass_glue {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) {w w' : X ⟶ Y} (ρ : w ≅ V) (γ : w ≅ w') :
    relClass ε ρ (γ.symm ≪≫ ρ) γ = Iso.refl (𝟙 X) := by
  unfold relClass
  rw [← autClass_refl ε]
  congr 1
  ext
  simp

/-- Inverse data of `Φ_I`'s base word `U_I ⊗ L_I : I ⊗ (I ⊗ I) ⟶ I ⊗ I` (the target of `Φ_I`): `whiskerLeftEquivCounit I (η^L_I)⁻¹`. -/
def phiCounit :
    (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  whiskerLeftEquivCounit (unitObj B) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).symm

/-- **The ledger of `Φ_I`** (`braidUnitUPhiIso I = Φ1 ≪⊗≫ … ≪⊗≫ Φ11`): with references `ρ₀ … ρ₁₁` of the twelve letter-words to the base
`U_I ⊗ L_I` (the words after each glue referenced by `γ⁻¹ ≪≫ ρ`, so the glue has class 0), the relative class of `Φ_I` is the sum of the relative
classes of its eleven cells `Φ1 (ε^a)⁻¹, Φ2 η^{b⊗I}, Φ3 S⁻¹_{I,I,I}, Φ4 ρ⁻¹_{I,I}, Φ5 R_{b•}, Φ6 ρ_{I,I}, Φ7 ε^a, Φ8 b⁻¹_{(R_I,U)}, Φ9 (η^b)⁻¹, Φ10 μ_{I,I}, Φ11 ε^a`. -/
theorem braidUnitUPhi_ledger
    (ρ₀ : (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≅
      𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))
    (ρ₁ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) (ρ₂ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))
    (ρ₃ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) (ρ₄ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))
    (ρ₅ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) (ρ₆ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))
    (ρ₇ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) (ρ₈ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))
    (ρ₉ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) (ρ₁₀ : _ ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))
    (ρ₁₁ : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≅
      𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B)) ρ₀ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₁) (braidUnitUPhiIso (unitObj B)) =
      relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₀) ρ₁
          (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
            (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm) (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₁) ρ₂
          (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
            (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B))
              (whiskerRightEquivUnit (braidUnit (unitObj B) (unitObj B)) (unitObj B))))
            (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₂) ρ₃
          (whiskerRightIso (hexS (unitObj B) (unitObj B) (unitObj B)).symm
            ((braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≫
              (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₃) ρ₄
          (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B))
            (whiskerLeftIso (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) (unitObj B)).symm)) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₄) ρ₅
          (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B)) (runitNat (braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₅) ρ₆
          (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B))
            (whiskerRightIso (rightTwoUnitor (unitObj B) (unitObj B)) (braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₆) ρ₇
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B))
            (whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B))
              ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₇) ρ₈
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B))
            (whiskerRightIso (braidNat (runit (unitObj B)) (𝟙 (unitObj B))).symm (braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₈) ρ₉
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
            (braidUnit (unitObj B) (unitObj B)).symm) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₉) ρ₁₀
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (middleTwoUnitor (unitObj B) (unitObj B))) ≪≫
        relClass phiCounit (BicategoricalCoherence.iso.symm ≪≫ ρ₁₀) ρ₁₁
          (whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B)) (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) := by
  unfold braidUnitUPhiIso
  simp only [bicategoricalIsoComp]
  rw [relClass_trans phiCounit _ ρ₀ _, relClass_refl, Iso.refl_trans,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₀) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₁ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₁) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₂ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₂) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₃ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₃) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₄ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₄) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₅ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₅) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₆ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₆) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₇ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₇) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₈ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₈) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₉ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₉) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₁₀ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₀) _, relClass_glue, Iso.refl_trans,
    relClass_trans phiCounit _ ρ₁₁ _,
    relClass_trans phiCounit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₁) _, relClass_glue, Iso.refl_trans,
    relClass_refl, Iso.trans_refl]

/-- Inverse data of `Φ'_I`'s base word `R_I ⊗ U_I : (I ⊗ I) ⊗ I ⟶ I ⊗ I` (the target of `Φ'_I`): `whiskerRightEquivCounit (η^R_I)⁻¹ I`. -/
def phi'Counit :
    (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  whiskerRightEquivCounit (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).symm (unitObj B)

/-- The unit of `phi'Counit`'s inverse data: `whiskerRightEquivUnit (ε^R_I)⁻¹ I : 𝟙 (I⊗I) ≅ (R•_I ⊗ U) ≫ (R_I ⊗ U)`. -/
def phi'Unit :
    𝟙 (unitObj B ⊗ unitObj B) ≅ (runitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :=
  whiskerRightEquivUnit (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm (unitObj B)

/-- **The ledger of `Φ'_I`** (`braidUnitZetaPhiIso I = Φ'1 ≪⊗≫ … ≪⊗≫ Φ'10`): with references `ρ₀ … ρ₁₀` of the eleven letter-words to the base
`R_I ⊗ U_I`, the relative class of `Φ'_I` is the sum of the relative classes of its ten cells `Φ'1 η^a, Φ'2 η^{I⊗b}, Φ'3 R⁻¹_{I,I,I}, Φ'4 λ_{I,I},
Φ'5 ε^a, Φ'6 L_{b•}, Φ'7 λ⁻¹_{I,I}, Φ'8 b⁻¹_{(U,L_I)}, Φ'9 (η^b)⁻¹, Φ'10 μ⁻¹_{I,I}` (glue at class 0 by `relClass_glue`). -/
theorem braidUnitZetaPhi_ledger
    (ρ₀ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (ρ₁ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (ρ₂ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (ρ₃ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (ρ₄ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (ρ₅ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (ρ₆ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (ρ₇ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (ρ₈ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (ρ₉ : _ ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))
    (ρ₁₀ : middleTwoUnitorSrc (unitObj B) (unitObj B) ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B)) ρ₀ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₀) (braidUnitZetaPhiIso (unitObj B)) =
      relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₀) ρ₁
          (whiskerRightIso (whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
            (assocUnit (unitObj B) (unitObj B) (unitObj B))) (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₁) ρ₂
          (whiskerRightIso (whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
            (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
              (whiskerLeftEquivUnit (unitObj B) (braidUnit (unitObj B) (unitObj B)))))
            (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₂) ρ₃
          (whiskerRightIso (hexR (unitObj B) (unitObj B) (unitObj B)).symm
            ((𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) ≫
              (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₃) ρ₄
          (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B))
            (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B))
              (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (leftTwoUnitor (unitObj B) (unitObj B))))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₄) ρ₅
          (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B))
            (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B))
              (whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₅) ρ₆
          (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) (lunitNat (braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₆) ρ₇
          (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B))
            (whiskerRightIso (leftTwoUnitor (unitObj B) (unitObj B)).symm (braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₇) ρ₈
          (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
            (whiskerRightIso (braidNat (𝟙 (unitObj B)) (lunit (unitObj B))).symm (braidInv (unitObj B) (unitObj B)))) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₈) ρ₉
          (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)))
            (braidUnit (unitObj B) (unitObj B)).symm) ≪≫
        relClass phi'Counit (BicategoricalCoherence.iso.symm ≪≫ ρ₉) ρ₁₀ (middleTwoUnitor (unitObj B) (unitObj B)).symm := by
  unfold braidUnitZetaPhiIso
  simp only [bicategoricalIsoComp]
  rw [relClass_trans phi'Counit _ ρ₀ _, relClass_refl, Iso.refl_trans,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₀) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₁ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₁) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₂ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₂) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₃ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₃) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₄ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₄) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₅ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₅) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₆ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₆) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₇ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₇) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₈ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₈) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₉ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₉) _, relClass_glue, Iso.refl_trans,
    relClass_trans phi'Counit _ ρ₁₀ _,
    relClass_trans phi'Counit _ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₀) _, relClass_glue, Iso.refl_trans,
    relClass_refl, Iso.trans_refl]

/-! ### First letter identifications: the hexagon cells Φ3 and Φ'3 as the letter classes `ŝ⁻¹`, `r̂⁻¹` (convention (A)) -/

/-- The context of Φ3 in `Φ_I`: `(b• ⊗ U) ⊙ a ⊙ (U ⊗ R_I) : (I⊗I)⊗I ⟶ I⊗I`. -/
abbrev phi3Ctx : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B :=
  (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≫
    (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))

/-- Inverse data of `phi3Ctx` (counit): the composite of those of `b• ⊗ U`, `a`, `U ⊗ R_I`. -/
def phi3CtxCounit :
    phi3Ctx (B := B) ≫ ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≫
        (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  compCounit (whiskerRightEquivCounit (braidCounit (unitObj B) (unitObj B)) (unitObj B))
    (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
      (whiskerLeftEquivCounit (unitObj B) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).symm))

/-- Inverse data of `phi3Ctx` (unit). -/
def phi3CtxUnit :
    𝟙 (unitObj B ⊗ unitObj B) ≅
      (((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≫
        (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ phi3Ctx (B := B) :=
  compUnit (whiskerRightEquivUnit (braidUnit (unitObj B) (unitObj B)) (unitObj B))
    (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm
      (whiskerLeftEquivUnit (unitObj B) (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm))

/-- **Φ3 is `ŝ⁻¹`** (first letter identification, DAG node `lem_braiding_unit_agree_weak_braid_pseudonat_at_unit` step 1, convention (A)): for
ANY letter-level references `ρ_SS : hexSSrc I I I ≅ a•`, `ρ_ST : hexSTgt I I I ≅ a•` (BL's `sHat β b₂a := relClass ε_{a•} ρ_SS ρ_ST (hexS I I I)`,
with `ε_{a•} = assocCounit I I I`) and any base-change iso `κ : a• ⊙ phi3Ctx ≅ U_I ⊗ L_I`, the Φ3 summand of `braidUnitUPhi_ledger`, read with the
whiskered references `(ρ_ST ▷ ctx) ≪≫ κ`, `(ρ_SS ▷ ctx) ≪≫ κ`, is `(relClass ε_{a•} ρ_SS ρ_ST (hexS I I I))⁻¹`: `relClass_base_change` to the base
`a• ⊙ ctx`, `relClass_whiskerRight`, `relClass_symm`. -/
theorem phi3_class (ρSS : hexSSrc (unitObj B) (unitObj B) (unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))
    (ρST : hexSTgt (unitObj B) (unitObj B) (unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))
    (κ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ phi3Ctx (B := B) ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B)) (whiskerRightIso ρST (phi3Ctx (B := B)) ≪≫ κ) (whiskerRightIso ρSS (phi3Ctx (B := B)) ≪≫ κ)
        (whiskerRightIso (hexS (unitObj B) (unitObj B) (unitObj B)).symm (phi3Ctx (B := B))) =
      (relClass (assocCounit (unitObj B) (unitObj B) (unitObj B)) ρSS ρST (hexS (unitObj B) (unitObj B) (unitObj B))).symm := by
  rw [relClass_base_change (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) phi3CtxCounit) phiCounit
    (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) phi3CtxUnit) κ, relClass_whiskerRight, relClass_symm]

/-- The context of Φ'3 in `Φ'_I`: `(U ⊗ b•) ⊙ a• ⊙ (L_I ⊗ U) : I⊗(I⊗I) ⟶ I⊗I`. -/
abbrev phi'3Ctx : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ unitObj B :=
  (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B) ≫
    (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))

/-- Inverse data of `phi'3Ctx` (counit). -/
def phi'3CtxCounit :
    phi'3Ctx (B := B) ≫ ((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B)) ≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  compCounit (whiskerLeftEquivCounit (unitObj B) (braidCounit (unitObj B) (unitObj B)))
    (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B))
      (whiskerRightEquivCounit (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).symm (unitObj B)))

/-- Inverse data of `phi'3Ctx` (unit). -/
def phi'3CtxUnit :
    𝟙 (unitObj B ⊗ unitObj B) ≅
      (((lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) (unitObj B) (unitObj B)) ≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))) ≫ phi'3Ctx (B := B) :=
  compUnit (whiskerLeftEquivUnit (unitObj B) (braidUnit (unitObj B) (unitObj B)))
    (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B))
      (whiskerRightEquivUnit (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).symm (unitObj B)))

/-- **Φ'3 is `r̂⁻¹`** (the mirror; BL's `rHat β b₂'ā := relClass ε_a ρ_RS ρ_RT (hexR I I I)` with `ε_a = (assocUnit I I I)⁻¹`). -/
theorem phi'3_class (ρRS : hexRSrc (unitObj B) (unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
    (ρRT : hexRTgt (unitObj B) (unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
    (κ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ phi'3Ctx (B := B) ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B)) (whiskerRightIso ρRT (phi'3Ctx (B := B)) ≪≫ κ) (whiskerRightIso ρRS (phi'3Ctx (B := B)) ≪≫ κ)
        (whiskerRightIso (hexR (unitObj B) (unitObj B) (unitObj B)).symm (phi'3Ctx (B := B))) =
      (relClass (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm ρRS ρRT (hexR (unitObj B) (unitObj B) (unitObj B))).symm := by
  rw [relClass_base_change (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm phi'3CtxCounit) phi'Counit
    (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm phi'3CtxUnit) κ, relClass_whiskerRight, relClass_symm]

/-! ### The ledger of a vertical mate (for the braiding letters Φ5 = `R_{b•}`, Φ'6 = `L_{b•}`) -/

/-- Whiskering on the right distributes over `≪≫` (iso form of `comp_whiskerRight`). PROTECTED, as `whiskerLeftIso_trans'`. -/
protected theorem whiskerRightIso_trans' {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {a b c : C} {f g h : a ⟶ b} (η : f ≅ g) (θ : g ≅ h)
    (i : b ⟶ c) : whiskerRightIso (η ≪≫ θ) i = whiskerRightIso η i ≪≫ whiskerRightIso θ i := by
  ext
  simp

/-- **The ledger of a vertical mate**: `vmate ε η n = r°⁻¹ ; ((e'⊙t) ◁ η) ; a°⁻¹ ; ((a° ; (e' ◁ n⁻¹) ; a°⁻¹ ; (ε ▷ s) ; l°) ▷ y')` has, with references
`ρ₀` (source word), `ρA`, `ρB`, `ρC` (the targets of its three non-structural pieces) and the structural pieces referenced by `γ⁻¹ ≪≫ ρ` (class 0,
`relClass_glue`), the relative class `cl((e'⊙t) ◁ η) + cl((e' ◁ n⁻¹) ▷ y') + cl((ε ▷ s) ▷ y')`. -/
theorem relClass_vmate {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y)
    {V : P' ⟶ S} {V' : S ⟶ P'} (εV : V ≫ V' ≅ 𝟙 P') (ρ₀ : e' ≫ t ≅ V) (ρA : _ ≅ V) (ρB : _ ≅ V) (ρC : _ ≅ V) :
    relClass εV ρ₀ ((whiskerRightIso (λ_ s) y').symm ≪≫ ρC) (vmate ε η n) =
      relClass εV ((ρ_ (e' ≫ t)).symm.symm ≪≫ ρ₀) ρA (whiskerLeftIso (e' ≫ t) η) ≪≫
        relClass εV ((whiskerRightIso (α_ e' t y) y').symm ≪≫ ((α_ (e' ≫ t) y y').symm.symm ≪≫ ρA)) ρB
          (whiskerRightIso (whiskerLeftIso e' n.symm) y') ≪≫
        relClass εV ((whiskerRightIso (α_ e' e s).symm y').symm ≪≫ ρB) ρC (whiskerRightIso (whiskerRightIso ε s) y') := by
  unfold vmate
  rw [BraidedMonoidalBicategory.whiskerRightIso_trans', BraidedMonoidalBicategory.whiskerRightIso_trans',
    BraidedMonoidalBicategory.whiskerRightIso_trans', BraidedMonoidalBicategory.whiskerRightIso_trans',
    relClass_trans εV _ ((ρ_ (e' ≫ t)).symm.symm ≪≫ ρ₀) _, relClass_glue, Iso.refl_trans,
    relClass_trans εV _ ρA _,
    relClass_trans εV _ ((α_ (e' ≫ t) y y').symm.symm ≪≫ ρA) _, relClass_glue, Iso.refl_trans,
    relClass_trans εV _ ((whiskerRightIso (α_ e' t y) y').symm ≪≫ ((α_ (e' ≫ t) y y').symm.symm ≪≫ ρA)) _,
    relClass_glue, Iso.refl_trans,
    relClass_trans εV _ ρB _,
    relClass_trans εV _ ((whiskerRightIso (α_ e' e s).symm y').symm ≪≫ ρB) _, relClass_glue, Iso.refl_trans,
    relClass_trans εV _ ρC _, relClass_glue, Iso.trans_refl]

/-! ### The braiding letters Φ5 = `R_{b•}` and Φ'6 = `L_{b•}`: transports of the letter classes, which open by the vmate ledger -/

/-- Inverse data (counit) of `hexSSrc I I I = a• ⊙ b_{I⊗I,I} ⊙ a•`. -/
def hexSSrcCounit :
    hexSSrc (unitObj B) (unitObj B) (unitObj B) ≫
        ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ braidInv (unitObj B ⊗ unitObj B) (unitObj B)) ≫
          assoc (unitObj B) (unitObj B) (unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B))
    (compCounit (braidUnit (unitObj B ⊗ unitObj B) (unitObj B)).symm (assocCounit (unitObj B) (unitObj B) (unitObj B)))

/-- Inverse data (unit) of `hexSSrc I I I`. -/
def hexSSrcUnit :
    𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅
      ((assoc (unitObj B) (unitObj B) (unitObj B) ≫ braidInv (unitObj B ⊗ unitObj B) (unitObj B)) ≫
          assoc (unitObj B) (unitObj B) (unitObj B)) ≫ hexSSrc (unitObj B) (unitObj B) (unitObj B) :=
  compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B))
    (compUnit (braidCounit (unitObj B ⊗ unitObj B) (unitObj B)).symm (assocUnit (unitObj B) (unitObj B) (unitObj B)))

/-- **Φ5 is the transport of the letter class of `R_{b•}`**: for any base `V` of `B((I⊗I)⊗I, I⊗I)` with inverse data `(εV, ηV)`, references
`ρ₁ : (b• ⊗ U) ⊙ R_{I⊗I} ≅ V`, `ρ₂ : R_{I⊗I} ⊙ b• ≅ V` of the two words of `R_{b•}`, and a base change `κ : hexSSrc ⊙ V ≅ U_I ⊗ L_I`, the Φ5 summand
of `braidUnitUPhi_ledger` read with the whiskered references `(hexSSrc ◁ ρᵢ) ≪≫ κ` is `tr_{hexSSrc} (relClass εV ρ₁ ρ₂ R_{b•})`
(`relClass_base_change`, `relClass_whiskerLeft`). -/
theorem phi5_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : runit (unitObj B ⊗ unitObj B) ≫ braidInv (unitObj B) (unitObj B) ≅ V)
    (κ : hexSSrc (unitObj B) (unitObj B) (unitObj B) ≫ V ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B)) (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B)) ρ₁ ≪≫ κ)
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B)) ρ₂ ≪≫ κ)
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B)) (runitNat (braidInv (unitObj B) (unitObj B)))) =
      autTransport hexSSrcCounit (relClass εV ρ₁ ρ₂ (runitNat (braidInv (unitObj B) (unitObj B)))) := by
  rw [relClass_base_change (compCounit hexSSrcCounit εV) phiCounit (compUnit hexSSrcUnit ηV) κ, relClass_whiskerLeft]

/-- **The letter class of `R_{b•}` opened**: by `runitNat_braidInv_eq_vmate` and `relClass_vmate`, with the vmate's references, it is the sum of the
classes of `((b• ⊗ U) ⊙ R_{I⊗I}) ◁ η^b`, `((b• ⊗ U) ◁ R_b⁻¹) ▷ b•` and `(ε^{b⊗U} ▷ R_{I⊗I}) ▷ b•`. -/
theorem runitNat_braidInv_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _)
    (ρ₁ : (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρA : _ ≅ V) (ρB : _ ≅ V) (ρC : _ ≅ V) :
    relClass εV ρ₁ ((whiskerRightIso (λ_ (runit (unitObj B ⊗ unitObj B))) (braidInv (unitObj B) (unitObj B))).symm ≪≫ ρC)
        (runitNat (braidInv (unitObj B) (unitObj B))) =
      relClass εV ((ρ_ ((braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B))).symm.symm ≪≫ ρ₁) ρA
          (whiskerLeftIso ((braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B))
            (braidUnit (unitObj B) (unitObj B))) ≪≫
        relClass εV ((whiskerRightIso (α_ (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B))
            (braid (unitObj B) (unitObj B))) (braidInv (unitObj B) (unitObj B))).symm ≪≫
            ((α_ ((braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B))
              (braidInv (unitObj B) (unitObj B))).symm.symm ≪≫ ρA)) ρB
          (whiskerRightIso (whiskerLeftIso (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
            (runitNat (braid (unitObj B) (unitObj B))).symm) (braidInv (unitObj B) (unitObj B))) ≪≫
        relClass εV ((whiskerRightIso (α_ (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
            (runit (unitObj B ⊗ unitObj B))).symm (braidInv (unitObj B) (unitObj B))).symm ≪≫ ρB) ρC
          (whiskerRightIso (whiskerRightIso (whiskerRightEquivCounit (braidCounit (unitObj B) (unitObj B)) (unitObj B))
            (runit (unitObj B ⊗ unitObj B))) (braidInv (unitObj B) (unitObj B))) := by
  rw [runitNat_braidInv_eq_vmate, relClass_vmate]

/-- Inverse data (counit) of `hexRSrc I I I = a ⊙ b_{I,I⊗I} ⊙ a`. -/
def hexRSrcCounit :
    hexRSrc (unitObj B) (unitObj B) (unitObj B) ≫
        ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B ⊗ unitObj B)) ≫
          assocInv (unitObj B) (unitObj B) (unitObj B)) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
    (compCounit (braidUnit (unitObj B) (unitObj B ⊗ unitObj B)).symm (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm)

/-- Inverse data (unit) of `hexRSrc I I I`. -/
def hexRSrcUnit :
    𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅
      ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B ⊗ unitObj B)) ≫
          assocInv (unitObj B) (unitObj B) (unitObj B)) ≫ hexRSrc (unitObj B) (unitObj B) (unitObj B) :=
  compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm
    (compUnit (braidCounit (unitObj B) (unitObj B ⊗ unitObj B)).symm (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm)

/-- **Φ'6 is the transport of the letter class of `L_{b•}`** (the mirror of `phi5_class`, base change to `R_I ⊗ U_I`). -/
theorem phi'6_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ lunit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : lunit (unitObj B ⊗ unitObj B) ≫ braidInv (unitObj B) (unitObj B) ≅ V)
    (κ : hexRSrc (unitObj B) (unitObj B) (unitObj B) ≫ V ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B)) (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) ρ₁ ≪≫ κ)
        (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) ρ₂ ≪≫ κ)
        (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) (lunitNat (braidInv (unitObj B) (unitObj B)))) =
      autTransport hexRSrcCounit (relClass εV ρ₁ ρ₂ (lunitNat (braidInv (unitObj B) (unitObj B)))) := by
  rw [relClass_base_change (compCounit hexRSrcCounit εV) phi'Counit (compUnit hexRSrcUnit ηV) κ, relClass_whiskerLeft]

/-- **The letter class of `L_{b•}` opened** (the mirror of `runitNat_braidInv_class`, by `lunitNat_braidInv_eq_vmate` and `relClass_vmate`):
the classes of `((U ⊗ b•) ⊙ L_{I⊗I}) ◁ η^b`, `((U ⊗ b•) ◁ L_b⁻¹) ▷ b•`, `(ε^{U⊗b} ▷ L_{I⊗I}) ▷ b•`. -/
theorem lunitNat_braidInv_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _)
    (ρ₁ : (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ lunit (unitObj B ⊗ unitObj B) ≅ V)
    (ρA : _ ≅ V) (ρB : _ ≅ V) (ρC : _ ≅ V) :
    relClass εV ρ₁ ((whiskerRightIso (λ_ (lunit (unitObj B ⊗ unitObj B))) (braidInv (unitObj B) (unitObj B))).symm ≪≫ ρC)
        (lunitNat (braidInv (unitObj B) (unitObj B))) =
      relClass εV ((ρ_ ((𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ lunit (unitObj B ⊗ unitObj B))).symm.symm ≪≫ ρ₁) ρA
          (whiskerLeftIso ((𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ lunit (unitObj B ⊗ unitObj B))
            (braidUnit (unitObj B) (unitObj B))) ≪≫
        relClass εV ((whiskerRightIso (α_ (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
            (braid (unitObj B) (unitObj B))) (braidInv (unitObj B) (unitObj B))).symm ≪≫
            ((α_ ((𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ lunit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B))
              (braidInv (unitObj B) (unitObj B))).symm.symm ≪≫ ρA)) ρB
          (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B))
            (lunitNat (braid (unitObj B) (unitObj B))).symm) (braidInv (unitObj B) (unitObj B))) ≪≫
        relClass εV ((whiskerRightIso (α_ (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
            (lunit (unitObj B ⊗ unitObj B))).symm (braidInv (unitObj B) (unitObj B))).symm ≪≫ ρB) ρC
          (whiskerRightIso (whiskerRightIso (whiskerLeftEquivCounit (unitObj B) (braidCounit (unitObj B) (unitObj B)))
            (lunit (unitObj B ⊗ unitObj B))) (braidInv (unitObj B) (unitObj B))) := by
  rw [lunitNat_braidInv_eq_vmate, relClass_vmate]

/-! ### The braiding letters Φ2, Φ9, Φ8 and their mirrors Φ'2, Φ'9, Φ'8 -/

/-- **The whiskered unit `η^{s⊗W}` opened**: `whiskerRightEquivUnit η W = ι⁻¹ ; (η ⊗ U_W) ; χ⁻¹` has, with references `ρ₀ ρ₁ ρ₂ ρ₃` of its four words,
the relative class `cl(ι⁻¹) + cl(η ⊗ U_W) + cl(χ⁻¹)` (`relClass_trans` twice). -/
theorem relClass_whiskerRightEquivUnit {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s') (W : B)
    {V : Y ⊗ W ⟶ Y ⊗ W} {V' : Y ⊗ W ⟶ Y ⊗ W} (εV : V ≫ V' ≅ 𝟙 _)
    (ρ₀ : 𝟙 (Y ⊗ W) ≅ V) (ρ₁ : _ ≅ V) (ρ₂ : _ ≅ V) (ρ₃ : (s ⊗ₘ 𝟙 W) ≫ (s' ⊗ₘ 𝟙 W) ≅ V) :
    relClass εV ρ₀ ρ₃ (whiskerRightEquivUnit η W) =
      relClass εV ρ₀ ρ₁ ((tensorFun B).mapId (Y, W)).symm ≪≫
        relClass εV ρ₁ ρ₂ ((tensorFun B).map₂Iso (Iso.prod η (Iso.refl (𝟙 W)))) ≪≫
        relClass εV ρ₂ ρ₃ (tensorRightComp s s' W).symm := by
  unfold whiskerRightEquivUnit
  rw [relClass_trans εV ρ₀ ρ₁ ρ₃, relClass_trans εV ρ₁ ρ₂ ρ₃]

/-- The mirror: `whiskerLeftEquivUnit X η = ι⁻¹ ; (U_X ⊗ η) ; χ⁻¹`. -/
theorem relClass_whiskerLeftEquivUnit (X : B) {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (η : 𝟙 Y ≅ s ≫ s')
    {V : X ⊗ Y ⟶ X ⊗ Y} {V' : X ⊗ Y ⟶ X ⊗ Y} (εV : V ≫ V' ≅ 𝟙 _)
    (ρ₀ : 𝟙 (X ⊗ Y) ≅ V) (ρ₁ : _ ≅ V) (ρ₂ : _ ≅ V) (ρ₃ : (𝟙 X ⊗ₘ s) ≫ (𝟙 X ⊗ₘ s') ≅ V) :
    relClass εV ρ₀ ρ₃ (whiskerLeftEquivUnit X η) =
      relClass εV ρ₀ ρ₁ ((tensorFun B).mapId (X, Y)).symm ≪≫
        relClass εV ρ₁ ρ₂ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) η)) ≪≫
        relClass εV ρ₂ ρ₃ (tensorLeftComp X s s').symm := by
  unfold whiskerLeftEquivUnit
  rw [relClass_trans εV ρ₀ ρ₁ ρ₃, relClass_trans εV ρ₁ ρ₂ ρ₃]

/-- Inverse data (counit) of the context `U ⊗ b : I⊗(I⊗I) ⟶ I⊗(I⊗I)` (the first whisker of Φ2). -/
def ubCounit :
    (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≅
      𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  whiskerLeftEquivCounit (unitObj B) (braidUnit (unitObj B) (unitObj B)).symm

def ubUnit :
    𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅
      (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) :=
  whiskerLeftEquivUnit (unitObj B) (braidCounit (unitObj B) (unitObj B)).symm

/-- Inverse data of the context `a ⊙ (U ⊗ R_I) : (I⊗I)⊗I ⟶ I⊗I` (the right whisker of Φ2). -/
def phi2CtxCounit :
    (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≫
        ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≅
      𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
    (whiskerLeftEquivCounit (unitObj B) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).symm)

def phi2CtxUnit :
    𝟙 (unitObj B ⊗ unitObj B) ≅
      ((𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ assocInv (unitObj B) (unitObj B) (unitObj B)) ≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) :=
  compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm
    (whiskerLeftEquivUnit (unitObj B) (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm)

/-- **Φ2 is a double transport of the letter class of `η^{b⊗I}`**: Φ2 = `((U ⊗ b) ◁ (a• ◁ η^{b⊗I})) ▷ (a ⊙ (U ⊗ R_I))`; with references
`((U⊗b) ◁ (a• ◁ ρᵢ)) ▷ ctx ≪≫ κ` its summand is `tr_{U⊗b} (tr_{a•} (relClass εV ρ₁ ρ₂ η^{b⊗I}))` (`relClass_base_change`, `relClass_whiskerRight`,
`relClass_whiskerLeft` twice). -/
theorem phi2_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B}
    {V' : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ V)
    (ρ₂ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ V)
    (κ : ((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ V)) ≫
        (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) ρ₁))
          (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) ρ₂))
          (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B))
            (whiskerRightEquivUnit (braidUnit (unitObj B) (unitObj B)) (unitObj B))))
          (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)))) =
      autTransport ubCounit (autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B))
        (relClass εV ρ₁ ρ₂ (whiskerRightEquivUnit (braidUnit (unitObj B) (unitObj B)) (unitObj B)))) := by
  rw [relClass_base_change (compCounit (compCounit ubCounit (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) εV))
      phi2CtxCounit) phiCounit
      (compUnit (compUnit ubUnit (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) ηV)) phi2CtxUnit) κ,
    relClass_whiskerRight, relClass_whiskerLeft, relClass_whiskerLeft]

/-- **Φ9 is minus the transport of the letter class of `η^b`**: Φ9 = `(a• ⊙ (R_I ⊗ U)) ◁ (η^b)⁻¹`; with references `(a• ⊙ (R_I⊗U)) ◁ ρᵢ ≪≫ κ`,
its summand is `tr (relClass εV ρ₁ ρ₂ η^b)⁻¹` (`relClass_base_change`, `relClass_whiskerLeft`, `relClass_symm`). -/
theorem phi9_class {V : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B} {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : 𝟙 (unitObj B ⊗ unitObj B) ≅ V) (ρ₂ : braid (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B) ≅ V)
    (κ : (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫ V ≅
      𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ρ₂ ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ρ₁ ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))
          (braidUnit (unitObj B) (unitObj B)).symm) =
      autTransport (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) (phi'Counit (B := B)))
        (relClass εV ρ₁ ρ₂ (braidUnit (unitObj B) (unitObj B))).symm := by
  rw [relClass_base_change (compCounit (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) phi'Counit) εV) phiCounit
      (compUnit (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) phi'Unit) ηV) κ,
    relClass_whiskerLeft, relClass_symm]

/-- **Φ8 is minus the transport of the letter class of `b_{(R_I,U)}`**: Φ8 = `a• ◁ (b⁻¹_{(R_I,U)} ▷ b•)`; with references `a• ◁ (ρᵢ ▷ b•) ≪≫ κ`
its summand is `tr_{a•} (relClass εV ρ₁ ρ₂ b_{(R_I,U)})⁻¹` (`relClass_base_change`, `relClass_whiskerLeft`, `relClass_whiskerRight`, `relClass_symm`). -/
theorem phi8_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ braid (unitObj B) (unitObj B) ≅ V)
    (ρ₂ : braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≅ V)
    (κ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (V ≫ braidInv (unitObj B) (unitObj B)) ≅
      𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (whiskerRightIso ρ₂ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (whiskerRightIso ρ₁ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B))
          (whiskerRightIso (braidNat (runit (unitObj B)) (𝟙 (unitObj B))).symm (braidInv (unitObj B) (unitObj B)))) =
      autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B))
        (relClass εV ρ₁ ρ₂ (braidNat (runit (unitObj B)) (𝟙 (unitObj B)))).symm := by
  rw [relClass_base_change (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B))
      (compCounit εV (braidCounit (unitObj B) (unitObj B)))) phiCounit
      (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) (compUnit ηV (braidUnit (unitObj B) (unitObj B)))) κ,
    relClass_whiskerLeft, relClass_whiskerRight, relClass_symm]

/-- The unit of `phiCounit`'s inverse data: `𝟙 (I⊗I) ≅ (U ⊗ L•_I) ≫ (U ⊗ L_I)`. -/
def phiUnit :
    𝟙 (unitObj B ⊗ unitObj B) ≅ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :=
  whiskerLeftEquivUnit (unitObj B) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).symm

/-- Inverse data of `L_I ⊗ U : (I⊗I)⊗I ⟶ I⊗I` (counit), type-pinned. -/
def lunitUCounit :
    (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  whiskerRightEquivCounit (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).symm (unitObj B)

def lunitUUnit :
    𝟙 (unitObj B ⊗ unitObj B) ≅ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :=
  whiskerRightEquivUnit (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).symm (unitObj B)

/-- Inverse data of the context `b ⊗ U : (I⊗I)⊗I ⟶ (I⊗I)⊗I` (the first whisker of Φ'2). -/
def buCounit :
    (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  whiskerRightEquivCounit (braidUnit (unitObj B) (unitObj B)).symm (unitObj B)

def buUnit :
    𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅
      (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :=
  whiskerRightEquivUnit (braidCounit (unitObj B) (unitObj B)).symm (unitObj B)

/-- **Φ'2 is a double transport of the letter class of `η^{I⊗b}`** (the mirror of `phi2_class`): Φ'2 = `((b ⊗ U) ◁ (a ◁ η^{I⊗b})) ▷ (a• ⊙ (L_I ⊗ U))`. -/
theorem phi'2_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)}
    {V' : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ V)
    (ρ₂ : (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≅ V)
    (κ : ((braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (assoc (unitObj B) (unitObj B) (unitObj B) ≫ V)) ≫
        (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B))
        (whiskerRightIso (whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
          (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) ρ₁))
          (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
          (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) ρ₂))
          (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B))
          (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
            (whiskerLeftEquivUnit (unitObj B) (braidUnit (unitObj B) (unitObj B)))))
          (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)))) =
      autTransport buCounit (autTransport (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
        (relClass εV ρ₁ ρ₂ (whiskerLeftEquivUnit (unitObj B) (braidUnit (unitObj B) (unitObj B))))) := by
  rw [relClass_base_change (compCounit (compCounit buCounit (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm εV))
      (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) lunitUCounit)) phi'Counit
      (compUnit (compUnit buUnit (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm ηV))
        (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) lunitUUnit)) κ,
    relClass_whiskerRight, relClass_whiskerLeft, relClass_whiskerLeft]

/-- **Φ'9 is minus the transport of the letter class of `η^b`** (the mirror of `phi9_class`): Φ'9 = `(a ⊙ (U ⊗ L_I)) ◁ (η^b)⁻¹`. -/
theorem phi'9_class {V : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B} {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : 𝟙 (unitObj B ⊗ unitObj B) ≅ V) (ρ₂ : braid (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B) ≅ V)
    (κ : (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ≫ V ≅
      runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B))
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ρ₂ ≪≫ κ)
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) ρ₁ ≪≫ κ)
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)))
          (braidUnit (unitObj B) (unitObj B)).symm) =
      autTransport (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm (phiCounit (B := B)))
        (relClass εV ρ₁ ρ₂ (braidUnit (unitObj B) (unitObj B))).symm := by
  rw [relClass_base_change (compCounit (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm phiCounit) εV) phi'Counit
      (compUnit (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm phiUnit) ηV) κ,
    relClass_whiskerLeft, relClass_symm]

/-- **Φ'8 is minus the transport of the letter class of `b_{(U,L_I)}`** (the mirror of `phi8_class`): Φ'8 = `a ◁ (b⁻¹_{(U,L_I)} ▷ b•)`. -/
theorem phi'8_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≫ braid (unitObj B) (unitObj B) ≅ V)
    (ρ₂ : braid (unitObj B) (unitObj B ⊗ unitObj B) ≫ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅ V)
    (κ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (V ≫ braidInv (unitObj B) (unitObj B)) ≅
      runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B))
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) (whiskerRightIso ρ₂ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) (whiskerRightIso ρ₁ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B))
          (whiskerRightIso (braidNat (𝟙 (unitObj B)) (lunit (unitObj B))).symm (braidInv (unitObj B) (unitObj B)))) =
      autTransport (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
        (relClass εV ρ₁ ρ₂ (braidNat (𝟙 (unitObj B)) (lunit (unitObj B)))).symm := by
  rw [relClass_base_change (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
      (compCounit εV (braidCounit (unitObj B) (unitObj B)))) phi'Counit
      (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm (compUnit ηV (braidUnit (unitObj B) (unitObj B)))) κ,
    relClass_whiskerLeft, relClass_whiskerRight, relClass_symm]

/-! ### The (W)-level braiding letters R2 = `R_b⁻¹ ▷ R_I` and R6 = `R_b ▷ L_I` -/

/-- Inverse data of `R_I : I ⊗ I ⟶ I` (counit, type-pinned) and `L_I`. -/
def runitICounit : runit (unitObj B) ≫ runitInv (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B) :=
  (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).symm
def runitIUnit : 𝟙 (unitObj B) ≅ runitInv (unitObj B) ≫ runit (unitObj B) :=
  (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm
def lunitICounit : lunit (unitObj B) ≫ lunitInv (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B) :=
  (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B)).symm
def lunitIUnit : 𝟙 (unitObj B) ≅ lunitInv (unitObj B) ≫ lunit (unitObj B) :=
  (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B)).symm

/-- **R2 is minus the letter class of `R_b`**: with references `ρᵢ ▷ R_I ≪≫ κ` (`ρ₁ : (b ⊗ U) ⊙ R_{I⊗I} ≅ V`, `ρ₂ : R_{I⊗I} ⊙ b ≅ V`), the summand
`R_b⁻¹ ▷ R_I` of `braidUnitAgreeW_ledger` is `(relClass εV ρ₁ ρ₂ R_b)⁻¹` (no transport: the whiskering is on the right). -/
theorem wR2_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B) ≅ V)
    (κ : V ≫ runit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₂ (runit (unitObj B)) ≪≫ κ) (whiskerRightIso ρ₁ (runit (unitObj B)) ≪≫ κ)
        (whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))).symm (runit (unitObj B))) =
      (relClass εV ρ₁ ρ₂ (runitNat (braid (unitObj B) (unitObj B)))).symm := by
  rw [relClass_base_change (compCounit εV runitICounit) wCounit (compUnit ηV runitIUnit) κ, relClass_whiskerRight,
    relClass_symm]

/-- **R6 is the letter class of `R_b`**: with references `ρᵢ ▷ L_I ≪≫ κ`, the summand `R_b ▷ L_I` is `relClass εV ρ₁ ρ₂ R_b`. -/
theorem wR6_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B) ≅ V)
    (κ : V ≫ lunit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₁ (lunit (unitObj B)) ≪≫ κ) (whiskerRightIso ρ₂ (lunit (unitObj B)) ≪≫ κ)
        (whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))) (lunit (unitObj B))) =
      relClass εV ρ₁ ρ₂ (runitNat (braid (unitObj B) (unitObj B))) := by
  rw [relClass_base_change (compCounit εV lunitICounit) wCounit (compUnit ηV lunitIUnit) κ, relClass_whiskerRight]

/-! ### Cancellations in class form: the triangle identity of an adjoint equivalence -/

/-- **The left triangle in class form**: for an adjoint equivalence `e ⊣ e'` (unit `η`, counit `ε`, left triangle `η ▷ e ⊗≫ e ◁ ε = λ ≫ ρ⁻¹`),
a base `V` of `B(X, Y)` with reference `ρ_e : e ≅ V`, and any reference `ρ_X` of the middle word `(e ⊙ e') ⊙ e`:
`cl(η ▷ e) + cl(e ◁ ε) = 0` (the structural pieces referenced by `γ⁻¹ ≪≫ ρ`). The relation that cancels the `η^b`-letters (Φ2, Φ9, Φ'2, Φ'9)
against the `ε^b`-pieces of `R_{b•}`, `L_{b•}` (`runitNat_braidInv_class`, `lunitNat_braidInv_class`) once the references are shared. -/
theorem relClass_leftTriangle {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {e : X ⟶ Y} {e' : Y ⟶ X}
    (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y) (hLT : leftZigzag η.hom ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {V : X ⟶ Y} {V' : Y ⟶ X} (εV : V ≫ V' ≅ 𝟙 X) (ρe : e ≅ V) (ρX : (e ≫ e') ≫ e ≅ V) :
    relClass εV ((λ_ e).symm.symm ≪≫ ρe) ρX (whiskerRightIso η e) ≪≫
        relClass εV ((α_ e e' e).symm ≪≫ ρX) (ρ_ e ≪≫ ρe) (whiskerLeftIso e ε) = Iso.refl (𝟙 X) := by
  have hiso : (λ_ e).symm ≪≫ whiskerRightIso η e ≪≫ α_ e e' e ≪≫ whiskerLeftIso e ε ≪≫ ρ_ e = Iso.refl e := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom]
    calc (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom
        = (λ_ e).inv ≫ leftZigzag η.hom ε.hom ≫ (ρ_ e).hom := by
          unfold leftZigzag
          bicategory
      _ = 𝟙 e := by
          rw [hLT]
          simp
  have h0 := relClass_refl εV ρe
  rw [← hiso] at h0
  rw [relClass_trans εV _ ((λ_ e).symm.symm ≪≫ ρe) _, relClass_glue, Iso.refl_trans,
    relClass_trans εV _ ρX _, relClass_trans εV _ ((α_ e e' e).symm ≪≫ ρX) _, relClass_glue, Iso.refl_trans,
    relClass_trans εV _ (ρ_ e ≪≫ ρe) _] at h0
  have hlast : relClass εV (ρ_ e ≪≫ ρe) ρe (ρ_ e) = Iso.refl (𝟙 X) := by
    unfold relClass
    rw [← autClass_refl εV]
    congr 1
    ext
    simp
  rw [hlast, Iso.trans_refl] at h0
  exact h0

/-! ### The shared names: Φ3 = `(sHat ρSS ρST)⁻¹`, Φ'3 = `(rHat ρRS ρRT)⁻¹` (BL's `HexagonClassesAtUnit`), and the braiding triangle -/

/-- `phi3_class` with BL's name: the Φ3 summand is `(sHat ρSS ρST)⁻¹` (`sHat ρSS ρST = relClass (assocCounit I I I) ρSS ρST (hexS I I I)` by
definition, `sHat_eq`). With the canonical references, `(sHatOf β b₂a)⁻¹`. -/
theorem phi3_class_sHat (ρSS : hexSSrc (unitObj B) (unitObj B) (unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))
    (ρST : hexSTgt (unitObj B) (unitObj B) (unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B))
    (κ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ phi3Ctx (B := B) ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B)) (whiskerRightIso ρST (phi3Ctx (B := B)) ≪≫ κ) (whiskerRightIso ρSS (phi3Ctx (B := B)) ≪≫ κ)
        (whiskerRightIso (hexS (unitObj B) (unitObj B) (unitObj B)).symm (phi3Ctx (B := B))) =
      (sHat ρSS ρST).symm :=
  phi3_class ρSS ρST κ

/-- `phi'3_class` with BL's name: the Φ'3 summand is `(rHat ρRS ρRT)⁻¹` (`rHat_eq`). With the canonical references, `(rHatOf β b₂'ā)⁻¹`. -/
theorem phi'3_class_rHat (ρRS : hexRSrc (unitObj B) (unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
    (ρRT : hexRTgt (unitObj B) (unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
    (κ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ phi'3Ctx (B := B) ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B)) (whiskerRightIso ρRT (phi'3Ctx (B := B)) ≪≫ κ) (whiskerRightIso ρRS (phi'3Ctx (B := B)) ≪≫ κ)
        (whiskerRightIso (hexR (unitObj B) (unitObj B) (unitObj B)).symm (phi'3Ctx (B := B))) =
      (rHat ρRS ρRT).symm :=
  phi'3_class ρRS ρRT κ

/-- **The triangle of `b ⊣ b•` in class form**: `cl(η^b ▷ b) + cl(b ◁ ε^b) = 0` (`relClass_leftTriangle` at the component adjoint equivalence
`(braidEquiv B).app (I, I)`), for any base of `B(I⊗I, I⊗I)` with reference `ρ_b : b ≅ V` and any reference `ρ_X` of `(b ⊙ b•) ⊙ b`. -/
theorem braid_leftTriangle_class {V : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B} {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    (εV : V ≫ V' ≅ 𝟙 _) (ρb : braid (unitObj B) (unitObj B) ≅ V)
    (ρX : (braid (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B)) ≫ braid (unitObj B) (unitObj B) ≅ V) :
    relClass εV ((λ_ (braid (unitObj B) (unitObj B))).symm.symm ≪≫ ρb) ρX
          (whiskerRightIso (braidUnit (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))) ≪≫
        relClass εV ((α_ (braid (unitObj B) (unitObj B)) (braidInv (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).symm ≪≫ ρX)
          (ρ_ (braid (unitObj B) (unitObj B)) ≪≫ ρb) (whiskerLeftIso (braid (unitObj B) (unitObj B)) (braidCounit (unitObj B) (unitObj B))) =
      Iso.refl (𝟙 (unitObj B ⊗ unitObj B)) :=
  relClass_leftTriangle (braidUnit (unitObj B) (unitObj B)) (braidCounit (unitObj B) (unitObj B))
    ((braidEquiv B).app (unitObj B, unitObj B)).left_triangle_hom εV ρb ρX

/-! ### Cancellations in additive form (`AutClassAbel`: `Aut(𝟙 X)` is an additive abelian group, `abel` does the bookkeeping) -/

open scoped Cattrace.Bicategory.AutId in
/-- **R2 + R6 = 0 with shared references**: the two occurrences of `R_b` in `wR` (`R_b⁻¹ ▷ R_I` and `R_b ▷ L_I`), read with the same letter-level
references `ρ₁ ρ₂` (any base changes `κ κ'`), cancel: `wR2_class`, `wR6_class`. -/
theorem wR2_add_wR6 {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B) ≅ V)
    (κ : V ≫ runit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (κ' : V ≫ lunit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₂ (runit (unitObj B)) ≪≫ κ) (whiskerRightIso ρ₁ (runit (unitObj B)) ≪≫ κ)
        (whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))).symm (runit (unitObj B))) +
      relClass (wCounit (B := B)) (whiskerRightIso ρ₁ (lunit (unitObj B)) ≪≫ κ') (whiskerRightIso ρ₂ (lunit (unitObj B)) ≪≫ κ')
        (whiskerRightIso (runitNat (braid (unitObj B) (unitObj B))) (lunit (unitObj B))) = 0 := by
  rw [wR2_class εV ηV ρ₁ ρ₂ κ, wR6_class εV ηV ρ₁ ρ₂ κ', AutId.symm_eq_neg]
  abel

open scoped Cattrace.Bicategory.AutId in
/-- **`cl(η^b ▷ b) = −cl(b ◁ ε^b)`** (the braiding triangle `braid_leftTriangle_class` in additive form): the `η^b`-letters are minus the
`ε^b`-letters once their references are shared. -/
theorem braid_eta_class_eq_neg_eps_class {V : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ρb : braid (unitObj B) (unitObj B) ≅ V)
    (ρX : (braid (unitObj B) (unitObj B) ≫ braidInv (unitObj B) (unitObj B)) ≫ braid (unitObj B) (unitObj B) ≅ V) :
    relClass εV ((λ_ (braid (unitObj B) (unitObj B))).symm.symm ≪≫ ρb) ρX
        (whiskerRightIso (braidUnit (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))) =
      -relClass εV ((α_ (braid (unitObj B) (unitObj B)) (braidInv (unitObj B) (unitObj B)) (braid (unitObj B) (unitObj B))).symm ≪≫ ρX)
        (ρ_ (braid (unitObj B) (unitObj B)) ≪≫ ρb) (whiskerLeftIso (braid (unitObj B) (unitObj B)) (braidCounit (unitObj B) (unitObj B))) := by
  have h := braid_leftTriangle_class εV ρb ρX
  rw [AutId.trans_eq_add, AutId.refl_eq_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### Self-reference: a letter referenced by itself has class 0 (the forced-reference recursion of the assembly) -/

/-- `cl(ρ⁻¹ ; θ ; (θ⁻¹ ; ρ)) = 0`: when the target word's reference is `θ⁻¹ ≪≫ ρ` (the letter itself), the letter's class is 0. -/
theorem relClass_self_tgt {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ : X ⟶ Y} (ρ : w₁ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε ρ (θ.symm ≪≫ ρ) θ = Iso.refl (𝟙 X) := by
  unfold relClass
  rw [← autClass_refl ε]
  congr 1
  ext
  simp

/-- The mirror: when the source word's reference is `θ ≪≫ ρ`, the class is 0. -/
theorem relClass_self_src {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ : X ⟶ Y} (ρ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε (θ ≪≫ ρ) ρ θ = Iso.refl (𝟙 X) := by
  unfold relClass
  rw [← autClass_refl ε]
  congr 1
  ext
  simp

open scoped Cattrace.Bicategory.AutId in
/-- The transport of an inverse is the inverse of the transport (`autTransport_neg` of `AutClassAbel` in `≪≫`/`symm` notation). -/
theorem autTransport_symm {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {T : X ⟶ Y} {T' : Y ⟶ X}
    (ε : T ≫ T' ≅ 𝟙 X) (u : 𝟙 Y ≅ 𝟙 Y) : autTransport ε u.symm = (autTransport ε u).symm := by
  rw [AutId.symm_eq_neg, AutId.symm_eq_neg]
  exact autTransport_neg ε u

/-! ### The monoidal letters of `Φ_I`, `Φ'_I` as transports of their letter classes: Φ4, Φ6 (`ρ_{I,I}`), Φ10 (`μ_{I,I}`), Φ'4, Φ'7 (`λ_{I,I}`), Φ'10 (`μ_{I,I}`) -/

/-- Inverse data of the context `b• ⊗ U : (I⊗I)⊗I ⟶ (I⊗I)⊗I` (counit `(b• ⊗ U) ⊙ (b ⊗ U) ≅ 𝟙`, unit). -/
def bInvUCounit :
    (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≅
      𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  whiskerRightEquivCounit (braidCounit (unitObj B) (unitObj B)) (unitObj B)
def bInvUUnit :
    𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅
      (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :=
  whiskerRightEquivUnit (braidUnit (unitObj B) (unitObj B)) (unitObj B)
/-- Inverse data of the context `U ⊗ b• : I⊗(I⊗I) ⟶ I⊗(I⊗I)`. -/
def ubInvCounit :
    (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≅
      𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  whiskerLeftEquivCounit (unitObj B) (braidCounit (unitObj B) (unitObj B))
def ubInvUnit :
    𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅
      (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) :=
  whiskerLeftEquivUnit (unitObj B) (braidUnit (unitObj B) (unitObj B))

/-- **Φ4 is minus the double transport of the letter class of `ρ_{I,I}`** (`rightTwoUnitor I I : R_{I⊗I} ≅ a ⊙ (U ⊗ R_I)`, letter references
`ρ₁ : R_{I⊗I} ≅ V`, `ρ₂ : a ⊙ (U ⊗ R_I) ≅ V`): Φ4 = `hexSSrc ◁ ((b• ⊗ U) ◁ ρ_{I,I}⁻¹)`, contexts `hexSSrc` then `b• ⊗ U`. -/
theorem phi4_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≅ V)
    (κ : hexSSrc (unitObj B) (unitObj B) (unitObj B) ≫ ((braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ V) ≅
      𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B))
          (whiskerLeftIso (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ρ₂) ≪≫ κ)
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B))
          (whiskerLeftIso (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ρ₁) ≪≫ κ)
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B))
          (whiskerLeftIso (braidInv (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) (unitObj B)).symm)) =
      (autTransport hexSSrcCounit (autTransport bInvUCounit (relClass εV ρ₁ ρ₂ (rightTwoUnitor (unitObj B) (unitObj B))))).symm := by
  rw [relClass_base_change (compCounit hexSSrcCounit (compCounit bInvUCounit εV)) phiCounit
      (compUnit hexSSrcUnit (compUnit bInvUUnit ηV)) κ,
    relClass_whiskerLeft, relClass_whiskerLeft, relClass_symm, autTransport_symm, autTransport_symm]

/-- **Φ6 is the transport of the letter class of `ρ_{I,I}`** along `hexSSrc`: Φ6 = `hexSSrc ◁ (ρ_{I,I} ▷ b•)`. -/
theorem phi6_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (unitObj B ⊗ unitObj B) ≅ V)
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≅ V)
    (κ : hexSSrc (unitObj B) (unitObj B) (unitObj B) ≫ (V ≫ braidInv (unitObj B) (unitObj B)) ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B)) (whiskerRightIso ρ₁ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B)) (whiskerRightIso ρ₂ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) (unitObj B))
          (whiskerRightIso (rightTwoUnitor (unitObj B) (unitObj B)) (braidInv (unitObj B) (unitObj B)))) =
      autTransport hexSSrcCounit (relClass εV ρ₁ ρ₂ (rightTwoUnitor (unitObj B) (unitObj B))) := by
  rw [relClass_base_change (compCounit hexSSrcCounit (compCounit εV (braidCounit (unitObj B) (unitObj B)))) phiCounit
      (compUnit hexSSrcUnit (compUnit ηV (braidUnit (unitObj B) (unitObj B)))) κ,
    relClass_whiskerLeft, relClass_whiskerRight]

/-- **Φ10 is the transport along `a•` of the letter class of `μ_{I,I}`** (`middleTwoUnitor I I : R_I ⊗ U ≅ a ⊙ (U ⊗ L_I)`): Φ10 = `a• ◁ μ_{I,I}`. -/
theorem phi10_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (unitObj B) ⊗ₘ 𝟙 (unitObj B) ≅ V)
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≅ V)
    (κ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ V ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B)) (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) ρ₁ ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) ρ₂ ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (middleTwoUnitor (unitObj B) (unitObj B))) =
      autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B)) (relClass εV ρ₁ ρ₂ (middleTwoUnitor (unitObj B) (unitObj B))) := by
  rw [relClass_base_change (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) εV) phiCounit
      (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) ηV) κ, relClass_whiskerLeft]

/-- **Φ'4 is the triple transport of the letter class of `λ_{I,I}`** (`leftTwoUnitor I I : L_I ⊗ U ≅ a ⊙ L_{I⊗I}`): Φ'4 =
`hexRSrc ◁ ((U ⊗ b•) ◁ (a• ◁ λ_{I,I}))`, contexts `hexRSrc`, `U ⊗ b•`, `a•`. -/
theorem phi'4_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B) ≅ V)
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ lunit (unitObj B ⊗ unitObj B) ≅ V)
    (κ : hexRSrc (unitObj B) (unitObj B) (unitObj B) ≫
        ((𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B)) ≫ (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ V)) ≅
      runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B))
        (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B))
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) ρ₁)) ≪≫ κ)
        (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B))
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) ρ₂)) ≪≫ κ)
        (whiskerLeftIso (hexRSrc (unitObj B) (unitObj B) (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braidInv (unitObj B) (unitObj B))
          (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B)) (leftTwoUnitor (unitObj B) (unitObj B))))) =
      autTransport hexRSrcCounit (autTransport ubInvCounit (autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B))
        (relClass εV ρ₁ ρ₂ (leftTwoUnitor (unitObj B) (unitObj B))))) := by
  rw [relClass_base_change (compCounit hexRSrcCounit (compCounit ubInvCounit
      (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) εV))) phi'Counit
      (compUnit hexRSrcUnit (compUnit ubInvUnit (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) ηV))) κ,
    relClass_whiskerLeft, relClass_whiskerLeft, relClass_whiskerLeft]

/-- **Φ'7 is minus the transport along `a ⊙ b_{I,I⊗I}` of the letter class of `λ_{I,I}`**: Φ'7 = `(a ⊙ b₂') ◁ (λ_{I,I}⁻¹ ▷ b•)`. -/
theorem phi'7_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B) ≅ V)
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ lunit (unitObj B ⊗ unitObj B) ≅ V)
    (κ : (assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B)) ≫ (V ≫ braidInv (unitObj B) (unitObj B)) ≅
      runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B))
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B))
          (whiskerRightIso ρ₂ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B))
          (whiskerRightIso ρ₁ (braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B) (unitObj B ⊗ unitObj B))
          (whiskerRightIso (leftTwoUnitor (unitObj B) (unitObj B)).symm (braidInv (unitObj B) (unitObj B)))) =
      (autTransport (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm (braidUnit (unitObj B) (unitObj B ⊗ unitObj B)).symm)
        (relClass εV ρ₁ ρ₂ (leftTwoUnitor (unitObj B) (unitObj B)))).symm := by
  rw [relClass_base_change (compCounit (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
      (braidUnit (unitObj B) (unitObj B ⊗ unitObj B)).symm) (compCounit εV (braidCounit (unitObj B) (unitObj B)))) phi'Counit
      (compUnit (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm (braidCounit (unitObj B) (unitObj B ⊗ unitObj B)).symm)
        (compUnit ηV (braidUnit (unitObj B) (unitObj B)))) κ,
    relClass_whiskerLeft, relClass_whiskerRight, relClass_symm, autTransport_symm]

/-- **Φ'10 is minus the letter class of `μ_{I,I}`** (no context, no whisker: a base change to `R_I ⊗ U`). -/
theorem phi'10_class {V : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B}
    {V' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (unitObj B) ⊗ₘ 𝟙 (unitObj B) ≅ V)
    (ρ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≅ V)
    (κ : V ≅ runit (unitObj B) ⊗ₘ 𝟙 (unitObj B)) :
    relClass (phi'Counit (B := B)) (ρ₂ ≪≫ κ) (ρ₁ ≪≫ κ) (middleTwoUnitor (unitObj B) (unitObj B)).symm =
      (relClass εV ρ₁ ρ₂ (middleTwoUnitor (unitObj B) (unitObj B))).symm := by
  rw [relClass_base_change εV phi'Counit ηV κ, relClass_symm]

/-! ### The canonical transports, and every context of the ledgers identified with its canonical one (BU's `ContextIsos`) -/

/-- `tr_a : Aut(𝟙 (I⊗(I⊗I))) → Aut(𝟙 ((I⊗I)⊗I))`, the canonical transport along `a` (counit `(η^a)⁻¹ : a ⊙ a• ≅ 𝟙`). -/
def trA (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B))) :
    𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  autTransport (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm u
/-- `tr_{a•} : Aut(𝟙 ((I⊗I)⊗I)) → Aut(𝟙 (I⊗(I⊗I)))` (counit `ε^a : a• ⊙ a ≅ 𝟙`). -/
def trAInv (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B)) :
    𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B)) u
/-- Inverse data of `R_{I⊗I} : (I⊗I)⊗I ⟶ I⊗I` and `L_{I⊗I} : I⊗(I⊗I) ⟶ I⊗I` (type-pinned, so that `compCounit`/`rw` see the plain objects). -/
def runitIICounit : runit (unitObj B ⊗ unitObj B) ≫ runitInv (unitObj B ⊗ unitObj B) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B ⊗ unitObj B)).symm
def runitIIUnit : 𝟙 (unitObj B ⊗ unitObj B) ≅ runitInv (unitObj B ⊗ unitObj B) ≫ runit (unitObj B ⊗ unitObj B) :=
  (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B ⊗ unitObj B)).symm
def lunitIICounit : lunit (unitObj B ⊗ unitObj B) ≫ lunitInv (unitObj B ⊗ unitObj B) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ unitObj B)).symm
def lunitIIUnit : 𝟙 (unitObj B ⊗ unitObj B) ≅ lunitInv (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B ⊗ unitObj B) :=
  (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ unitObj B)).symm

/-- `tr_{R_{I⊗I}} : Aut(𝟙 (I⊗I)) → Aut(𝟙 ((I⊗I)⊗I))` (the transport of `relClass_tensorRightUnit`, `trR_eq`). -/
def trR (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) :
    𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) :=
  autTransport runitIICounit u
/-- `tr_{L_{I⊗I}} : Aut(𝟙 (I⊗I)) → Aut(𝟙 (I⊗(I⊗I)))` (the transport of `relClass_tensorLeftUnit`, `trL_eq`). -/
def trL (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) :
    𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  autTransport lunitIICounit u

/-- The transport of `relClass_tensorRightUnit` at `X = I ⊗ I` is `trR`. -/
theorem trR_eq (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) :
    autTransport (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B ⊗ unitObj B)).symm u = trR u := rfl
/-- The transport of `relClass_tensorLeftUnit` at `X = I ⊗ I` is `trL`. -/
theorem trL_eq (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) :
    autTransport (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ unitObj B)).symm u = trL u := rfl

section Contexts

/-- E1: the transport along `U ⊗ b` is the identity (`trivUb β`). -/
theorem autTransport_ub (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) : autTransport (ubCounit (B := B)) u = u :=
  autTransport_eq_self_of_iso_id ubCounit ubUnit (Shuffle22.trivUb β) u
/-- E2: along `b ⊗ U` (`trivbU β`). -/
theorem autTransport_bu (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) : autTransport (buCounit (B := B)) u = u :=
  autTransport_eq_self_of_iso_id buCounit buUnit (Shuffle22.trivbU β) u
/-- E3: along `b• ⊗ U` (`trivbInvU β`). -/
theorem autTransport_bInvU (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) : autTransport (bInvUCounit (B := B)) u = u :=
  autTransport_eq_self_of_iso_id bInvUCounit bInvUUnit (trivbInvU β) u
/-- E4: along `U ⊗ b•` (`trivUbInv β`). -/
theorem autTransport_ubInv (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) : autTransport (ubInvCounit (B := B)) u = u :=
  autTransport_eq_self_of_iso_id ubInvCounit ubInvUnit (trivUbInv β) u
/-- E6: along `a ⊙ b_{I,I⊗I}` (the context of Φ'7; `assocBraid₂'Triv b₂'ā`). -/
theorem autTransport_aBraid₂' (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm
      (braidUnit (unitObj B) (unitObj B ⊗ unitObj B)).symm) u = u :=
  autTransport_eq_self_of_iso_id _ (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm
    (braidCounit (unitObj B) (unitObj B ⊗ unitObj B)).symm) (assocBraid₂'Triv b₂'ā) u
/-- E7: along `hexRSrc ⊙ (U ⊗ b•) ⊙ a•` (the context of Φ'4; `ctxE7 β b₂'ā`, left-nested as `autTransport_comp` merges). -/
theorem autTransport_E7 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport hexRSrcCounit (autTransport ubInvCounit (autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B)) u)) = u := by
  rw [← autTransport_comp, ← autTransport_comp]
  exact autTransport_eq_self_of_iso_id _ (compUnit (compUnit hexRSrcUnit ubInvUnit) (assocUnit (unitObj B) (unitObj B) (unitObj B)))
    (ctxE7 β b₂'ā) u
/-- E9: `tr_a ∘ tr_{a•} = id`. -/
theorem trA_trAInv (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) : trA (trAInv u) = u := by
  unfold trA trAInv
  rw [← autTransport_comp]
  exact autTransport_eq_self_of_iso_id _ (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm
    (assocUnit (unitObj B) (unitObj B) (unitObj B))) (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm u
/-- E9': `tr_{a•} ∘ tr_a = id`. -/
theorem trAInv_trA (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) : trAInv (trA u) = u := by
  unfold trA trAInv
  rw [← autTransport_comp]
  exact autTransport_eq_self_of_iso_id _ (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B))
    (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm) (assocCounit (unitObj B) (unitObj B) (unitObj B)) u
/-- A1: Φ2's double context `(U ⊗ b) ⊙ a•` is `tr_{a•}` (`ctxA1 β`). -/
theorem autTransport_A1 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport ubCounit (autTransport (assocCounit (unitObj B) (unitObj B) (unitObj B)) u) = trAInv u := by
  unfold trAInv
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit ubUnit (assocUnit (unitObj B) (unitObj B) (unitObj B))) (ctxA1 β) u
/-- A2: Φ4's / the `R̂_b`-piece's context `hexSSrc ⊙ (b• ⊗ U)` is `tr_{a•}` (`ctxA2 β b₂a`). -/
theorem autTransport_A2 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport hexSSrcCounit (autTransport bInvUCounit u) = trAInv u := by
  unfold trAInv
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit hexSSrcUnit bInvUUnit) (ctxA2 β b₂a) u
/-- A3: `hexSSrc` is `tr_{a•}` (`refSSrc b₂a`). -/
theorem autTransport_A3 (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 _) : autTransport hexSSrcCounit u = trAInv u :=
  autTransport_eq_of_iso _ _ hexSSrcUnit (refSSrc b₂a) u
/-- B1: Φ'2's double context `(b ⊗ U) ⊙ a` is `tr_a` (`ctxB1 β`). -/
theorem autTransport_B1 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) :
    autTransport buCounit (autTransport (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm u) = trA u := by
  unfold trA
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit buUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm) (ctxB1 β) u
/-- B2: `hexRSrc ⊙ (U ⊗ b•)` is `tr_a` (`ctxB2 β b₂'ā`). -/
theorem autTransport_B2 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) :
    autTransport hexRSrcCounit (autTransport ubInvCounit u) = trA u := by
  unfold trA
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit hexRSrcUnit ubInvUnit) (ctxB2 β b₂'ā) u
/-- B3: `hexRSrc` is `tr_a` (`refRSrc b₂'ā`). -/
theorem autTransport_B3 (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) : autTransport hexRSrcCounit u = trA u :=
  autTransport_eq_of_iso _ _ hexRSrcUnit (refRSrc b₂'ā) u
/-- C1: Φ9's context `a• ⊙ (R_I ⊗ U)` is `tr_{L_{I⊗I}}` (`assocInvRunitTensorUnit`; monoidal only). -/
theorem autTransport_C1 (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) (phi'Counit (B := B))) u = trL u :=
  autTransport_eq_of_iso _ lunitIICounit (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) phi'Unit) assocInvRunitTensorUnit u
/-- C2: the `η̂_b`-piece of Φ5, context `hexSSrc ⊙ ((b• ⊗ U) ⊙ R_{I⊗I})`, is `tr_{L_{I⊗I}}` (`ctxC2' β b₂a`). -/
theorem autTransport_C2 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport hexSSrcCounit (autTransport (compCounit bInvUCounit
      runitIICounit) u) = trL u := by
  unfold trL
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit hexSSrcUnit (compUnit bInvUUnit
    runitIIUnit)) (ctxC2' β b₂a) u
/-- C3: the `η̂_b`-piece of `L_{b•}` at its own level, context `(U ⊗ b•) ⊙ L_{I⊗I}`, is `tr_{L_{I⊗I}}` (`ctxC3 β`). -/
theorem autTransport_C3 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport (compCounit ubInvCounit lunitIICounit) u = trL u :=
  autTransport_eq_of_iso _ lunitIICounit (compUnit ubInvUnit lunitIIUnit) (ctxC3 β) u
/-- D1: Φ'9's context `a ⊙ (U ⊗ L_I)` is `tr_{R_{I⊗I}}` (`assocTensorLunit`; monoidal only). -/
theorem autTransport_D1 (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport (compCounit (assocUnit (unitObj B) (unitObj B) (unitObj B)).symm (phiCounit (B := B))) u = trR u :=
  autTransport_eq_of_iso _ runitIICounit (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm phiUnit) assocTensorLunit u
/-- D2: the `η̂_b`-piece of Φ'6, context `hexRSrc ⊙ ((U ⊗ b•) ⊙ L_{I⊗I})`, is `tr_{R_{I⊗I}}` (`ctxD2' β b₂'ā`). -/
theorem autTransport_D2 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (b₂'ā : braid (unitObj B) (unitObj B ⊗ unitObj B) ≅ assocInv (unitObj B) (unitObj B) (unitObj B)) (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport hexRSrcCounit (autTransport (compCounit ubInvCounit
      lunitIICounit) u) = trR u := by
  unfold trR
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit hexRSrcUnit (compUnit ubInvUnit
    lunitIIUnit)) (ctxD2' β b₂'ā) u
/-- D3: the `η̂_b`-piece of `R_{b•}` at its own level, context `(b• ⊗ U) ⊙ R_{I⊗I}`, is `tr_{R_{I⊗I}}` (`ctxD3 β`). -/
theorem autTransport_D3 (β : braid (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ unitObj B)) (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) :
    autTransport (compCounit bInvUCounit runitIICounit) u = trR u :=
  autTransport_eq_of_iso _ runitIICounit (compUnit bInvUUnit runitIIUnit) (ctxD3 β) u
/-- D4: `tr_a ∘ tr_{L_{I⊗I}} = tr_{R_{I⊗I}}` (`omegaI⁻¹ : a ⊙ L_{I⊗I} ≅ R_{I⊗I}`; monoidal only). -/
theorem trA_trL (u : 𝟙 (unitObj B ⊗ unitObj B) ≅ 𝟙 _) : trA (trL u) = trR u := by
  unfold trA trL trR
  rw [← autTransport_comp]
  exact autTransport_eq_of_iso _ _ (compUnit (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm lunitIIUnit) (omegaI (B := B)).symm u

end Contexts

/-! ### The forced-reference step, and the three `ε^a`-letters of `Φ_I` (Φ1, Φ7, Φ11) as named classes -/

/-- **The forced-reference step**: a letter lemma `∀ κ, relClass ε (X' ≪≫ κ) (Y' ≪≫ κ) θ = c` (shapes `X' : w₁ ≅ W`, `Y' : w₂ ≅ W`, base
change `κ : W ≅ V`) applies to ANY reference `ρ : w₁ ≅ V` of the source word, with the forced reference `Y' ≪≫ (X'⁻¹ ≪≫ ρ)` of the target
word (PLAN §6–§7: the intermediate references of a chain telescope away, `relClass_trans`). -/
theorem relClass_forced {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ W : X ⟶ Y} (X' : w₁ ≅ W) (Y' : w₂ ≅ W) (θ : w₁ ≅ w₂) (c : 𝟙 X ≅ 𝟙 X)
    (h : ∀ κ : W ≅ V, relClass ε (X' ≪≫ κ) (Y' ≪≫ κ) θ = c) (ρ : w₁ ≅ V) :
    relClass ε ρ (Y' ≪≫ (X'.symm ≪≫ ρ)) θ = c := by
  have := h (X'.symm ≪≫ ρ)
  rwa [Iso.self_symm_id_assoc] at this

/-- Inverse data of `U ⊗ R_I : I⊗(I⊗I) ⟶ I⊗I` (type-pinned). -/
def uRCounit : (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) :=
  whiskerLeftEquivCounit (unitObj B) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)).symm
def uRUnit : 𝟙 (unitObj B ⊗ unitObj B) ≅ (𝟙 (unitObj B) ⊗ₘ runitInv (unitObj B)) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) :=
  whiskerLeftEquivUnit (unitObj B) (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (unitObj B)).symm

/-- **Φ1 is minus the transport along `U ⊗ b` of the letter class of `ε^a`** (`assocCounit I I I : a• ⊙ a ≅ 𝟙`, letter references
`ρ₁ : a• ⊙ a ≅ V`, `ρ₂ : 𝟙 ≅ V` to a base `V` of `B(I⊗(I⊗I), I⊗(I⊗I))`): Φ1 = `((U ⊗ b) ◁ (ε^a)⁻¹) ▷ (U ⊗ R_I)`. -/
theorem phi1_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)}
    {V' : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≅ V)
    (ρ₂ : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ V)
    (κ : ((𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ≫ V) ≫ (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≅
      𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ρ₂) (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B)) ρ₁) (𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) (unitObj B))
          (assocCounit (unitObj B) (unitObj B) (unitObj B)).symm) (𝟙 (unitObj B) ⊗ₘ runit (unitObj B))) =
      (autTransport ubCounit (relClass εV ρ₁ ρ₂ (assocCounit (unitObj B) (unitObj B) (unitObj B)))).symm := by
  rw [relClass_base_change (compCounit (compCounit ubCounit εV) uRCounit) phiCounit (compUnit (compUnit ubUnit ηV) uRUnit) κ,
    relClass_whiskerRight, relClass_whiskerLeft, relClass_symm, autTransport_symm]

/-- **Φ7 is the transport along `a• ⊙ b_{I⊗I,I}` of the letter class of `ε^a`**: Φ7 = `(a• ⊙ b₂) ◁ (ε^a ▷ ((U ⊗ R_I) ⊙ b•))`. -/
theorem phi7_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)}
    {V' : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≅ V)
    (ρ₂ : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ V)
    (κ : (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B)) ≫
        (V ≫ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) (unitObj B))) ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B))
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B))
          (whiskerRightIso ρ₁ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B))
          (whiskerRightIso ρ₂ ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) (unitObj B))) ≪≫ κ)
        (whiskerLeftIso (assocInv (unitObj B) (unitObj B) (unitObj B) ≫ braid (unitObj B ⊗ unitObj B) (unitObj B))
          (whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B))
            ((𝟙 (unitObj B) ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) (unitObj B)))) =
      autTransport (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B)) (braidUnit (unitObj B ⊗ unitObj B) (unitObj B)).symm)
        (relClass εV ρ₁ ρ₂ (assocCounit (unitObj B) (unitObj B) (unitObj B))) := by
  rw [relClass_base_change (compCounit (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B))
      (braidUnit (unitObj B ⊗ unitObj B) (unitObj B)).symm) (compCounit εV (compCounit uRCounit (braidCounit (unitObj B) (unitObj B)))))
      phiCounit
      (compUnit (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B)) (braidCounit (unitObj B ⊗ unitObj B) (unitObj B)).symm)
        (compUnit ηV (compUnit uRUnit (braidUnit (unitObj B) (unitObj B))))) κ,
    relClass_whiskerLeft, relClass_whiskerRight]

/-- **Φ11 is the letter class of `ε^a`** (right whisker by `U ⊗ L_I`, base change only): Φ11 = `ε^a ▷ (U ⊗ L_I)`. -/
theorem phi11_class {V : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)}
    {V' : unitObj B ⊗ (unitObj B ⊗ unitObj B) ⟶ unitObj B ⊗ (unitObj B ⊗ unitObj B)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : assocInv (unitObj B) (unitObj B) (unitObj B) ≫ assoc (unitObj B) (unitObj B) (unitObj B) ≅ V)
    (ρ₂ : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ V)
    (κ : V ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≅ 𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) :
    relClass (phiCounit (B := B)) (whiskerRightIso ρ₁ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≪≫ κ)
        (whiskerRightIso ρ₂ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) ≪≫ κ)
        (whiskerRightIso (assocCounit (unitObj B) (unitObj B) (unitObj B)) (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B))) =
      relClass εV ρ₁ ρ₂ (assocCounit (unitObj B) (unitObj B) (unitObj B)) := by
  rw [relClass_base_change (compCounit εV phiCounit) phiCounit (compUnit ηV phiUnit) κ, relClass_whiskerRight]

/-- E5: the transport along `a• ⊙ b_{I⊗I,I}` (the context of Φ7) is the identity (`assocInvBraid₂Triv b₂a`). -/
theorem autTransport_aInvBraid₂ (b₂a : braid (unitObj B ⊗ unitObj B) (unitObj B) ≅ assoc (unitObj B) (unitObj B) (unitObj B))
    (u : 𝟙 (unitObj B ⊗ (unitObj B ⊗ unitObj B)) ≅ 𝟙 _) :
    autTransport (compCounit (assocCounit (unitObj B) (unitObj B) (unitObj B))
      (braidUnit (unitObj B ⊗ unitObj B) (unitObj B)).symm) u = u :=
  autTransport_eq_self_of_iso_id _ (compUnit (assocUnit (unitObj B) (unitObj B) (unitObj B))
    (braidCounit (unitObj B ⊗ unitObj B) (unitObj B)).symm) (assocInvBraid₂Triv b₂a) u

/-! ### `phi_total`: the Φ-chain with forced references — the sum of its eleven letter classes -/

section PhiTotal
local notation "I" => unitObj B

/-- **The Φ-chain summed with forced references.** Bases `V₁ : (I⊗I)⊗I ⟶ I⊗I`, `V₂ : I⊗(I⊗I) ⟶ I⊗(I⊗I)`, `V₃ : (I⊗I)⊗I ⟶ (I⊗I)⊗I`,
`V₄ : I⊗I ⟶ I⊗I` with inverse data; letter-level references `ρe` (`ε^a`), `ρh` (`η^{b⊗U}`), `ρSS ρST` (`S_{I,I,I}`), `ρρ` (`ρ_{I,I}`), `ρR` (`R_{b•}`),
`ρb` (`b_{(R_I,U)}`), `ρη` (`η^b`), `ρμ` (`μ_{I,I}`); a source reference `ρ₀` of `Φ_I`'s source word; and the eleven intermediate references
FORCED by the letters (`h₁ … h₁₁`, `relClass_forced`). Then `cl(ρ₀⁻¹ ; Φ_I ; (γ⁻¹ ; ρ₁₁))` is the sum of the eleven letter classes:
`−tr_{U⊗b}(ε̂_a) + tr_{U⊗b}(tr_{a•}(η̂^{b⊗U})) − ŝ − tr_{hexSSrc}(tr_{b•⊗U}(ρ̂)) + tr_{hexSSrc}(R̂_{b•}) + tr_{hexSSrc}(ρ̂) + tr_{a•⊙b₂}(ε̂_a) − tr_{a•}(b̂_{(R_I,U)})
− tr_{a•⊙(R_I⊗U)}(η̂_b) + tr_{a•}(μ̂) + ε̂_a` (each letter at its own references; the transports are identified with the canonical ones by
`autTransport_ub`, `autTransport_A1/A2/A3`, `autTransport_aInvBraid₂`, `autTransport_C1`). PLAN §7. -/
theorem phi_total
    {V₁ : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V₁' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (ε₁ : V₁ ≫ V₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ V₁' ≫ V₁)
    {V₂ : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)} {V₂' : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)} (ε₂ : V₂ ≫ V₂' ≅ 𝟙 _) (η₂ : 𝟙 _ ≅ V₂' ≫ V₂)
    {V₃ : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I} {V₃' : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I} (ε₃ : V₃ ≫ V₃' ≅ 𝟙 _) (η₃ : 𝟙 _ ≅ V₃' ≫ V₃)
    {V₄ : I ⊗ I ⟶ I ⊗ I} {V₄' : I ⊗ I ⟶ I ⊗ I} (ε₄ : V₄ ≫ V₄' ≅ 𝟙 _) (η₄ : 𝟙 _ ≅ V₄' ≫ V₄)
    (ρe₁ : assocInv I I I ≫ assoc I I I ≅ V₂) (ρe₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V₂)
    (ρh₁ : 𝟙 ((I ⊗ I) ⊗ I) ≅ V₃) (ρh₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (braidInv I I ⊗ₘ 𝟙 I) ≅ V₃)
    (ρSS : hexSSrc I I I ≅ assocInv I I I) (ρST : hexSTgt I I I ≅ assocInv I I I)
    (ρρ₁ : runit (I ⊗ I) ≅ V₁) (ρρ₂ : assoc I I I ≫ (𝟙 I ⊗ₘ runit I) ≅ V₁)
    (ρR₁ : (braidInv I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ V₁) (ρR₂ : runit (I ⊗ I) ≫ braidInv I I ≅ V₁)
    (ρb₁ : (runit I ⊗ₘ 𝟙 I) ≫ braid I I ≅ V₁) (ρb₂ : braid (I ⊗ I) I ≫ (𝟙 I ⊗ₘ runit I) ≅ V₁)
    (ρη₁ : 𝟙 (I ⊗ I) ≅ V₄) (ρη₂ : braid I I ≫ braidInv I I ≅ V₄)
    (ρμ₁ : runit I ⊗ₘ 𝟙 I ≅ V₁) (ρμ₂ : assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≅ V₁)
    (ρ₀ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I)
    (ρ₁ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₂ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₃ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₄ : _ ≅ 𝟙 I ⊗ₘ lunit I)
    (ρ₅ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₆ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₇ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₈ : _ ≅ 𝟙 I ⊗ₘ lunit I)
    (ρ₉ : _ ≅ 𝟙 I ⊗ₘ lunit I) (ρ₁₀ : _ ≅ 𝟙 I ⊗ₘ lunit I)
    (ρ₁₁ : 𝟙 (I ⊗ (I ⊗ I)) ≫ (𝟙 I ⊗ₘ lunit I) ≅ 𝟙 I ⊗ₘ lunit I)
    (h₁ : ρ₁ = whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) ρe₁) (𝟙 I ⊗ₘ runit I) ≪≫
      ((whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) ρe₂) (𝟙 I ⊗ₘ runit I)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₀)))
    (h₂ : ρ₂ = whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (whiskerLeftIso (assocInv I I I) ρh₂)) (assoc I I I ≫ (𝟙 I ⊗ₘ runit I)) ≪≫
      ((whiskerRightIso (whiskerLeftIso (𝟙 I ⊗ₘ braid I I) (whiskerLeftIso (assocInv I I I) ρh₁)) (assoc I I I ≫ (𝟙 I ⊗ₘ runit I))).symm ≪≫
        (BicategoricalCoherence.iso.symm ≪≫ ρ₁)))
    (h₃ : ρ₃ = whiskerRightIso ρSS (phi3Ctx (B := B)) ≪≫
      ((whiskerRightIso ρST (phi3Ctx (B := B))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₂)))
    (h₄ : ρ₄ = whiskerLeftIso (hexSSrc I I I) (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) ρρ₁) ≪≫
      ((whiskerLeftIso (hexSSrc I I I) (whiskerLeftIso (braidInv I I ⊗ₘ 𝟙 I) ρρ₂)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₃)))
    (h₅ : ρ₅ = whiskerLeftIso (hexSSrc I I I) ρR₂ ≪≫
      ((whiskerLeftIso (hexSSrc I I I) ρR₁).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₄)))
    (h₆ : ρ₆ = whiskerLeftIso (hexSSrc I I I) (whiskerRightIso ρρ₂ (braidInv I I)) ≪≫
      ((whiskerLeftIso (hexSSrc I I I) (whiskerRightIso ρρ₁ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₅)))
    (h₇ : ρ₇ = whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I) (whiskerRightIso ρe₂ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I)) ≪≫
      ((whiskerLeftIso (assocInv I I I ≫ braid (I ⊗ I) I) (whiskerRightIso ρe₁ ((𝟙 I ⊗ₘ runit I) ≫ braidInv I I))).symm ≪≫
        (BicategoricalCoherence.iso.symm ≪≫ ρ₆)))
    (h₈ : ρ₈ = whiskerLeftIso (assocInv I I I) (whiskerRightIso ρb₁ (braidInv I I)) ≪≫
      ((whiskerLeftIso (assocInv I I I) (whiskerRightIso ρb₂ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₇)))
    (h₉ : ρ₉ = whiskerLeftIso (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) ρη₁ ≪≫
      ((whiskerLeftIso (assocInv I I I ≫ (runit I ⊗ₘ 𝟙 I)) ρη₂).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₈)))
    (h₁₀ : ρ₁₀ = whiskerLeftIso (assocInv I I I) ρμ₂ ≪≫
      ((whiskerLeftIso (assocInv I I I) ρμ₁).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₉)))
    (h₁₁ : ρ₁₁ = whiskerRightIso ρe₂ (𝟙 I ⊗ₘ lunit I) ≪≫
      ((whiskerRightIso ρe₁ (𝟙 I ⊗ₘ lunit I)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₀))) :
    relClass (phiCounit (B := B)) ρ₀ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₁) (braidUnitUPhiIso I) =
      (autTransport ubCounit (relClass ε₂ ρe₁ ρe₂ (assocCounit I I I))).symm ≪≫
        autTransport ubCounit (autTransport (assocCounit I I I) (relClass ε₃ ρh₁ ρh₂ (whiskerRightEquivUnit (braidUnit I I) I))) ≪≫
        (sHat ρSS ρST).symm ≪≫
        (autTransport hexSSrcCounit (autTransport bInvUCounit (relClass ε₁ ρρ₁ ρρ₂ (rightTwoUnitor I I)))).symm ≪≫
        autTransport hexSSrcCounit (relClass ε₁ ρR₁ ρR₂ (runitNat (braidInv I I))) ≪≫
        autTransport hexSSrcCounit (relClass ε₁ ρρ₁ ρρ₂ (rightTwoUnitor I I)) ≪≫
        autTransport (compCounit (assocCounit I I I) (braidUnit (I ⊗ I) I).symm) (relClass ε₂ ρe₁ ρe₂ (assocCounit I I I)) ≪≫
        autTransport (assocCounit I I I) (relClass ε₁ ρb₁ ρb₂ (braidNat (runit I) (𝟙 I))).symm ≪≫
        autTransport (compCounit (assocCounit I I I) (phi'Counit (B := B))) (relClass ε₄ ρη₁ ρη₂ (braidUnit I I)).symm ≪≫
        autTransport (assocCounit I I I) (relClass ε₁ ρμ₁ ρμ₂ (middleTwoUnitor I I)) ≪≫
        relClass ε₂ ρe₁ ρe₂ (assocCounit I I I) := by
  rw [braidUnitUPhi_ledger ρ₀ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ ρ₇ ρ₈ ρ₉ ρ₁₀ ρ₁₁]
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  rw [relClass_forced phiCounit _ _ _ _ (phi1_class ε₂ η₂ ρe₁ ρe₂),
    relClass_forced phiCounit _ _ _ _ (phi2_class ε₃ η₃ ρh₁ ρh₂),
    relClass_forced phiCounit _ _ _ _ (phi3_class_sHat ρSS ρST),
    relClass_forced phiCounit _ _ _ _ (phi4_class ε₁ η₁ ρρ₁ ρρ₂),
    relClass_forced phiCounit _ _ _ _ (phi5_class ε₁ η₁ ρR₁ ρR₂),
    relClass_forced phiCounit _ _ _ _ (phi6_class ε₁ η₁ ρρ₁ ρρ₂),
    relClass_forced phiCounit _ _ _ _ (phi7_class ε₂ η₂ ρe₁ ρe₂),
    relClass_forced phiCounit _ _ _ _ (phi8_class ε₁ η₁ ρb₁ ρb₂),
    relClass_forced phiCounit _ _ _ _ (phi9_class ε₄ η₄ ρη₁ ρη₂),
    relClass_forced phiCounit _ _ _ _ (phi10_class ε₁ η₁ ρμ₁ ρμ₂),
    relClass_forced phiCounit _ _ _ _ (phi11_class ε₂ η₂ ρe₁ ρe₂)]

end PhiTotal

/-! ### `phi'_total`: the Φ'-chain with forced references — the sum of its ten letter classes -/

section PhiPrimeTotal
local notation "I" => unitObj B

/-- **Φ'1 is the transport along `b ⊗ U` of the letter class of `η^a`** (`assocUnit I I I : 𝟙 ≅ a ⊙ a•`, references `ρ₁ : 𝟙 ≅ V`, `ρ₂ : a ⊙ a• ≅ V`):
Φ'1 = `((b ⊗ U) ◁ η^a) ▷ (L_I ⊗ U)`. -/
theorem phi'1_class {V : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I} {V' : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : 𝟙 ((I ⊗ I) ⊗ I) ≅ V) (ρ₂ : assoc I I I ≫ assocInv I I I ≅ V)
    (κ : ((braid I I ⊗ₘ 𝟙 I) ≫ V) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I) :
    relClass (phi'Counit (B := B))
        (whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρ₁) (lunit I ⊗ₘ 𝟙 I) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρ₂) (lunit I ⊗ₘ 𝟙 I) ≪≫ κ)
        (whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (assocUnit I I I)) (lunit I ⊗ₘ 𝟙 I)) =
      autTransport buCounit (relClass εV ρ₁ ρ₂ (assocUnit I I I)) := by
  rw [relClass_base_change (compCounit (compCounit buCounit εV) lunitUCounit) phi'Counit (compUnit (compUnit buUnit ηV) lunitUUnit) κ,
    relClass_whiskerRight, relClass_whiskerLeft]

/-- **Φ'5 is the double transport along `hexRSrc ⊙ (U ⊗ b•)` of the letter class of `ε^a`**: Φ'5 = `hexRSrc ◁ ((U ⊗ b•) ◁ (ε^a ▷ L_{I⊗I}))`. -/
theorem phi'5_class {V : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)} {V' : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : assocInv I I I ≫ assoc I I I ≅ V) (ρ₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V)
    (κ : hexRSrc I I I ≫ ((𝟙 I ⊗ₘ braidInv I I) ≫ (V ≫ lunit (I ⊗ I))) ≅ runit I ⊗ₘ 𝟙 I) :
    relClass (phi'Counit (B := B))
        (whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso ρ₁ (lunit (I ⊗ I)))) ≪≫ κ)
        (whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso ρ₂ (lunit (I ⊗ I)))) ≪≫ κ)
        (whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso (assocCounit I I I) (lunit (I ⊗ I))))) =
      autTransport hexRSrcCounit (autTransport ubInvCounit (relClass εV ρ₁ ρ₂ (assocCounit I I I))) := by
  rw [relClass_base_change (compCounit hexRSrcCounit (compCounit ubInvCounit (compCounit εV lunitIICounit))) phi'Counit
      (compUnit hexRSrcUnit (compUnit ubInvUnit (compUnit ηV lunitIIUnit))) κ,
    relClass_whiskerLeft, relClass_whiskerLeft, relClass_whiskerRight]

/-- **The Φ'-chain summed with forced references** (the mirror of `phi_total`; bases `V₁ : (I⊗I)⊗I ⟶ I⊗I`, `V₂ : I⊗(I⊗I) ⟶ I⊗(I⊗I)`,
`V₃ : (I⊗I)⊗I ⟶ (I⊗I)⊗I`, `V₄ : I⊗I ⟶ I⊗I`, `V₅ : I⊗(I⊗I) ⟶ I⊗I`; letter references `ρa` (`η^a`), `ρh'` (`η^{U⊗b}`), `ρRS ρRT` (`R_{I,I,I}`),
`ρλ` (`λ_{I,I}`), `ρe` (`ε^a`), `ρL` (`L_{b•}`), `ρb'` (`b_{(U,L_I)}`), `ρη` (`η^b`), `ρμ` (`μ_{I,I}`)): `cl(ρ₀⁻¹ ; Φ'_I ; (γ⁻¹ ; ρ₁₀))` is
`tr_{b⊗U}(η̂_a) + tr_{b⊗U}(tr_a(η̂^{U⊗b})) − r̂ + tr_{hexRSrc}(tr_{U⊗b•}(tr_{a•}(λ̂))) + tr_{hexRSrc}(tr_{U⊗b•}(ε̂_a)) + tr_{hexRSrc}(L̂_{b•}) − tr_{a⊙b₂'}(λ̂)
− tr_a(b̂_{(U,L_I)}) − tr_{a⊙(U⊗L_I)}(η̂_b) − μ̂`. -/
theorem phi'_total
    {V₁ : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V₁' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (ε₁ : V₁ ≫ V₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ V₁' ≫ V₁)
    {V₂ : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)} {V₂' : I ⊗ (I ⊗ I) ⟶ I ⊗ (I ⊗ I)} (ε₂ : V₂ ≫ V₂' ≅ 𝟙 _) (η₂ : 𝟙 _ ≅ V₂' ≫ V₂)
    {V₃ : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I} {V₃' : (I ⊗ I) ⊗ I ⟶ (I ⊗ I) ⊗ I} (ε₃ : V₃ ≫ V₃' ≅ 𝟙 _) (η₃ : 𝟙 _ ≅ V₃' ≫ V₃)
    {V₄ : I ⊗ I ⟶ I ⊗ I} {V₄' : I ⊗ I ⟶ I ⊗ I} (ε₄ : V₄ ≫ V₄' ≅ 𝟙 _) (η₄ : 𝟙 _ ≅ V₄' ≫ V₄)
    {V₅ : I ⊗ (I ⊗ I) ⟶ I ⊗ I} {V₅' : I ⊗ I ⟶ I ⊗ (I ⊗ I)} (ε₅ : V₅ ≫ V₅' ≅ 𝟙 _) (η₅ : 𝟙 _ ≅ V₅' ≫ V₅)
    (ρa₁ : 𝟙 ((I ⊗ I) ⊗ I) ≅ V₃) (ρa₂ : assoc I I I ≫ assocInv I I I ≅ V₃)
    (ρh'₁ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V₂) (ρh'₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ braidInv I I) ≅ V₂)
    (ρRS : hexRSrc I I I ≅ assoc I I I) (ρRT : hexRTgt I I I ≅ assoc I I I)
    (ρla₁ : lunit I ⊗ₘ 𝟙 I ≅ V₁) (ρla₂ : assoc I I I ≫ lunit (I ⊗ I) ≅ V₁)
    (ρe₁ : assocInv I I I ≫ assoc I I I ≅ V₂) (ρe₂ : 𝟙 (I ⊗ (I ⊗ I)) ≅ V₂)
    (ρL₁ : (𝟙 I ⊗ₘ braidInv I I) ≫ lunit (I ⊗ I) ≅ V₅) (ρL₂ : lunit (I ⊗ I) ≫ braidInv I I ≅ V₅)
    (ρb'₁ : (𝟙 I ⊗ₘ lunit I) ≫ braid I I ≅ V₅) (ρb'₂ : braid I (I ⊗ I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ V₅)
    (ρη₁ : 𝟙 (I ⊗ I) ≅ V₄) (ρη₂ : braid I I ≫ braidInv I I ≅ V₄)
    (ρμ₁ : runit I ⊗ₘ 𝟙 I ≅ V₁) (ρμ₂ : assoc I I I ≫ (𝟙 I ⊗ₘ lunit I) ≅ V₁)
    (ρ₀ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I)
    (ρ₁ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₂ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₃ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₄ : _ ≅ runit I ⊗ₘ 𝟙 I)
    (ρ₅ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₆ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₇ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₈ : _ ≅ runit I ⊗ₘ 𝟙 I)
    (ρ₉ : _ ≅ runit I ⊗ₘ 𝟙 I) (ρ₁₀ : runit I ⊗ₘ 𝟙 I ≅ runit I ⊗ₘ 𝟙 I)
    (h₁ : ρ₁ = whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρa₂) (lunit I ⊗ₘ 𝟙 I) ≪≫
      ((whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρa₁) (lunit I ⊗ₘ 𝟙 I)).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₀)))
    (h₂ : ρ₂ = whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (whiskerLeftIso (assoc I I I) ρh'₂)) (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I)) ≪≫
      ((whiskerRightIso (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (whiskerLeftIso (assoc I I I) ρh'₁)) (assocInv I I I ≫ (lunit I ⊗ₘ 𝟙 I))).symm ≪≫
        (BicategoricalCoherence.iso.symm ≪≫ ρ₁)))
    (h₃ : ρ₃ = whiskerRightIso ρRS (phi'3Ctx (B := B)) ≪≫
      ((whiskerRightIso ρRT (phi'3Ctx (B := B))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₂)))
    (h₄ : ρ₄ = whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerLeftIso (assocInv I I I) ρla₂)) ≪≫
      ((whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerLeftIso (assocInv I I I) ρla₁))).symm ≪≫
        (BicategoricalCoherence.iso.symm ≪≫ ρ₃)))
    (h₅ : ρ₅ = whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso ρe₂ (lunit (I ⊗ I)))) ≪≫
      ((whiskerLeftIso (hexRSrc I I I) (whiskerLeftIso (𝟙 I ⊗ₘ braidInv I I) (whiskerRightIso ρe₁ (lunit (I ⊗ I))))).symm ≪≫
        (BicategoricalCoherence.iso.symm ≪≫ ρ₄)))
    (h₆ : ρ₆ = whiskerLeftIso (hexRSrc I I I) ρL₂ ≪≫
      ((whiskerLeftIso (hexRSrc I I I) ρL₁).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₅)))
    (h₇ : ρ₇ = whiskerLeftIso (assoc I I I ≫ braid I (I ⊗ I)) (whiskerRightIso ρla₁ (braidInv I I)) ≪≫
      ((whiskerLeftIso (assoc I I I ≫ braid I (I ⊗ I)) (whiskerRightIso ρla₂ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₆)))
    (h₈ : ρ₈ = whiskerLeftIso (assoc I I I) (whiskerRightIso ρb'₁ (braidInv I I)) ≪≫
      ((whiskerLeftIso (assoc I I I) (whiskerRightIso ρb'₂ (braidInv I I))).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₇)))
    (h₉ : ρ₉ = whiskerLeftIso (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ρη₁ ≪≫
      ((whiskerLeftIso (assoc I I I ≫ (𝟙 I ⊗ₘ lunit I)) ρη₂).symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₈)))
    (h₁₀ : ρ₁₀ = ρμ₁ ≪≫ (ρμ₂.symm ≪≫ (BicategoricalCoherence.iso.symm ≪≫ ρ₉))) :
    relClass (phi'Counit (B := B)) ρ₀ (BicategoricalCoherence.iso.symm ≪≫ ρ₁₀) (braidUnitZetaPhiIso I) =
      autTransport buCounit (relClass ε₃ ρa₁ ρa₂ (assocUnit I I I)) ≪≫
        autTransport buCounit (autTransport (assocUnit I I I).symm (relClass ε₂ ρh'₁ ρh'₂ (whiskerLeftEquivUnit I (braidUnit I I)))) ≪≫
        (rHat ρRS ρRT).symm ≪≫
        autTransport hexRSrcCounit (autTransport ubInvCounit (autTransport (assocCounit I I I) (relClass ε₁ ρla₁ ρla₂ (leftTwoUnitor I I)))) ≪≫
        autTransport hexRSrcCounit (autTransport ubInvCounit (relClass ε₂ ρe₁ ρe₂ (assocCounit I I I))) ≪≫
        autTransport hexRSrcCounit (relClass ε₅ ρL₁ ρL₂ (lunitNat (braidInv I I))) ≪≫
        (autTransport (compCounit (assocUnit I I I).symm (braidUnit I (I ⊗ I)).symm) (relClass ε₁ ρla₁ ρla₂ (leftTwoUnitor I I))).symm ≪≫
        autTransport (assocUnit I I I).symm (relClass ε₅ ρb'₁ ρb'₂ (braidNat (𝟙 I) (lunit I))).symm ≪≫
        autTransport (compCounit (assocUnit I I I).symm (phiCounit (B := B))) (relClass ε₄ ρη₁ ρη₂ (braidUnit I I)).symm ≪≫
        (relClass ε₁ ρμ₁ ρμ₂ (middleTwoUnitor I I)).symm := by
  rw [braidUnitZetaPhi_ledger ρ₀ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ ρ₇ ρ₈ ρ₉ ρ₁₀]
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  rw [relClass_forced phi'Counit _ _ _ _ (phi'1_class ε₃ η₃ ρa₁ ρa₂),
    relClass_forced phi'Counit _ _ _ _ (phi'2_class ε₂ η₂ ρh'₁ ρh'₂),
    relClass_forced phi'Counit _ _ _ _ (phi'3_class_rHat ρRS ρRT),
    relClass_forced phi'Counit _ _ _ _ (phi'4_class ε₁ η₁ ρla₁ ρla₂),
    relClass_forced phi'Counit _ _ _ _ (phi'5_class ε₂ η₂ ρe₁ ρe₂),
    relClass_forced phi'Counit _ _ _ _ (phi'6_class ε₅ η₅ ρL₁ ρL₂),
    relClass_forced phi'Counit _ _ _ _ (phi'7_class ε₁ η₁ ρla₁ ρla₂),
    relClass_forced phi'Counit _ _ _ _ (phi'8_class ε₅ η₅ ρb'₁ ρb'₂),
    relClass_forced phi'Counit _ _ _ _ (phi'9_class ε₄ η₄ ρη₁ ρη₂),
    relClass_forced phi'Counit _ _ _ _ (phi'10_class ε₁ η₁ ρμ₁ ρμ₂)]

end PhiPrimeTotal

/-! ### The Ψ-level: the letters of `a ◁ Ψ_I` and of `Ψ'_I` as classes, and `psi_total`, `psi'_total` (modular in the Φ-chain's total) -/

section PsiTotal
local notation "I" => unitObj B

/-- Ψ1: `a ◁ L⁻¹_{b⊙R_I}` is minus `tr_a` of the letter class of `L_{b⊙R_I}` (base `V : I⊗(I⊗I) ⟶ I`). -/
theorem psi1_class {V : I ⊗ (I ⊗ I) ⟶ I} {V' : I ⟶ I ⊗ (I ⊗ I)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≫ lunit I ≅ V) (ρ₂ : lunit (I ⊗ I) ≫ (braid I I ≫ runit I) ≅ V)
    (κ : assoc I I I ≫ V ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerLeftIso (assoc I I I) ρ₂ ≪≫ κ) (whiskerLeftIso (assoc I I I) ρ₁ ≪≫ κ)
        (whiskerLeftIso (assoc I I I) (lunitNat (braid I I ≫ runit I)).symm) =
      (trA (relClass εV ρ₁ ρ₂ (lunitNat (braid I I ≫ runit I)))).symm := by
  unfold trA
  rw [relClass_base_change (compCounit (assocUnit I I I).symm εV) wCounit (compUnit (assocCounit I I I).symm ηV) κ,
    relClass_whiskerLeft, relClass_symm, autTransport_symm]

/-- Ψ2: `a ◁ (χ ▷ L_I)` is `tr_a` of the letter class of the tensorator `χ = braidUnitUChi I` (base `V : I⊗(I⊗I) ⟶ I⊗I`). -/
theorem psi2_class {V : I ⊗ (I ⊗ I) ⟶ I ⊗ I} {V' : I ⊗ I ⟶ I ⊗ (I ⊗ I)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : 𝟙 I ⊗ₘ (braid I I ≫ runit I) ≅ V) (ρ₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ V)
    (κ : assoc I I I ≫ (V ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerLeftIso (assoc I I I) (whiskerRightIso ρ₁ (lunit I)) ≪≫ κ)
        (whiskerLeftIso (assoc I I I) (whiskerRightIso ρ₂ (lunit I)) ≪≫ κ)
        (whiskerLeftIso (assoc I I I) (whiskerRightIso (braidUnitUChi I) (lunit I))) =
      trA (relClass εV ρ₁ ρ₂ (braidUnitUChi I)) := by
  unfold trA
  rw [relClass_base_change (compCounit (assocUnit I I I).symm (compCounit εV lunitICounit)) wCounit
      (compUnit (assocCounit I I I).symm (compUnit ηV lunitIUnit)) κ,
    relClass_whiskerLeft, relClass_whiskerRight]

/-- Ψ3: `a ◁ (Φ_I ▷ L_I)` is `tr_a` of the class of `Φ_I` read with ANY references `ρ₀`, `ρend` of its two words (the hook for `phi_total`). -/
theorem psi3_class (ρ₀ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I) (ρend : 𝟙 I ⊗ₘ lunit I ≅ 𝟙 I ⊗ₘ lunit I)
    (κ : assoc I I I ≫ ((𝟙 I ⊗ₘ lunit I) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerLeftIso (assoc I I I) (whiskerRightIso ρ₀ (lunit I)) ≪≫ κ)
        (whiskerLeftIso (assoc I I I) (whiskerRightIso ρend (lunit I)) ≪≫ κ)
        (whiskerLeftIso (assoc I I I) (whiskerRightIso (braidUnitUPhiIso I) (lunit I))) =
      trA (relClass phiCounit ρ₀ ρend (braidUnitUPhiIso I)) := by
  unfold trA
  rw [relClass_base_change (compCounit (assocUnit I I I).symm (compCounit phiCounit lunitICounit)) wCounit
      (compUnit (assocCounit I I I).symm (compUnit phiUnit lunitIUnit)) κ,
    relClass_whiskerLeft, relClass_whiskerRight]

/-- Ψ4: `a ◁ L_{L_I}` is `tr_a` of the letter class of `L_{L_I}` (base `V : I⊗(I⊗I) ⟶ I`). -/
theorem psi4_class {V : I ⊗ (I ⊗ I) ⟶ I} {V' : I ⟶ I ⊗ (I ⊗ I)} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (𝟙 I ⊗ₘ lunit I) ≫ lunit I ≅ V) (ρ₂ : lunit (I ⊗ I) ≫ lunit I ≅ V)
    (κ : assoc I I I ≫ V ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerLeftIso (assoc I I I) ρ₁ ≪≫ κ) (whiskerLeftIso (assoc I I I) ρ₂ ≪≫ κ)
        (whiskerLeftIso (assoc I I I) (lunitNat (lunit I))) =
      trA (relClass εV ρ₁ ρ₂ (lunitNat (lunit I))) := by
  unfold trA
  rw [relClass_base_change (compCounit (assocUnit I I I).symm εV) wCounit (compUnit (assocCounit I I I).symm ηV) κ,
    relClass_whiskerLeft]

/-- **The Ψ-level summed with forced references, modular in the Φ-chain**: given `hΦ : cl(ρ₀Φ⁻¹ ; Φ_I ; ρendΦ) = cΦ` (`phi_total`), the letter
`L3 = a ◁ Ψ_I` of `braidUnitAgreeW_ledger`, read from any `ρ₂` to the forced `ρ₃`, is `−tr_a(L̂_{b⊙R_I}) + tr_a(χ̂) + tr_a(cΦ) + tr_a(L̂_{L_I})`. -/
theorem psi_total
    {V₆ : I ⊗ (I ⊗ I) ⟶ I} {V₆' : I ⟶ I ⊗ (I ⊗ I)} (ε₆ : V₆ ≫ V₆' ≅ 𝟙 _) (η₆ : 𝟙 _ ≅ V₆' ≫ V₆)
    {V₅ : I ⊗ (I ⊗ I) ⟶ I ⊗ I} {V₅' : I ⊗ I ⟶ I ⊗ (I ⊗ I)} (ε₅ : V₅ ≫ V₅' ≅ 𝟙 _) (η₅ : 𝟙 _ ≅ V₅' ≫ V₅)
    (ρLn₁ : (𝟙 I ⊗ₘ (braid I I ≫ runit I)) ≫ lunit I ≅ V₆) (ρLn₂ : lunit (I ⊗ I) ≫ (braid I I ≫ runit I) ≅ V₆)
    (ρχ₁ : 𝟙 I ⊗ₘ (braid I I ≫ runit I) ≅ V₅) (ρχ₂ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ V₅)
    (ρLL₁ : (𝟙 I ⊗ₘ lunit I) ≫ lunit I ≅ V₆) (ρLL₂ : lunit (I ⊗ I) ≫ lunit I ≅ V₆)
    (ρ₀Φ : (𝟙 I ⊗ₘ braid I I) ≫ (𝟙 I ⊗ₘ runit I) ≅ 𝟙 I ⊗ₘ lunit I) (ρendΦ : 𝟙 I ⊗ₘ lunit I ≅ 𝟙 I ⊗ₘ lunit I)
    (cΦ : 𝟙 (I ⊗ (I ⊗ I)) ≅ 𝟙 (I ⊗ (I ⊗ I))) (hΦ : relClass (phiCounit (B := B)) ρ₀Φ ρendΦ (braidUnitUPhiIso I) = cΦ)
    (ρ₂ : assoc I I I ≫ (lunit (I ⊗ I) ≫ (braid I I ≫ runit I)) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (τ₁ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (τ₂ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (τ₃ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (ρ₃ : assoc I I I ≫ (lunit (I ⊗ I) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (h₁ : τ₁ = whiskerLeftIso (assoc I I I) ρLn₁ ≪≫ ((whiskerLeftIso (assoc I I I) ρLn₂).symm ≪≫ ρ₂))
    (h₂ : τ₂ = whiskerLeftIso (assoc I I I) (whiskerRightIso ρχ₂ (lunit I)) ≪≫
      ((whiskerLeftIso (assoc I I I) (whiskerRightIso ρχ₁ (lunit I))).symm ≪≫ τ₁))
    (h₃ : τ₃ = whiskerLeftIso (assoc I I I) (whiskerRightIso ρendΦ (lunit I)) ≪≫
      ((whiskerLeftIso (assoc I I I) (whiskerRightIso ρ₀Φ (lunit I))).symm ≪≫ τ₂))
    (h₄ : ρ₃ = whiskerLeftIso (assoc I I I) ρLL₂ ≪≫ ((whiskerLeftIso (assoc I I I) ρLL₁).symm ≪≫ τ₃)) :
    relClass (wCounit (B := B)) ρ₂ ρ₃ (whiskerLeftIso (assoc I I I) (braidUnitUPsiIso I)) =
      (trA (relClass ε₆ ρLn₁ ρLn₂ (lunitNat (braid I I ≫ runit I)))).symm ≪≫
        trA (relClass ε₅ ρχ₁ ρχ₂ (braidUnitUChi I)) ≪≫ trA cΦ ≪≫ trA (relClass ε₆ ρLL₁ ρLL₂ (lunitNat (lunit I))) := by
  rw [braidUnitAgreeW_ledger_psi ρ₂ ρ₃ τ₁ τ₂ τ₃]
  subst h₁ h₂ h₃ h₄
  rw [relClass_forced wCounit _ _ _ _ (psi1_class ε₆ η₆ ρLn₁ ρLn₂), relClass_forced wCounit _ _ _ _ (psi2_class ε₅ η₅ ρχ₁ ρχ₂),
    relClass_forced wCounit _ _ _ _ (psi3_class ρ₀Φ ρendΦ), relClass_forced wCounit _ _ _ _ (psi4_class ε₆ η₆ ρLL₁ ρLL₂), hΦ]

/-- Ψ'1: `R⁻¹_{b⊙L_I}` is minus the letter class of `R_{b⊙L_I}` (base `V : (I⊗I)⊗I ⟶ I`; base change only). -/
theorem psi'1_class {V : (I ⊗ I) ⊗ I ⟶ I} {V' : I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≫ runit I ≅ V) (ρ₂ : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ V)
    (κ : V ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (ρ₂ ≪≫ κ) (ρ₁ ≪≫ κ) (runitNat (braid I I ≫ lunit I)).symm =
      (relClass εV ρ₁ ρ₂ (runitNat (braid I I ≫ lunit I))).symm := by
  rw [relClass_base_change εV wCounit ηV κ, relClass_symm]

/-- Ψ'2: `χ' ▷ R_I` is the letter class of the tensorator `χ' = braidUnitZetaChi I` (base `V : (I⊗I)⊗I ⟶ I⊗I`). -/
theorem psi'2_class {V : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (braid I I ≫ lunit I) ⊗ₘ 𝟙 I ≅ V) (ρ₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ V)
    (κ : V ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₁ (runit I) ≪≫ κ) (whiskerRightIso ρ₂ (runit I) ≪≫ κ)
        (whiskerRightIso (braidUnitZetaChi I) (runit I)) =
      relClass εV ρ₁ ρ₂ (braidUnitZetaChi I) := by
  rw [relClass_base_change (compCounit εV runitICounit) wCounit (compUnit ηV runitIUnit) κ, relClass_whiskerRight]

/-- Ψ'3: `Φ'_I ▷ R_I` is the class of `Φ'_I` read with ANY references (the hook for `phi'_total`). -/
theorem psi'3_class (ρ₀ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I) (ρend : runit I ⊗ₘ 𝟙 I ≅ runit I ⊗ₘ 𝟙 I)
    (κ : (runit I ⊗ₘ 𝟙 I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₀ (runit I) ≪≫ κ) (whiskerRightIso ρend (runit I) ≪≫ κ)
        (whiskerRightIso (braidUnitZetaPhiIso I) (runit I)) =
      relClass phi'Counit ρ₀ ρend (braidUnitZetaPhiIso I) := by
  rw [relClass_base_change (compCounit phi'Counit runitICounit) wCounit (compUnit phi'Unit runitIUnit) κ, relClass_whiskerRight]

/-- Ψ'4: `R_{R_I}` is the letter class of `R_{R_I}` (base `V : (I⊗I)⊗I ⟶ I`; base change only). -/
theorem psi'4_class {V : (I ⊗ I) ⊗ I ⟶ I} {V' : I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : (runit I ⊗ₘ 𝟙 I) ≫ runit I ≅ V) (ρ₂ : runit (I ⊗ I) ≫ runit I ≅ V)
    (κ : V ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (ρ₁ ≪≫ κ) (ρ₂ ≪≫ κ) (runitNat (runit I)) = relClass εV ρ₁ ρ₂ (runitNat (runit I)) := by
  rw [relClass_base_change εV wCounit ηV κ]

/-- **The Ψ'-level summed with forced references, modular in the Φ'-chain**: given `hΦ'` (`phi'_total`), the letter `R8 = Ψ'_I` of
`braidUnitAgreeW_ledger`, read from any `σ₇` to the forced `ρ₆`, is `−R̂_{b⊙L_I} + χ̂' + cΦ' + R̂_{R_I}` (no transports: `Ψ'_I` lives in `A_W`). -/
theorem psi'_total
    {V₇ : (I ⊗ I) ⊗ I ⟶ I} {V₇' : I ⟶ (I ⊗ I) ⊗ I} (ε₇ : V₇ ≫ V₇' ≅ 𝟙 _) (η₇ : 𝟙 _ ≅ V₇' ≫ V₇)
    {V₁ : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V₁' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (ε₁ : V₁ ≫ V₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ V₁' ≫ V₁)
    (ρRn₁ : ((braid I I ≫ lunit I) ⊗ₘ 𝟙 I) ≫ runit I ≅ V₇) (ρRn₂ : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ V₇)
    (ρχ'₁ : (braid I I ≫ lunit I) ⊗ₘ 𝟙 I ≅ V₁) (ρχ'₂ : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ V₁)
    (ρRR₁ : (runit I ⊗ₘ 𝟙 I) ≫ runit I ≅ V₇) (ρRR₂ : runit (I ⊗ I) ≫ runit I ≅ V₇)
    (ρ₀Φ' : (braid I I ⊗ₘ 𝟙 I) ≫ (lunit I ⊗ₘ 𝟙 I) ≅ runit I ⊗ₘ 𝟙 I) (ρendΦ' : runit I ⊗ₘ 𝟙 I ≅ runit I ⊗ₘ 𝟙 I)
    (cΦ' : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I)) (hΦ' : relClass (phi'Counit (B := B)) ρ₀Φ' ρendΦ' (braidUnitZetaPhiIso I) = cΦ')
    (σ₇ : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (τ'₁ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (τ'₂ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (τ'₃ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (ρ₆ : runit (I ⊗ I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (h₁ : τ'₁ = ρRn₁ ≪≫ (ρRn₂.symm ≪≫ σ₇))
    (h₂ : τ'₂ = whiskerRightIso ρχ'₂ (runit I) ≪≫ ((whiskerRightIso ρχ'₁ (runit I)).symm ≪≫ τ'₁))
    (h₃ : τ'₃ = whiskerRightIso ρendΦ' (runit I) ≪≫ ((whiskerRightIso ρ₀Φ' (runit I)).symm ≪≫ τ'₂))
    (h₄ : ρ₆ = ρRR₂ ≪≫ (ρRR₁.symm ≪≫ τ'₃)) :
    relClass (wCounit (B := B)) σ₇ ρ₆ (braidUnitZetaPsiIso I) =
      (relClass ε₇ ρRn₁ ρRn₂ (runitNat (braid I I ≫ lunit I))).symm ≪≫ relClass ε₁ ρχ'₁ ρχ'₂ (braidUnitZetaChi I) ≪≫ cΦ' ≪≫
        relClass ε₇ ρRR₁ ρRR₂ (runitNat (runit I)) := by
  rw [braidUnitAgreeW_ledger_psi' σ₇ ρ₆ τ'₁ τ'₂ τ'₃]
  subst h₁ h₂ h₃ h₄
  rw [relClass_forced wCounit _ _ _ _ (psi'1_class ε₇ η₇ ρRn₁ ρRn₂), relClass_forced wCounit _ _ _ _ (psi'2_class ε₁ η₁ ρχ'₁ ρχ'₂),
    relClass_forced wCounit _ _ _ _ (psi'3_class ρ₀Φ' ρendΦ'), relClass_forced wCounit _ _ _ _ (psi'4_class ε₇ η₇ ρRR₁ ρRR₂), hΦ']

end PsiTotal

/-! ### The top level: the letters of `wL`, `wR` as classes, the mismatch class `m`, and `braidUnitAgreeW_iff_M` -/

section TopLevel
local notation "I" => unitObj B

/-- Splitting a relative class at an intermediate reference of the TARGET word: `cl(ρ₁⁻¹ θ ρ₃) = cl(ρ₁⁻¹ θ ρ₂) + cl(ρ₂⁻¹ ρ₃)` — the mismatch
class `relClass ε ρ₂ ρ₃ (Iso.refl _)` of two references of one word. -/
theorem relClass_shift {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y : C} {V : X ⟶ Y} {V' : Y ⟶ X}
    (ε : V ≫ V' ≅ 𝟙 X) {w₁ w₂ : X ⟶ Y} (ρ₁ : w₁ ≅ V) (ρ₂ ρ₃ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass ε ρ₁ ρ₃ θ = relClass ε ρ₁ ρ₂ θ ≪≫ relClass ε ρ₂ ρ₃ (Iso.refl w₂) := by
  rw [← relClass_trans, Iso.trans_refl]

/-- L1: `Ω_I ▷ (b ⊙ R_I)` is the letter class of `Ω_I = omegaI : R_{I⊗I} ≅ a ⊙ L_{I⊗I}` (base `V : (I⊗I)⊗I ⟶ I⊗I`; right whisker, no transport). -/
theorem wL1_class {V : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (I ⊗ I) ≅ V) (ρ₂ : assoc I I I ≫ lunit (I ⊗ I) ≅ V)
    (κ : V ≫ (braid I I ≫ runit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₁ (braid I I ≫ runit I) ≪≫ κ) (whiskerRightIso ρ₂ (braid I I ≫ runit I) ≪≫ κ)
        (whiskerRightIso (omegaI (B := B)) (braid I I ≫ runit I)) =
      relClass εV ρ₁ ρ₂ (omegaI (B := B)) := by
  rw [relClass_base_change (compCounit εV (compCounit (braidUnit I I).symm runitICounit)) wCounit
      (compUnit ηV (compUnit (braidCounit I I).symm runitIUnit)) κ, relClass_whiskerRight]

/-- L5: `Ω_I⁻¹ ▷ L_I` is minus the letter class of `Ω_I`. -/
theorem wL5_class {V : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (I ⊗ I) ≅ V) (ρ₂ : assoc I I I ≫ lunit (I ⊗ I) ≅ V)
    (κ : V ≫ lunit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerRightIso ρ₂ (lunit I) ≪≫ κ) (whiskerRightIso ρ₁ (lunit I) ≪≫ κ)
        (whiskerRightIso (omegaI (B := B)).symm (lunit I)) =
      (relClass εV ρ₁ ρ₂ (omegaI (B := B))).symm := by
  rw [relClass_base_change (compCounit εV lunitICounit) wCounit (compUnit ηV lunitIUnit) κ, relClass_whiskerRight, relClass_symm]

/-- L6: `θ₃ = unitorsAgreeStep₃ : R_{I⊗I} ⊙ L_I ≅ R_{I⊗I} ⊙ R_I` is its letter class (base `V : (I⊗I)⊗I ⟶ I`; base change only). -/
theorem wL6_class {V : (I ⊗ I) ⊗ I ⟶ I} {V' : I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (I ⊗ I) ≫ lunit I ≅ V) (ρ₂ : runit (I ⊗ I) ≫ runit I ≅ V)
    (κ : V ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (ρ₁ ≪≫ κ) (ρ₂ ≪≫ κ) (unitorsAgreeStep₃ (B := B)) = relClass εV ρ₁ ρ₂ (unitorsAgreeStep₃ (B := B)) := by
  rw [relClass_base_change εV wCounit ηV κ]

/-- R4: `(b ⊗ U) ◁ θ₃⁻¹` is minus the transport along `b ⊗ U` of the letter class of `θ₃`. -/
theorem wR4_class {V : (I ⊗ I) ⊗ I ⟶ I} {V' : I ⟶ (I ⊗ I) ⊗ I} (εV : V ≫ V' ≅ 𝟙 _) (ηV : 𝟙 _ ≅ V' ≫ V)
    (ρ₁ : runit (I ⊗ I) ≫ lunit I ≅ V) (ρ₂ : runit (I ⊗ I) ≫ runit I ≅ V)
    (κ : (braid I I ⊗ₘ 𝟙 I) ≫ V ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) :
    relClass (wCounit (B := B)) (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρ₂ ≪≫ κ) (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρ₁ ≪≫ κ)
        (whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) (unitorsAgreeStep₃ (B := B)).symm) =
      (autTransport buCounit (relClass εV ρ₁ ρ₂ (unitorsAgreeStep₃ (B := B)))).symm := by
  rw [relClass_base_change (compCounit buCounit εV) wCounit (compUnit buUnit ηV) κ, relClass_whiskerLeft, relClass_symm,
    autTransport_symm]

/-- **The (W) defect decomposed with forced references** (PLAN §7). Letter references: `ρΩ` for `Ω_I`, `ρθ` for `θ₃`, `ρRb` for `R_b`; the
classes `cΨ`, `cΨ'` of `a ◁ Ψ_I` and `Ψ'_I` at the forced source references `ρ₂`, `σ₇` and ANY target references `ρ₃`, `ρ₆R` (`psi_total`,
`psi'_total`); the structural letters at class 0 (`relClass_self_tgt`); and the final word `R_{I⊗I} ⊙ R_I` reached with `ρ₆L` along `wL` and with
`ρ₆R` along `wR`: `autClass wCounit (wL ; wR⁻¹) = (Ω̂ + 0 + cΨ + 0 − Ω̂ + θ̂₃) − (0 − R̂_b + 0 − tr_{b⊗U} θ̂₃ + 0 + R̂_b + 0 + (cΨ' + m))`, with
`m := relClass wCounit ρ₆R ρ₆L (Iso.refl _)` the mismatch class of the two references of the final word. -/
theorem braidUnitAgreeW_defect
    {V₁ : (I ⊗ I) ⊗ I ⟶ I ⊗ I} {V₁' : I ⊗ I ⟶ (I ⊗ I) ⊗ I} (ε₁ : V₁ ≫ V₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ V₁' ≫ V₁)
    {V₇ : (I ⊗ I) ⊗ I ⟶ I} {V₇' : I ⟶ (I ⊗ I) ⊗ I} (ε₇ : V₇ ≫ V₇' ≅ 𝟙 _) (η₇ : 𝟙 _ ≅ V₇' ≫ V₇)
    (ρΩ₁ : runit (I ⊗ I) ≅ V₁) (ρΩ₂ : assoc I I I ≫ lunit (I ⊗ I) ≅ V₁)
    (ρθ₁ : runit (I ⊗ I) ≫ lunit I ≅ V₇) (ρθ₂ : runit (I ⊗ I) ≫ runit I ≅ V₇)
    (ρRb₁ : (braid I I ⊗ₘ 𝟙 I) ≫ runit (I ⊗ I) ≅ V₁) (ρRb₂ : runit (I ⊗ I) ≫ braid I I ≅ V₁)
    (ρ₁ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (ρ₂ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (ρ₃ : assoc I I I ≫ (lunit (I ⊗ I) ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (ρ₄ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (ρ₅ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (ρ₆L : runit (I ⊗ I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (σ₁ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (σ₂ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (σ₃ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (σ₄ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (σ₅ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I)) (σ₆ : _ ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (σ₇ : runit (I ⊗ I) ≫ (braid I I ≫ lunit I) ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (ρ₆R : runit (I ⊗ I) ≫ runit I ≅ runit (I ⊗ I) ≫ (braid I I ≫ runit I))
    (cΨ cΨ' : 𝟙 ((I ⊗ I) ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ I))
    (hΨ : relClass (wCounit (B := B)) ρ₂ ρ₃ (whiskerLeftIso (assoc I I I) (braidUnitUPsiIso I)) = cΨ)
    (hΨ' : relClass (wCounit (B := B)) σ₇ ρ₆R (braidUnitZetaPsiIso I) = cΨ')
    (h₁ : ρ₁ = whiskerRightIso ρΩ₂ (braid I I ≫ runit I) ≪≫
      ((whiskerRightIso ρΩ₁ (braid I I ≫ runit I)).symm ≪≫ Iso.refl (runit (I ⊗ I) ≫ (braid I I ≫ runit I))))
    (h₂ : ρ₂ = (α_ (assoc I I I) (lunit (I ⊗ I)) (braid I I ≫ runit I)).symm ≪≫ ρ₁)
    (h₄ : ρ₄ = (α_ (assoc I I I) (lunit (I ⊗ I)) (lunit I)).symm.symm ≪≫ ρ₃)
    (h₅ : ρ₅ = whiskerRightIso ρΩ₁ (lunit I) ≪≫ ((whiskerRightIso ρΩ₂ (lunit I)).symm ≪≫ ρ₄))
    (h₆ : ρ₆L = ρθ₂ ≪≫ (ρθ₁.symm ≪≫ ρ₅))
    (g₁ : σ₁ = (α_ (runit (I ⊗ I)) (braid I I) (runit I)).symm.symm ≪≫ Iso.refl (runit (I ⊗ I) ≫ (braid I I ≫ runit I)))
    (g₂ : σ₂ = whiskerRightIso ρRb₁ (runit I) ≪≫ ((whiskerRightIso ρRb₂ (runit I)).symm ≪≫ σ₁))
    (g₃ : σ₃ = (α_ (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (runit I)).symm ≪≫ σ₂)
    (g₄ : σ₄ = whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρθ₁ ≪≫ ((whiskerLeftIso (braid I I ⊗ₘ 𝟙 I) ρθ₂).symm ≪≫ σ₃))
    (g₅ : σ₅ = (α_ (braid I I ⊗ₘ 𝟙 I) (runit (I ⊗ I)) (lunit I)).symm.symm ≪≫ σ₄)
    (g₆ : σ₆ = whiskerRightIso ρRb₂ (lunit I) ≪≫ ((whiskerRightIso ρRb₁ (lunit I)).symm ≪≫ σ₅))
    (g₇ : σ₇ = (α_ (runit (I ⊗ I)) (braid I I) (lunit I)).symm ≪≫ σ₆) :
    autClass (wCounit (B := B)) (braidUnitAgreeWLeft (B := B) ≪≫ (braidUnitAgreeWRight (B := B)).symm) =
      (relClass ε₁ ρΩ₁ ρΩ₂ (omegaI (B := B)) ≪≫ Iso.refl _ ≪≫ cΨ ≪≫ Iso.refl _ ≪≫ (relClass ε₁ ρΩ₁ ρΩ₂ (omegaI (B := B))).symm ≪≫
        relClass ε₇ ρθ₁ ρθ₂ (unitorsAgreeStep₃ (B := B))) ≪≫
      (Iso.refl _ ≪≫ (relClass ε₁ ρRb₁ ρRb₂ (runitNat (braid I I))).symm ≪≫ Iso.refl _ ≪≫
        (autTransport buCounit (relClass ε₇ ρθ₁ ρθ₂ (unitorsAgreeStep₃ (B := B)))).symm ≪≫ Iso.refl _ ≪≫
        relClass ε₁ ρRb₁ ρRb₂ (runitNat (braid I I)) ≪≫ Iso.refl _ ≪≫
        (cΨ' ≪≫ relClass (wCounit (B := B)) ρ₆R ρ₆L (Iso.refl (runit (I ⊗ I) ≫ runit I)))).symm := by
  rw [braidUnitAgreeW_ledger ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆L σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇, relClass_shift wCounit σ₇ ρ₆R ρ₆L, hΨ', hΨ]
  subst h₁ h₂ h₄ h₅ h₆ g₁ g₂ g₃ g₄ g₅ g₆ g₇
  rw [relClass_forced wCounit _ _ _ _ (wL1_class ε₁ η₁ ρΩ₁ ρΩ₂), relClass_self_tgt,
    relClass_self_tgt, relClass_forced wCounit _ _ _ _ (wL5_class ε₁ η₁ ρΩ₁ ρΩ₂),
    relClass_forced wCounit _ _ _ _ (wL6_class ε₇ η₇ ρθ₁ ρθ₂),
    relClass_self_tgt, relClass_forced wCounit _ _ _ _ (wR2_class ε₁ η₁ ρRb₁ ρRb₂), relClass_self_tgt,
    relClass_forced wCounit _ _ _ _ (wR4_class ε₇ η₇ ρθ₁ ρθ₂), relClass_self_tgt,
    relClass_forced wCounit _ _ _ _ (wR6_class ε₁ η₁ ρRb₁ ρRb₂), relClass_self_tgt]

end TopLevel

open scoped Cattrace.Bicategory.AutId in
/-- **(W) ⟺ (M), parametric form** (PLAN §7; the lead's ruling of 22:58Z, BU's PLAN.md §12): for any letter references (`ρΩ`, `ρθ`, `ρRb`), any
classes `cΨ`, `cΨ'` of `a ◁ Ψ_I` and `Ψ'_I` at the forced source references and any target references `ρ₃`, `ρ₆R` (`psi_total`, `psi'_total` give
them as sums of letter classes), with the chain references forced (`h`, `g`):
`braidUnitAgreeW B ↔ cΨ + θ̂₃ + tr_{b⊗U}(θ̂₃) − cΨ' − m = 0` in `Aut(𝟙 ((I⊗I)⊗I))`, where `m = cl((ρ₆R)⁻¹ ; ρ₆L)` is the mismatch class of the two
forced references of the final word `R_{I⊗I} ⊙ R_I` — the holonomy of the stock loop. The letters `Ω_I` (L1 against L5) and `R_b` (R2 against
R6) cancel by `abel`. -/
theorem braidUnitAgreeW_iff_M
    {V₁ : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B ⊗ unitObj B} {V₁' : unitObj B ⊗ unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B}
    (ε₁ : V₁ ≫ V₁' ≅ 𝟙 _) (η₁ : 𝟙 _ ≅ V₁' ≫ V₁)
    {V₇ : (unitObj B ⊗ unitObj B) ⊗ unitObj B ⟶ unitObj B} {V₇' : unitObj B ⟶ (unitObj B ⊗ unitObj B) ⊗ unitObj B}
    (ε₇ : V₇ ≫ V₇' ≅ 𝟙 _) (η₇ : 𝟙 _ ≅ V₇' ≫ V₇)
    (ρΩ₁ : runit (unitObj B ⊗ unitObj B) ≅ V₁) (ρΩ₂ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ lunit (unitObj B ⊗ unitObj B) ≅ V₁)
    (ρθ₁ : runit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B) ≅ V₇) (ρθ₂ : runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) ≅ V₇)
    (ρRb₁ : (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B ⊗ unitObj B) ≅ V₁)
    (ρRb₂ : runit (unitObj B ⊗ unitObj B) ≫ braid (unitObj B) (unitObj B) ≅ V₁)
    (ρ₁ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₂ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₃ : assoc (unitObj B) (unitObj B) (unitObj B) ≫ (lunit (unitObj B ⊗ unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₄ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₅ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₆L : runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₁ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₂ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₃ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₄ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₅ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₆ : _ ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (σ₇ : runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ lunit (unitObj B)) ≅
      runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (ρ₆R : runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B) ≅ runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))
    (cΨ cΨ' : 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B) ≅ 𝟙 ((unitObj B ⊗ unitObj B) ⊗ unitObj B))
    (hΨ : relClass (wCounit (B := B)) ρ₂ ρ₃ (whiskerLeftIso (assoc (unitObj B) (unitObj B) (unitObj B)) (braidUnitUPsiIso (unitObj B))) = cΨ)
    (hΨ' : relClass (wCounit (B := B)) σ₇ ρ₆R (braidUnitZetaPsiIso (unitObj B)) = cΨ')
    (h₁ : ρ₁ = whiskerRightIso ρΩ₂ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)) ≪≫
      ((whiskerRightIso ρΩ₁ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).symm ≪≫
        Iso.refl (runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B)))))
    (h₂ : ρ₂ = (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B))
      (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))).symm ≪≫ ρ₁)
    (h₄ : ρ₄ = (α_ (assoc (unitObj B) (unitObj B) (unitObj B)) (lunit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).symm.symm ≪≫ ρ₃)
    (h₅ : ρ₅ = whiskerRightIso ρΩ₁ (lunit (unitObj B)) ≪≫ ((whiskerRightIso ρΩ₂ (lunit (unitObj B))).symm ≪≫ ρ₄))
    (h₆ : ρ₆L = ρθ₂ ≪≫ (ρθ₁.symm ≪≫ ρ₅))
    (g₁ : σ₁ = (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (runit (unitObj B))).symm.symm ≪≫
      Iso.refl (runit (unitObj B ⊗ unitObj B) ≫ (braid (unitObj B) (unitObj B) ≫ runit (unitObj B))))
    (g₂ : σ₂ = whiskerRightIso ρRb₁ (runit (unitObj B)) ≪≫ ((whiskerRightIso ρRb₂ (runit (unitObj B))).symm ≪≫ σ₁))
    (g₃ : σ₃ = (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (runit (unitObj B))).symm ≪≫ σ₂)
    (g₄ : σ₄ = whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ρθ₁ ≪≫
      ((whiskerLeftIso (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ρθ₂).symm ≪≫ σ₃))
    (g₅ : σ₅ = (α_ (braid (unitObj B) (unitObj B) ⊗ₘ 𝟙 (unitObj B)) (runit (unitObj B ⊗ unitObj B)) (lunit (unitObj B))).symm.symm ≪≫ σ₄)
    (g₆ : σ₆ = whiskerRightIso ρRb₂ (lunit (unitObj B)) ≪≫ ((whiskerRightIso ρRb₁ (lunit (unitObj B))).symm ≪≫ σ₅))
    (g₇ : σ₇ = (α_ (runit (unitObj B ⊗ unitObj B)) (braid (unitObj B) (unitObj B)) (lunit (unitObj B))).symm ≪≫ σ₆) :
    braidUnitAgreeW B ↔
      cΨ + relClass ε₇ ρθ₁ ρθ₂ (unitorsAgreeStep₃ (B := B)) + autTransport buCounit (relClass ε₇ ρθ₁ ρθ₂ (unitorsAgreeStep₃ (B := B))) -
        cΨ' - relClass (wCounit (B := B)) ρ₆R ρ₆L (Iso.refl (runit (unitObj B ⊗ unitObj B) ≫ runit (unitObj B))) = 0 := by
  rw [braidUnitAgreeW_iff_class, braidUnitAgreeW_defect ε₁ η₁ ε₇ η₇ ρΩ₁ ρΩ₂ ρθ₁ ρθ₂ ρRb₁ ρRb₂ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆L σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ σ₇ ρ₆R
    cΨ cΨ' hΨ hΨ' h₁ h₂ h₄ h₅ h₆ g₁ g₂ g₃ g₄ g₅ g₆ g₇, AutId.eq_refl_iff_eq_zero]
  apply Iff.of_eq
  congr 1
  simp only [AutId.trans_eq_add, AutId.symm_eq_neg, AutId.refl_eq_zero]
  abel

end ClassForm

end Cattrace.BraidedMonoidalBicategory
