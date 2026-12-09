import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStrandNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpStackNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The jump over a strand is natural (the mirror of `jumpUnderCell_isModif` / `jumpUnderStrand_isModif`)

STATEMENT FILE (G3, for the helper): the theorems below are the right-identity mirrors of the left side's jump
naturality: `jumpOverCell`/`jumpOverStrand` (NecklaceMoves.lean) in place of `jumpUnderCell`/`jumpUnderStrand`, with
`lunit ↔ runit`, `braid Z W ↔ braid W Z`, `braidUnitInvZeta ↔ braidUnitInvU`. Each docstring names the landed original
("mirror of …") and its proof route. Deliverable: this file with the `sorry`s replaced (helpers `jo_`-prefixed in a
section above), statements unchanged. Consumers: the walk block `g1eRASq21Blk537` (G4's right side A, EqStepsRA21p8),
whose normalized walk jumps the source `d.evDual` over three strands (`jumpOverStrand d.dual (A ⊗ d.dual) d.evDual`,
`jumpOverStrand A d.dual d.evDual`, `jumpOverTop d.dual d.evDual`) with the box `M` on the stacked strands.
Author: G3 (statements), proofs: G1's helper. Source: G3's JumpNaturality.lean, JumpStrandNat.lean, JumpStackNat.lean.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

/-! ### The cell-level jump `jumpOverCell W S` (mirror of JumpBundle.lean l.515, JumpNaturality.lean l.119-140) -/

/-- The over-jump cell is the generic jump `jumpOf` of the syllepsis `ν_{Z,W}`, the naturality of `b` at `(S, U_W)`
and `braidUnitInvU W` (mirror of `jumpUnderCell_eq_jumpOf`, JumpBundle.lean l.515; checked: `rfl`). -/
theorem jumpOverCell_eq_jumpOf (W : B) {Z : B} (S : unitObj B ⟶ Z) :
    jumpOverCell W S = jumpOf (syllepsis Z W) (braidNat S (𝟙 W)) (braidUnitInvU W) := rfl

/-- The modification axiom of `braidUnitInvU W : L•_W ⊙ b_{I,W} ≅ R•_W` along `G : W ⟶ W'`: from
`compNat (lunitInvNaturality G) (braidNat (𝟙 I) G)` to `runitInvNaturality G`. Mirror of `braidUnitInvZeta_isModif`
(JumpNaturality.lean l.119-130). Proof: `h₀ : IsModif (compNat (braidNat (𝟙 (unitObj B)) G) (runitNat G)) (lunitNat G)
(braidUnitUIso W').hom (braidUnitUIso W).hom := braidUnitU_naturality G` (BraidingUnit.lean l.373, the mirror of
`braidUnitZeta_naturality`; `braidUnitU X` is `(braidUnitUIso X).hom`), then `unfold braidUnitInvU` and
`exact IsModif.varTgtFirst (lunitCounit_isModif G) (IsModif.varSrcLast (runitUnit_isModif G) h₀)`
(ModificationAxioms.lean l.166-195: `braidUnitInvU W = varTgtFirst (counitApp (lunitEquiv B) W)
(varSrcLast (unitApp (runitEquiv B) W) (braidUnitUIso W))`, NecklaceMoves.lean l.414). -/
theorem braidUnitInvU_isModif {W W' : B} (G : W ⟶ W') :
    IsModif (compNat (lunitInvNaturality G) (braidNat (𝟙 (unitObj B)) G)) (runitInvNaturality G)
      (braidUnitInvU W').hom (braidUnitInvU W).hom := by
  have h₀ : IsModif (compNat (braidNat (𝟙 (unitObj B)) G) (runitNat G)) (lunitNat G)
      (braidUnitUIso W').hom (braidUnitUIso W).hom := braidUnitU_naturality G
  unfold braidUnitInvU
  exact IsModif.varTgtFirst (lunitCounit_isModif G) (IsModif.varSrcLast (runitUnit_isModif G) h₀)

/-- **The jump over a strand is natural in the strand**: along `G : W ⟶ W'`, `jumpOverCell W S` and `jumpOverCell W' S`
satisfy the modification axiom between the naturality square of the source `L•_W ⊙ (S ⊗ U_W)`
(`compNat (lunitInvNaturality G) (blockInterchange S G)`) and that of the target `R•_W ⊙ (U_W ⊗ S) ⊙ b_{W,Z}`
(`compNat (runitInvNaturality G) (compNat (blockInterchange G S).symm (braidNat G (𝟙 Z)))`). Mirror of
`jumpUnderCell_isModif` (JumpNaturality.lean l.131-140). Proof: `rw [jumpOverCell_eq_jumpOf, jumpOverCell_eq_jumpOf]`,
`refine jumpOf_isModif (SyllepticMonoidalBicategoryStruct.syllepsis_naturality (𝟙 Z) G) ?_ (braidUnitInvU_isModif G)`
(JumpNaturality.lean l.58: `hν` is the syllepsis `ν_{Z,W}` along `(𝟙 Z, G)`, `hz` the `braidUnitInvU` axiom above), and
for `hn` (the naturality square `b_{(S,U_W)} = braidNat S (𝟙 W)` between `compNat (blockInterchange S G) (braidNat (𝟙 Z) G)`
and `compNat (braidNat (𝟙 I) G) (blockInterchange G S).symm`): `rw [blockInterchange_eq_postNat_idNat,
blockInterchange_symm_eq_postNat]` and `braidNat_interchange` (ModificationAxioms.lean l.348) at the pair of unit squares
`((idNat S).symm, idNat G)` — the mirror of `braidNat_interchange (idNat G) (idNat S).symm`; check the argument order
against `braidNat_interchange`'s statement. -/
theorem jumpOverCell_isModif {W W' : B} (G : W ⟶ W') {Z : B} (S : unitObj B ⟶ Z) :
    IsModif (compNat (lunitInvNaturality G) (blockInterchange S G))
      (compNat (runitInvNaturality G) (compNat (blockInterchange G S).symm (braidNat G (𝟙 Z))))
      (jumpOverCell W' S).hom (jumpOverCell W S).hom := by
  rw [jumpOverCell_eq_jumpOf, jumpOverCell_eq_jumpOf]
  refine jumpOf_isModif (SyllepticMonoidalBicategoryStruct.syllepsis_naturality (𝟙 Z) G) ?_
    (braidUnitInvU_isModif G)
  rw [blockInterchange_eq_postNat_idNat, blockInterchange_symm_eq_postNat]
  exact braidNat_interchange (idNat S).symm (idNat G)

/-! ### Generic factor lemmas (G1): the rest-naturality of the two factors the mirror lacks, and their supports -/

section FactorLemmas

/-- The counit `ε^a_{y₁,y₂} : a• ⊙ a ≅ 𝟙` in the slot form: along `G : R ⟶ R'` it satisfies the modification axiom from
`κ⁻ ; κ` to `idNat (U ⊗ (U ⊗ G))` (`assocCounit_isModif` at `(U, U, G)` read through `slotKappaInv_kappa`; the counit
twin of `assocUnit_slotKappa_isModif`). -/
theorem assocCounit_slotKappa_isModif (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    IsModif (compNat (slotKappaInv y₁ y₂ G) (slotKappa y₁ y₂ G)) (idNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)))
      (assocCounit y₁ y₂ R').hom (assocCounit y₁ y₂ R).hom := by
  rw [slotKappaInv_kappa]
  exact assocCounit_isModif (𝟙 y₁) (𝟙 y₂) G

/-- **Stay's `λ` in the `assoc`-form is natural in the rest**: along `a : T ⟶ T'` the instances of
`lunitInvTensor' w T : L•_{w⊗T} ≅ (L•_w ⊗ U_T) ⊙ a_{I,w,T}` satisfy the modification axiom from
`lunitInvNaturality (U_w ⊗ a)` to `blockInterchange L•_w a ; κ_{I,w}` (`lunitInvTensor_isModif` carried through the
variation `varTgtLast` along the counit `ε^a_{I,w,T}`: `IsModif.varTgtLast` with `assocCounit_slotKappa_isModif`). -/
theorem lunitInvTensor'_isModif (w : B) {T T' : B} (a : T ⟶ T') :
    IsModif (lunitInvNaturality (𝟙 w ⊗ₘ a))
      (compNat (blockInterchange (lunitInv w) a) (slotKappa (unitObj B) w a))
      (lunitInvTensor' w T').hom (lunitInvTensor' w T).hom := by
  have hε : IsModif (idNat (𝟙 (unitObj B) ⊗ₘ (𝟙 w ⊗ₘ a)))
      (compNat (slotKappaInv (unitObj B) w a) (slotKappa (unitObj B) w a))
      (assocCounit (unitObj B) w T').symm.hom (assocCounit (unitObj B) w T).symm.hom :=
    IsModif.symm (θ := assocCounit (unitObj B) w T') (θ' := assocCounit (unitObj B) w T)
      (assocCounit_slotKappa_isModif (unitObj B) w a)
  have h := IsModif.varTgtLast hε (lunitInvTensor_isModif w a)
  unfold lunitInvTensor'
  exact IsModif.symm (θ := varTgtLast (assocCounit (unitObj B) w T').symm (lunitInvTensor w T'))
    (θ' := varTgtLast (assocCounit (unitObj B) w T).symm (lunitInvTensor w T)) h

/-- **The square `a_{(S, U_r, U_T)}` of `a` is natural in the rest** (the `a`-mirror of `assocInvNat_rest_isModif`):
along `t : T ⟶ T'` its instances satisfy the modification axiom from `blockInterchange (S ⊗ U_r) t ; κ_{W,r}` to
`κ_{Z,r} ; ⊗(λ_S ≪≫ ρ_S⁻¹, U_r ⊗ idNat t)` (`IsModif.interchange` of `a` at the unit swaps, the unit constraint
`tensorIdLeft` moved by `whiskerNatRight_blockInterchange_id_conj`). -/
theorem assocNat_src_rest_isModif {Z W : B} (S : Z ⟶ W) (r : B) {T T' : B} (t : T ⟶ T') :
    IsModif (compNat (blockInterchange (S ⊗ₘ 𝟙 r) t) (slotKappa W r t))
      (compNat (slotKappa Z r t)
        (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatLeft (𝟙 r) (idNat t)))))
      (assocNat S (𝟙 r) (𝟙 T')).hom (assocNat S (𝟙 r) (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (Iso.prod (ρ_ (𝟙 r) ≪≫ (λ_ (𝟙 r)).symm) (idNat t)) :
      (𝟙 Z ×ₘ (𝟙 r ×ₘ t)) ≫ (S ×ₘ (𝟙 r ×ₘ 𝟙 T')) ≅ (S ×ₘ (𝟙 r ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (𝟙 r ×ₘ t)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  have h' : IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ (𝟙 r) ≪≫ (λ_ (𝟙 r)).symm) :
            (𝟙 Z ×ₘ 𝟙 r) ≫ (S ×ₘ 𝟙 r) ≅ (S ×ₘ 𝟙 r) ≫ (𝟙 W ×ₘ 𝟙 r))) (idNat t) :
          ((𝟙 Z ⊗ₘ 𝟙 r) ×ₘ t) ≫ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T') ≅ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 r) ×ₘ t)))
        (assocNat (𝟙 W) (𝟙 r) t))
      (compNat (assocNat (𝟙 Z) (𝟙 r) t)
        (postNat (tensorFun B) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (whiskerNatLeft (𝟙 r) (idNat t)))))
      (assocNat S (𝟙 r) (𝟙 T')).hom (assocNat S (𝟙 r) (𝟙 T)).hom := h
  have h2 := h'.preWhisker (tensorIdLeft Z r t).symm
  rw [compNat_whiskerRight, compNat_whiskerRight] at h2
  have e : whiskerRightIso (tensorIdLeft Z r t).symm ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T') ≪≫
      postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ (𝟙 r) ≪≫ (λ_ (𝟙 r)).symm) :
            (𝟙 Z ×ₘ 𝟙 r) ≫ (S ×ₘ 𝟙 r) ≅ (S ×ₘ 𝟙 r) ≫ (𝟙 W ×ₘ 𝟙 r))) (idNat t) :
          ((𝟙 Z ⊗ₘ 𝟙 r) ×ₘ t) ≫ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T') ≅ ((S ⊗ₘ 𝟙 r) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 r) ×ₘ t)) =
        blockInterchange (S ⊗ₘ 𝟙 r) t ≪≫ whiskerLeftIso ((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T) (tensorIdLeft W r t).symm := by
    have hc := congrArg Iso.hom (whiskerNatRight_blockInterchange_id_conj S r t)
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hc
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← cancel_mono (((S ⊗ₘ 𝟙 r) ⊗ₘ 𝟙 T) ◁ (tensorIdLeft W r t).hom)]
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.comp_id]
    rw [hc, inv_hom_whiskerRight_assoc]
  rw [e, compNat_conj_middle] at h2
  exact h2

/-- **The square `a•_{(U_W, S, U_T)}` of `a•` is natural in the rest** (the `a•`-mirror of `assocNat_mid_rest_isModif`):
along `t : T ⟶ T'` its instances satisfy the modification axiom from `U_W ⊗ blockInterchange S t ; κ⁻_{W,Z}` to
`κ⁻_{W,Y} ; blockInterchange (U_W ⊗ S) t` (`IsModif.interchange` of `a•` at the unit swaps, the unit constraints
`tensorIdLeft` moved by `whiskerNatRight_blockInterchange_id_conj₂`). -/
theorem assocInvNat_mid_rest_isModif (W : B) {Y Z : B} (S : Y ⟶ Z) {T T' : B} (t : T ⟶ T') :
    IsModif (compNat (whiskerNatLeft (𝟙 W) (blockInterchange S t)) (slotKappaInv W Z t))
      (compNat (slotKappaInv W Y t) (blockInterchange (𝟙 W ⊗ₘ S) t))
      (assocInvNat (𝟙 W) S (𝟙 T')).hom (assocInvNat (𝟙 W) S (𝟙 T)).hom := by
  have h := IsModif.interchange (assocEquiv B).inv
    (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (Iso.prod (λ_ S ≪≫ (ρ_ S).symm) (ρ_ t ≪≫ (λ_ t).symm)) :
      (𝟙 W ×ₘ (𝟙 Y ×ₘ t)) ≫ (𝟙 W ×ₘ (S ×ₘ 𝟙 T')) ≅ (𝟙 W ×ₘ (S ×ₘ 𝟙 T)) ≫ (𝟙 W ×ₘ (𝟙 Z ×ₘ t)))
  rw [postNat_assocSource, postNat_assocTarget] at h
  have h' : IsModif
      (compNat (whiskerNatLeft (𝟙 W) (blockInterchange S t)) (assocInvNat (𝟙 W) (𝟙 Z) t))
      (compNat (assocInvNat (𝟙 W) (𝟙 Y) t)
        (postNat (tensorFun B) (Iso.prod (postNat (tensorFun B)
          (Iso.prod (ρ_ (𝟙 W) ≪≫ (λ_ (𝟙 W)).symm) (λ_ S ≪≫ (ρ_ S).symm) :
            (𝟙 W ×ₘ 𝟙 Y) ≫ (𝟙 W ×ₘ S) ≅ (𝟙 W ×ₘ S) ≫ (𝟙 W ×ₘ 𝟙 Z))) (ρ_ t ≪≫ (λ_ t).symm) :
          ((𝟙 W ⊗ₘ 𝟙 Y) ×ₘ t) ≫ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T') ≅ ((𝟙 W ⊗ₘ S) ×ₘ 𝟙 T) ≫ ((𝟙 W ⊗ₘ 𝟙 Z) ×ₘ t))))
      (assocInvNat (𝟙 W) S (𝟙 T')).hom (assocInvNat (𝟙 W) S (𝟙 T)).hom := by
    rw [blockInterchange_eq_postNat, whiskerNatLeft_eq_postNat]
    exact h
  have h2 := h'.postWhisker (tensorIdLeft W Z t)
  rw [compNat_whiskerLeft, compNat_whiskerLeft, whiskerNatRight_blockInterchange_id_conj₂,
    ← compNat_conj_middle] at h2
  exact h2

end FactorLemmas

/-! ### The strand jump `jumpOverStrand w T S` and its core (mirror of Jump.lean l.57, JumpNaturality.lean l.354-411) -/

section StrandJump

variable {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

/-- The single crossing `⟦w ▷ (z₁ z₂)⟧` with `T` above, as `jumpOverStrand` leaves it (mirror of `crossUnder`,
Jump.lean l.57): `jumpOverStrand w T S : srcIns (w ⊗ T) S ≅ (𝟙 w ⊗ₘ srcIns T S) ≫ crossOver z₁ z₂ w T`. -/
abbrev crossOver (z₁ z₂ w T : B) : w ⊗ (z₁ ⊗ (z₂ ⊗ T)) ⟶ z₁ ⊗ (z₂ ⊗ (w ⊗ T)) :=
  (𝟙 w ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫
    assoc z₁ z₂ (w ⊗ T)

/-- `jumpOverStrand w T S` is literally the insertion into `crossOver` (by `rfl`; the shape check of `crossOver`). -/
theorem jumpOverStrand_type_check (w T : B) :
    (jumpOverStrand w T S : srcIns (w ⊗ T) S ≅ (𝟙 w ⊗ₘ srcIns T S) ≫ crossOver z₁ z₂ w T) = jumpOverStrand w T S :=
  rfl

/-- The crossing `⟦w ▷ (z₁ z₂)⟧ ⊗ T` is natural in the stacked strand `T`: a letter `a : T ⟶ T'` passes
`U_w ⊗ a•_{z₁,z₂,T}`, `a•_{w,Z,T}`, `b_{w,Z} ⊗ U_T`, `a_{Z,w,T}` and `a_{z₁,z₂,w⊗T}` (`U_w ⊗ slotKappaInv`,
`slotKappaInv`, `blockInterchange`, `slotKappa`, `slotKappa`). Mirror of `crossUnder_natural` (JumpStrandNat.lean l.51). -/
def crossOver_natural (w : B) {T T' : B} (a : T ⟶ T') :
    (𝟙 w ⊗ₘ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ a))) ≫ crossOver z₁ z₂ w T' ≅
      crossOver z₁ z₂ w T ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w ⊗ₘ a))) :=
  compNat (tlComp₂₂ w (slotKappaInv z₁ z₂ a)) (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
    (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (compNat (slotKappa (z₁ ⊗ z₂) w a)
      (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a)))))

/-- **The core of the strand jump** `jumpOverStrand w T S`: its cells on the two letters `L•_{w⊗T}`, `S ⊗ U_{w⊗T}` only —
`λ•'_{w,T}` (`lunitInvTensor'`), the unit constraint and the naturality of `a` at `(S, U_w, U_T)`, the whiskered jump
`trComp₂₃ (jumpOverCell w S) T`, `μ•_{w,T}` (`middleTwoUnitorRev`), the naturality of `a•` at `(U_w, S, U_T)` — without
the idle last letter `a_{z₁,z₂,w⊗T}`, without the inserted unit of `U_w ⊗ a_{z₁,z₂,T}` and without the tensorator of the
three letters under `U_w ⊗ −`. Mirror of `jumpUnderStrandCore` (JumpNaturality.lean l.375); the factors are those of
`jumpOverStrand` (NecklaceMoves.lean l.477-500) with the trailing `assoc z₁ z₂ (w ⊗ T)` removed from the whiskers and
`trComp₂₁ (Iso.refl _) T ≪≫ trComp₁₃ (jumpOverCell w S) T` written as `trComp₂₃ (jumpOverCell w S) T`
(`trComp₂₁_refl_trComp₁₃`, JumpNaturality.lean l.360). -/
noncomputable def jumpOverStrandCore (w T : B) :
    lunitInv (w ⊗ T) ≫ (S ⊗ₘ 𝟙 (w ⊗ T)) ≅
      ((𝟙 w ⊗ₘ lunitInv T) ≫ (𝟙 w ⊗ₘ (S ⊗ₘ 𝟙 T))) ≫
        (assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T) :=
  whiskerRightIso (lunitInvTensor' w T) (S ⊗ₘ 𝟙 (w ⊗ T)) ≪⊗≫
    whiskerLeftIso (lunitInv w ⊗ₘ 𝟙 T)
      (whiskerLeftIso (assoc (unitObj B) w T) (tensorIdRight S w T).symm ≪≫ (assocNat S (𝟙 w) (𝟙 T)).symm) ≪⊗≫
    whiskerRightIso (trComp₂₃ (jumpOverCell w S) T) (assoc (z₁ ⊗ z₂) w T) ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev w T)
      (((𝟙 w ⊗ₘ S) ⊗ₘ 𝟙 T) ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T) ≪⊗≫
    whiskerLeftIso (𝟙 w ⊗ₘ lunitInv T)
      (whiskerRightIso (assocInvNat (𝟙 w) S (𝟙 T)).symm ((braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T)) ≪⊗≫
    Iso.refl _

/-- `jumpOverStrand w T S` is its core whiskered by the idle last letter `a_{z₁,z₂,w⊗T}`, the inserted unit of
`U_w ⊗ a_{z₁,z₂,T}` and the tensorator of the three letters under `U_w ⊗ −`. Mirror of `jumpUnderStrand_eq_core`
(JumpNaturality.lean l.392-410): `rw [jumpOverStrand, trComp₂₁_refl_trComp₁₃]; ext; simp only [jumpOverStrandCore,
bicategoricalIsoComp, BicategoricalCoherence.*_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp, comp_whiskerRight,
id_whiskerRight, whiskerLeft_id]; bicategory`. -/
theorem jumpOverStrand_eq_core (w T : B) :
    jumpOverStrand w T S =
      Iso.refl _ ≪⊗≫ whiskerRightIso (jumpOverStrandCore S w T) (assoc z₁ z₂ (w ⊗ T)) ≪⊗≫
        whiskerLeftIso (𝟙 w ⊗ₘ lunitInv T) (whiskerLeftIso (𝟙 w ⊗ₘ (S ⊗ₘ 𝟙 T))
          (whiskerRightIso (whiskerLeftEquivUnit w (assocUnit z₁ z₂ T))
            (assocInv w (z₁ ⊗ z₂) T ≫ (braid w (z₁ ⊗ z₂) ⊗ₘ 𝟙 T) ≫ assoc (z₁ ⊗ z₂) w T ≫
              assoc z₁ z₂ (w ⊗ T)))) ≪⊗≫
        whiskerRightIso (tensorLeftComp₃ w (lunitInv T) (S ⊗ₘ 𝟙 T) (assoc z₁ z₂ T)) (crossOver z₁ z₂ w T) ≪⊗≫
        Iso.refl _ := by
  rw [jumpOverStrand, trComp₂₁_refl_trComp₁₃]
  ext
  simp only [jumpOverStrandCore, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, Category.id_comp, whiskerLeft_comp,
    comp_whiskerRight, id_whiskerRight]
  bicategory

/-- **The core of the over-jump is natural in the stacked strand** (G1 helper; mirror of `jumpCore_isModif`): along
`a : T ⟶ T'`, `jumpOverStrandCore S w T'` and `jumpOverStrandCore S w T` are a modification from the squares of the two
letters `L•_{w⊗T}`, `S ⊗ U_{w⊗T}` to the squares of the five letters of the core's target. Factor by factor:
`lunitInvTensor'_isModif`, `tensorIdRight_isModif` with `assocNat_src_rest_isModif`, `trComp₂₃_isModif` (the
whiskered jump), `middleTwoUnitorRev_isModif`, `assocInvNat_mid_rest_isModif`, with `IsModif.associator` between. -/
theorem jo_jumpOverCore_isModif (w : B) {T T' : B} (a : T ⟶ T') :
    IsModif (compNat (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a)))
      (compNat (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
        (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
          (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a))))
      (jumpOverStrandCore S w T').hom (jumpOverStrandCore S w T).hom := by
  -- c1: Stay's lambda in the `assoc`-form, whiskered right by the second letter
  have c1 := IsModif.whiskerRight (lunitInvTensor'_isModif w a) (blockInterchange S (𝟙 w ⊗ₘ a))
  have r1 := IsModif.associator (blockInterchange (lunitInv w) a) (slotKappa (unitObj B) w a)
    (blockInterchange S (𝟙 w ⊗ₘ a))
  -- c2: the unit constraint and the associator letter under `L•_w ⊗ U_T`
  have c2a := IsModif.whiskerLeft (blockInterchange (lunitInv w) a) (IsModif.whiskerLeft (slotKappa (unitObj B) w a)
    (IsModif.symm (θ := tensorIdRight S w T') (θ' := tensorIdRight S w T) (tensorIdRight_isModif S w a)))
  have c2b := IsModif.whiskerLeft (blockInterchange (lunitInv w) a)
    (IsModif.symm (θ := assocNat S (𝟙 w) (𝟙 T')) (θ' := assocNat S (𝟙 w) (𝟙 T))
      (assocNat_src_rest_isModif S w a))
  have r2 := IsModif.associator_inv (blockInterchange (lunitInv w) a) (blockInterchange (S ⊗ₘ 𝟙 w) a)
    (slotKappa (z₁ ⊗ z₂) w a)
  -- c3: the whiskered jump, right-whiskered by `assoc Z w T`
  have c3 := IsModif.whiskerRight (trComp₂₃_isModif (jumpOverCell w S) a) (slotKappa (z₁ ⊗ z₂) w a)
  have r3 := IsModif.associator (blockInterchange (runitInv w) a)
    (compNat (blockInterchange (𝟙 w ⊗ₘ S) a) (blockInterchange (braid w (z₁ ⊗ z₂)) a)) (slotKappa (z₁ ⊗ z₂) w a)
  -- c4: the middle unitor
  have c4 := IsModif.whiskerRight (middleTwoUnitorRev_isModif w a)
    (compNat (compNat (blockInterchange (𝟙 w ⊗ₘ S) a) (blockInterchange (braid w (z₁ ⊗ z₂)) a))
      (slotKappa (z₁ ⊗ z₂) w a))
  have r4 := IsModif.associator (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (slotKappaInv w (unitObj B) a)
    (compNat (compNat (blockInterchange (𝟙 w ⊗ₘ S) a) (blockInterchange (braid w (z₁ ⊗ z₂)) a))
      (slotKappa (z₁ ⊗ z₂) w a))
  -- c5: `a•` at `(U_w, S, U_T)` under `U_w ⊗ L•_T`
  have r5 := IsModif.whiskerLeft (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (IsModif.whiskerLeft (slotKappaInv w (unitObj B) a)
      (IsModif.associator (blockInterchange (𝟙 w ⊗ₘ S) a) (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (slotKappa (z₁ ⊗ z₂) w a)))
  have r6 := IsModif.whiskerLeft (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (IsModif.associator_inv (slotKappaInv w (unitObj B) a) (blockInterchange (𝟙 w ⊗ₘ S) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a)))
  have c5 := IsModif.whiskerLeft (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (IsModif.whiskerRight (IsModif.symm (θ := assocInvNat (𝟙 w) S (𝟙 T')) (θ' := assocInvNat (𝟙 w) S (𝟙 T))
      (assocInvNat_mid_rest_isModif w S a))
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a)))
  have r7 := IsModif.whiskerLeft (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (IsModif.associator (whiskerNatLeft (𝟙 w) (blockInterchange S a)) (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a)))
  have r8 := IsModif.associator_inv (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (whiskerNatLeft (𝟙 w) (blockInterchange S a))
    (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a)))
  have total := IsModif.trans' c1 (IsModif.trans' r1 (IsModif.trans' c2a (IsModif.trans' c2b (IsModif.trans' r2
    (IsModif.trans' c3 (IsModif.trans' r3 (IsModif.trans' c4 (IsModif.trans' r4 (IsModif.trans' r5
      (IsModif.trans' r6 (IsModif.trans' c5 (IsModif.trans' r7 r8))))))))))))
  refine IsModif.congr_cell total ?_ ?_ <;>
  · simp only [jumpOverStrandCore, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, whiskerLeft_comp, id_whiskerRight,
      Category.comp_id, Category.id_comp, Category.assoc]
    bicategory

/-- **The jump over a strand is natural in the stacked strand** (the mirror of `jumpUnderStrand_isModif`,
JumpStrandNat.lean l.160-231): a letter `a : T ⟶ T'` passes the insertion `ins_{w⊗T} S` before the jump
(`srcBottomPast S (U_w ⊗ a)`) and `U_w ⊗ ins_T S ⊙ ⟦w ▷ Z⟧ ⊗ T` after it (`srcBottomPast S a` under `U_w ⊗ −`, then
`crossOver_natural w a`); the two jumps form a modification between these squares. Route: `jumpOverStrand_eq_core`
writes the jump as its core followed by the inserted unit and the tensorator; the core is natural factor by factor
(the reusable factor lemmas of the left side, all generic in the mover: `lunitInvTensor'` ↔ `lunitInvTensor_isModif`
(mirror needed, JumpBundle/JumpNaturality), `assocNat_mid_rest_isModif`, `tensorIdRight_isModif`, `trComp₂₃_isModif`
(the whiskered `jumpOverCell` is idle in `T`), `middleTwoUnitorRev'_isModif` ↔ `middleTwoUnitorRev` (mirror),
`assocInvNat_rest_isModif`, `tensorLeftComp₃_isModif`, `slotKappa_kappaInv_isModif` for the inserted unit, all in
JumpStrandNat.lean's import closure), the `IsModif` calculus (`IsModif.trans'`, `.whiskerLeft`, `.whiskerRight`,
`.associator`, `.associator_inv`, `.leftUnitor`, `.symm`, `.congr_cell`; ComponentModification.lean, Hex25Unit.lean)
pasting the factors as in JumpStrandNat.lean l.166-231. -/
theorem jumpOverStrand_isModif (w : B) {T T' : B} (a : T ⟶ T') :
    IsModif (srcBottomPast S (𝟙 w ⊗ₘ a))
      (compNat (tlComp₂₂ w (srcBottomPast S a)) (crossOver_natural w a))
      (jumpOverStrand w T' S).hom (jumpOverStrand w T S).hom := by
  rw [srcBottomPast_eq_compNat S (𝟙 w ⊗ₘ a), tlComp₂₂_eq_whiskerNatLeft, srcBottomPast_eq_compNat S a]
  unfold crossOver_natural
  rw [tlComp₂₂_eq_whiskerNatLeft]
  -- the core under the idle last letter `a_{z₁,z₂,w⊗T}`
  have s1 := IsModif.associator_inv (lunitInvNaturality (𝟙 w ⊗ₘ a)) (blockInterchange S (𝟙 w ⊗ₘ a))
    (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))
  have s2 := IsModif.whiskerRight (jo_jumpOverCore_isModif S w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))
  -- reassociate the five letters of the core's target with the idle letter
  have s3 := IsModif.associator
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a)))
    (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))
  have s4 := IsModif.whiskerLeft
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (IsModif.associator (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a))
      (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a)))
  have s5 := IsModif.whiskerLeft
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (IsModif.whiskerLeft (slotKappaInv w (z₁ ⊗ z₂) a)
      (IsModif.associator (blockInterchange (braid w (z₁ ⊗ z₂)) a) (slotKappa (z₁ ⊗ z₂) w a)
        (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))))
  -- insert the unit of `a_{z₁,z₂,T}` under `w`
  have s6 := IsModif.whiskerLeft
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (IsModif.symm (θ := λ_ _) (θ' := λ_ _) (IsModif.leftUnitor (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (compNat (slotKappa (z₁ ⊗ z₂) w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a)))))))
  have s7 := IsModif.whiskerLeft
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (IsModif.whiskerRight (whiskerLeftEquivUnit_isModif (assocUnit_slotKappa_isModif z₁ z₂ a) w)
      (compNat (slotKappaInv w (z₁ ⊗ z₂) a) (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (compNat (slotKappa (z₁ ⊗ z₂) w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))))))
  -- reassociate to the two squares of the statement
  have s8 := IsModif.whiskerLeft
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (IsModif.associator (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a)) (whiskerNatLeft (𝟙 w) (slotKappaInv z₁ z₂ a))
      (compNat (slotKappaInv w (z₁ ⊗ z₂) a) (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (compNat (slotKappa (z₁ ⊗ z₂) w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))))))
  have s9 := IsModif.associator_inv
    (compNat (whiskerNatLeft (𝟙 w) (lunitInvNaturality a)) (whiskerNatLeft (𝟙 w) (blockInterchange S a)))
    (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a))
    (compNat (whiskerNatLeft (𝟙 w) (slotKappaInv z₁ z₂ a)) (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (compNat (slotKappa (z₁ ⊗ z₂) w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))))))
  have s10 := IsModif.whiskerRight (IsModif.associator (whiskerNatLeft (𝟙 w) (lunitInvNaturality a))
    (whiskerNatLeft (𝟙 w) (blockInterchange S a)) (whiskerNatLeft (𝟙 w) (slotKappa z₁ z₂ a)))
    (compNat (whiskerNatLeft (𝟙 w) (slotKappaInv z₁ z₂ a)) (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (compNat (slotKappa (z₁ ⊗ z₂) w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))))))
  -- the three letters of `U_w ⊗ ins_T S`
  have s11 := IsModif.whiskerRight
    (tensorLeftComp₃_isModif w (lunitInvNaturality a) (blockInterchange S a) (slotKappa z₁ z₂ a))
    (compNat (whiskerNatLeft (𝟙 w) (slotKappaInv z₁ z₂ a)) (compNat (slotKappaInv w (z₁ ⊗ z₂) a)
      (compNat (blockInterchange (braid w (z₁ ⊗ z₂)) a)
        (compNat (slotKappa (z₁ ⊗ z₂) w a) (slotKappa z₁ z₂ (𝟙 w ⊗ₘ a))))))
  have total := IsModif.trans' s1 (IsModif.trans' s2 (IsModif.trans' s3 (IsModif.trans' s4 (IsModif.trans' s5
    (IsModif.trans' s6 (IsModif.trans' s7 (IsModif.trans' s8 (IsModif.trans' s9 (IsModif.trans' s10 s11)))))))))
  refine IsModif.congr_cell total ?_ ?_ <;>
  · rw [jumpOverStrand_eq_core]
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
      whiskerLeft_comp, id_whiskerRight, Category.comp_id, Category.id_comp,
      Category.assoc]
    bicategory

end StrandJump

end BraidedMonoidalBicategory
end Cattrace
