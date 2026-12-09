import Cattrace.Bicategory.Monoidal.Weak.Braided
import Cattrace.Bicategory.Monoidal.UnitorsAgree

/-!
# The braiding letters at the unit words, trivialized — region B3a of `lem_braiding_unit_2cells_agree_weak`

DAG node `lem_braiding_unit_agree_weak_braid_unit_word_trivialization` (G3). Let `B` be a braided monoidal bicategory in the
fully weak sense (Stay, `ccb.tex` lines 1106-1180 for the braiding and its pseudonaturality 2-cells `b_{(f,g)}`; lines 841-875 for
the 2-unitors), `I` its unit, `b := b_{I,I}`, and `β : b ≅ U_{I⊗I}` any invertible 2-cell (for instance `braidUnitBetaIso`,
`lem_braiding_unit` (2a)). The braiding 1-cells at the unit words are conjugate to unit-word 1-cells:

* (a) `braidTensorUnitLeftIso : b_{I⊗I,I} ≅ (L_I ⊗ U) ⊙ b ⊙ (U ⊗ L_I^•)`, from the pseudonaturality 2-cell `b_{(L_I,U_I)}` by Stay's
  (V3) along the equivalence `U ⊗ L_I` (`varSrcLast`); `braidTensorUnitLeftTriv β : b_{I⊗I,I} ≅ τ := (L_I ⊗ U) ⊙ (U ⊗ L_I^•)`.
* (b) `braidTensorUnitRightIso : b_{I,I⊗I} ≅ (U ⊗ L_I) ⊙ b ⊙ (L_I^• ⊗ U)` from `b_{(U_I,L_I)}`; `braidTensorUnitRightTriv β`.
* (c) `braidTensorUnitBothIso : b_{I⊗I,I⊗I} ≅ (L_I ⊗ L_I) ⊙ b ⊙ (L_I^• ⊗ L_I^•)` from `b_{(L_I,L_I)}`; `braidTensorUnitBothTriv β :
  b_{I⊗I,I⊗I} ≅ U_{(I⊗I)⊗(I⊗I)}`, through `β` and the unit `tensorEquivUnit` of the tensored equivalence `L_I ⊗ L_I`.
* (d) `tauIsoAssoc : τ ≅ a_{I,I,I}` through `μ_{I,I}` (`middleTwoUnitor`), `θ₂ = unitorsAgreeStep₂ : L_I ⊗ U ≅ R_I ⊗ U`
  (`lem_unit_equivalences_agree` step 3) and the unit of `U ⊗ L_I`; `tauIsoAssocInv : τ' := (U ⊗ L_I) ⊙ (L_I^• ⊗ U) ≅ a^•_{I,I,I}`, the mirror
  (through `μ` solved along `a`, `varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)`, and `θ₂⁻¹`).
* (e) the pseudonaturality 2-cells of `a`, `a^•` at triples of 1-cells among `{b, U}` are conjugate, through `β` in the braiding slot
  (`StrongTrans.naturality_naturality`), to the cells at identities: `assocNat_braid_fst_conj`, `assocNat_braid_snd_conj`,
  `assocNat_braid_thd_conj`, `assocInvNat_braid_fst_conj`, `assocInvNat_braid_thd_conj` (the faces R4, R5, R9-R12 of Stay's axiom (5) at `I⁴`).
The six braiding-letter trivializations `triv*`, the words of axiom (5) at `I⁴` and the four B3a trivializations `tL₁ tL₂ tR₁ tR₂` live in
the B3 module `Shuffle22AtUnit` (region B3b, namespace `Shuffle22`), which instantiates its hypothesis `bb : b_{I⊗I,I⊗I} ≅ 𝟙` with
`braidTensorUnitBothTriv β` from here.

Shared with `lem_braiding_unit_agree_weak_hexagon_faces_at_unit` (i)/(ii): its conjugating cells `hexRSrcNat`/`hexRTgtNat` at `(L_I, U, U)`
contain the same `b_{(L_I,U)}`, `b_{(L_I,U⊗U)}`. Conventions as in `Cattrace.Bicategory.Monoidal.BraidingUnitAgree` (`I := unitObj B`, composition
diagrammatic). This brick imports only the defining modules (`Weak.Braided`, `UnitorsAgree`), never the parent statement module
`BraidingUnitAgreeWeak`, which the assembly step D imports it into.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section TensorEquiv

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit of the tensor `s₁ ⊗ s₂` of two adjoint equivalences, with inverse `s₁' ⊗ s₂'`: the unit constraint `ι` of `⊗`
inverted, `⊗` applied to `(η₁, η₂)`, and the tensorator (`tensorLeftComp`'s pattern with both factors varying). -/
def tensorEquivUnit {X₁ Y₁ X₂ Y₂ : B} {s₁ : X₁ ⟶ Y₁} {s₁' : Y₁ ⟶ X₁} {s₂ : X₂ ⟶ Y₂} {s₂' : Y₂ ⟶ X₂}
    (η₁ : 𝟙 X₁ ≅ s₁ ≫ s₁') (η₂ : 𝟙 X₂ ≅ s₂ ≫ s₂') :
    𝟙 (X₁ ⊗ X₂) ≅ (s₁ ⊗ₘ s₂) ≫ (s₁' ⊗ₘ s₂') :=
  ((tensorFun B).mapId (X₁, X₂)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod η₁ η₂) ≪≫
    (tensorFun B).mapComp (s₁ ×ₘ s₂) (s₁' ×ₘ s₂')

/-- The counit of the tensor of two adjoint equivalences, mirror of `tensorEquivUnit`. -/
def tensorEquivCounit {X₁ Y₁ X₂ Y₂ : B} {s₁ : X₁ ⟶ Y₁} {s₁' : Y₁ ⟶ X₁} {s₂ : X₂ ⟶ Y₂} {s₂' : Y₂ ⟶ X₂}
    (ε₁ : s₁' ≫ s₁ ≅ 𝟙 Y₁) (ε₂ : s₂' ≫ s₂ ≅ 𝟙 Y₂) :
    (s₁' ⊗ₘ s₂') ≫ (s₁ ⊗ₘ s₂) ≅ 𝟙 (Y₁ ⊗ Y₂) :=
  ((tensorFun B).mapComp (s₁' ×ₘ s₂') (s₁ ×ₘ s₂)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod ε₁ ε₂) ≪≫
    (tensorFun B).mapId (Y₁, Y₂)

end TensorEquiv

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]

local notation "I" => unitObj B

/-- `η^L_I : 𝟙 (I ⊗ I) ≅ L_I ⊙ L_I^•`, the unit of the component adjoint equivalence `L_I`. -/
abbrev lunitUnitI : 𝟙 (I ⊗ I) ≅ lunit I ≫ lunitInv I := Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) I

/-! ### (a)-(c): the braidings at the unit words -/

/-- (a) `b_{I⊗I,I} ≅ (L_I ⊗ U) ⊙ b ⊙ (U ⊗ L_I^•)`: Stay's (V3) of `b_{(L_I,U_I)}⁻¹ : b_{I⊗I,I} ⊙ (U ⊗ L_I) ≅ (L_I ⊗ U) ⊙ b` along
the equivalence `U ⊗ L_I` (unit `whiskerLeftEquivUnit I η^L_I`). -/
def braidTensorUnitLeftIso :
    braid (I ⊗ I) I ≅ (lunit I ⊗ₘ 𝟙 I) ≫ braid I I ≫ (𝟙 I ⊗ₘ lunitInv I) :=
  varSrcLast (whiskerLeftEquivUnit I lunitUnitI) (braidNat (lunit I) (𝟙 I)).symm ≪≫ α_ _ _ _

/-- (b) `b_{I,I⊗I} ≅ (U ⊗ L_I) ⊙ b ⊙ (L_I^• ⊗ U)`: (V3) of `b_{(U_I,L_I)}⁻¹` along `L_I ⊗ U`. -/
def braidTensorUnitRightIso :
    braid I (I ⊗ I) ≅ (𝟙 I ⊗ₘ lunit I) ≫ braid I I ≫ (lunitInv I ⊗ₘ 𝟙 I) :=
  varSrcLast (whiskerRightEquivUnit lunitUnitI I) (braidNat (𝟙 I) (lunit I)).symm ≪≫ α_ _ _ _

/-- (c) `b_{I⊗I,I⊗I} ≅ (L_I ⊗ L_I) ⊙ b ⊙ (L_I^• ⊗ L_I^•)`: (V3) of `b_{(L_I,L_I)}⁻¹` along `L_I ⊗ L_I`. -/
def braidTensorUnitBothIso :
    braid (I ⊗ I) (I ⊗ I) ≅ (lunit I ⊗ₘ lunit I) ≫ braid I I ≫ (lunitInv I ⊗ₘ lunitInv I) :=
  varSrcLast (tensorEquivUnit lunitUnitI lunitUnitI) (braidNat (lunit I) (lunit I)).symm ≪≫ α_ _ _ _

/-- (a) trivialized along `β`: `b_{I⊗I,I} ≅ τ = (L_I ⊗ U) ⊙ (U ⊗ L_I^•)`. -/
def braidTensorUnitLeftTriv (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braid (I ⊗ I) I ≅ (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I) :=
  braidTensorUnitLeftIso ≪≫
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (lunit I ⊗ₘ 𝟙 I) (whiskerRightIso β (𝟙 I ⊗ₘ lunitInv I)) ≪⊗≫ Iso.refl _)

/-- (b) trivialized along `β`: `b_{I,I⊗I} ≅ τ' = (U ⊗ L_I) ⊙ (L_I^• ⊗ U)`. -/
def braidTensorUnitRightTriv (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braid I (I ⊗ I) ≅ (𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I) :=
  braidTensorUnitRightIso ≪≫
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (𝟙 I ⊗ₘ lunit I) (whiskerRightIso β (lunitInv I ⊗ₘ 𝟙 I)) ≪⊗≫ Iso.refl _)

/-- (c) trivialized along `β`: `b_{I⊗I,I⊗I} ≅ U_{(I⊗I)⊗(I⊗I)}`, the unit of `L_I ⊗ L_I` cancelling the two outer letters. -/
def braidTensorUnitBothTriv (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    braid (I ⊗ I) (I ⊗ I) ≅ 𝟙 ((I ⊗ I) ⊗ (I ⊗ I)) :=
  braidTensorUnitBothIso ≪≫
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (lunit I ⊗ₘ lunit I) (whiskerRightIso β (lunitInv I ⊗ₘ lunitInv I)) ≪⊗≫
      Iso.refl _) ≪≫ (tensorEquivUnit lunitUnitI lunitUnitI).symm

/-! ### (d): the trivialized braidings against the associator -/

/-- (d) `τ = (L_I ⊗ U) ⊙ (U ⊗ L_I^•) ≅ a_{I,I,I}`: `θ₂ : L_I ⊗ U ≅ R_I ⊗ U`, `μ_{I,I} : R_I ⊗ U ≅ a ⊙ (U ⊗ L_I)`, and the unit of `U ⊗ L_I`. -/
def tauIsoAssoc : (lunit I ⊗ₘ 𝟙 I) ≫ (𝟙 I ⊗ₘ lunitInv I) ≅ assoc I I I :=
  whiskerRightIso unitorsAgreeStep₂ (𝟙 I ⊗ₘ lunitInv I) ≪≫
    whiskerRightIso (middleTwoUnitor I I) (𝟙 I ⊗ₘ lunitInv I) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (assoc I I I) (whiskerLeftEquivUnit I lunitUnitI).symm ≪≫ ρ_ _

/-- (d') `τ' = (U ⊗ L_I) ⊙ (L_I^• ⊗ U) ≅ a^•_{I,I,I}`: `μ_{I,I}` solved along `a` (`U ⊗ L_I ≅ a^• ⊙ (R_I ⊗ U)`), `θ₂⁻¹`, and the unit of `L_I ⊗ U`. -/
def tauIsoAssocInv : (𝟙 I ⊗ₘ lunit I) ≫ (lunitInv I ⊗ₘ 𝟙 I) ≅ assocInv I I I :=
  whiskerRightIso (varTgtFirst (assocCounit I I I) (middleTwoUnitor I I)).symm (lunitInv I ⊗ₘ 𝟙 I) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso (assocInv I I I) (whiskerRightIso unitorsAgreeStep₂.symm (lunitInv I ⊗ₘ 𝟙 I)) ≪≫
    whiskerLeftIso (assocInv I I I) (whiskerRightEquivUnit lunitUnitI I).symm ≪≫ ρ_ _

/-! ### (e): the pseudonaturality cells of `a`, `a^•` at braiding slots are conjugate to those at identities

The tensored 2-cells are spelled with nested `(tensorFun B).map₂`, which is what the composite pseudofunctors `assocSource`,
`assocTarget` compute definitionally (the spelling `braidNat_natural` relies on). -/

/-- `(β ⊗ U) ⊗ U : (b ⊗ U) ⊗ U ⟶ (U₂ ⊗ U) ⊗ U` -/
abbrev betaFst₂ (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    ((braid I I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) ⟶ ((𝟙 (I ⊗ I) ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 I) :=
  (tensorFun B).map₂ ((tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 I)) ×ₘ 𝟙 (𝟙 I))
/-- `β ⊗ (U ⊗ U) : b ⊗ (U ⊗ U) ⟶ U₂ ⊗ (U ⊗ U)` -/
abbrev betaFst₂' (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    (braid I I ⊗ₘ (𝟙 I ⊗ₘ 𝟙 I)) ⟶ (𝟙 (I ⊗ I) ⊗ₘ (𝟙 I ⊗ₘ 𝟙 I)) :=
  (tensorFun B).map₂ (β.hom ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ 𝟙 (𝟙 I)))
/-- `(U ⊗ U) ⊗ β` -/
abbrev betaThd₂ (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ braid I I) ⟶ ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ 𝟙 (I ⊗ I)) :=
  (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ 𝟙 (𝟙 I)) ×ₘ β.hom)
/-- `U ⊗ (U ⊗ β)` -/
abbrev betaThd₂' (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ braid I I)) ⟶ (𝟙 I ⊗ₘ (𝟙 I ⊗ₘ 𝟙 (I ⊗ I))) :=
  (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ β.hom))
/-- `(U ⊗ β) ⊗ U` -/
abbrev betaSnd₂ (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    ((𝟙 I ⊗ₘ braid I I) ⊗ₘ 𝟙 I) ⟶ ((𝟙 I ⊗ₘ 𝟙 (I ⊗ I)) ⊗ₘ 𝟙 I) :=
  (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ β.hom) ×ₘ 𝟙 (𝟙 I))
/-- `U ⊗ (β ⊗ U)` -/
abbrev betaSnd₂' (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    (𝟙 I ⊗ₘ (braid I I ⊗ₘ 𝟙 I)) ⟶ (𝟙 I ⊗ₘ (𝟙 (I ⊗ I) ⊗ₘ 𝟙 I)) :=
  (tensorFun B).map₂ (𝟙 (𝟙 I) ×ₘ (tensorFun B).map₂ (β.hom ×ₘ 𝟙 (𝟙 I)))

/-- (e) at `(b, U, U)` (face R4 of (5) at I⁴): `naturality_naturality` of `a` along `β ×ₘ 𝟙 ×ₘ 𝟙`. -/
theorem assocNat_braid_fst_conj (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    betaFst₂ β ▷ assoc (I ⊗ I) I I ≫ (assocNat (𝟙 (I ⊗ I)) (𝟙 I) (𝟙 I)).hom =
      (assocNat (braid I I) (𝟙 I) (𝟙 I)).hom ≫ assoc (I ⊗ I) I I ◁ betaFst₂' β :=
  (assocEquiv B).hom.naturality_naturality (a := (I ⊗ I, I, I)) (b := (I ⊗ I, I, I))
    (f := braid I I ×ₘ (𝟙 I ×ₘ 𝟙 I)) (g := 𝟙 (I ⊗ I) ×ₘ (𝟙 I ×ₘ 𝟙 I)) (β.hom ×ₘ (𝟙 (𝟙 I) ×ₘ 𝟙 (𝟙 I)))

/-- (e) at `(U, U, b)` (faces R5, R11). -/
theorem assocNat_braid_thd_conj (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    betaThd₂ β ▷ assoc I I (I ⊗ I) ≫ (assocNat (𝟙 I) (𝟙 I) (𝟙 (I ⊗ I))).hom =
      (assocNat (𝟙 I) (𝟙 I) (braid I I)).hom ≫ assoc I I (I ⊗ I) ◁ betaThd₂' β :=
  (assocEquiv B).hom.naturality_naturality (a := (I, I, I ⊗ I)) (b := (I, I, I ⊗ I))
    (f := 𝟙 I ×ₘ (𝟙 I ×ₘ braid I I)) (g := 𝟙 I ×ₘ (𝟙 I ×ₘ 𝟙 (I ⊗ I))) (𝟙 (𝟙 I) ×ₘ (𝟙 (𝟙 I) ×ₘ β.hom))

/-- (e) at `(U, b, U)` (faces R9, R10). -/
theorem assocNat_braid_snd_conj (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    betaSnd₂ β ▷ assoc I (I ⊗ I) I ≫ (assocNat (𝟙 I) (𝟙 (I ⊗ I)) (𝟙 I)).hom =
      (assocNat (𝟙 I) (braid I I) (𝟙 I)).hom ≫ assoc I (I ⊗ I) I ◁ betaSnd₂' β :=
  (assocEquiv B).hom.naturality_naturality (a := (I, I ⊗ I, I)) (b := (I, I ⊗ I, I))
    (f := 𝟙 I ×ₘ (braid I I ×ₘ 𝟙 I)) (g := 𝟙 I ×ₘ (𝟙 (I ⊗ I) ×ₘ 𝟙 I)) (𝟙 (𝟙 I) ×ₘ (β.hom ×ₘ 𝟙 (𝟙 I)))

/-- (e) for `a^•` at `(U, U, b)` (face R11). -/
theorem assocInvNat_braid_thd_conj (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    betaThd₂' β ▷ assocInv I I (I ⊗ I) ≫ (assocInvNat (𝟙 I) (𝟙 I) (𝟙 (I ⊗ I))).hom =
      (assocInvNat (𝟙 I) (𝟙 I) (braid I I)).hom ≫ assocInv I I (I ⊗ I) ◁ betaThd₂ β :=
  (assocEquiv B).inv.naturality_naturality (a := (I, I, I ⊗ I)) (b := (I, I, I ⊗ I))
    (f := 𝟙 I ×ₘ (𝟙 I ×ₘ braid I I)) (g := 𝟙 I ×ₘ (𝟙 I ×ₘ 𝟙 (I ⊗ I))) (𝟙 (𝟙 I) ×ₘ (𝟙 (𝟙 I) ×ₘ β.hom))

/-- (e) for `a^•` at `(b, U, U)` (face R12). -/
theorem assocInvNat_braid_fst_conj (β : braid I I ≅ 𝟙 (I ⊗ I)) :
    betaFst₂' β ▷ assocInv (I ⊗ I) I I ≫ (assocInvNat (𝟙 (I ⊗ I)) (𝟙 I) (𝟙 I)).hom =
      (assocInvNat (braid I I) (𝟙 I) (𝟙 I)).hom ≫ assocInv (I ⊗ I) I I ◁ betaFst₂ β :=
  (assocEquiv B).inv.naturality_naturality (a := (I ⊗ I, I, I)) (b := (I ⊗ I, I, I))
    (f := braid I I ×ₘ (𝟙 I ×ₘ 𝟙 I)) (g := 𝟙 (I ⊗ I) ×ₘ (𝟙 I ×ₘ 𝟙 I)) (β.hom ×ₘ (𝟙 (𝟙 I) ×ₘ 𝟙 (𝟙 I)))

end Cattrace.BraidedMonoidalBicategory
