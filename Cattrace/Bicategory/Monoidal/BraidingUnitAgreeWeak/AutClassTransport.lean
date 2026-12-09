import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.AutClassConjInvariant
import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeakBricks

/-!
# Transport of the class of an automorphism: along whiskering by an equivalence, and under the unit pseudofunctors

DAG node `lem_braiding_unit_agree_weak_aut_class_transport` (G3; the transport brick of the additive reading of regions B3c, C1, C2 of the
direct proof of `lem_braiding_unit_2cells_agree_weak`, `lean/.sandbox/G3/braiding_unit_plan_BU/PLAN.md` §11.4). The class `cl_W φ ∈ Aut(𝟙 X)`
of an automorphism `φ` of an invertible 1-cell `W : X ⟶ Y` is `autClass` of `lem_braiding_unit_agree_weak_aut_class_conj_invariant`.

(a) Any bicategory. For an invertible `T : X ⟶ Y` with inverse data `(T', ε_T : T ⊙ T' ≅ 𝟙 X)`:
* `autTransport ε_T : Aut(𝟙 Y) → Aut(𝟙 X)`, `u ↦ cl_T (r°⁻¹ ; (T ◁ u) ; r°)`, a homomorphism (`autTransport_trans`, `autTransport_refl`),
  injective given a unit `η_T : 𝟙 Y ≅ T' ⊙ T` (`autTransport_injective`);
* for an invertible `V : Y ⟶ Z` with inverse data `(V', ε_V)`, `T ⊙ V` has the inverse data `(V' ⊙ T', compCounit ε_T ε_V)` (and the unit
  `compUnit η_T η_V`), and the classes of whiskered automorphisms are: `autClass_whiskerLeft`: `cl_{T⊙V} (T ◁ φ) = autTransport ε_T (cl_V φ)`;
  `autClass_whiskerRight`: `cl_{T⊙V} (ψ ▷ V) = cl_T ψ`; the same for the relative classes `relClass` of 2-cells between different words
  (`relClass_whiskerLeft`, `relClass_whiskerRight`).

(b) A monoidal bicategory (`MonoidalBicategoryStruct`, nothing of the axioms). For an invertible `f : X ⟶ Y` with inverse data `(f', ε_f)` and
a unit `η_f`, and `θ : f ≅ f`: `autClass_tensorRightUnit`: `cl_{f ⊗ U_I} (θ ⊗ U_I) = autTransport ε_{R_X} (cl_f θ)` — the class of the image of
`θ` under `− ⊗ I` (with the inverse data `whiskerRightEquivCounit ε_f I` of `f ⊗ U_I`) is the transport of the class of `θ` along the right unitor
`R_X : X ⊗ I ⟶ X` (inverse data `(R•_X, η^R_X⁻¹)`); `autClass_tensorLeftUnit`: the mirror along `L_X` for `U_I ⊗ θ`. Proof: the pseudonaturality
of `R` in the 2-cell `θ` (`runitNat_natural₂`: `(θ ⊗ U) ▷ R_Y = R_f ; (R_X ◁ θ) ; R_f⁻¹`), then `autClass_whiskerRight`, the transport
`autClass_conj` along `R_f`, and `autClass_whiskerLeft`.

For `lem_braiding_unit_2cells_agree_weak`: the hexagon cells enter (H) (`lem_braiding_unit_agree_weak_shuffle22_at_unit`, faces R2, R3, R13,
R14) as `S ⊗ U`, `U ⊗ S`, `R⁻¹ ⊗ U`, `U ⊗ R⁻¹`, and (W) (`lem_braiding_unit_agree_weak_bridge`) as the whiskered `S⁻¹` (Φ3) and `R⁻¹` (Φ'3);
(a) and (b) express every such occurrence as a transport of the two unknowns `r̂ = cl R_{I,I,I}`, `ŝ = cl S_{I,I,I}` into one abelian group.

Source: no document states it (Eckmann–Hilton: `whiskerLeft_eq_whiskerRight_of_iso_id`, `VerticalMate.lean`; the unitor pseudonaturality, Stay
`ccb.tex` l. 837-840, Mathlib `StrongTrans.naturality_naturality`); the statements are the agent's (NL, 2026-11-17).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.Bicategory

section Whiskering

variable {C : Type u} [CategoryTheory.Bicategory.{w, v} C] {X Y Z : C}

/-- `tr_T u := cl_T (r°⁻¹ ; (T ◁ u) ; r°)`, the transport of `u ∈ Aut(𝟙 Y)` to `Aut(𝟙 X)` along the invertible `T : X ⟶ Y` with inverse data
`ε : T ≫ T' ≅ 𝟙 X`. -/
def autTransport {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u : 𝟙 Y ≅ 𝟙 Y) : 𝟙 X ≅ 𝟙 X :=
  autClass ε ((ρ_ T).symm ≪≫ whiskerLeftIso T u ≪≫ ρ_ T)

@[simp] theorem autTransport_hom {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u : 𝟙 Y ≅ 𝟙 Y) :
    (autTransport ε u).hom = ε.inv ≫ ((ρ_ T).inv ≫ T ◁ u.hom ≫ (ρ_ T).hom) ▷ T' ≫ ε.hom := by
  simp [autTransport, autClass]

/-- `tr_T` is a homomorphism. -/
theorem autTransport_trans {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (u v : 𝟙 Y ≅ 𝟙 Y) :
    autTransport ε (u ≪≫ v) = autTransport ε u ≪≫ autTransport ε v := by
  unfold autTransport
  rw [← autClass_trans]
  congr 1
  ext
  simp

theorem autTransport_refl {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) :
    autTransport ε (Iso.refl (𝟙 Y)) = Iso.refl (𝟙 X) := by
  unfold autTransport
  rw [← autClass_refl ε]
  congr 1
  ext
  simp

/-- `tr_T` is injective, given a unit `η : 𝟙 Y ≅ T' ≫ T`: `cl_T` is injective (`autClass_injective`) and so is `T ◁ −` (the left
cancellation along `T`, `Bicategory.leftCancel_whiskerLeft`). -/
theorem autTransport_injective {T : X ⟶ Y} {T' : Y ⟶ X} (ε : T ≫ T' ≅ 𝟙 X) (η : 𝟙 Y ≅ T' ≫ T)
    {u v : 𝟙 Y ≅ 𝟙 Y} (h : autTransport ε u = autTransport ε v) : u = v := by
  have h1 := autClass_injective ε η h
  have h2 := congrArg Iso.hom h1
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.cancel_iso_inv_left, cancel_mono] at h2
  ext
  calc u.hom = Bicategory.leftCancel η.symm (T ◁ u.hom) := (Bicategory.leftCancel_whiskerLeft η.symm u.hom).symm
    _ = Bicategory.leftCancel η.symm (T ◁ v.hom) := by rw [h2]
    _ = v.hom := Bicategory.leftCancel_whiskerLeft η.symm v.hom

/-- The inverse data of a composite `T ≫ V` of invertible 1-cells: `(V' ≫ T', a° ; (T ◁ (a°⁻¹ ; (ε_V ▷ T') ; l°)) ; ε_T)`. -/
def compCounit {T : X ⟶ Y} {T' : Y ⟶ X} (εT : T ≫ T' ≅ 𝟙 X) {V : Y ⟶ Z} {V' : Z ⟶ Y} (εV : V ≫ V' ≅ 𝟙 Y) :
    (T ≫ V) ≫ (V' ≫ T') ≅ 𝟙 X :=
  α_ T V (V' ≫ T') ≪≫ whiskerLeftIso T ((α_ V V' T').symm ≪≫ whiskerRightIso εV T' ≪≫ λ_ T') ≪≫ εT

/-- The unit of a composite `T ≫ V`: `η_V ; (V' ◁ (l°⁻¹ ; (η_T ▷ V) ; a°)) ; a°⁻¹ : 𝟙 Z ≅ (V' ≫ T') ≫ (T ≫ V)`. -/
def compUnit {T : X ⟶ Y} {T' : Y ⟶ X} (ηT : 𝟙 Y ≅ T' ≫ T) {V : Y ⟶ Z} {V' : Z ⟶ Y} (ηV : 𝟙 Z ≅ V' ≫ V) :
    𝟙 Z ≅ (V' ≫ T') ≫ (T ≫ V) :=
  ηV ≪≫ whiskerLeftIso V' ((λ_ V).symm ≪≫ whiskerRightIso ηT V ≪≫ α_ T' T V) ≪≫ (α_ V' T' (T ≫ V)).symm

/-- LEFT WHISKERING: `cl_{T⊙V} (T ◁ φ) = tr_T (cl_V φ)` for `φ : V ≅ V` (coherence: both sides are `ε_T⁻¹ ; (T ◁ (ε_V⁻¹ ; (φ ▷ V') ; ε_V)) ▷ T' ; ε_T`
up to associators and unitors). -/
theorem autClass_whiskerLeft {T : X ⟶ Y} {T' : Y ⟶ X} (εT : T ≫ T' ≅ 𝟙 X) {V : Y ⟶ Z} {V' : Z ⟶ Y}
    (εV : V ≫ V' ≅ 𝟙 Y) (φ : V ≅ V) :
    autClass (compCounit εT εV) (whiskerLeftIso T φ) = autTransport εT (autClass εV φ) := by
  ext
  simp only [autClass_hom, autTransport_hom, compCounit, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

/-- RIGHT WHISKERING: `cl_{T⊙V} (ψ ▷ V) = cl_T ψ` for `ψ : T ≅ T`: `ψ` passes the `V`-part by the interchange law and `ε_V⁻¹ ; ε_V` cancels. -/
theorem autClass_whiskerRight {T : X ⟶ Y} {T' : Y ⟶ X} (εT : T ≫ T' ≅ 𝟙 X) {V : Y ⟶ Z} {V' : Z ⟶ Y}
    (εV : V ≫ V' ≅ 𝟙 Y) (ψ : T ≅ T) :
    autClass (compCounit εT εV) (whiskerRightIso ψ V) = autClass εT ψ := by
  ext
  simp only [autClass_hom, compCounit, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  calc _ = εT.inv ≫ (𝟙 _ ⊗≫ (T ◁ (εV.inv ▷ T') ≫ ψ.hom ▷ ((V ≫ V') ≫ T')) ⊗≫ T ◁ (εV.hom ▷ T') ⊗≫ 𝟙 _) ≫
        εT.hom := by
        bicategory
    _ = εT.inv ≫ (𝟙 _ ⊗≫ ψ.hom ▷ (𝟙 Y ≫ T') ⊗≫ (T ◁ (εV.inv ▷ T') ≫ T ◁ (εV.hom ▷ T')) ⊗≫ 𝟙 _) ≫ εT.hom := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by
        rw [← whiskerLeft_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id]
        bicategory

/-- The relative class of a left-whiskered 2-cell `T ◁ θ`, through the whiskered reference isos, is the transport of the relative class of `θ`. -/
theorem relClass_whiskerLeft {T : X ⟶ Y} {T' : Y ⟶ X} (εT : T ≫ T' ≅ 𝟙 X) {V : Y ⟶ Z} {V' : Z ⟶ Y}
    (εV : V ≫ V' ≅ 𝟙 Y) {w₁ w₂ : Y ⟶ Z} (ρ₁ : w₁ ≅ V) (ρ₂ : w₂ ≅ V) (θ : w₁ ≅ w₂) :
    relClass (compCounit εT εV) (whiskerLeftIso T ρ₁) (whiskerLeftIso T ρ₂) (whiskerLeftIso T θ) =
      autTransport εT (relClass εV ρ₁ ρ₂ θ) := by
  unfold relClass
  rw [← autClass_whiskerLeft εT εV]
  congr 1
  ext
  simp

/-- The relative class of a right-whiskered 2-cell `θ ▷ V` is the relative class of `θ`. -/
theorem relClass_whiskerRight {T : X ⟶ Y} {T' : Y ⟶ X} (εT : T ≫ T' ≅ 𝟙 X) {V : Y ⟶ Z} {V' : Z ⟶ Y}
    (εV : V ≫ V' ≅ 𝟙 Y) {t₁ t₂ : X ⟶ Y} (ρ₁ : t₁ ≅ T) (ρ₂ : t₂ ≅ T) (θ : t₁ ≅ t₂) :
    relClass (compCounit εT εV) (whiskerRightIso ρ₁ V) (whiskerRightIso ρ₂ V) (whiskerRightIso θ V) =
      relClass εT ρ₁ ρ₂ θ := by
  unfold relClass
  rw [← autClass_whiskerRight εT εV]
  congr 1
  ext
  simp

end Whiskering

end Cattrace.Bicategory

namespace Cattrace.MonoidalBicategory

open Cattrace.Bicategory Cattrace.BraidedMonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

section UnitTensor

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {X Y : B}

/-- **UNIT-TENSOR TRANSPORT (right)**: for an invertible `f : X ⟶ Y` (inverse data `(f', ε_f)`, unit `η_f`) and `θ : f ≅ f`, the class of
`θ ⊗ U_I : f ⊗ U_I ≅ f ⊗ U_I` (the image of `θ` under `− ⊗ I`, `tensorRightIso₁₁ θ I` written out; inverse data `whiskerRightEquivCounit ε_f I`
of `f ⊗ U_I`) is the transport of the class of `θ` along the right unitor `R_X` (inverse data `(R•_X, (η^R_X)⁻¹)`). By `runitNat_natural₂`
(`(θ ⊗ U) ▷ R_Y = R_f ; (R_X ◁ θ) ; R_f⁻¹`), `autClass_whiskerRight`, `autClass_conj` along `R_f`, `autClass_whiskerLeft`. -/
theorem autClass_tensorRightUnit {f : X ⟶ Y} {f' : Y ⟶ X} (εf : f ≫ f' ≅ 𝟙 X) (ηf : 𝟙 Y ≅ f' ≫ f) (θ : f ≅ f) :
    autClass (whiskerRightEquivCounit εf (unitObj B))
        ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl (𝟙 (unitObj B))))) =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).symm (autClass εf θ) := by
  have hnat : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl (𝟙 (unitObj B))))) (runit Y) =
      runitNat f ≪≫ whiskerLeftIso (runit X) θ ≪≫ (runitNat f).symm := by
    ext
    simp only [whiskerRightIso_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact runitNat_natural₂ θ.hom
  have h1 := autClass_whiskerRight (whiskerRightEquivCounit εf (unitObj B))
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y).symm
    ((tensorFun B).map₂Iso (Iso.prod θ (Iso.refl (𝟙 (unitObj B)))))
  have h2 := autClass_conj
    (compCounit (whiskerRightEquivCounit εf (unitObj B)) (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y).symm)
    (compCounit (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).symm εf)
    (compUnit (whiskerRightEquivUnit ηf (unitObj B)) (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) Y).symm)
    (runitNat f) (whiskerLeftIso (runit X) θ)
  have h3 := autClass_whiskerLeft (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).symm εf θ
  exact h1.symm.trans ((congrArg (fun ι => autClass (compCounit (whiskerRightEquivCounit εf (unitObj B))
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Y).symm) ι) hnat).trans (h2.trans h3))

/-- **UNIT-TENSOR TRANSPORT (left)**: the mirror, `cl_{U_I ⊗ f} (U_I ⊗ θ) = tr_{L_X} (cl_f θ)` with the inverse data `whiskerLeftEquivCounit I ε_f`
and `(L•_X, (η^L_X)⁻¹)`, by `lunitNat_natural₂`. -/
theorem autClass_tensorLeftUnit {f : X ⟶ Y} {f' : Y ⟶ X} (εf : f ≫ f' ≅ 𝟙 X) (ηf : 𝟙 Y ≅ f' ≫ f) (θ : f ≅ f) :
    autClass (whiskerLeftEquivCounit (unitObj B) εf)
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) θ)) =
      autTransport (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).symm (autClass εf θ) := by
  have hnat : whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) θ)) (lunit Y) =
      lunitNat f ≪≫ whiskerLeftIso (lunit X) θ ≪≫ (lunitNat f).symm := by
    ext
    simp only [whiskerRightIso_hom, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact lunitNat_natural₂ θ.hom
  have h1 := autClass_whiskerRight (whiskerLeftEquivCounit (unitObj B) εf)
    (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y).symm
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) θ))
  have h2 := autClass_conj
    (compCounit (whiskerLeftEquivCounit (unitObj B) εf) (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y).symm)
    (compCounit (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).symm εf)
    (compUnit (whiskerLeftEquivUnit (unitObj B) ηf) (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) Y).symm)
    (lunitNat f) (whiskerLeftIso (lunit X) θ)
  have h3 := autClass_whiskerLeft (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).symm εf θ
  exact h1.symm.trans ((congrArg (fun ι => autClass (compCounit (whiskerLeftEquivCounit (unitObj B) εf)
    (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Y).symm) ι) hnat).trans (h2.trans h3))

end UnitTensor

end Cattrace.MonoidalBicategory
