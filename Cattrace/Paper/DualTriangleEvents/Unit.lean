import Cattrace.Paper.DualTriangleEvents.Counit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.TriangleCoherence

/-!
# `lem_dual_triangle_events_unit`: `dtbCE` is `adjQ.unit ⊗ U_{A*}` read on the events

The second bridging lemma of `Cattrace.Paper.DualTriangleEvents` (`def_dual_triangle_events_cells`): the cell `C_E : U_{S₀} ⟶ E_x ⊙ E*_8` of
the necklace (`dtbCE`: the unit box split, the unit slot, `d.evUnit` under `U_A ⊗ −`, `slotSinkSrc`) equals the unit of the split dual pair
`adjQ : Q ⊣ Q*` of `lem_dual_triangle_compare` tensored with `U_{A*}` and read on the events through `rdtCmpE6`, `rdtCmpEy` (`dtbCEOfAdj`).

The proof is the mirror of `Cattrace.Paper.DualTriangleEvents.Counit`, at the level of dual pairs: both sides are units of dual pairs
`E_x ⊣ E*_8` in events (`dtbAdjE'` of `Adjunctions`, `dtbAdjE''` below), and the two dual pairs are equal (`dtbAdjE''_eq`), assembled from
identities of adjunctions up to transport (`Cattrace.Paper.DualTriangleEvents.Transports`): the carried factors of `adj_Q ⊗ U` against the
factors of `adj_E` under `U_A ⊗ −` — (E1') the unitors through Stay's `μ` (`middleTwoUnitorMirror`, `middleTwoUnitorRev'`), (E2') the
evaluation through the pseudonaturality of `a•` — and the comparison of the composite transports with `rdtCmpE6`, `rdtCmpEy`, where G3's
`assocNat`-based cells meet the `assocInvNat`-based ones through the mate law `assocInvNat_hom_eq` (from `assocInvNat_inv_eq` of
`SlotUnitForms.TriangleCoherence`) and the right triangle identities of `a• ⊣ a`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- `a• ⊣ a` at `(A*, A, A*)` carried by `A ⊗ −`. -/
noncomputable abbrev dtbAdjAssocLeftInv : (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ⊣ (𝟙 A ⊗ₘ assoc d.dual A d.dual) :=
  (tensorLeft A).mapAdjunction (assocInvAdj d.dual A d.dual)

/-- The regroup adjoint equivalence read as `rg ⊣ rg'`: `a• ⊣ a` at `(A*, A, A*)` under `U_A ⊗ −`, then `a• ⊣ a` at `(A, A* ⊗ A, A*)`. -/
noncomputable def dtbAdjRgInv : dtbRg d ⊣ dtbRg' d :=
  (dtbAdjAssocLeftInv d).comp (assocInvAdj A (d.dual ⊗ A) d.dual)

/-- The unit of `rg ⊣ rg'` is `dtbRgCancel⁻¹`. -/
theorem dtbAdjRgInv_unit : (dtbAdjRgInv d).unit = (dtbRgCancel d).inv := by
  simp only [dtbAdjRgInv, Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, tensorLeft_mapAdjunction_unit,
    assocInvAdj_unit, dtbRgCancel, tlWhisk, tensorIdIso, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  bicategory

/-- `adj_Q` carried by `− ⊗ A*`. -/
noncomputable abbrev dtbAdjQU : (d.splitQ ⊗ₘ 𝟙 d.dual) ⊣ (d.splitQStar ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction d.adjQ

/-- The events dual pair `E_x ⊣ E*_8` built from the squares' side: `rg ⊣ rg'` then `adj_Q ⊗ U_{A*}`, read on the events through
`rdtCmpE6⁻¹`, `rdtCmpEy⁻¹`. -/
noncomputable def dtbAdjE'' : dtbEx d ⊣ dtbE8 d :=
  adjOfIsoRight (adjOfIsoLeft ((dtbAdjRgInv d).comp (dtbAdjQU d)) (rdtCmpE6 d).symm) (rdtCmpEy d).symm

/-- The unit of `dtbAdjE''` is `dtbCEOfAdj`. -/
theorem dtbAdjE''_unit : (dtbAdjE'' d).unit = dtbCEOfAdj d := by
  simp only [dtbAdjE'', adjOfIsoLeft, adjOfIsoRight, Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit,
    dtbAdjRgInv_unit, tensorRight_mapAdjunction_unit, dtbCEOfAdj, tensorIdIso, Iso.symm_hom, Category.assoc]
  bicategory

/-- `E ⊣ E*` carried by `− ⊗ A*`, then by `A ⊗ −`. -/
noncomputable abbrev dtbAdjEvLU : (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ⊣ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) :=
  (tensorLeft A).mapAdjunction (dtbAdjEvRight d d.dual)

/-- `E ⊣ E*` carried by `A ⊗ −`, then by `− ⊗ A*`. -/
noncomputable abbrev dtbAdjEvUL : ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ⊣ ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction d.adjEvLeft

/-- `L ⊣ L•` at `A*` carried by `A ⊗ −`. -/
noncomputable abbrev dtbAdjLL : (𝟙 A ⊗ₘ lunit d.dual) ⊣ (𝟙 A ⊗ₘ lunitInv d.dual) :=
  (tensorLeft A).mapAdjunction (lunitAdj d.dual)

/-- `R ⊣ R•` at `A` carried by `− ⊗ A*`. -/
noncomputable abbrev dtbAdjRU : (runit A ⊗ₘ 𝟙 d.dual) ⊣ (runitInv A ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction (runitAdj A)

/-- The unit `u_R : U_{X ⊗ I} ≅ R_X ⊙ R•_X` of the right unitor, typed on the tensor 1-cells. -/
def dtbRunitUnit (X : B) : 𝟙 (X ⊗ unitObj B) ≅ runit X ≫ runitInv X := Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X

theorem lunitAdj_counit' (X : B) : (lunitAdj X).counit = (dtbLunitCounit X).hom := rfl

theorem runitAdj_unit' (X : B) : (runitAdj X).unit = (dtbRunitUnit X).hom := rfl

/-- `middleTwoUnitorRev'` on `hom`, its cells typed on the tensor 1-cells (`rfl`). -/
theorem middleTwoUnitorRev'_hom' :
    (middleTwoUnitorRev' A d.dual).hom =
      (ρ_ (𝟙 A ⊗ₘ lunitInv d.dual)).inv ≫ (𝟙 A ⊗ₘ lunitInv d.dual) ◁ (assocCounit A (unitObj B) d.dual).inv ≫
        (α_ (𝟙 A ⊗ₘ lunitInv d.dual) (assocInv A (unitObj B) d.dual) (assoc A (unitObj B) d.dual)).inv ≫
        ((𝟙 A ⊗ₘ lunitInv d.dual) ◁
            ((ρ_ (assocInv A (unitObj B) d.dual)).inv ≫
              assocInv A (unitObj B) d.dual ◁
                (((tensorFun B).mapId (A ⊗ unitObj B, d.dual)).inv ≫
                  (tensorFun B).map₂ ((dtbRunitUnit A).hom ×ₘ 𝟙 (𝟙 d.dual)) ≫
                  (tensorRightComp (runit A) (runitInv A) d.dual).inv) ≫
              (α_ (assocInv A (unitObj B) d.dual) (runit A ⊗ₘ 𝟙 d.dual) (runitInv A ⊗ₘ 𝟙 d.dual)).inv ≫
              (middleTwoUnitorMirror A d.dual).inv ▷ (runitInv A ⊗ₘ 𝟙 d.dual)) ≫
          (α_ (𝟙 A ⊗ₘ lunitInv d.dual) (𝟙 A ⊗ₘ lunit d.dual) (runitInv A ⊗ₘ 𝟙 d.dual)).inv ≫
          ((tensorLeftComp A (lunitInv d.dual) (lunit d.dual)).hom ≫
            (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (dtbLunitCounit d.dual).hom) ≫ ((tensorFun B).mapId (A, d.dual)).hom) ▷
              (runitInv A ⊗ₘ 𝟙 d.dual) ≫
          (λ_ (runitInv A ⊗ₘ 𝟙 d.dual)).hom) ▷ assoc A (unitObj B) d.dual := rfl

/-- **(E1'), key identity**: `middleTwoUnitorRev'` is, by construction, the transpose of `middleTwoUnitorMirror⁻¹` under `L ⊣ L•` at
`A*` carried by `A ⊗ −` (counit side) and `a• ⊣ a` at `(A, I, A*)` followed by `R ⊣ R•` at `A` carried by `− ⊗ A*` (unit side). -/
theorem middleTwoUnitorRev'_hom_eq :
    (middleTwoUnitorRev' A d.dual).hom =
      conjugateEquiv (dtbAdjLL d) ((assocInvAdj A (unitObj B) d.dual).comp (dtbAdjRU d)) (middleTwoUnitorMirror A d.dual).inv := by
  rw [conjugateEquiv_apply', tensorLeft_mapAdjunction_counit, lunitAdj_counit', middleTwoUnitorRev'_hom']
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, assocInvAdj_unit, tensorRight_mapAdjunction_unit,
    runitAdj_unit']
  bicategory

/-- **(E1')**: `a• ⊣ a` at `(A, I, A*)` followed by `R ⊣ R•` at `A` carried by `− ⊗ A*` is `L ⊣ L•` at `A*` carried by `A ⊗ −`,
carried along Stay's `μ` (`middleTwoUnitorMirror`, left adjoints) and `middleTwoUnitorRev'` (right adjoints). -/
theorem dtbE1' :
    (assocInvAdj A (unitObj B) d.dual).comp (dtbAdjRU d) =
      adjOfIsoRight (adjOfIsoLeft (dtbAdjLL d) (middleTwoUnitorMirror A d.dual)) (middleTwoUnitorRev' A d.dual) := by
  rw [adj_eq_transport_conj ((assocInvAdj A (unitObj B) d.dual).comp (dtbAdjRU d)) (dtbAdjLL d) (middleTwoUnitorMirror A d.dual)]
  congr 1
  ext
  simp only [Iso.symm_hom, conjugateIsoEquiv_apply_inv]
  exact (middleTwoUnitorRev'_hom_eq d).symm


/-! Local names for the cells of (E2') (file-local notation; `A`, `d` are the section's). -/

set_option hygiene false in
local notation "aI" => (assoc A (unitObj B) d.dual)
set_option hygiene false in
local notation "aIi" => (assocInv A (unitObj B) d.dual)
set_option hygiene false in
local notation "aM" => (assoc A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "aMi" => (assocInv A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "EU" => (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "EU'" => (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "EAU" => ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "EAU'" => ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "ec" => (d.adjEv.counit)
set_option hygiene false in
local notation "uMi" => (assocUnit A (d.dual ⊗ A) d.dual).inv
set_option hygiene false in
local notation "cMh" => (assocCounit A (d.dual ⊗ A) d.dual).hom
set_option hygiene false in
local notation "cMi" => (assocCounit A (d.dual ⊗ A) d.dual).inv
set_option hygiene false in
local notation "uIh" => (assocUnit A (unitObj B) d.dual).hom
set_option hygiene false in
local notation "uIi" => (assocUnit A (unitObj B) d.dual).inv
set_option hygiene false in
local notation "nEi" => (assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)).inv
set_option hygiene false in
local notation "nE'i" => (assocInvNat (𝟙 A) d.ev (𝟙 d.dual)).inv
set_option hygiene false in
local notation "ι₀" => ((tensorFun B).mapId (unitObj B, d.dual))
set_option hygiene false in
local notation "κLU" => ((tensorLeftComp A (d.evDual ⊗ₘ 𝟙 d.dual) (d.ev ⊗ₘ 𝟙 d.dual)).hom ≫
  (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ((tensorRightComp d.evDual d.ev d.dual).hom ≫ (tensorFun B).map₂ (ec ×ₘ 𝟙 (𝟙 d.dual)) ≫
    ((tensorFun B).mapId (unitObj B, d.dual)).hom)) ≫ ((tensorFun B).mapId (A, unitObj B ⊗ d.dual)).hom)
set_option hygiene false in
local notation "κA'" => ((tensorLeftComp A d.evDual d.ev).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ ec) ≫
  ((tensorFun B).mapId (A, unitObj B)).hom)
set_option hygiene false in
local notation "κUL" => ((tensorRightComp (𝟙 A ⊗ₘ d.evDual) (𝟙 A ⊗ₘ d.ev) d.dual).hom ≫
  (tensorFun B).map₂ (κA' ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId (A ⊗ unitObj B, d.dual)).hom)
set_option hygiene false in
local notation "Ncc" => (assocInvNat (𝟙 A ≫ 𝟙 A) (d.evDual ≫ d.ev) (𝟙 d.dual ≫ 𝟙 d.dual))
set_option hygiene false in
local notation "N₁" => (assocInvNat (𝟙 A) (𝟙 (unitObj B)) (𝟙 d.dual))
set_option hygiene false in
local notation "SQ" => (squarePaste (assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)) (assocInvNat (𝟙 A) d.ev (𝟙 d.dual)))
set_option hygiene false in
local notation "W₁h" => (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 A ≫ 𝟙 A))
    ((tensorFun B).mapComp (d.evDual ×ₘ 𝟙 d.dual) (d.ev ×ₘ 𝟙 d.dual)))).hom ≫
  ((tensorFun B).mapComp (𝟙 A ×ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) (𝟙 A ×ₘ (d.ev ⊗ₘ 𝟙 d.dual))).hom)
set_option hygiene false in
local notation "W₂i" => (((tensorFun B).mapComp ((𝟙 A ⊗ₘ d.evDual) ×ₘ 𝟙 d.dual) ((𝟙 A ⊗ₘ d.ev) ×ₘ 𝟙 d.dual)).inv ≫
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 A ×ₘ d.evDual) (𝟙 A ×ₘ d.ev))
    (Iso.refl (𝟙 d.dual ≫ 𝟙 d.dual)))).inv)
set_option hygiene false in
local notation "XX" => ((tensorFun B).map₂ ((λ_ (𝟙 A)).hom ×ₘ (tensorFun B).map₂ (ec ×ₘ (λ_ (𝟙 d.dual)).hom)))
set_option hygiene false in
local notation "YY" => ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 A)).hom ×ₘ ec) ×ₘ (λ_ (𝟙 d.dual)).hom))
set_option hygiene false in
local notation "ιR" => (tlWhisk A ι₀ ≪≫ (tensorFun B).mapId (A, unitObj B ⊗ d.dual))
set_option hygiene false in
local notation "ιR'" => (tensorIdLeft A (unitObj B) (𝟙 d.dual) ≪≫ (tensorFun B).mapId (A ⊗ unitObj B, d.dual))

/-- The comparison of left adjoints for (E2'): `(U_A ⊗ (E ⊗ U)) ⊙ a•_{A,I,A*} ≅ a•_{A,A*⊗A,A*} ⊙ ((U_A ⊗ E) ⊗ U)`, the
pseudonaturality `assocInvNat` of `a•` at `(U_A, E, U_{A*})`. -/
noncomputable def dtbTauL₂' :
    (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) ≫ assocInv A (unitObj B) d.dual ≅
      assocInv A (d.dual ⊗ A) d.dual ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) :=
  assocInvNat (𝟙 A) d.ev (𝟙 d.dual)

/-- The comparison of right adjoints for (E2'): `a_{A,I,A*} ⊙ (U_A ⊗ (E* ⊗ U)) ≅ ((U_A ⊗ E*) ⊗ U) ⊙ a_{A,A*⊗A,A*}` — the counit of
`a` at `(A, A* ⊗ A, A*)` inserted, the pseudonaturality `assocInvNat` of `a•` at `(U_A, E*, U_{A*})`, the unit of `a` at `(A, I, A*)`
removed. -/
noncomputable def dtbTauR₂' :
    assoc A (unitObj B) d.dual ≫ (𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≅
      ((𝟙 A ⊗ₘ d.evDual) ⊗ₘ 𝟙 d.dual) ≫ assoc A (d.dual ⊗ A) d.dual :=
  whiskerLeftIso (assoc A (unitObj B) d.dual)
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ (assocCounit A (d.dual ⊗ A) d.dual).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat (𝟙 A) d.evDual (𝟙 d.dual)) (assoc A (d.dual ⊗ A) d.dual) ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (assocUnit A (unitObj B) d.dual).symm _ ≪≫ λ_ _

/-- The triangle identity of `a• ⊣ a` at `(A, A* ⊗ A, A*)`: the counit of `a` against `a•` is the unit of `a` against `a`. -/
theorem dtbE2'_tri : cMh ▷ aMi = (α_ aMi aM aMi).hom ≫ aMi ◁ uMi ≫ (ρ_ aMi).hom ≫ (λ_ aMi).inv := by
  have h : cMi ▷ aMi ⊗≫ aMi ◁ uMi = (λ_ aMi).hom ≫ (ρ_ aMi).inv :=
    (assocInvAdj A (d.dual ⊗ A) d.dual).left_triangle
  calc cMh ▷ aMi = cMh ▷ aMi ≫ ((λ_ aMi).hom ≫ (ρ_ aMi).inv) ≫ (ρ_ aMi).hom ≫ (λ_ aMi).inv := by simp
    _ = cMh ▷ aMi ≫ (cMi ▷ aMi ⊗≫ aMi ◁ uMi) ≫ (ρ_ aMi).hom ≫ (λ_ aMi).inv := by rw [h]
    _ = ((cMh ≫ cMi) ▷ aMi ⊗≫ aMi ◁ uMi) ≫ (ρ_ aMi).hom ≫ (λ_ aMi).inv := by bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

/-- The pasted square of the two pseudonaturality cells, inverted, in atoms. -/
theorem dtbE2'_sq_inv :
    (SQ).inv = (α_ aIi EAU EAU').inv ≫ nEi ▷ EAU' ≫ (α_ EU aMi EAU').hom ≫ EU ◁ nE'i ≫ (α_ EU EU' aIi).inv := by
  simp [squarePaste]

/-- The inverse of the pasted square through `Ncc⁻¹` (`assocInvNat_comp`). -/
theorem dtbE2'_sq_inv' : (SQ).inv = aIi ◁ W₂i ≫ (Ncc).inv ≫ W₁h ▷ aIi := by
  rw [assocInvNat_comp]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight, Category.comp_id]

/-- The pseudonaturality of `a•` at the 2-cell `(λ, P_E, λ)`, inverted. -/
theorem dtbE2'_nat : (Ncc).inv ≫ XX ▷ aIi = aIi ◁ YY ≫ (N₁).inv := by
  have h := assocInvNat_natural (f := 𝟙 A ≫ 𝟙 A) (f₁ := 𝟙 A) (g := d.evDual ≫ d.ev) (g₁ := 𝟙 (unitObj B))
    (h := 𝟙 d.dual ≫ 𝟙 d.dual) (h₁ := 𝟙 d.dual) (λ_ (𝟙 A)).hom ec (λ_ (𝟙 d.dual)).hom
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
  exact h

/-- The unit axiom of `a•` at `(A, I, A*)`, inverted. -/
theorem dtbE2'_N₁_inv : (N₁).inv = aIi ◁ (ιR').hom ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv ≫ (ιR).inv ▷ aIi := by
  rw [assocInvNat_id_id_id, unitSwapIso_inv]

/-- **(M')**: the tensorators and unit constraints of `⊗` on the strand `(U ⊙ U) ⊗ ((E* ⊙ E) ⊗ (U ⊙ U))`: `W₁` and the carried counit of
`E` under `U_A ⊗ (− ⊗ U_{A*})` are `⊗((λ, (P_E, λ)))` followed by the unit constraints of `U_A ⊗ (U_I ⊗ U_{A*})`. -/
theorem dtbE2'_M :
    W₁h ≫ κLU = XX ≫ (tlWhisk A ι₀).hom ≫ ((tensorFun B).mapId (A, unitObj B ⊗ d.dual)).hom := by
  simp only [tensorLeftComp, tensorRightComp, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · simp
  · simp [← PrelaxFunctor.map₂_comp]

/-- **(M₂')**: `W₂⁻¹`, `⊗(⊗((λ, P_E)), λ)` and the unit constraints of `U_{A⊗I} ⊗ U` are the carried counit of `E` under `(U_A ⊗ −) ⊗ U_{A*}`. -/
theorem dtbE2'_M₂ :
    ((tensorFun B).mapComp ((𝟙 A ⊗ₘ d.evDual) ×ₘ 𝟙 d.dual) ((𝟙 A ⊗ₘ d.ev) ×ₘ 𝟙 d.dual)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (𝟙 A ×ₘ d.evDual) (𝟙 A ×ₘ d.ev))
        (Iso.refl (𝟙 d.dual ≫ 𝟙 d.dual)))).inv ≫
      YY ≫ (tensorIdLeft A (unitObj B) (𝟙 d.dual)).hom ≫ ((tensorFun B).mapId (A ⊗ unitObj B, d.dual)).hom = κUL := by
  simp only [tensorRightComp, tensorLeftComp, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [← PrelaxFunctor.map₂_comp]
  · simp

/-- The bracket of (E2'): the two pseudonaturality cells and the carried counit under `U_A ⊗ (− ⊗ U)`, through the pseudonaturality of
`a•` at `P_E`, are the carried counit under `(U_A ⊗ −) ⊗ U`. -/
theorem dtbE2'_Kbr :
    ((α_ aIi EAU EAU').inv ≫ nEi ▷ EAU' ≫ (α_ EU aMi EAU').hom ≫ EU ◁ nE'i ≫ (α_ EU EU' aIi).inv) ≫ κLU ▷ aIi =
      aIi ◁ κUL ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv := by
  rw [← dtbE2'_sq_inv, dtbE2'_sq_inv', Category.assoc, Category.assoc, ← comp_whiskerRight, dtbE2'_M, comp_whiskerRight,
    comp_whiskerRight, reassoc_of% (dtbE2'_nat d), dtbE2'_N₁_inv]
  simp only [Iso.trans_inv, Iso.trans_hom, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight,
    Category.comp_id, ← whiskerLeft_comp_assoc]
  rw [dtbE2'_M₂]

/-- **(E2')**: `a• ⊣ a` at `(A, A* ⊗ A, A*)` followed by `E ⊣ E*` carried by `(U_A ⊗ −) ⊗ U_{A*}` is `E ⊣ E*` carried by `U_A ⊗ (− ⊗ U_{A*})`
followed by `a• ⊣ a` at `(A, I, A*)`, carried along `dtbTauL₂'` and `dtbTauR₂'`: the pseudonaturality cells of `a•` at `(U, E, U)` and
at `(U, E*, U)` are mates along the dual pair `E ⊣ E*`. -/
theorem dtbE2' :
    (assocInvAdj A (d.dual ⊗ A) d.dual).comp (dtbAdjEvUL d) =
      adjOfIsoRight (adjOfIsoLeft ((dtbAdjEvLU d).comp (assocInvAdj A (unitObj B) d.dual)) (dtbTauL₂' d)) (dtbTauR₂' d) := by
  apply Adjunction.ext_of_counit
  simp only [adjOfIsoLeft, adjOfIsoRight, Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, assocInvAdj_counit,
    tensorRight_mapAdjunction_counit, tensorLeft_mapAdjunction_counit]
  simp only [dtbTauL₂', dtbTauR₂', Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
    Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ uIh ▷ (EAU ≫ aM ≫ aMi ≫ EAU') ⊗≫
        aI ◁ (nEi ▷ (aM ≫ aMi ≫ EAU') ⊗≫ EU ◁ ((cMh ▷ aMi) ▷ EAU') ⊗≫ EU ◁ nE'i ⊗≫ κLU ▷ aIi) ⊗≫ uIi := by
        bicategory
    _ = 𝟙 _ ⊗≫ uIh ▷ (EAU ≫ aM ≫ aMi ≫ EAU') ⊗≫
        aI ◁ (nEi ▷ (aM ≫ aMi ≫ EAU') ⊗≫
          EU ◁ (((α_ aMi aM aMi).hom ≫ aMi ◁ uMi ≫ (ρ_ aMi).hom ≫ (λ_ aMi).inv) ▷ EAU') ⊗≫ EU ◁ nE'i ⊗≫ κLU ▷ aIi) ⊗≫
        uIi := by
        rw [dtbE2'_tri]
    -- the unit of `a` at `(A, A* ⊗ A, A*)` before the pseudonaturality cell at `E*`
    _ = 𝟙 _ ⊗≫ uIh ▷ (EAU ≫ aM ≫ aMi ≫ EAU') ⊗≫
        aI ◁ ((nEi ▷ ((aM ≫ aMi) ≫ EAU') ≫ (EU ≫ aMi) ◁ (uMi ▷ EAU')) ⊗≫ EU ◁ nE'i ⊗≫ κLU ▷ aIi) ⊗≫ uIi := by
        bicategory
    _ = 𝟙 _ ⊗≫ uIh ▷ (EAU ≫ aM ≫ aMi ≫ EAU') ⊗≫
        aI ◁ (((aIi ≫ EAU) ◁ (uMi ▷ EAU') ≫ nEi ▷ (𝟙 _ ≫ EAU')) ⊗≫ EU ◁ nE'i ⊗≫ κLU ▷ aIi) ⊗≫ uIi := by
        rw [← whisker_exchange]
    -- and before the unit of `a` at `(A, I, A*)`
    _ = 𝟙 _ ⊗≫ (uIh ▷ (EAU ≫ ((aM ≫ aMi) ≫ EAU')) ≫ (aI ≫ aIi) ◁ (EAU ◁ (uMi ▷ EAU'))) ⊗≫
        aI ◁ (nEi ▷ EAU' ⊗≫ EU ◁ nE'i ⊗≫ κLU ▷ aIi) ⊗≫ uIi := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (EAU ◁ (uMi ▷ EAU')) ≫ uIh ▷ (EAU ≫ (𝟙 _ ≫ EAU'))) ⊗≫
        aI ◁ (nEi ▷ EAU' ⊗≫ EU ◁ nE'i ⊗≫ κLU ▷ aIi) ⊗≫ uIi := by
        rw [← whisker_exchange]
    -- the bracket
    _ = 𝟙 _ ⊗≫ EAU ◁ (uMi ▷ EAU') ⊗≫ uIh ▷ (EAU ≫ EAU') ⊗≫
        aI ◁ (((α_ aIi EAU EAU').inv ≫ nEi ▷ EAU' ≫ (α_ EU aMi EAU').hom ≫ EU ◁ nE'i ≫ (α_ EU EU' aIi).inv) ≫
          κLU ▷ aIi) ⊗≫ uIi := by
        bicategory
    _ = 𝟙 _ ⊗≫ EAU ◁ (uMi ▷ EAU') ⊗≫ uIh ▷ (EAU ≫ EAU') ⊗≫ aI ◁ (aIi ◁ κUL ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv) ⊗≫ uIi := by
        rw [dtbE2'_Kbr]
    -- the unit of `a` at `(A, I, A*)` past the carried counit, against its inverse
    _ = 𝟙 _ ⊗≫ EAU ◁ (uMi ▷ EAU') ⊗≫ (uIh ▷ (EAU ≫ EAU') ≫ (aI ≫ aIi) ◁ κUL) ⊗≫ uIi := by
        bicategory
    _ = 𝟙 _ ⊗≫ EAU ◁ (uMi ▷ EAU') ⊗≫ (𝟙 _ ◁ κUL ≫ uIh ▷ 𝟙 _) ⊗≫ uIi := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ EAU ◁ (uMi ▷ EAU') ⊗≫ κUL ⊗≫ (uIh ≫ uIi) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory


/-- `W ⊗ −` on a composite adjunction, as the transported composite of the carried adjunctions (typed on the tensor 1-cells). -/
theorem tensorLeft_mapAdjunction_comp_eq (W : B) {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (tensorLeft W).mapAdjunction (adj₁.comp adj₂) =
      adjOfIsoRight (adjOfIsoLeft
        (((tensorLeft W).mapAdjunction adj₁ : (𝟙 W ⊗ₘ f₁) ⊣ (𝟙 W ⊗ₘ g₁)).comp
          ((tensorLeft W).mapAdjunction adj₂ : (𝟙 W ⊗ₘ f₂) ⊣ (𝟙 W ⊗ₘ g₂)))
        (tensorLeftComp W f₁ f₂)) (tensorLeftComp W g₂ g₁) := by
  rw [mapAdjunction_comp_eq', tensorLeft_mapComp_eq, tensorLeft_mapComp_eq]
  rfl

/-- `adj_Q ⊗ U` as the transported composite of its two carried factors, typed on the tensor 1-cells. -/
theorem dtbAdjQU_eq :
    dtbAdjQU d =
      adjOfIsoRight (adjOfIsoLeft ((dtbAdjEvUL d).comp (dtbAdjRU d)) (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) d.dual))
        (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual) := by
  rw [dtbAdjQU, TwoDualizableData.adjQ, tensorRight_mapAdjunction_comp_eq]
  rfl

/-- `dtbAdjE` as the transported composite of the three carried factors, typed on the tensor 1-cells. -/
theorem dtbAdjE_eq :
    dtbAdjE d =
      adjOfIsoRight (adjOfIsoLeft
        ((dtbAdjAssocLeftInv d).comp
          (adjOfIsoRight (adjOfIsoLeft ((dtbAdjEvLU d).comp (dtbAdjLL d)) (tensorLeftComp A (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)))
            (tensorLeftComp A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual))))
        (tensorLeftComp A (assocInv d.dual A d.dual) ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))
        (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assoc d.dual A d.dual)) := by
  rw [dtbAdjE, dtbAdjE0, tensorLeft_mapAdjunction_comp_eq, tensorLeft_mapAdjunction_comp_eq]
  rfl


/-- `assocInvNat_inv_eq` read on `hom`: the pseudonaturality cell of `a•` is the mate of that of `a` (the counit of `a` at the source
triple inserted, the unit of `a` at the target triple removed). -/
theorem assocInvNat_hom_eq {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (assocInvNat f g h).hom =
      𝟙 _ ⊗≫ (assocCounit X Y Z).inv ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
        assocInv X Y Z ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ⊗≫
        assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv) ⊗≫ 𝟙 _ := by
  have key : (assocInvNat f g h).inv ≫
      (𝟙 _ ⊗≫ (assocCounit X Y Z).inv ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z') ⊗≫
        assocInv X Y Z ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ⊗≫
        assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv) ⊗≫ 𝟙 _) = 𝟙 _ := by
    rw [assocInvNat_inv_eq]
    calc _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom) ⊗≫
          assocInv X Y Z ◁ ((assocNat f g h).hom ▷ assocInv X' Y' Z') ⊗≫
          (((assocCounit X Y Z).hom ≫ (assocCounit X Y Z).inv) ▷ ((f ⊗ₘ (g ⊗ₘ h)) ≫ assocInv X' Y' Z')) ⊗≫
          assocInv X Y Z ◁ ((assocNat f g h).inv ▷ assocInv X' Y' Z') ⊗≫
          assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').hom) ⊗≫
          assocInv X Y Z ◁ (((assocNat f g h).hom ≫ (assocNat f g h).inv) ▷ assocInv X' Y' Z') ⊗≫
          assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ (assocUnit X' Y' Z').inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
      _ = 𝟙 _ ⊗≫ assocInv X Y Z ◁ (((f ⊗ₘ g) ⊗ₘ h) ◁ ((assocUnit X' Y' Z').hom ≫ (assocUnit X' Y' Z').inv)) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
      _ = _ := by rw [Iso.hom_inv_id, whiskerLeft_id]; bicategory
  rw [Iso.inv_comp_eq, Category.comp_id] at key
  exact key.symm

/-- `middleTwoUnitorMirror` on `hom`, its cells typed (`rfl`). -/
theorem middleTwoUnitorMirror_hom' :
    (middleTwoUnitorMirror A d.dual).hom =
      (((λ_ (𝟙 A ⊗ₘ lunit d.dual)).inv ≫ (assocCounit A (unitObj B) d.dual).inv ▷ (𝟙 A ⊗ₘ lunit d.dual)) ≫
        (α_ (assocInv A (unitObj B) d.dual) (assoc A (unitObj B) d.dual) (𝟙 A ⊗ₘ lunit d.dual)).hom) ≫
        assocInv A (unitObj B) d.dual ◁ (middleTwoUnitor A d.dual).inv := rfl

/-- The tensorator of `W ⊗ −` over three factors, right-nested, against the left-nested one and the associator
(`Pseudofunctor.map₂_associator` for `tensorLeft W`). -/
theorem tensorLeftComp_right_nested (W : B) {a b c e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (tensorLeftComp W f g).hom ▷ (𝟙 W ⊗ₘ h) ≫ (tensorLeftComp W (f ≫ g) h).hom ≫
        (tensorFun B).map₂ (a := (W, a)) (b := (W, e)) (𝟙 (𝟙 W) ×ₘ (α_ f g h).hom) =
      (α_ _ _ _).hom ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).hom ≫ (tensorLeftComp W f (g ≫ h)).hom := by
  have E : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (α_ f g h))).hom =
      (tensorLeftComp W (f ≫ g) h).inv ≫ (tensorLeftComp W f g).inv ▷ (𝟙 W ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).hom ≫ (tensorLeftComp W f (g ≫ h)).hom := by
    have E := (tensorLeft W).map₂_associator f g h
    simp only [tensorLeft_map₂, tensorLeft_map, tensorLeft_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at E
    exact E
  rw [show (tensorFun B).map₂ (a := (W, a)) (b := (W, e)) (𝟙 (𝟙 W) ×ₘ (α_ f g h).hom) =
    ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (α_ f g h))).hom from rfl, E]
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]

/-! Local names for the comparisons Φl', Φr'. -/

set_option hygiene false in
local notation "RU1" => (runit A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "RUi1" => (runitInv A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "LL1" => (𝟙 A ⊗ₘ lunit d.dual)
set_option hygiene false in
local notation "LLi1" => (𝟙 A ⊗ₘ lunitInv d.dual)
set_option hygiene false in
local notation "Aa" => (𝟙 A ⊗ₘ assocInv d.dual A d.dual)
set_option hygiene false in
local notation "Aa'" => (𝟙 A ⊗ₘ assoc d.dual A d.dual)
set_option hygiene false in
local notation "VM" => (varTgtFirst (assocCounit A (d.dual ⊗ A) d.dual) (assocNat (𝟙 A) d.ev (𝟙 d.dual)))
set_option hygiene false in
local notation "μμ" => (middleTwoUnitor A d.dual)
set_option hygiene false in
local notation "Mir" => (middleTwoUnitorMirror A d.dual)
set_option hygiene false in
local notation "Rev" => (middleTwoUnitorRev' A d.dual)
set_option hygiene false in
local notation "nE'h" => (assocInvNat (𝟙 A) d.ev (𝟙 d.dual)).hom
set_option hygiene false in
local notation "NEs" => (assocNat (𝟙 A) d.evDual (𝟙 d.dual))
set_option hygiene false in
local notation "tRCQ" => (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) d.dual)
set_option hygiene false in
local notation "tRCQs" => (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual)
set_option hygiene false in
local notation "tLC1" => (tensorLeftComp A (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual))
set_option hygiene false in
local notation "tLC2" => (tensorLeftComp A (assocInv d.dual A d.dual) ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))
set_option hygiene false in
local notation "tLC3" => (tensorLeftComp A (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual))
set_option hygiene false in
local notation "tLC4" => (tensorLeftComp A (lunitInv d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual))
set_option hygiene false in
local notation "tLC5" => (tensorLeftComp A (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "tLC6" => (tensorLeftComp A (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) (assoc d.dual A d.dual))




set_option hygiene false in
local notation "NE" => (assocNat (𝟙 A) d.ev (𝟙 d.dual))
set_option hygiene false in
local notation "cIi" => (assocCounit A (unitObj B) d.dual).inv
set_option hygiene false in
local notation "cIh" => (assocCounit A (unitObj B) d.dual).hom

/-- `varTgtFirst` of the counit of `a` at `(A, A* ⊗ A, A*)` and the pseudonaturality of `a` at `(U_A, E, U_{A*})`, on `hom` (`rfl`). -/
theorem dtbVM_hom' : (VM).hom = aMi ◁ (NE).hom ≫ (α_ aMi aM EU').inv ≫ cMh ▷ EU' ≫ (λ_ EU').hom := rfl

/-- The right triangle identity of `a• ⊣ a` at `(A, I, A*)`. -/
theorem dtbTriI : aI ◁ cIi ⊗≫ uIi ▷ aI = (ρ_ aI).hom ≫ (λ_ aI).inv :=
  (assocInvAdj A (unitObj B) d.dual).right_triangle

/-- The right triangle identity of `a• ⊣ a` at `(A, A* ⊗ A, A*)`. -/
theorem dtbTriM : aM ◁ cMi ⊗≫ uMi ▷ aM = (ρ_ aM).hom ≫ (λ_ aM).inv :=
  (assocInvAdj A (d.dual ⊗ A) d.dual).right_triangle

/-- `dtbTauR₂'` is the pseudonaturality of `a` at `(U_A, E*, U_{A*})`, inverted: the mate law `assocInvNat_hom_eq` and the two
right triangle identities of `a• ⊣ a` at `(A, I, A*)` and `(A, A* ⊗ A, A*)`. -/
theorem dtbTauR₂'_eq : dtbTauR₂' d = (assocNat (𝟙 A) d.evDual (𝟙 d.dual)).symm := by
  ext
  simp only [dtbTauR₂', Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  rw [assocInvNat_hom_eq]
  calc _ = 𝟙 _ ⊗≫ aI ◁ (𝟙 _ ◁ (EU ◁ cMi) ≫ cIi ▷ (EU ≫ (aMi ≫ aM))) ⊗≫
        (aI ≫ aIi) ◁ ((NEs).inv ▷ (aMi ≫ aM) ⊗≫ EAU ◁ (uMi ▷ aM)) ⊗≫ uIi ▷ (EAU ≫ aM) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ aI ◁ (cIi ▷ (EU ≫ 𝟙 _) ≫ (aIi ≫ aI) ◁ (EU ◁ cMi)) ⊗≫
        (aI ≫ aIi) ◁ ((NEs).inv ▷ (aMi ≫ aM) ⊗≫ EAU ◁ (uMi ▷ aM)) ⊗≫ uIi ▷ (EAU ≫ aM) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ aI ◁ (cIi ▷ EU) ⊗≫ (aI ≫ aIi) ◁ ((aI ≫ EU) ◁ cMi ≫ (NEs).inv ▷ (aMi ≫ aM)) ⊗≫
        (aI ≫ aIi) ◁ (EAU ◁ (uMi ▷ aM)) ⊗≫ uIi ▷ (EAU ≫ aM) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ aI ◁ (cIi ▷ EU) ⊗≫ (aI ≫ aIi) ◁ ((NEs).inv ▷ 𝟙 _ ≫ (EAU ≫ aM) ◁ cMi) ⊗≫
        (aI ≫ aIi) ◁ (EAU ◁ (uMi ▷ aM)) ⊗≫ uIi ▷ (EAU ≫ aM) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ aI ◁ (cIi ▷ EU) ⊗≫ (aI ≫ aIi) ◁ (NEs).inv ⊗≫ (aI ≫ aIi) ◁ (EAU ◁ (aM ◁ cMi ⊗≫ uMi ▷ aM)) ⊗≫
        uIi ▷ (EAU ≫ aM) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ aI ◁ (cIi ▷ EU) ⊗≫ ((aI ≫ aIi) ◁ (NEs).inv ≫ uIi ▷ (EAU ≫ aM)) ⊗≫ 𝟙 _ := by
        rw [dtbTriM]; bicategory
    _ = 𝟙 _ ⊗≫ aI ◁ (cIi ▷ EU) ⊗≫ (uIi ▷ (aI ≫ EU) ≫ 𝟙 _ ◁ (NEs).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (aI ◁ cIi ⊗≫ uIi ▷ aI) ▷ EU ⊗≫ (NEs).inv ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [dtbTriI]; bicategory

/-- The core of Φl': Stay's `μ` through its mirror and the two readings of the pseudonaturality of `a` at `(U_A, E, U_{A*})`
(`assocInvNat` against `varTgtFirst … (assocNat …)`) cancel: the mate law `assocInvNat_hom_eq` and the right triangle identity of
`a• ⊣ a` at `(A, I, A*)`. -/
theorem dtbPhiL_core :
    EU' ◁ (Mir).hom ≫ (α_ EU' aIi RU1).inv ≫ nE'h ▷ RU1 ≫ (α_ aMi EAU' RU1).hom ≫ aMi ◁ (EAU' ◁ (μμ).hom) ≫
      aMi ◁ (α_ EAU' aI LL1).inv ≫ (α_ aMi (EAU' ≫ aI) LL1).inv ≫ (VM).hom ▷ LL1 = 𝟙 (EU' ≫ LL1) := by
  rw [middleTwoUnitorMirror_hom', dtbVM_hom']
  calc _ = 𝟙 _ ⊗≫ EU' ◁ ((λ_ LL1).inv ≫ cIi ▷ LL1 ≫ (α_ aIi aI LL1).hom) ⊗≫
        ((EU' ≫ aIi) ◁ (μμ).inv ≫ nE'h ▷ RU1) ⊗≫ (aMi ≫ EAU') ◁ (μμ).hom ⊗≫
        (aMi ◁ (NE).hom ≫ (α_ aMi aM EU').inv ≫ cMh ▷ EU' ≫ (λ_ EU').hom) ▷ LL1 ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ EU' ◁ ((λ_ LL1).inv ≫ cIi ▷ LL1 ≫ (α_ aIi aI LL1).hom) ⊗≫
        (nE'h ▷ (aI ≫ LL1) ≫ (aMi ≫ EAU') ◁ (μμ).inv) ⊗≫ (aMi ≫ EAU') ◁ (μμ).hom ⊗≫
        (aMi ◁ (NE).hom ≫ (α_ aMi aM EU').inv ≫ cMh ▷ EU' ≫ (λ_ EU').hom) ▷ LL1 ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ EU' ◁ ((λ_ LL1).inv ≫ cIi ▷ LL1 ≫ (α_ aIi aI LL1).hom) ⊗≫ nE'h ▷ (aI ≫ LL1) ⊗≫
        (aMi ≫ EAU') ◁ ((μμ).inv ≫ (μμ).hom) ⊗≫
        (aMi ◁ (NE).hom ≫ (α_ aMi aM EU').inv ≫ cMh ▷ EU' ≫ (λ_ EU').hom) ▷ LL1 ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (EU' ◁ (cIi ▷ LL1) ≫
          ((λ_ EU').inv ≫ cMi ▷ EU' ≫ (α_ aMi aM EU').hom ≫ aMi ◁ (NE).inv) ▷ ((aIi ≫ aI) ≫ LL1)) ⊗≫
        (aMi ≫ EAU') ◁ (uIi ▷ (aI ≫ LL1)) ⊗≫ aMi ◁ ((NE).hom ▷ LL1) ⊗≫ cMh ▷ (EU' ≫ LL1) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, whiskerLeft_id, assocInvNat_hom_eq]; bicategory
    _ = 𝟙 _ ⊗≫ (((λ_ EU').inv ≫ cMi ▷ EU' ≫ (α_ aMi aM EU').hom ≫ aMi ◁ (NE).inv) ▷ (𝟙 _ ≫ LL1) ≫
          (aMi ≫ (EAU' ≫ aI)) ◁ (cIi ▷ LL1)) ⊗≫
        (aMi ≫ EAU') ◁ (uIi ▷ (aI ≫ LL1)) ⊗≫ aMi ◁ ((NE).hom ▷ LL1) ⊗≫ cMh ▷ (EU' ≫ LL1) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ cMi ▷ (EU' ≫ LL1) ⊗≫ aMi ◁ ((NE).inv ▷ LL1) ⊗≫ (aMi ≫ EAU') ◁ ((aI ◁ cIi ⊗≫ uIi ▷ aI) ▷ LL1) ⊗≫
        aMi ◁ ((NE).hom ▷ LL1) ⊗≫ cMh ▷ (EU' ≫ LL1) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ cMi ▷ (EU' ≫ LL1) ⊗≫ aMi ◁ (((NE).inv ≫ (NE).hom) ▷ LL1) ⊗≫ cMh ▷ (EU' ≫ LL1) ⊗≫ 𝟙 _ := by
        rw [dtbTriI]; bicategory
    _ = 𝟙 _ ⊗≫ (cMi ≫ cMh) ▷ (EU' ≫ LL1) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = _ := by
        rw [Iso.inv_hom_id]; bicategory

/-- The two events dual pairs `E_x ⊣ E*_8` agree. -/
theorem dtbAdjE''_eq : dtbAdjE'' d = dtbAdjE' d := by
  unfold dtbAdjE'' dtbAdjRgInv
  rw [dtbAdjQU_eq]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq (adj₁ := dtbAdjAssocLeftInv d) (adj₂ := assocInvAdj A (d.dual ⊗ A) d.dual)
    (adj₃ := (dtbAdjEvUL d).comp (dtbAdjRU d))]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq' (adj₁ := assocInvAdj A (d.dual ⊗ A) d.dual) (adj₂ := dtbAdjEvUL d) (adj₃ := dtbAdjRU d)]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbE2']
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left, adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq (adj₁ := dtbAdjEvLU d) (adj₂ := assocInvAdj A (unitObj B) d.dual) (adj₃ := dtbAdjRU d)]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbE1']
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbAdjE', dtbAdjE_eq]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  congr 1
  · congr 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
    simp only [rdtCmpE6, dtbTauL₂', dtbRg, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
      Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
      bicategoricalIsoComp, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ Aa ◁ (EU' ◁ (Mir).hom ⊗≫ nE'h ▷ RU1 ⊗≫ 𝟙 (aMi ≫ (EAU' ≫ RU1))) ⊗≫
            (Aa ≫ aMi) ◁ ((tRCQ).hom ≫ (tRCQ).inv) ⊗≫ (Aa ≫ aMi) ◁ (EAU' ◁ (μμ).hom) ⊗≫ Aa ◁ ((VM).hom ▷ LL1) ⊗≫
            Aa ◁ (tLC1).hom ⊗≫ (tLC2).hom := by
          bicategory
      _ = 𝟙 _ ⊗≫ Aa ◁ (EU' ◁ (Mir).hom ⊗≫ nE'h ▷ RU1 ⊗≫ 𝟙 (aMi ≫ (EAU' ≫ RU1))) ⊗≫
            (Aa ≫ aMi) ◁ 𝟙 (EAU' ≫ RU1) ⊗≫ (Aa ≫ aMi) ◁ (EAU' ◁ (μμ).hom) ⊗≫ Aa ◁ ((VM).hom ▷ LL1) ⊗≫
            Aa ◁ (tLC1).hom ⊗≫ (tLC2).hom := by
          rw [Iso.hom_inv_id]
      _ = 𝟙 _ ⊗≫ Aa ◁ (EU' ◁ (Mir).hom ≫ (α_ EU' aIi RU1).inv ≫ nE'h ▷ RU1 ≫ (α_ aMi EAU' RU1).hom ≫
            aMi ◁ (EAU' ◁ (μμ).hom) ≫ aMi ◁ (α_ EAU' aI LL1).inv ≫ (α_ aMi (EAU' ≫ aI) LL1).inv ≫ (VM).hom ▷ LL1) ⊗≫
            Aa ◁ (tLC1).hom ⊗≫ (tLC2).hom := by
          bicategory
      _ = 𝟙 _ ⊗≫ Aa ◁ 𝟙 (EU' ≫ LL1) ⊗≫ Aa ◁ (tLC1).hom ⊗≫ (tLC2).hom := by
          rw [dtbPhiL_core]
      _ = _ := by
          bicategory
  · ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Category.assoc]
    rw [dtbTauR₂'_eq]
    simp only [rdtCmpEy, dtbRg', tlWhisk, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_inv, bicategoricalIsoComp, Category.assoc]
    rw [tensorLeftComp_right_nested]
    calc _ = 𝟙 _ ⊗≫ (Rev).hom ▷ (EU ≫ Aa') ⊗≫ RUi1 ◁ ((NEs).inv ▷ Aa') ⊗≫ ((tRCQs).hom ≫ (tRCQs).inv) ▷ (aM ≫ Aa') ⊗≫
            RUi1 ◁ ((NEs).hom ▷ Aa') ⊗≫ (Rev).inv ▷ (EU ≫ Aa') ⊗≫ LLi1 ◁ (tLC3).hom ⊗≫ (tLC4).hom := by
          bicategory
      _ = 𝟙 _ ⊗≫ (Rev).hom ▷ (EU ≫ Aa') ⊗≫ RUi1 ◁ (((NEs).inv ≫ (NEs).hom) ▷ Aa') ⊗≫ (Rev).inv ▷ (EU ≫ Aa') ⊗≫
            LLi1 ◁ (tLC3).hom ⊗≫ (tLC4).hom := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ ((Rev).hom ≫ (Rev).inv) ▷ (EU ≫ Aa') ⊗≫ LLi1 ◁ (tLC3).hom ⊗≫ (tLC4).hom := by
          rw [Iso.inv_hom_id]; bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]; bicategory

/-- **Bridging lemma (η)**: `dtbCE d = dtbCEOfAdj d`, i.e. `C_E` is `adjQ.unit ⊗ U_{A*}` read on the events.

**Proof.** Both sides are the units of dual pairs `E_x ⊣ E*_8` in events: the left side is the unit of `dtbAdjE'`, the dual pair
`adj_E` at the rest `A*` carried by `U_A ⊗ −` with its right adjoint re-bracketed (`dtbAdjE'_unit`); the right side is the unit of
`dtbAdjE''`, the regroup dual pair `rg ⊣ rg'` composed with `adj_Q ⊗ U_{A*}` and transported along the comparisons `rdtCmpE6⁻¹`,
`rdtCmpEy⁻¹` (`dtbAdjE''_unit`). So it suffices that the two dual pairs are equal (`dtbAdjE''_eq`), the mirror of the Counit route
(`Cattrace.Paper.DualTriangleEvents.Counit`), with the laws of `Cattrace.Paper.DualTriangleEvents.Transports`:
1. `adj_Q ⊗ U_{A*}` is the composite of its two carried factors `((U_A ⊗ E) ⊗ U ⊣ …)` and `(R ⊣ R•)_A ⊗ U` through the tensorators
   (`dtbAdjQU_eq`); `rg ⊣ rg'` is `(a• ⊣ a)_{A*,A,A*}` under `U_A ⊗ −` followed by `(a• ⊣ a)_{A,A*⊗A,A*}` (`dtbAdjRgInv`), and the first
   factor is shared with `adj_E` carried by `U_A ⊗ −` (`dtbAdjE_eq`, `tensorLeft_mapAdjunction_comp_eq`).
2. **(E2')** `(a• ⊣ a)_{A,A*⊗A,A*} ∘ ((U_A ⊗ E) ⊗ U ⊣ …) = (U_A ⊗ (E ⊗ U) ⊣ …) ∘ (a• ⊣ a)_{A,I,A*}` transported along the
   pseudonaturality `assocInvNat` of `a•` at `(U_A, E, U_{A*})` resp. `(U_A, E*, U_{A*})` (`dtbE2'`): on counits, the pseudonaturality of
   `a•` at the 2-cell `P_E` and at the composite `E* ⊙ E` (`assocInvNat_natural`, `assocInvNat_comp`, `assocInvNat_id_id_id`), the
   triangle identity of `a• ⊣ a` at `(A, A* ⊗ A, A*)`, and the pseudofunctor laws of `⊗` for the tensorators and unit constraints
   (`dtbE2'_M`, `dtbE2'_M₂`).
3. **(E1')** `(a• ⊣ a)_{A,I,A*} ∘ (R ⊣ R•)_A ⊗ U = U_A ⊗ (L ⊣ L•)_{A*}` transported along Stay's `μ` (`middleTwoUnitorMirror`) and
   `middleTwoUnitorRev'` (`dtbE1'`): `middleTwoUnitorRev'` is by construction the transpose of `middleTwoUnitorMirror⁻¹`
   (`middleTwoUnitorRev'_hom_eq`), so this is `adj_eq_transport_conj`.
4. The composite transports are compared with `rdtCmpE6`, `rdtCmpEy`: on the left adjoints the two readings of the pseudonaturality of
   `a` at `(U_A, E, U_{A*})` (`assocInvNat` against `varTgtFirst … (assocNat …)`) cancel through the mate law `assocInvNat_hom_eq` and the
   right triangle identity of `a• ⊣ a` at `(A, I, A*)` (`dtbPhiL_core`); on the right adjoints `dtbTauR₂'` is the pseudonaturality of `a`
   at `(U_A, E*, U_{A*})` inverted, by the same mate law and the right triangle identities at `(A, I, A*)` and `(A, A* ⊗ A, A*)`
   (`dtbTauR₂'_eq`); the rest is the tensorator law `tensorLeftComp_right_nested` and coherence. ∎ -/
theorem dtb_CE_eq : dtbCE d = dtbCEOfAdj d := by
  rw [← dtbAdjE'_unit, ← dtbAdjE''_unit, dtbAdjE''_eq]

end TwoDualizableData

end Cattrace
