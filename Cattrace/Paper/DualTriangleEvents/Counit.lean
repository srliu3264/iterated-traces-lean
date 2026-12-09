import Cattrace.Paper.DualTriangleEvents.Transports
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps

/-!
# `lem_dual_triangle_events_counit`: `pairCancel` on `C*_7 ⊙ C_1` is `adjP.counit ⊗ U_{A*}` read on the events

The first bridging lemma of `Cattrace.Paper.DualTriangleEvents` (`def_dual_triangle_events_cells`): the cancellation `P_C` of the pair
`C*_7 ⊙ C_1` of the necklace (`pairCancel d.coevDual d.coev d.coevCounit`, `def_3_fold_twisting_map`) equals the counit of the split dual pair
`adjP : P ⊣ P*` of `lem_dual_triangle_compare` tensored with `U_{A*}` and read on the events through the comparisons `rdtCmpC2`, `rdtCmpC5`
(`dtbPairCancelOfAdj`).

The proof works at the level of dual pairs: both sides are counits of dual pairs `C_1 ⊣ C*_7` in events (`dtbAdjC'`, `dtbAdjC''` of
`Cattrace.Paper.DualTriangleEvents.Adjunctions` and below), and the two dual pairs are equal (`dtbAdjC''_eq`). The equality is assembled
from identities of adjunctions up to transport along isomorphisms of their adjoints (`adjOfIsoLeft`, `adjOfIsoRight` and their laws,
`Cattrace.Paper.DualTriangleEvents.Transports`): the three carried factors of `adj_P ⊗ U` against the factors of `adj_P` at the rest `A ⊗ A*` — (E1) the left
unitor through `lunitInvTensor` and Stay's `λ`, (E2) the coevaluation through the pseudonaturality of `a•`, (E3) the associator through the
pentagonator — and the comparison of the composite transports with `srcRegroup` (Φl) and `sinkRegroup` (Φr).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData


open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- `a ⊣ a•` at `(A*, A, A*)` carried by `A ⊗ −`. -/
noncomputable abbrev dtbAdjAssocLeft : (𝟙 A ⊗ₘ assoc d.dual A d.dual) ⊣ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) :=
  (tensorLeft A).mapAdjunction (assocAdj d.dual A d.dual)

/-- The regroup adjoint equivalence `rg' ⊣ rg`: `a ⊣ a•` at `(A, A* ⊗ A, A*)` then `a ⊣ a•` at `(A*, A, A*)` under `U_A ⊗ −`. -/
noncomputable def dtbAdjRg : dtbRg' d ⊣ dtbRg d :=
  (assocAdj A (d.dual ⊗ A) d.dual).comp (dtbAdjAssocLeft d)

/-- The counit of the regroup adjoint equivalence is `dtbRgCancel`. -/
theorem dtbAdjRg_counit : (dtbAdjRg d).counit = (dtbRgCancel d).hom := by
  rw [dtbAdjRg, Bicategory.Adjunction.comp_counit]
  unfold Bicategory.Adjunction.compCounit
  rw [dtbAdjAssocLeft, tensorLeft_mapAdjunction_counit, assocAdj_counit, assocAdj_counit]
  unfold dtbRgCancel tlWhisk
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

/-- `adj_P` carried by `− ⊗ A*`: `P ⊗ U ⊣ P* ⊗ U`. -/
noncomputable abbrev dtbAdjPU : (d.splitP ⊗ₘ 𝟙 d.dual) ⊣ (d.splitPStar ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction d.adjP

/-- The counit of `adj_P ⊗ U`: the tensorator, `ε_P ⊗ U`, the unit constraint. -/
theorem dtbAdjPU_counit : (dtbAdjPU d).counit =
    (tensorRightComp d.splitPStar d.splitP d.dual).hom ≫ (tensorFun B).map₂ (d.adjP.counit ×ₘ 𝟙 (𝟙 d.dual)) ≫
      (tensorIdIso (A ⊗ (d.dual ⊗ A)) d.dual).hom := by
  rw [dtbAdjPU, Pseudofunctor.mapAdjunction_counit, tensorRight_mapComp_inv_eq, tensorRight_mapId]
  rfl

/-- The dual pair `C_1 ⊣ C*_7` through the comparisons: `adj_P ⊗ U` then the regroup, carried along `rdtCmpC5⁻¹`, `rdtCmpC2⁻¹`. -/
noncomputable def dtbAdjC'' : dtbC1 d ⊣ dtbC7 d :=
  adjOfIsoRight (adjOfIsoLeft ((dtbAdjPU d).comp (dtbAdjRg d)) (rdtCmpC5 d).symm) (rdtCmpC2 d).symm

/-- Its counit is `dtbPairCancelOfAdj`. -/
theorem dtbAdjC''_counit : (dtbAdjC'' d).counit = dtbPairCancelOfAdj d := by
  unfold dtbAdjC'' adjOfIsoRight adjOfIsoLeft dtbPairCancelOfAdj
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, dtbAdjPU_counit, dtbAdjRg_counit, Iso.symm_inv]
  bicategory



/-- The tensorator of `− ⊗ W` over three factors, left-nested, against the right-nested `tensorRightComp₃` and the associator
(`Pseudofunctor.map₂_associator` for `tensorRight W`). -/
theorem tensorRightComp_left_nested (W : B) {a b c e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (tensorRightComp f g W).hom ▷ (h ⊗ₘ 𝟙 W) ≫ (tensorRightComp (f ≫ g) h W).hom =
      (α_ _ _ _).hom ≫ (tensorRightComp₃ f g h W).hom ≫ (tensorFun B).map₂ ((α_ f g h).inv ×ₘ 𝟙 (𝟙 W)) := by
  have E : ((tensorFun B).map₂Iso (Iso.prod (α_ f g h) (Iso.refl (𝟙 W)))).hom =
      (tensorRightComp (f ≫ g) h W).inv ≫ (tensorRightComp f g W).inv ▷ (h ⊗ₘ 𝟙 W) ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ 𝟙 W) ◁ (tensorRightComp g h W).hom ≫ (tensorRightComp f (g ≫ h) W).hom := by
    have E := (tensorRight W).map₂_associator f g h
    simp only [tensorRight_map₂, tensorRight_map, tensorRight_mapComp_eq, Iso.symm_hom, Iso.symm_inv] at E
    exact E
  have hI : (tensorFun B).map₂ (a := (a, W)) (b := (e, W)) ((α_ f g h).inv ×ₘ 𝟙 (𝟙 W)) =
      ((tensorFun B).map₂Iso (Iso.prod (α_ f g h) (Iso.refl (𝟙 W)))).inv := rfl
  rw [← cancel_mono ((tensorFun B).map₂Iso (Iso.prod (α_ f g h) (Iso.refl (𝟙 W)))).hom, hI]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [E]
  simp only [tensorRightComp₃, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc]

/-- `L• ⊣ L` at `A`, carried by `− ⊗ A*`. -/
noncomputable abbrev dtbAdjLU : (lunitInv A ⊗ₘ 𝟙 d.dual) ⊣ (lunit A ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction (lunitInvAdj A)

/-- `C ⊣ C*` carried by `− ⊗ A`, then by `− ⊗ A*`. -/
noncomputable abbrev dtbAdjMU : ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ⊣ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction (dtbAdjCoevRight d A)

/-- `a ⊣ a•` at `(A, A*, A)`, carried by `− ⊗ A*`. -/
noncomputable abbrev dtbAdjAsU : (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ⊣ (assocInv A d.dual A ⊗ₘ 𝟙 d.dual) :=
  (tensorRight d.dual).mapAdjunction (assocAdj A d.dual A)

/-- The counit `c_L : L•_X ⊙ L_X ≅ U_X` of the left unitor, typed on the tensor 1-cells (as `lunitUnitIso` types the unit). -/
def dtbLunitCounit (X : B) : lunitInv X ≫ lunit X ≅ 𝟙 X := Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X

/-- The unit of `L• ⊣ L` is `c_L⁻¹` (`dtbLunitCounit`). -/
theorem lunitInvAdj_unit' (X : B) : (lunitInvAdj X).unit = (dtbLunitCounit X).inv := rfl

/-- `Swallowtail.lunitAssocInv` on `hom`, its cells typed on the tensor 1-cells (`rfl`). -/
theorem lunitAssocInv_hom' (X Y : B) :
    (Swallowtail.lunitAssocInv X Y).hom =
      (λ_ (lunit (X ⊗ Y))).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        ((assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y)) ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (assocInv (unitObj B) X Y) (assoc (unitObj B) X Y) (lunit (X ⊗ Y))).hom ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (assocInv (unitObj B) X Y ◁ (leftTwoUnitor X Y).inv) ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (assocInv (unitObj B) X Y) (lunit X ⊗ₘ 𝟙 Y) (lunitInv X ⊗ₘ 𝟙 Y)).hom ≫
        assocInv (unitObj B) X Y ◁ (tensorRightComp (lunit X) (lunitInv X) Y).hom ≫
        assocInv (unitObj B) X Y ◁ (tensorFun B).map₂ ((lunitUnitIso X).inv ×ₘ 𝟙 (𝟙 Y)) ≫
        assocInv (unitObj B) X Y ◁ ((tensorFun B).mapId (unitObj B ⊗ X, Y)).hom ≫
        (ρ_ (assocInv (unitObj B) X Y)).hom := rfl

/-- `lunitInvTensor` on `hom`, its cells typed on the tensor 1-cells (`rfl`). -/
theorem lunitInvTensor_hom' (X Y : B) :
    (lunitInvTensor X Y).hom =
      (λ_ (lunitInv X ⊗ₘ 𝟙 Y)).inv ≫ (dtbLunitCounit (X ⊗ Y)).inv ▷ (lunitInv X ⊗ₘ 𝟙 Y) ≫
        (α_ (lunitInv (X ⊗ Y)) (lunit (X ⊗ Y)) (lunitInv X ⊗ₘ 𝟙 Y)).hom ≫ lunitInv (X ⊗ Y) ◁ (Swallowtail.lunitAssocInv X Y).hom := rfl

/-- **(E1), key identity**: `lunitInvTensor A A* : L•_A ⊗ U ≅ L•_R ⊙ a•_{I,A,A*}` is, by construction, the transpose of
`(leftTwoUnitor A A*)⁻¹ : a_{I,A,A*} ⊙ L_R ⟶ L_A ⊗ U` under `L• ⊣ L` at `R` followed by `a• ⊣ a` at `(I, A, A*)` (unit side) and
`L• ⊣ L` at `A` carried by `− ⊗ A*` (counit side): `Swallowtail.lunitAssocInv` is the double transpose of `leftTwoUnitor⁻¹`, and
`lunitInvTensor` transposes it once more. No triangle identity is involved. -/
theorem lunitInvTensor_hom_eq :
    (lunitInvTensor A d.dual).hom =
      (conjugateEquiv ((lunitInvAdj (A ⊗ d.dual)).comp (assocInvAdj (unitObj B) A d.dual)) (dtbAdjLU d)).symm
        (leftTwoUnitor A d.dual).inv := by
  rw [conjugateEquiv_symm_apply', tensorRight_mapAdjunction_counit, dtbAdjC0_counit_lunit, lunitInvTensor_hom', lunitAssocInv_hom']
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, lunitInvAdj_unit', assocInvAdj_unit]
  bicategory

/-- **(E1)**: `L• ⊣ L` at `A` carried by `− ⊗ A*` is `L• ⊣ L` at `R = A ⊗ A*` followed by `a• ⊣ a` at `(I, A, A*)`, carried along
`lunitInvTensor` (left adjoints) and Stay's `λ_{A,A*}` (`leftTwoUnitor`, right adjoints). -/
theorem dtbE1 :
    dtbAdjLU d =
      adjOfIsoRight (adjOfIsoLeft ((lunitInvAdj (A ⊗ d.dual)).comp (assocInvAdj (unitObj B) A d.dual)) (lunitInvTensor A d.dual).symm)
        (leftTwoUnitor A d.dual).symm := by
  rw [adj_eq_transport_conj (dtbAdjLU d) ((lunitInvAdj (A ⊗ d.dual)).comp (assocInvAdj (unitObj B) A d.dual))
    (lunitInvTensor A d.dual).symm]
  congr 1
  ext
  simp only [Iso.symm_hom, conjugateIsoEquiv_apply_inv, Iso.symm_inv]
  rw [lunitInvTensor_hom_eq, Equiv.apply_symm_apply]

/-- The comparison of left adjoints for (E2): `(C ⊗ U_R) ⊙ a•_{R,A,A*} ≅ a•_{I,A,A*} ⊙ ((C ⊗ U_A) ⊗ U_{A*})` — the unit constraint
`tensorIdRight` and the pseudonaturality `assocInvNat` of `a•` at `(C, U_A, U_{A*})`. -/
noncomputable def dtbTauL₂ :
    (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≅ assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) :=
  whiskerRightIso (tensorIdRight d.coev A d.dual).symm (assocInv (A ⊗ d.dual) A d.dual) ≪≫ assocInvNat d.coev (𝟙 A) (𝟙 d.dual)

/-- The comparison of right adjoints for (E2): `a_{R,A,A*} ⊙ (C* ⊗ U_R) ≅ ((C* ⊗ U_A) ⊗ U_{A*}) ⊙ a_{I,A,A*}` — `tensorIdRight`, the counit
of `a` at `(I, A, A*)` inserted, the pseudonaturality `assocInvNat` of `a•` at `(C*, U_A, U_{A*})`, the unit of `a` at `(R, A, A*)` removed. -/
noncomputable def dtbTauR₂ :
    assoc (A ⊗ d.dual) A d.dual ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ assoc (unitObj B) A d.dual :=
  whiskerLeftIso (assoc (A ⊗ d.dual) A d.dual)
      ((tensorIdRight d.coevDual A d.dual).symm ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso _ (assocCounit (unitObj B) A d.dual).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)) (assoc (unitObj B) A d.dual) ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (assocUnit (A ⊗ d.dual) A d.dual).symm _ ≪≫ λ_ _

/-! Local names for the cells of (E2) (file-local notation; `A`, `d` are the section's). -/

set_option hygiene false in
local notation "aI" => (assoc (unitObj B) A d.dual)
set_option hygiene false in
local notation "aIi" => (assocInv (unitObj B) A d.dual)
set_option hygiene false in
local notation "aR" => (assoc (A ⊗ d.dual) A d.dual)
set_option hygiene false in
local notation "aRi" => (assocInv (A ⊗ d.dual) A d.dual)
set_option hygiene false in
local notation "ee" => (𝟙 A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "CU" => (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual))
set_option hygiene false in
local notation "CU'" => (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))
set_option hygiene false in
local notation "CUU" => (d.coevDual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "CUU'" => (d.coev ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))
set_option hygiene false in
local notation "CAU" => ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "CAU'" => ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "cc" => (d.adjCoev.counit)
set_option hygiene false in
local notation "uIi" => (assocUnit (unitObj B) A d.dual).inv
set_option hygiene false in
local notation "cIh" => (assocCounit (unitObj B) A d.dual).hom
set_option hygiene false in
local notation "cIi" => (assocCounit (unitObj B) A d.dual).inv
set_option hygiene false in
local notation "uRh" => (assocUnit (A ⊗ d.dual) A d.dual).hom
set_option hygiene false in
local notation "uRi" => (assocUnit (A ⊗ d.dual) A d.dual).inv
set_option hygiene false in
local notation "nCi" => (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).inv
set_option hygiene false in
local notation "nC'i" => (assocInvNat d.coev (𝟙 A) (𝟙 d.dual)).inv
set_option hygiene false in
local notation "tIRh" => (tensorIdRight d.coevDual A d.dual).hom
set_option hygiene false in
local notation "tIR'h" => (tensorIdRight d.coev A d.dual).hom
set_option hygiene false in
local notation "ι₀" => ((tensorFun B).mapId (A, d.dual))
set_option hygiene false in
local notation "κR" => ((tensorRightComp d.coevDual d.coev (A ⊗ d.dual)).hom ≫
  (tensorFun B).map₂ (cc ×ₘ 𝟙 (𝟙 (A ⊗ d.dual))) ≫ ((tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual)).hom)
set_option hygiene false in
local notation "κA" => ((tensorRightComp d.coevDual d.coev A).hom ≫ (tensorFun B).map₂ (cc ×ₘ 𝟙 (𝟙 A)) ≫
  ((tensorFun B).mapId (A ⊗ d.dual, A)).hom)
set_option hygiene false in
local notation "κ₂" => ((tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (d.coev ⊗ₘ 𝟙 A) d.dual).hom ≫
  (tensorFun B).map₂ (κA ×ₘ 𝟙 (𝟙 d.dual)) ≫ ((tensorFun B).mapId ((A ⊗ d.dual) ⊗ A, d.dual)).hom)
set_option hygiene false in
local notation "Ncc" => (assocInvNat (d.coevDual ≫ d.coev) (𝟙 A ≫ 𝟙 A) (𝟙 d.dual ≫ 𝟙 d.dual))
set_option hygiene false in
local notation "N₁" => (assocInvNat (𝟙 (A ⊗ d.dual)) (𝟙 A) (𝟙 d.dual))
set_option hygiene false in
local notation "SQ" => (squarePaste (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)) (assocInvNat d.coev (𝟙 A) (𝟙 d.dual)))
set_option hygiene false in
local notation "W₁h" => (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (d.coevDual ≫ d.coev))
    ((tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 d.dual) (𝟙 A ×ₘ 𝟙 d.dual)))).hom ≫
  ((tensorFun B).mapComp (d.coevDual ×ₘ ee) (d.coev ×ₘ ee)).hom)
set_option hygiene false in
local notation "W₂i" => (((tensorFun B).mapComp ((d.coevDual ⊗ₘ 𝟙 A) ×ₘ 𝟙 d.dual) ((d.coev ⊗ₘ 𝟙 A) ×ₘ 𝟙 d.dual)).inv ≫
  ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (d.coevDual ×ₘ 𝟙 A) (d.coev ×ₘ 𝟙 A))
    (Iso.refl (𝟙 d.dual ≫ 𝟙 d.dual)))).inv)
set_option hygiene false in
local notation "XX" => ((tensorFun B).map₂ (cc ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 A)).hom ×ₘ (λ_ (𝟙 d.dual)).hom)))
set_option hygiene false in
local notation "YY" => ((tensorFun B).map₂ ((tensorFun B).map₂ (cc ×ₘ (λ_ (𝟙 A)).hom) ×ₘ (λ_ (𝟙 d.dual)).hom))
set_option hygiene false in
local notation "ιR" => (tlWhisk (A ⊗ d.dual) ι₀ ≪≫ (tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual))
set_option hygiene false in
local notation "ιR'" => (tensorIdLeft (A ⊗ d.dual) A (𝟙 d.dual) ≪≫ (tensorFun B).mapId ((A ⊗ d.dual) ⊗ A, d.dual))

/-- The triangle identity of `a• ⊣ a` at `(I, A, A*)`: the counit of `a` against `a•` is the unit of `a` against `a`. -/
theorem dtbE2_tri : cIh ▷ aIi = (α_ aIi aI aIi).hom ≫ aIi ◁ uIi ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv := by
  have h : cIi ▷ aIi ⊗≫ aIi ◁ uIi = (λ_ aIi).hom ≫ (ρ_ aIi).inv :=
    (assocInvAdj (unitObj B) A d.dual).left_triangle
  calc cIh ▷ aIi = cIh ▷ aIi ≫ ((λ_ aIi).hom ≫ (ρ_ aIi).inv) ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv := by simp
    _ = cIh ▷ aIi ≫ (cIi ▷ aIi ⊗≫ aIi ◁ uIi) ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv := by rw [h]
    _ = ((cIh ≫ cIi) ▷ aIi ⊗≫ aIi ◁ uIi) ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv := by bicategory
    _ = _ := by rw [Iso.hom_inv_id, id_whiskerRight]; bicategory

/-- The pasted square of the two pseudonaturality cells, inverted, in atoms. -/
theorem dtbE2_sq_inv :
    (SQ).inv = (α_ aRi CAU CAU').inv ≫ nCi ▷ CAU' ≫ (α_ CUU aIi CAU').hom ≫ CUU ◁ nC'i ≫ (α_ CUU CUU' aRi).inv := by
  simp [squarePaste]

/-- The inverse of the pasted square through `NN⁻¹`. -/
theorem dtbE2_sq_inv' : (SQ).inv = aRi ◁ W₂i ≫ (Ncc).inv ≫ W₁h ▷ aRi := by
  rw [assocInvNat_comp]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc,
    inv_hom_whiskerRight, Category.comp_id]

/-- The pseudonaturality of `a•` at the 2-cell `(P_C, λ, λ)`, inverted. -/
theorem dtbE2_nat : (Ncc).inv ≫ XX ▷ aRi = aRi ◁ YY ≫ (N₁).inv := by
  have h := assocInvNat_natural (f := d.coevDual ≫ d.coev) (f₁ := 𝟙 (A ⊗ d.dual)) (g := 𝟙 A ≫ 𝟙 A) (g₁ := 𝟙 A)
    (h := 𝟙 d.dual ≫ 𝟙 d.dual) (h₁ := 𝟙 d.dual) cc (λ_ (𝟙 A)).hom (λ_ (𝟙 d.dual)).hom
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]
  exact h

/-- The unit axiom of `a•`, inverted. -/
theorem dtbE2_N₁_inv : (N₁).inv = aRi ◁ (ιR').hom ≫ (ρ_ aRi).hom ≫ (λ_ aRi).inv ≫ (ιR).inv ▷ aRi := by
  rw [assocInvNat_id_id_id, unitSwapIso_inv]

/-- **(M)**: the tensorators and unit constraints of `⊗` on the strand `(C* ⊙ C) ⊗ (U ⊗ U)`: `W₁`, the unit constraints
`tensorIdRight` and the carried counit at `R` are `⊗(P_C × (λ, λ))` followed by the unit constraints of `U_R ⊗ U_R`. -/
theorem dtbE2_M :
    W₁h ≫ tIRh ▷ CUU' ≫ CU ◁ tIR'h ≫ κR =
      XX ≫ (tlWhisk (A ⊗ d.dual) ι₀).hom ≫ ((tensorFun B).mapId (A ⊗ d.dual, A ⊗ d.dual)).hom := by
  have hwr : ∀ {a b c : B × B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
      ((tensorFun B).mapComp f h).hom ≫ (tensorFun B).map₂ η ▷ (tensorFun B).map h =
        (tensorFun B).map₂ (η ▷ h) ≫ ((tensorFun B).mapComp g h).hom := by
    intros; rw [Pseudofunctor.map₂_whisker_right]; simp
  have hwl : ∀ {a b c : B × B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
      ((tensorFun B).mapComp f g).hom ≫ (tensorFun B).map f ◁ (tensorFun B).map₂ η =
        (tensorFun B).map₂ (f ◁ η) ≫ ((tensorFun B).mapComp f h).hom := by
    intros; rw [Pseudofunctor.map₂_whisker_left]; simp
  simp only [tensorRightComp, tensorIdRight, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Category.assoc]
  rw [reassoc_of% hwr, reassoc_of% hwl, Iso.hom_inv_id_assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · simp
  · simp
    have h'' : (tensorFun B).map₂ ((ρ_ (𝟙 A)).hom ×ₘ (ρ_ (𝟙 d.dual)).hom) =
        ((tensorFun B).mapComp (𝟙 A ×ₘ 𝟙 d.dual) (𝟙 A ×ₘ 𝟙 d.dual)).hom ≫
          ((tensorFun B).mapId (A, d.dual)).hom ▷ (𝟙 A ⊗ₘ 𝟙 d.dual) ≫ (λ_ (𝟙 A ⊗ₘ 𝟙 d.dual)).hom := by
      have h := (tensorFun B).map₂_left_unitor (𝟙 (A, d.dual))
      rw [← unitors_equal, ← unitors_equal]
      exact h
    rw [h'', Category.assoc, Category.assoc]

/-- **(M₂)**: the tensorators and unit constraints of `⊗` on the strand `((C* ⊙ C) ⊗ U) ⊗ U`: `W₂⁻¹`, `⊗(⊗(P_C × λ) × λ)` and the
unit constraints of `U_{R⊗A} ⊗ U` are the carried counit at `A`, carried by `− ⊗ A*`. -/
theorem dtbE2_M₂ :
    ((tensorFun B).mapComp ((d.coevDual ⊗ₘ 𝟙 A) ×ₘ 𝟙 d.dual) ((d.coev ⊗ₘ 𝟙 A) ×ₘ 𝟙 d.dual)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (d.coevDual ×ₘ 𝟙 A) (d.coev ×ₘ 𝟙 A))
        (Iso.refl (𝟙 d.dual ≫ 𝟙 d.dual)))).inv ≫
      YY ≫ (tensorIdLeft (A ⊗ d.dual) A (𝟙 d.dual)).hom ≫ ((tensorFun B).mapId ((A ⊗ d.dual) ⊗ A, d.dual)).hom = κ₂ := by
  simp only [tensorRightComp, tensorIdLeft, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  congr 1
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [← PrelaxFunctor.map₂_comp]
  · simp

/-- The bracket of (E2): the two pseudonaturality cells, the unit constraints and the carried counit at `R`, through the
pseudonaturality of `a•` at `P_C`, are the carried counit at `A` carried by `− ⊗ A*`. -/
theorem dtbE2_Kbr :
    ((α_ aRi CAU CAU').inv ≫ nCi ▷ CAU' ≫ (α_ CUU aIi CAU').hom ≫ CUU ◁ nC'i ≫ (α_ CUU CUU' aRi).inv) ≫
      (tIRh ▷ CUU' ≫ CU ◁ tIR'h ≫ κR) ▷ aRi = aRi ◁ κ₂ ≫ (ρ_ aRi).hom ≫ (λ_ aRi).inv := by
  rw [← dtbE2_sq_inv, dtbE2_sq_inv', Category.assoc, Category.assoc, ← comp_whiskerRight, dtbE2_M, comp_whiskerRight, comp_whiskerRight,
    reassoc_of% (dtbE2_nat d), dtbE2_N₁_inv]
  simp only [Iso.trans_inv, Iso.trans_hom, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, inv_hom_whiskerRight,
    Category.comp_id, ← whiskerLeft_comp_assoc]
  rw [dtbE2_M₂]

theorem dtbE2 :
    (assocInvAdj (unitObj B) A d.dual).comp (dtbAdjMU d) =
      adjOfIsoRight (adjOfIsoLeft ((dtbAdjCoevRight d (A ⊗ d.dual)).comp (assocInvAdj (A ⊗ d.dual) A d.dual)) (dtbTauL₂ d))
        (dtbTauR₂ d) := by
  apply Adjunction.ext_of_counit
  simp only [adjOfIsoLeft, adjOfIsoRight, Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, assocInvAdj_counit,
    tensorRight_mapAdjunction_counit]
  simp only [dtbTauL₂, dtbTauR₂, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
    Category.assoc]
  symm
  calc _ = 𝟙 _ ⊗≫ uRh ▷ (CAU ≫ aI ≫ aIi ≫ CAU') ⊗≫
        aR ◁ (nCi ▷ (aI ≫ aIi ≫ CAU') ⊗≫ CUU ◁ ((cIh ▷ aIi) ▷ CAU') ⊗≫ tIRh ▷ (aIi ≫ CAU') ⊗≫ CU ◁ nC'i ⊗≫
          CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        bicategory
    _ = 𝟙 _ ⊗≫ uRh ▷ (CAU ≫ aI ≫ aIi ≫ CAU') ⊗≫
        aR ◁ (nCi ▷ (aI ≫ aIi ≫ CAU') ⊗≫
          CUU ◁ (((α_ aIi aI aIi).hom ≫ aIi ◁ uIi ≫ (ρ_ aIi).hom ≫ (λ_ aIi).inv) ▷ CAU') ⊗≫ tIRh ▷ (aIi ≫ CAU') ⊗≫
          CU ◁ nC'i ⊗≫ CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        rw [dtbE2_tri]
    -- the unit of `a` at `(I, A, A*)` before the pseudonaturality cell at `C*`
    _ = 𝟙 _ ⊗≫ uRh ▷ (CAU ≫ aI ≫ aIi ≫ CAU') ⊗≫
        aR ◁ ((nCi ▷ ((aI ≫ aIi) ≫ CAU') ≫ (CUU ≫ aIi) ◁ (uIi ▷ CAU')) ⊗≫ tIRh ▷ (aIi ≫ CAU') ⊗≫ CU ◁ nC'i ⊗≫
          CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        bicategory
    _ = 𝟙 _ ⊗≫ uRh ▷ (CAU ≫ aI ≫ aIi ≫ CAU') ⊗≫
        aR ◁ (((aRi ≫ CAU) ◁ (uIi ▷ CAU') ≫ nCi ▷ (𝟙 _ ≫ CAU')) ⊗≫ tIRh ▷ (aIi ≫ CAU') ⊗≫ CU ◁ nC'i ⊗≫
          CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        rw [← whisker_exchange]
    -- and before the unit of `a` at `(R, A, A*)`
    _ = 𝟙 _ ⊗≫ (uRh ▷ (CAU ≫ ((aI ≫ aIi) ≫ CAU')) ≫ (aR ≫ aRi) ◁ (CAU ◁ (uIi ▷ CAU'))) ⊗≫
        aR ◁ (nCi ▷ CAU' ⊗≫ tIRh ▷ (aIi ≫ CAU') ⊗≫ CU ◁ nC'i ⊗≫ CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (CAU ◁ (uIi ▷ CAU')) ≫ uRh ▷ (CAU ≫ (𝟙 _ ≫ CAU'))) ⊗≫
        aR ◁ (nCi ▷ CAU' ⊗≫ tIRh ▷ (aIi ≫ CAU') ⊗≫ CU ◁ nC'i ⊗≫ CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        rw [← whisker_exchange]
    -- the unit constraint at `C*` after the pseudonaturality cell at `C`
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ uRh ▷ (CAU ≫ CAU') ⊗≫
        aR ◁ (nCi ▷ CAU' ⊗≫ (tIRh ▷ (aIi ≫ CAU') ≫ CU ◁ nC'i) ⊗≫ CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        bicategory
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ uRh ▷ (CAU ≫ CAU') ⊗≫
        aR ◁ (nCi ▷ CAU' ⊗≫ (CUU ◁ nC'i ≫ tIRh ▷ (CUU' ≫ aRi)) ⊗≫ CU ◁ (tIR'h ▷ aRi) ⊗≫ κR ▷ aRi) ⊗≫ uRi := by
        rw [← whisker_exchange]
    -- the bracket
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ uRh ▷ (CAU ≫ CAU') ⊗≫
        aR ◁ (((α_ aRi CAU CAU').inv ≫ nCi ▷ CAU' ≫ (α_ CUU aIi CAU').hom ≫ CUU ◁ nC'i ≫ (α_ CUU CUU' aRi).inv) ≫
          (tIRh ▷ CUU' ≫ CU ◁ tIR'h ≫ κR) ▷ aRi) ⊗≫ uRi := by
        bicategory
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ uRh ▷ (CAU ≫ CAU') ⊗≫ aR ◁ (aRi ◁ κ₂ ≫ (ρ_ aRi).hom ≫ (λ_ aRi).inv) ⊗≫ uRi := by
        rw [dtbE2_Kbr]
    -- the unit of `a` at `(R, A, A*)` past the carried counit, against its inverse
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ (uRh ▷ (CAU ≫ CAU') ≫ (aR ≫ aRi) ◁ κ₂) ⊗≫ uRi := by
        bicategory
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ (𝟙 _ ◁ κ₂ ≫ uRh ▷ 𝟙 _) ⊗≫ uRi := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ CAU ◁ (uIi ▷ CAU') ⊗≫ κ₂ ⊗≫ (uRh ≫ uRi) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]; bicategory

/-- The comparison of left adjoints for the first two factors: `srcRegroup`'s first two steps (`lunitInvTensor`, `assocInvNat`,
`tensorIdRight`), read as `(L•_R ⊙ (C ⊗ U_R)) ⊙ a•_{R,A,A*} ≅ (L•_A ⊗ U) ⊙ ((C ⊗ U_A) ⊗ U)`. -/
noncomputable def dtbTauL₁₂ :
    (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ≫ assocInv (A ⊗ d.dual) A d.dual ≅
      (lunitInv A ⊗ₘ 𝟙 d.dual) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (lunitInv (A ⊗ d.dual))
      (whiskerRightIso (tensorIdRight d.coev A d.dual).symm (assocInv (A ⊗ d.dual) A d.dual) ≪≫
        assocInvNat d.coev (𝟙 A) (𝟙 d.dual)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (lunitInvTensor A d.dual).symm ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)

/-- The comparison of right adjoints for the first two factors, `a_{R,A,A*} ⊙ ((C* ⊗ U_R) ⊙ L_R) ≅ ((C* ⊗ U_A) ⊗ U) ⊙ (L_A ⊗ U)`: the
comparison `dtbTauR₂` of (E2) on the first factor, then Stay's `λ_{A,A*}` (`leftTwoUnitor`) on the second — the same cells as
`sinkRegroup`'s last two steps (`leftTwoUnitorAssocInv`, `assocInvNat`, `tensorIdRight`) and the unit of `a` at `(R, A, A*)`. -/
noncomputable def dtbTauR₁₂ :
    assoc (A ⊗ d.dual) A d.dual ≫ ((d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≅
      ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (lunit A ⊗ₘ 𝟙 d.dual) :=
  (α_ (assoc (A ⊗ d.dual) A d.dual) (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) (lunit (A ⊗ d.dual))).symm ≪≫
    whiskerRightIso (dtbTauR₂ d) (lunit (A ⊗ d.dual)) ≪≫
    α_ ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) (assoc (unitObj B) A d.dual) (lunit (A ⊗ d.dual)) ≪≫
    whiskerLeftIso ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) (leftTwoUnitor A d.dual).symm

/-- `dtbTauR₂` on `hom`, its cells typed on the tensor 1-cells (`rfl`). -/
theorem dtbTauR₂_hom' :
    (dtbTauR₂ d).hom =
      assoc (A ⊗ d.dual) A d.dual ◁
          ((tensorIdRight d.coevDual A d.dual).inv ≫ (ρ_ (d.coevDual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual))).inv ≫
            (d.coevDual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) ◁ (assocCounit (unitObj B) A d.dual).inv ≫
            (α_ (d.coevDual ⊗ₘ (𝟙 A ⊗ₘ 𝟙 d.dual)) (assocInv (unitObj B) A d.dual) (assoc (unitObj B) A d.dual)).inv ≫
            (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).hom ▷ assoc (unitObj B) A d.dual ≫
            (α_ (assocInv (A ⊗ d.dual) A d.dual) ((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) (assoc (unitObj B) A d.dual)).hom) ≫
        (α_ (assoc (A ⊗ d.dual) A d.dual) (assocInv (A ⊗ d.dual) A d.dual)
          (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ assoc (unitObj B) A d.dual)).inv ≫
        (assocUnit (A ⊗ d.dual) A d.dual).inv ▷ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ assoc (unitObj B) A d.dual) ≫
        (λ_ (((d.coevDual ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ assoc (unitObj B) A d.dual)).hom := rfl

/-- `leftTwoUnitorAssocInv` on `inv`, its cells typed (`rfl`; left-nested as `Iso.trans_inv` produces it). -/
theorem leftTwoUnitorAssocInv_inv' (X Y : B) :
    (leftTwoUnitorAssocInv X Y).inv =
      (((λ_ (lunit (X ⊗ Y))).inv ≫ (assocCounit (unitObj B) X Y).inv ▷ lunit (X ⊗ Y)) ≫
        (α_ (assocInv (unitObj B) X Y) (assoc (unitObj B) X Y) (lunit (X ⊗ Y))).hom) ≫
        assocInv (unitObj B) X Y ◁ (leftTwoUnitor X Y).inv := rfl

/-- `leftTwoUnitorAssocInv` on `hom`, its cells typed (`rfl`). -/
theorem leftTwoUnitorAssocInv_hom' (X Y : B) :
    (leftTwoUnitorAssocInv X Y).hom =
      assocInv (unitObj B) X Y ◁ (leftTwoUnitor X Y).hom ≫
        (α_ (assocInv (unitObj B) X Y) (assoc (unitObj B) X Y) (lunit (X ⊗ Y))).inv ≫
        (assocCounit (unitObj B) X Y).hom ▷ lunit (X ⊗ Y) ≫ (λ_ (lunit (X ⊗ Y))).hom := rfl

/-- **(E12)**: the first two factors at the rest `A`, carried by `− ⊗ A*`, are the first two factors at the rest `A ⊗ A*` followed by
`a• ⊣ a` at `(R, A, A*)`, carried along the comparisons. -/
theorem dtbE12 :
    (dtbAdjLU d).comp (dtbAdjMU d) =
      adjOfIsoRight (adjOfIsoLeft (((lunitInvAdj (A ⊗ d.dual)).comp (dtbAdjCoevRight d (A ⊗ d.dual))).comp
        (assocInvAdj (A ⊗ d.dual) A d.dual)) (dtbTauL₁₂ d)) (dtbTauR₁₂ d) := by
  rw [dtbE1]
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left,
    adjOfIsoLeft_adjOfIsoRight]
  rw [comp_assoc_eq (adj₁ := lunitInvAdj (A ⊗ d.dual)) (adj₂ := assocInvAdj (unitObj B) A d.dual) (adj₃ := dtbAdjMU d)]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbE2]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq' (adj₁ := lunitInvAdj (A ⊗ d.dual)) (adj₂ := dtbAdjCoevRight d (A ⊗ d.dual)) (adj₃ := assocInvAdj (A ⊗ d.dual) A d.dual)]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rfl

/-- `compCounit₂` of the counits of two adjunctions is the counit of their composite. -/
theorem compCounit₂_eq {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (adj₁ : s₁ ⊣ t₁) (adj₂ : s₂ ⊣ t₂)
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) (h₁ : adj₁.counit = ε₁.hom) (h₂ : adj₂.counit = ε₂.hom) :
    (compCounit₂ ε₁ ε₂).hom = (adj₁.comp adj₂).counit := by
  simp only [compCounit₂, Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit, h₁, h₂, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  bicategory

/-- `compUnit₂` of the units of two adjunctions is the unit of their composite. -/
theorem compUnit₂_eq {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (adj₁ : s₁ ⊣ t₁) (adj₂ : s₂ ⊣ t₂)
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (h₁ : adj₁.unit = η₁.hom) (h₂ : adj₂.unit = η₂.hom) :
    (compUnit₂ η₁ η₂).hom = (adj₁.comp adj₂).unit := by
  simp only [compUnit₂, Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit, h₁, h₂, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  bicategory

/-- **(E3a)**: the pentagonator is an isomorphism of adjunctions from the composite `a ⊣ a•` at `(A, A*, A)` carried by `− ⊗ A*`
followed by the regroup adjoint equivalence (left adjoint `pentSrc`) to `a ⊣ a•` at `(R, A, A*)` then at `(A, A*, R)` (left adjoint
`pentTgt`), with `pentRev` as the comparison of right adjoints (`pentRev` is its full mate by definition). -/
theorem dtbE3a :
    (dtbAdjAsU d).comp (dtbAdjRg d) =
      adjOfIsoRight (adjOfIsoLeft ((assocAdj (A ⊗ d.dual) A d.dual).comp (assocAdj A d.dual (A ⊗ d.dual)))
        (pentagonator A d.dual A d.dual).symm) (α_ _ _ _ ≪≫ pentRev A d.dual A d.dual).symm := by
  rw [adj_eq_transport_conj ((dtbAdjAsU d).comp (dtbAdjRg d)) ((assocAdj (A ⊗ d.dual) A d.dual).comp (assocAdj A d.dual (A ⊗ d.dual)))
    (pentagonator A d.dual A d.dual).symm]
  congr 2
  ext
  simp only [conjugateIsoEquiv_apply_hom, conjugateEquiv_apply', Iso.symm_hom, Iso.trans_hom, pentRev, fullMate,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  rw [compCounit₂_eq (dtbAdjAsU d) (dtbAdjRg d), compUnit₂_eq (assocAdj (A ⊗ d.dual) A d.dual) (assocAdj A d.dual (A ⊗ d.dual))]
  · bicategory
  · rfl
  · rfl
  · rw [tensorRight_mapAdjunction_counit, assocAdj_counit]; rfl
  · rw [dtbAdjRg_counit]
    unfold dtbRgCancel
    simp only [compCounit₂, whiskerLeftEquivCounit, tlWhisk, tensorIdIso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]

/-- `a• ⊣ a` followed by `a ⊣ a•` is the identity adjunction, transported along `c_a`. -/
theorem assocInvAdj_comp_assocAdj (X Y Z : B) :
    (assocInvAdj X Y Z).comp (assocAdj X Y Z) =
      adjOfIsoRight (adjOfIsoLeft (Bicategory.Adjunction.id _) (assocCounit X Y Z).symm) (assocCounit X Y Z).symm :=
  symm_adj_comp_adj (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z))



/-- `− ⊗ W` on a composite adjunction, as the transported composite of the carried adjunctions (typed on the tensor 1-cells). -/
theorem tensorRight_mapAdjunction_comp_eq (W : B) {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    (tensorRight W).mapAdjunction (adj₁.comp adj₂) =
      adjOfIsoRight (adjOfIsoLeft
        (((tensorRight W).mapAdjunction adj₁ : (f₁ ⊗ₘ 𝟙 W) ⊣ (g₁ ⊗ₘ 𝟙 W)).comp
          ((tensorRight W).mapAdjunction adj₂ : (f₂ ⊗ₘ 𝟙 W) ⊣ (g₂ ⊗ₘ 𝟙 W)))
        (tensorRightComp f₁ f₂ W)) (tensorRightComp g₂ g₁ W) := by
  rw [mapAdjunction_comp_eq', tensorRight_mapComp_eq, tensorRight_mapComp_eq]
  rfl

/-- `adj_P ⊗ U` as the transported composite of the three carried factors, typed on the tensor 1-cells. -/
theorem dtbAdjPU_eq :
    dtbAdjPU d =
      adjOfIsoRight (adjOfIsoLeft
        ((adjOfIsoRight (adjOfIsoLeft ((dtbAdjLU d).comp (dtbAdjMU d)) (tensorRightComp (lunitInv A) (d.coev ⊗ₘ 𝟙 A) d.dual))
          (tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual)).comp (dtbAdjAsU d))
        (tensorRightComp (lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) (assoc A d.dual A) d.dual))
        (tensorRightComp (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual) := by
  rw [dtbAdjPU, adjP_eq_dtbAdjC0, dtbAdjC0, tensorRight_mapAdjunction_comp_eq, tensorRight_mapAdjunction_comp_eq]
  rfl


set_option maxHeartbeats 1600000 in
/-- Stay's `λ_{A,A*}⁻¹ : a_{I,A,A*} ⊙ L_R ⟶ L_A ⊗ U` (`leftTwoUnitor`), typed on the tensor 1-cells. -/
def dtbThetaInv : assoc (unitObj B) A d.dual ≫ lunit (A ⊗ d.dual) ⟶ lunit A ⊗ₘ 𝟙 d.dual := (leftTwoUnitor A d.dual).inv

/-! Local names for the 1-cells and 2-cells of the right comparison Φr (file-local notation; `A`, `d` are the section's). -/

set_option hygiene false in
local notation "Ri" => (assocInv A d.dual (A ⊗ d.dual))
set_option hygiene false in
local notation "LR" => (lunit (A ⊗ d.dual))
set_option hygiene false in
local notation "LAU" => (lunit A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "Rg" => ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual)
set_option hygiene false in
local notation "AsUi" => (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)
set_option hygiene false in
local notation "εRi" => (assocCounit (A ⊗ d.dual) A d.dual).inv
set_option hygiene false in
local notation "πi" => (pentRev A d.dual A d.dual).inv
set_option hygiene false in
local notation "πh" => (pentRev A d.dual A d.dual).hom
set_option hygiene false in
local notation "αPi" => (α_ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) (assocInv A (d.dual ⊗ A) d.dual) (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)).inv
set_option hygiene false in
local notation "αPh" => (α_ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) (assocInv A (d.dual ⊗ A) d.dual) (assocInv A d.dual A ⊗ₘ 𝟙 d.dual)).hom
set_option hygiene false in
local notation "tIRi" => (tensorIdRight d.coevDual A d.dual).inv
set_option hygiene false in
local notation "nC" => (assocInvNat d.coevDual (𝟙 A) (𝟙 d.dual)).hom
set_option hygiene false in
local notation "θi" => (dtbThetaInv d)
set_option hygiene false in
local notation "lTUh" => (leftTwoUnitorAssocInv A d.dual).hom
set_option hygiene false in
local notation "tRC₁h" => (tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).hom
set_option hygiene false in
local notation "tRC₁i" => (tensorRightComp (d.coevDual ⊗ₘ 𝟙 A) (lunit A) d.dual).inv
set_option hygiene false in
local notation "tRC₂h" => (tensorRightComp (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).hom
set_option hygiene false in
local notation "tRC₂i" => (tensorRightComp (assocInv A d.dual A) ((d.coevDual ⊗ₘ 𝟙 A) ≫ lunit A) d.dual).inv
set_option hygiene false in
local notation "NN" => (tIRi ⊗≫ CUU ◁ cIi ⊗≫ nC ▷ aI ⊗≫ 𝟙 (aRi ≫ (CAU ≫ aI)))
set_option hygiene false in
local notation "TT" => (𝟙 (aR ≫ (CU ≫ LR)) ⊗≫ (aR ◁ NN) ▷ LR ⊗≫ uRi ▷ (CAU ≫ (aI ≫ LR)) ⊗≫ CAU ◁ θi)
set_option hygiene false in
local notation "Mi" => (nCi ▷ LAU ⊗≫ tIRh ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh)
set_option hygiene false in
local notation "QQ" => ((λ_ LR).inv ≫ cIi ▷ LR ≫ (α_ aIi aI LR).hom ≫ aIi ◁ θi)

/-- The two events dual pairs `C_1 ⊣ C*_7` agree: assembly of (E12), (E3a) with the transport laws. -/
theorem dtbAdjC''_eq : dtbAdjC'' d = dtbAdjC' d := by
  unfold dtbAdjC''
  rw [dtbAdjPU_eq]
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbE12]
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq (adj₁ := ((lunitInvAdj (A ⊗ d.dual)).comp (dtbAdjCoevRight d (A ⊗ d.dual))).comp (assocInvAdj (A ⊗ d.dual) A d.dual))
    (adj₂ := dtbAdjAsU d) (adj₃ := dtbAdjRg d)]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbE3a]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq (adj₁ := (lunitInvAdj (A ⊗ d.dual)).comp (dtbAdjCoevRight d (A ⊗ d.dual))) (adj₂ := assocInvAdj (A ⊗ d.dual) A d.dual)
    (adj₃ := (assocAdj (A ⊗ d.dual) A d.dual).comp (assocAdj A d.dual (A ⊗ d.dual)))]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq' (adj₁ := assocInvAdj (A ⊗ d.dual) A d.dual) (adj₂ := assocAdj (A ⊗ d.dual) A d.dual)
    (adj₃ := assocAdj A d.dual (A ⊗ d.dual))]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [assocInvAdj_comp_assocAdj]
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left, adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [id_comp_eq]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [show dtbAdjC' d = adjOfIsoRight (adjOfIsoLeft (dtbAdjC0 d (A ⊗ d.dual))
    (α_ (lunitInv (A ⊗ d.dual)) (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual)))) (Iso.refl _) from
    (adjOfIsoRight_refl _).symm]
  unfold dtbAdjC0
  congr 1
  · congr 1
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
    conv_lhs => simp only [← Category.assoc]
    rw [Iso.comp_inv_eq]
    simp only [Category.assoc, tensorRightComp_left_nested]
    simp only [dtbTauL₁₂, rdtCmpC5, srcRegroup, tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
      Iso.refl_inv, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      bicategoricalIsoComp, Category.assoc]
    bicategory
  · ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
    dsimp only [dtbRg]
    simp only [dtbTauR₁₂, dtbTauR₂, rdtCmpC2, sinkRegroup, tensorRightComp₃, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
      bicategoricalIsoComp]
    rw [show (leftTwoUnitor A d.dual).inv = dtbThetaInv d from rfl]
    have hTens : (AsUi ◁ tRC₁h ≫ tRC₂h) ≫ (tRC₂i ≫ AsUi ◁ tRC₁i) = 𝟙 (AsUi ≫ (CAU ≫ LAU)) := by
      rw [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv]
    have hπ : (πi ≫ αPi) ≫ (αPh ≫ πh) = 𝟙 (Ri ≫ aRi) := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    have tri : εRi ▷ aRi ⊗≫ aRi ◁ uRi = (λ_ aRi).hom ≫ (ρ_ aRi).inv :=
      (assocInvAdj (A ⊗ d.dual) A d.dual).left_triangle
    have hQ : QQ ≫ lTUh = 𝟙 LR := by
      rw [leftTwoUnitorAssocInv_hom']
      unfold dtbThetaInv
      simp only [Category.assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
    calc _ = 𝟙 _ ⊗≫ Ri ◁ (εRi ▷ (CU ≫ LR)) ⊗≫ (πi ≫ αPi) ▷ (aR ≫ (CU ≫ LR)) ⊗≫ (Rg ≫ AsUi) ◁ TT ⊗≫
            Rg ◁ ((AsUi ◁ tRC₁h ≫ tRC₂h) ≫ (tRC₂i ≫ AsUi ◁ tRC₁i)) ⊗≫ πh ▷ (CAU ≫ LAU) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (εRi ▷ (CU ≫ LR)) ⊗≫ (πi ≫ αPi) ▷ (aR ≫ (CU ≫ LR)) ⊗≫ (Rg ≫ AsUi) ◁ TT ⊗≫
            Rg ◁ 𝟙 (AsUi ≫ (CAU ≫ LAU)) ⊗≫ πh ▷ (CAU ≫ LAU) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          rw [hTens]
      -- (1) the pentagon past the comparison of the first factor
      _ = 𝟙 _ ⊗≫ Ri ◁ (εRi ▷ (CU ≫ LR)) ⊗≫ ((πi ≫ αPi) ▷ (aR ≫ (CU ≫ LR)) ≫ (Rg ≫ AsUi) ◁ TT) ⊗≫
            πh ▷ (CAU ≫ LAU) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (εRi ▷ (CU ≫ LR)) ⊗≫ ((Ri ≫ aRi) ◁ TT ≫ (πi ≫ αPi) ▷ (CAU ≫ LAU)) ⊗≫
            πh ▷ (CAU ≫ LAU) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ Ri ◁ (εRi ▷ (CU ≫ LR)) ⊗≫ (Ri ≫ aRi) ◁ TT ⊗≫ ((πi ≫ αPi) ≫ (αPh ≫ πh)) ▷ (CAU ≫ LAU) ⊗≫
            Ri ◁ Mi ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (εRi ▷ (CU ≫ LR)) ⊗≫ (Ri ≫ aRi) ◁ TT ⊗≫ 𝟙 (Ri ≫ aRi) ▷ (CAU ≫ LAU) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          rw [hπ]
      -- (2) the counit of `a` at `(R, A, A*)` past the cells of the rest
      _ = 𝟙 _ ⊗≫ Ri ◁ ((εRi ▷ (CU ≫ LR) ≫ (aRi ≫ aR) ◁ (NN ▷ LR)) ⊗≫
            aRi ◁ (uRi ▷ (CAU ≫ (aI ≫ LR)) ⊗≫ CAU ◁ θi)) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ ((𝟙 ((A ⊗ d.dual) ⊗ (A ⊗ d.dual)) ◁ (NN ▷ LR) ≫ εRi ▷ ((aRi ≫ (CAU ≫ aI)) ≫ LR)) ⊗≫
            aRi ◁ (uRi ▷ (CAU ≫ (aI ≫ LR)) ⊗≫ CAU ◁ θi)) ⊗≫ Ri ◁ Mi ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      -- (3) the triangle identity of `a• ⊣ a` at `(R, A, A*)`
      _ = 𝟙 _ ⊗≫ Ri ◁ (NN ▷ LR ⊗≫ (εRi ▷ aRi ⊗≫ aRi ◁ uRi) ▷ (CAU ≫ (aI ≫ LR)) ⊗≫ aRi ◁ (CAU ◁ θi)) ⊗≫
            Ri ◁ Mi ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (NN ▷ LR ⊗≫ ((λ_ aRi).hom ≫ (ρ_ aRi).inv) ▷ (CAU ≫ (aI ≫ LR)) ⊗≫ aRi ◁ (CAU ◁ θi)) ⊗≫
            Ri ◁ Mi ⊗≫ 𝟙 _ := by
          rw [tri]
      -- (4) Stay's `λ` past the pseudonaturality of `a•`
      _ = 𝟙 _ ⊗≫ Ri ◁ (tIRi ▷ LR ⊗≫ (CUU ◁ cIi) ▷ LR ⊗≫ (nC ▷ (aI ≫ LR) ≫ (aRi ≫ CAU) ◁ θi) ⊗≫ nCi ▷ LAU ⊗≫
            tIRh ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (tIRi ▷ LR ⊗≫ (CUU ◁ cIi) ▷ LR ⊗≫ ((CUU ≫ aIi) ◁ θi ≫ nC ▷ LAU) ⊗≫ nCi ▷ LAU ⊗≫
            tIRh ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ Ri ◁ ((tIRi ▷ LR ≫ CUU ◁ QQ) ⊗≫ (nC ≫ nCi) ▷ LAU ⊗≫ tIRh ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ ((tIRi ▷ LR ≫ CUU ◁ QQ) ⊗≫ 𝟙 (CUU ≫ aIi) ▷ LAU ⊗≫ tIRh ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]
      -- (5) the unit constraint past Stay's `λ` and the counit of `a` at `(I, A, A*)`
      _ = 𝟙 _ ⊗≫ Ri ◁ ((CU ◁ QQ ≫ tIRi ▷ (aIi ≫ LAU)) ⊗≫ 𝟙 (CUU ≫ aIi) ▷ LAU ⊗≫ tIRh ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ Ri ◁ (CU ◁ QQ ⊗≫ (tIRi ≫ tIRh) ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (CU ◁ QQ ⊗≫ 𝟙 CU ▷ (aIi ≫ LAU) ⊗≫ CU ◁ lTUh) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]
      _ = 𝟙 _ ⊗≫ Ri ◁ (CU ◁ (QQ ≫ lTUh)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ Ri ◁ (CU ◁ 𝟙 LR) ⊗≫ 𝟙 _ := by
          rw [hQ]
      _ = _ := by
          bicategory

/-- **Bridging lemma (ε)**: `pairCancel d.coevDual d.coev d.coevCounit = dtbPairCancelOfAdj d`, i.e. `P_C` on `C*_7 ⊙ C_1` is
`adjP.counit ⊗ U_{A*}` read on the events.

**Proof.** Both sides are the counits of dual pairs `C_1 ⊣ C*_7` in events: the left side is the counit of `dtbAdjC'`, the dual pair
`adj_P` at the rest `R = A ⊗ A*` with its left adjoint re-bracketed (`dtbAdjC'_counit`); the right side is the counit of `dtbAdjC''`,
the dual pair `adj_P ⊗ U_{A*}` at the rest `A` carried by `− ⊗ A*`, composed with the regroup dual pair `rg' ⊣ rg` and transported along
the comparisons `rdtCmpC5⁻¹`, `rdtCmpC2⁻¹` (`dtbAdjC''_counit`). So it suffices that the two dual pairs are equal (`dtbAdjC''_eq`), and
two adjunctions with the same left and right adjoints are equal when their counits are (`Adjunction.ext_of_counit`) — or, as here, when
one is the other transported along isomorphisms of the left and the right adjoints that are both identities.

`dtbAdjC''` is rewritten factor by factor into `dtbAdjC'`, each step an identity of adjunctions up to transports (`adjOfIsoLeft`,
`adjOfIsoRight`; their laws `adjOfIsoLeft_comp_left`, …, `adj_eq_transport_conj`):
1. `adj_P ⊗ U_{A*}` is the composite of the three carried factors `(L• ⊣ L) ⊗ U`, `((C ⊣ C*) ⊗ U_A) ⊗ U`, `(a ⊣ a•) ⊗ U` through the
   tensorators (`dtbAdjPU_eq`, `tensorRight_mapAdjunction_comp_eq`).
2. **(E1)** `(L• ⊣ L)_A ⊗ U = ((L• ⊣ L)_R ∘ (a• ⊣ a)_{I,A,A*})` transported along `lunitInvTensor` and Stay's `λ` (`dtbE1`): by
   construction `lunitInvTensor` is the transpose of `λ⁻¹` under these dual pairs (`lunitInvTensor_hom_eq`), so this is
   `adj_eq_transport_conj`.
3. **(E2)** `(a• ⊣ a)_{I,A,A*} ∘ ((C ⊣ C*) ⊗ U_A) ⊗ U = ((C ⊣ C*) ⊗ U_R) ∘ (a• ⊣ a)_{R,A,A*}` transported along `tensorIdRight` and the
   pseudonaturality `assocInvNat` of `a•` at `(C, U, U)` resp. `(C*, U, U)` (`dtbE2`): on counits, the pseudonaturality of `a•` at the 2-cell
   `P_C` and at the composite `C* ⊙ C` (`assocInvNat_natural`, `assocInvNat_comp`, `assocInvNat_id_id_id`), the triangle identity of
   `a• ⊣ a` at `(I, A, A*)`, and the pseudofunctor laws of `⊗` for the tensorators and unit constraints (`dtbE2_M`, `dtbE2_M₂`).
4. **(E3)** `(a ⊣ a•)_{A,A*,A} ⊗ U ∘ (rg' ⊣ rg) = (a ⊣ a•)_{R,A,A*} ∘ (a ⊣ a•)_{A,A*,R}` transported along the pentagonator and `pentRev`
   (`dtbE3a`): `pentRev` is the full mate of `π` by definition, so this is `adj_eq_transport_conj` and coherence.
5. `(a• ⊣ a)_{R,A,A*} ∘ (a ⊣ a•)_{R,A,A*}` is the identity dual pair transported along `c_a` (`assocInvAdj_comp_assocAdj`), and the
   associativity and unit laws of the composite of adjunctions (`comp_assoc_eq`, `id_comp_eq`) rebracket to `adj_P` at the rest `R`.

The composite of the left comparisons is the associator (Φl: `srcRegroup` against `lunitInvTensor`, `assocInvNat`, `tensorIdRight` and
the pentagonator, by coherence and the tensorator law `tensorRightComp_left_nested`); the composite of the right comparisons is the
identity (Φr: `sinkRegroup` against the same cells, four `whisker_exchange`s and the triangle identity of `a• ⊣ a` at `(R, A, A*)`). ∎ -/
theorem dtb_pairCancel_eq : pairCancel d.coevDual d.coev d.coevCounit = dtbPairCancelOfAdj d := by
  rw [← dtbAdjC'_counit, ← dtbAdjC''_counit, dtbAdjC''_eq]

end TwoDualizableData

end Cattrace
