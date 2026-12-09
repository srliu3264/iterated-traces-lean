import Cattrace.Paper.DualTriangleEvents.Adjunctions
import Cattrace.Paper.DualTriangleEvents.Transports
import Cattrace.Paper.DualTriangleEvents.Unit
import Cattrace.Paper.DualTriangleEvents.Lower
import Cattrace.Paper.DualTriangleEvents.Upper

/-!
# `lem_dual_triangle_events_conjugate`: the opened upper triangle is the conjugate of the collapsed lower triangle

The one identity behind both dual-triangle squares in events (`Cattrace.Paper.DualTriangleEvents.Adjunctions`: `left_of_C`, `right_of_C`):
with the events dual pairs `dtbAdjC' : C_1 ⊣ C*_7`, `dtbAdjE' : E_x ⊣ E*_8` and their composite `dtbAdjT`, the opened upper triangle
`dtbUT.hom : U ⟶ E*_8 ⊙ C*_7` is the conjugate, under `U ⊣ U` and `dtbAdjT`, of the collapsed lower triangle `dtbLT.inv : C_1 ⊙ E_x ⟶ U` —
the events form of `def_triangle_star`'s definition `△* = conjugateIsoEquiv (Adjunction.id A) adj_T △⁻¹` (`TriangleStar.triangleStarIso`).

Proved (0 `sorry`) from the four bridging lemmas and the transport laws: `dtbAdjT_eq` writes `dtbAdjT` as the identity dual pair at
`A ⊗ A*` transported along `dtbLTOfSplit`, `dtbUTOfSplit` — through `Counit`'s `dtbAdjC''_eq` and `Unit`'s `dtbAdjE''_eq`, the regroup adjoint
equivalence `dtbRgEquiv` (`dtbAdjRg_comp_dtbAdjRgInv`), `tensorRight_mapAdjunction_comp_eq`, the squares' identity `dtbSqAdj`
(`triangleStar_comp_splitRightIso_inv`), and `− ⊗ A*` on transports (`Transports`); `dtbIdEq` turns it, by `Upper`'s `dtb_UT_eq` and
`Lower`'s `dtb_LT_eq`, into `Adjunction.id = adjOfIsoRight (adjOfIsoLeft dtbAdjT dtbLT.symm) dtbUT.symm`; the mate lemma
`adj_eq_transport_conj` and `adjOfIsoRight_inj` then give the claim.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-- The unit of the regroup adjoint equivalence `rg' ⊣ rg` is `dtbRgCancel'⁻¹`. -/
theorem dtbAdjRg_unit : (dtbAdjRg d).unit = (dtbRgCancel' d).inv := by
  rw [dtbAdjRg, Bicategory.Adjunction.comp_unit]
  unfold Bicategory.Adjunction.compUnit
  rw [dtbAdjAssocLeft, tensorLeft_mapAdjunction_unit, assocAdj_unit, assocAdj_unit]
  unfold dtbRgCancel' whiskerLeftEquivUnit tensorIdIso
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Category.assoc]
  bicategory

/-- The counit of `rg ⊣ rg'` is `dtbRgCancel'`. -/
theorem dtbAdjRgInv_counit : (dtbAdjRgInv d).counit = (dtbRgCancel' d).hom := by
  rw [dtbAdjRgInv, Bicategory.Adjunction.comp_counit]
  unfold Bicategory.Adjunction.compCounit
  rw [dtbAdjAssocLeftInv, tensorLeft_mapAdjunction_counit, assocInvAdj_counit, assocInvAdj_counit]
  unfold dtbRgCancel' whiskerLeftEquivUnit
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Iso.refl_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Category.assoc]
  bicategory

/-- The regrouping `rg`, `rg'` as an adjoint equivalence, with unit `dtbRgCancel⁻¹` and counit `dtbRgCancel'`. -/
noncomputable def dtbRgEquiv : Bicategory.Equivalence (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ((A ⊗ (d.dual ⊗ A)) ⊗ d.dual) where
  hom := dtbRg d
  inv := dtbRg' d
  unit := (dtbRgCancel d).symm
  counit := dtbRgCancel' d
  left_triangle := by
    ext
    have h := (dtbAdjRgInv d).left_triangle
    rw [dtbAdjRgInv_unit, dtbAdjRgInv_counit] at h
    rw [leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom]
    exact h

theorem dtbRgEquiv_adj : (dtbRgEquiv d).adj = dtbAdjRgInv d := by
  apply Adjunction.ext'
  · rw [dtbAdjRgInv_unit]; rfl
  · rw [dtbAdjRgInv_counit]; rfl

theorem dtbRgEquiv_symm_adj : (dtbRgEquiv d).symm.adj = dtbAdjRg d := by
  apply Adjunction.ext'
  · rw [dtbAdjRg_unit]; rfl
  · rw [dtbAdjRg_counit]; rfl

/-- `rg' ⊣ rg` followed by `rg ⊣ rg'` is the identity dual pair transported along `dtbRgCancel'`. -/
theorem dtbAdjRg_comp_dtbAdjRgInv :
    (dtbAdjRg d).comp (dtbAdjRgInv d) =
      adjOfIsoRight (adjOfIsoLeft (Bicategory.Adjunction.id _) (dtbRgCancel' d).symm) (dtbRgCancel' d).symm := by
  rw [← dtbRgEquiv_adj, ← dtbRgEquiv_symm_adj]
  exact symm_adj_comp_adj (dtbRgEquiv d)

/-- The squares' identity in transport form: `adj_P ∘ adj_Q` is the identity dual pair at `A` transported along `△ ≫ splitLeftIso⁻¹`
and `△* ≫ splitRightIso⁻¹` (`triangleStar_comp_splitRightIso_inv`, i.e. `def_triangle_star`). -/
theorem dtbSqAdj :
    d.adjP.comp d.adjQ =
      adjOfIsoRight (adjOfIsoLeft (Bicategory.Adjunction.id A) (d.triangle ≪≫ d.splitLeftIso.symm))
        (d.triangleStarIso ≪≫ d.splitRightIso.symm) := by
  rw [adj_eq_transport_conj (d.adjP.comp d.adjQ) (Bicategory.Adjunction.id A) (d.triangle ≪≫ d.splitLeftIso.symm)]
  congr 1
  ext
  simp only [Iso.symm_hom, conjugateIsoEquiv_apply_inv, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, triangleStarIso_hom]
  exact (d.triangleStar_comp_splitRightIso_inv).symm

/-- `dtbAdjT`, read through the transports: the identity dual pair at `A ⊗ A*` transported along the split openings. -/
theorem dtbAdjT_eq :
    dtbAdjT d = adjOfIsoRight (adjOfIsoLeft (Bicategory.Adjunction.id (A ⊗ d.dual)) (dtbLTOfSplit d)) (dtbUTOfSplit d) := by
  have hPQ : (dtbAdjPU d).comp (dtbAdjQU d) =
      @adjOfIsoRight B _ (A ⊗ d.dual) (A ⊗ d.dual) ((d.splitP ⊗ₘ 𝟙 d.dual) ≫ (d.splitQ ⊗ₘ 𝟙 d.dual))
        ((d.splitQStar ≫ d.splitPStar) ⊗ₘ 𝟙 d.dual) ((d.splitQStar ⊗ₘ 𝟙 d.dual) ≫ (d.splitPStar ⊗ₘ 𝟙 d.dual))
        (@adjOfIsoLeft B _ (A ⊗ d.dual) (A ⊗ d.dual) ((d.splitP ≫ d.splitQ) ⊗ₘ 𝟙 d.dual)
          ((d.splitP ⊗ₘ 𝟙 d.dual) ≫ (d.splitQ ⊗ₘ 𝟙 d.dual)) ((d.splitQStar ≫ d.splitPStar) ⊗ₘ 𝟙 d.dual)
          ((tensorRight d.dual).mapAdjunction (d.adjP.comp d.adjQ)) (tensorRightComp d.splitP d.splitQ d.dual).symm)
        (tensorRightComp d.splitQStar d.splitPStar d.dual).symm :=
    adjOfIso_symm_eq (tensorRight_mapAdjunction_comp_eq d.dual d.adjP d.adjQ)
  rw [dtbAdjT, ← dtbAdjC''_eq, ← dtbAdjE''_eq]
  unfold dtbAdjC'' dtbAdjE''
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left, adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq (adj₁ := dtbAdjPU d) (adj₂ := dtbAdjRg d) (adj₃ := (dtbAdjRgInv d).comp (dtbAdjQU d))]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [comp_assoc_eq' (adj₁ := dtbAdjRg d) (adj₂ := dtbAdjRgInv d) (adj₃ := dtbAdjQU d)]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [dtbAdjRg_comp_dtbAdjRgInv]
  simp only [adjOfIsoLeft_comp_left, adjOfIsoRight_comp_left, adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [id_comp_eq]
  simp only [adjOfIsoLeft_comp_right, adjOfIsoRight_comp_right,
    adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  rw [hPQ]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoRight_trans]
  rw [dtbSqAdj, tensorRight_mapAdjunction_adjOfIsoRight, tensorRight_mapAdjunction_adjOfIsoLeft,
    tensorRight_mapAdjunction_id_eq]
  simp only [adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  apply adjOfIso_congr
  · ext
    simp only [dtbLTOfSplit, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Category.assoc, Bicategory.whiskerLeft_comp]
  · rw [whiskerLeftIso_trans_whiskerRightIso]
    ext
    simp only [dtbUTOfSplit, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Category.assoc, Bicategory.whiskerLeft_comp]
    bicategory

/-- The identity dual pair at `A ⊗ A*` is `dtbAdjT` transported along the openings `dtbLT`, `dtbUT`
(`dtb_LT_eq`, `dtb_UT_eq`). -/
theorem dtbIdEq :
    Bicategory.Adjunction.id (A ⊗ d.dual) = adjOfIsoRight (adjOfIsoLeft (dtbAdjT d) (dtbLT d).symm) (dtbUT d).symm := by
  rw [dtbAdjT_eq, ← dtb_LT_eq, ← dtb_UT_eq, adjOfIsoLeft_adjOfIsoRight, adjOfIsoLeft_trans, adjOfIsoRight_trans]
  simp only [Iso.self_symm_id, adjOfIsoLeft_refl, adjOfIsoRight_refl]

/-- **`lem_dual_triangle_events_conjugate`** (C): `(dtbUT d).hom = conjugateEquiv (Adjunction.id _) (dtbAdjT d) (dtbLT d).inv`. Equivalently
(`conjugateIsoEquiv`), the pair `(dtbLT, dtbUT⁻¹)` is an isomorphism of adjunctions `Adjunction.id (A ⊗ A*) ≅ dtbAdjT d`.

**Proof.** `adj_eq_transport_conj` writes `Adjunction.id (A ⊗ A*) = adjOfIsoRight (adjOfIsoLeft (dtbAdjT d) dtbLT.symm) φ.symm` with
`φ = conjugateIsoEquiv (Adjunction.id _) (dtbAdjT d) dtbLT.symm`; `dtbIdEq` writes the same identity dual pair with `dtbUT.symm` in place of
`φ.symm`. A transport along an isomorphism of right adjoints determines the isomorphism (`adjOfIsoRight_inj`: the unit of the transport is
`η ≫ f ◁ e.hom`, and `e.hom` is recovered from it by the right triangle identity and one interchange), so `dtbUT = φ`, and
`conjugateIsoEquiv_apply_hom` reads off the claim. -/
theorem dtbUT_eq_conjugate : (dtbUT d).hom = conjugateEquiv (Adjunction.id _) (dtbAdjT d) (dtbLT d).inv := by
  have h₃ : (dtbUT d).symm =
      (conjugateIsoEquiv (Bicategory.Adjunction.id (A ⊗ d.dual)) (dtbAdjT d) (dtbLT d).symm).symm :=
    adjOfIsoRight_inj ((dtbIdEq d).symm.trans (adj_eq_transport_conj _ (dtbAdjT d) (dtbLT d).symm))
  have h₄ := congrArg Iso.inv h₃
  simp only [Iso.symm_inv, conjugateIsoEquiv_apply_hom, Iso.symm_hom] at h₄
  exact h₄

end TwoDualizableData

end Cattrace
