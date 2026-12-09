import Cattrace.Paper.DualTriangleEvents
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# `def_dual_triangle_events_cells`, part `Adjunctions`: the events dual pairs

The four events `C_1, C*_7, E_x, E*_8` of `Cattrace.Paper.DualTriangleEvents` carry two dual pairs, and `pairCancel`, `dtbCE` are their
counit and unit: `dtbAdjC' : C_1 ⊣ C*_7` is the composite dual pair `L• ⊣ L`, `C ⊣ C*` carried by `− ⊗ (A ⊗ A*)`, `a ⊣ a•` (`adj_P` of
`DualTriangleCompare` at the rest `A ⊗ A*` instead of `A`: `dtbAdjC0`, with `d.adjP = dtbAdjC0 d A` by `rfl`), its left adjoint re-bracketed,
and `(dtbAdjC' d).counit = pairCancel …` (**(A)**, `pairCancel_eq_counit`); `dtbAdjE' : E_x ⊣ E*_8` is the composite dual pair `a• ⊣ a`,
`E ⊣ E*` carried by `− ⊗ A*`, `L ⊣ L•` (`dtbAdjE0` at the rest `A*`), carried by `A ⊗ −` (`dtbAdjE`), its right adjoint re-bracketed, and
`(dtbAdjE' d).unit = dtbCE d` (**(B)**, `dtbCE_eq_unit`). Their composite `dtbAdjT : C_1 ⊙ E_x ⊣ E*_8 ⊙ C*_7` is the triangle adjunction in
events. The two dual-triangle squares in events are then instances of the landed transpose lemmas `conjugateEquiv_id_comp_transpose` and
`conjugateEquiv_comp_id_transpose` (`DualTriangleCompare`, `DualTriangleCompareMirror`), given the one identity

  (C) `conjugateEquiv (Adjunction.id _) (dtbAdjT d) (dtbLT d).inv = (dtbUT d).hom`

(`lem_dual_triangle_events_conjugate`, module `Cattrace.Paper.DualTriangleEvents.Conjugate`): `left_of_C`, `right_of_C`. Also here, generic:
the transports `adjOfIsoLeft`, `adjOfIsoRight` of an adjunction along an isomorphism of one adjoint, and `compCounit_three`, `compUnit_three`.
No `sorry`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

omit [SymmetricMonoidalBicategoryWeak B] in
/-- Generic (for a later generic module): the counit of a left-nested three-fold composite of adjunctions, written out. -/
theorem compCounit_three {a b c e : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} {f₃ : c ⟶ e} {g₃ : e ⟶ c}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (adj₃ : f₃ ⊣ g₃) :
    ((adj₁.comp adj₂).comp adj₃).counit =
      𝟙 _ ⊗≫ g₃ ◁ ((𝟙 ((g₂ ≫ g₁) ≫ (f₁ ≫ f₂)) ⊗≫ g₂ ◁ adj₁.counit ▷ f₂ ⊗≫ adj₂.counit) ▷ f₃) ⊗≫ adj₃.counit := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit]
  bicategory

/-- `adj^R_C = F_R(adj_C) : (C ⊗ U_R) ⊣ (C* ⊗ U_R)`: `adjCoevRight` at an arbitrary rest `R`. -/
noncomputable abbrev dtbAdjCoevRight (R : B) : (d.coev ⊗ₘ 𝟙 R) ⊣ (d.coevDual ⊗ₘ 𝟙 R) :=
  (tensorRight R).mapAdjunction d.adjCoev

/-- The dual pair `C ⊣ C*` carried by `− ⊗ R`, between `L• ⊣ L` and `a ⊣ a•`: `adjP` at an arbitrary rest `R`. -/
noncomputable def dtbAdjC0 (R : B) :
    ((lunitInv R ≫ (d.coev ⊗ₘ 𝟙 R)) ≫ assoc A d.dual R) ⊣ (assocInv A d.dual R ≫ ((d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R)) :=
  ((lunitInvAdj R).comp (dtbAdjCoevRight d R)).comp (assocAdj A d.dual R)

/-- `adjP` is `dtbAdjC0` at the rest `A`. -/
theorem adjP_eq_dtbAdjC0 : d.adjP = dtbAdjC0 d A := rfl

/-- The counit of `L• ⊣ L` is the inverse of the unit `u_L` (`lunitUnitIso`). -/
theorem dtbAdjC0_counit_lunit (R : B) : (lunitInvAdj R).counit = (lunitUnitIso R).inv := rfl

/-- The counit of `a ⊣ a•` is `c_a` (`assocCounit`). -/
theorem dtbAdjC0_counit_assoc (R : B) : (assocAdj A d.dual R).counit = (assocCounit A d.dual R).hom := rfl

/-- The counit of `C ⊣ C*` carried by `− ⊗ R`: the tensorator, `P_C ⊗ U_R`, the unit constraint. -/
theorem dtbAdjCoevRight_counit (R : B) : (dtbAdjCoevRight d R).counit =
    (tensorRightComp d.coevDual d.coev R).hom ≫ (tensorFun B).map₂ (d.coevCounit ×ₘ 𝟙 (𝟙 R)) ≫
      ((tensorFun B).mapId (A ⊗ d.dual, R)).hom := by
  rw [dtbAdjCoevRight, Pseudofunctor.mapAdjunction_counit, tensorRight_mapComp_inv_eq, tensorRight_mapId]
  rfl

/-- **(A)**: `pairCancel` is the counit of the composite dual pair `dtbAdjC0 R`, up to the bracketing of its left adjoint. -/
theorem pairCancel_eq_counit (R : B) :
    pairCancel d.coevDual d.coev d.coevCounit =
      (assocInv A d.dual R ≫ (d.coevDual ⊗ₘ 𝟙 R) ≫ lunit R) ◁ (α_ _ _ _).inv ≫ (dtbAdjC0 d R).counit := by
  rw [dtbAdjC0, compCounit_three, dtbAdjC0_counit_lunit, dtbAdjC0_counit_assoc, dtbAdjCoevRight_counit]
  unfold pairCancel
  bicategory

omit [SymmetricMonoidalBicategoryWeak B] in
/-- Generic (for a later generic module): the unit of a right-nested three-fold composite of adjunctions, written out. -/
theorem compUnit_three {a b c e : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b} {f₃ : c ⟶ e} {g₃ : e ⟶ c}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (adj₃ : f₃ ⊣ g₃) :
    (adj₁.comp (adj₂.comp adj₃)).unit =
      adj₁.unit ⊗≫ f₁ ◁ ((adj₂.unit ⊗≫ f₂ ◁ adj₃.unit ▷ g₂ ⊗≫ 𝟙 ((f₂ ≫ f₃) ≫ (g₃ ≫ g₂))) ▷ g₁) ⊗≫ 𝟙 _ := by
  simp only [Bicategory.Adjunction.comp_unit, Bicategory.Adjunction.compUnit]
  bicategory

/-- `adj^R_E = F_R(adj_E) : (E ⊗ U_R) ⊣ (E* ⊗ U_R)`: `adjEvRight` at an arbitrary rest `R`. -/
noncomputable abbrev dtbAdjEvRight (R : B) : (d.ev ⊗ₘ 𝟙 R) ⊣ (d.evDual ⊗ₘ 𝟙 R) :=
  (tensorRight R).mapAdjunction d.adjEv

/-- The dual pair `E ⊣ E*` carried by `− ⊗ R`, between `a• ⊣ a` and `L ⊣ L•`: the sink `E` on `(A*, A)` with rest `R` and the
source `E*` into `(A*, A)` with rest `R`. -/
noncomputable def dtbAdjE0 (R : B) :
    (assocInv d.dual A R ≫ ((d.ev ⊗ₘ 𝟙 R) ≫ lunit R)) ⊣ ((lunitInv R ≫ (d.evDual ⊗ₘ 𝟙 R)) ≫ assoc d.dual A R) :=
  (assocInvAdj d.dual A R).comp ((dtbAdjEvRight d R).comp (lunitAdj R))

/-- The unit of `a• ⊣ a` is the inverse of `c_a`. -/
theorem dtbAdjE0_unit_assoc (R : B) : (assocInvAdj d.dual A R).unit = (assocCounit d.dual A R).inv := rfl

/-- The unit of `L ⊣ L•` is `u_L` (`lunitUnitIso'`). -/
theorem dtbAdjE0_unit_lunit (R : B) : (lunitAdj R).unit = (lunitUnitIso' R).hom := rfl

/-- The unit of `E ⊣ E*` carried by `− ⊗ R`: the unit constraint, `C_E ⊗ U_R`, the inverse tensorator. -/
theorem dtbAdjEvRight_unit (R : B) : (dtbAdjEvRight d R).unit =
    ((tensorFun B).mapId (d.dual ⊗ A, R)).inv ≫ (tensorFun B).map₂ (d.evUnit ×ₘ 𝟙 (𝟙 R)) ≫
      (tensorRightComp d.ev d.evDual R).inv := by
  rw [dtbAdjEvRight, Pseudofunctor.mapAdjunction_unit, tensorRight_mapId]
  rfl

/-- **(B1)**: the unit slot and `slotSinkSrc` are the unit of the composite dual pair `dtbAdjE0 A*`, up to the bracketing of its right adjoint. -/
theorem evUnitSlot_slotSinkSrc_eq_unit :
    dtbEvUnitSlot d ≫ (slotSinkSrc d.ev d.evDual d.dual).hom =
      (dtbAdjE0 d d.dual).unit ≫ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual) ◁ (α_ _ _ _).hom := by
  rw [dtbAdjE0, compUnit_three, dtbAdjE0_unit_assoc, dtbAdjE0_unit_lunit, dtbAdjEvRight_unit]
  unfold dtbEvUnitSlot slotSinkSrc
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    bicategoricalIsoComp]
  bicategory


/-- Generic: the unit of an adjunction carried by `A ⊗ −` (`Pseudofunctor.mapAdjunction` for `tensorLeft A`), typed on the tensor 1-cells. -/
theorem tensorLeft_mapAdjunction_unit {X Y : B} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    ((tensorLeft A).mapAdjunction adj).unit =
      (tensorIdIso A X).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ adj.unit) ≫ (tensorLeftComp A f g).inv := by
  rw [Pseudofunctor.mapAdjunction_unit, tensorLeft_mapId, tensorLeft_mapComp_eq]
  rfl

/-- The dual pair `E_x ⊣ E*_8`: `dtbAdjE0` at the rest `A*` carried by `A ⊗ −`. -/
noncomputable def dtbAdjE :
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ⊣
      (𝟙 A ⊗ₘ ((lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ assoc d.dual A d.dual)) :=
  (tensorLeft A).mapAdjunction (dtbAdjE0 d d.dual)

/-- `tensorLeftComp_natural_right` read backwards, for the inverse tensorator. -/
theorem tlc_inv_whisker (W : B) {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (η : y ⟶ y') :
    (tensorLeftComp W x y).inv ≫ (𝟙 W ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) =
      (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (x ◁ η)) ≫ (tensorLeftComp W x y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← DualPair.tensorLeftComp_natural_right, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **(B)**: `dtbCE` is the unit of `dtbAdjE`, up to the bracketing of `E*_8`. -/
theorem dtbCE_eq_unit :
    dtbCE d = (dtbAdjE d).unit ≫
      dtbEx d ◁ (tensorFun B).map₂ (𝟙 (𝟙 A) ×ₘ (α_ (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).hom) := by
  rw [dtbAdjE, tensorLeft_mapAdjunction_unit, Category.assoc, Category.assoc, tlc_inv_whisker,
    ← Category.assoc ((tensorFun B).map₂ _), map₂_id_mkHom_comp, ← evUnitSlot_slotSinkSrc_eq_unit]
  unfold dtbCE tlComp₁₂ tlWhisk
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [← Category.assoc ((tensorFun B).map₂ _), map₂_id_mkHom_comp]

section Transports

omit [SymmetricMonoidalBicategoryWeak B]

/-- Generic (for a later generic module): an adjunction carried along an isomorphism of its left adjoint. -/
def adjOfIsoLeft {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ e.hom ▷ g) (g ◁ e.inv ≫ adj.counit)
        = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (e.hom ▷ (g ≫ f') ≫ f' ◁ (g ◁ e.inv)) ⊗≫ f' ◁ adj.counit := by
          unfold leftZigzag; bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ e.inv) ⊗≫ (e.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 a ◁ e.inv ≫ adj.unit ▷ f) ⊗≫ (f ◁ adj.counit ≫ e.hom ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e.hom ⊗≫ 𝟙 _ := by
          unfold leftZigzag; bicategory
      _ = (λ_ f').hom ≫ (e.inv ≫ e.hom) ≫ (ρ_ f').inv := by
          rw [adj.left_triangle]; bicategory
      _ = _ := by rw [e.inv_hom_id, Category.id_comp]
  right_triangle := by
    calc rightZigzag (adj.unit ≫ e.hom ▷ g) (g ◁ e.inv ≫ adj.counit)
        = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ ((g ◁ e.hom) ▷ g ≫ (g ◁ e.inv) ▷ g) ⊗≫ adj.counit ▷ g := by
          unfold rightZigzag; bicategory
      _ = rightZigzag adj.unit adj.counit := by
          rw [← comp_whiskerRight, ← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id, id_whiskerRight]
          unfold rightZigzag; bicategory
      _ = _ := adj.right_triangle

/-- Generic (for a later generic module): an adjunction carried along an isomorphism of its right adjoint. -/
def adjOfIsoRight {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (adj : f ⊣ g) (e : g ≅ g') : f ⊣ g' where
  unit := adj.unit ≫ f ◁ e.hom
  counit := e.inv ▷ f ≫ adj.counit
  left_triangle := by
    calc leftZigzag (adj.unit ≫ f ◁ e.hom) (e.inv ▷ f ≫ adj.counit)
        = 𝟙 _ ⊗≫ adj.unit ▷ f ⊗≫ (f ◁ (e.hom ▷ f) ≫ f ◁ (e.inv ▷ f)) ⊗≫ f ◁ adj.counit := by
          unfold leftZigzag; bicategory
      _ = leftZigzag adj.unit adj.counit := by
          rw [← whiskerLeft_comp, ← comp_whiskerRight, e.hom_inv_id, id_whiskerRight, whiskerLeft_id]
          unfold leftZigzag; bicategory
      _ = _ := adj.left_triangle
  right_triangle := by
    calc rightZigzag (adj.unit ≫ f ◁ e.hom) (e.inv ▷ f ≫ adj.counit)
        = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫ (g' ◁ (f ◁ e.hom) ≫ e.inv ▷ (f ≫ g')) ⊗≫ adj.counit ▷ g' := by
          unfold rightZigzag; bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ e.inv ▷ (f ≫ g)) ⊗≫ ((g ≫ f) ◁ e.hom ≫ adj.counit ▷ g') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ▷ 𝟙 a ≫ g ◁ adj.unit) ⊗≫ (adj.counit ▷ g ≫ 𝟙 b ◁ e.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ e.hom ⊗≫ 𝟙 _ := by
          unfold rightZigzag; bicategory
      _ = (ρ_ g').hom ≫ (e.inv ≫ e.hom) ≫ (λ_ g').inv := by
          rw [adj.right_triangle]; bicategory
      _ = _ := by rw [e.inv_hom_id, Category.id_comp]

end Transports

/-- The dual pair `C_1 ⊣ C*_7` in events: `dtbAdjC0` at the rest `A ⊗ A*`, its left adjoint re-bracketed. -/
noncomputable def dtbAdjC' : dtbC1 d ⊣ dtbC7 d :=
  adjOfIsoLeft (dtbAdjC0 d (A ⊗ d.dual)) (α_ (lunitInv (A ⊗ d.dual)) (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) (assoc A d.dual (A ⊗ d.dual)))

/-- The counit of the events dual pair `C_1 ⊣ C*_7` is `pairCancel`. -/
theorem dtbAdjC'_counit : (dtbAdjC' d).counit = pairCancel d.coevDual d.coev d.coevCounit := by
  rw [pairCancel_eq_counit d (A ⊗ d.dual)]; rfl

/-- The dual pair `E_x ⊣ E*_8` in events: `dtbAdjE`, its right adjoint re-bracketed. -/
noncomputable def dtbAdjE' : dtbEx d ⊣ dtbE8 d :=
  adjOfIsoRight (dtbAdjE d) (tlWhisk A (α_ (lunitInv d.dual) (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)))

/-- The unit of the events dual pair `E_x ⊣ E*_8` is `dtbCE`. -/
theorem dtbAdjE'_unit : (dtbAdjE' d).unit = dtbCE d := by
  rw [dtbCE_eq_unit]; rfl

/-- The composite dual pair `C_1 ⊙ E_x ⊣ E*_8 ⊙ C*_7`: the triangle adjunction in events. -/
noncomputable def dtbAdjT : dtbC1 d ≫ dtbEx d ⊣ dtbE8 d ≫ dtbC7 d := (dtbAdjC' d).comp (dtbAdjE' d)

/-- The left dual-triangle square in events (`lem_dual_triangle_events`) from (C): `conjugateEquiv_id_comp_transpose` for the events dual pairs, the
invertible prefix moved. -/
theorem left_of_C (hC : conjugateEquiv (Adjunction.id _) (dtbAdjT d) (dtbLT d).inv = (dtbUT d).hom) :
    dtbE8 d ◁ pairCancel d.coevDual d.coev d.coevCounit ≫ (ρ_ (dtbE8 d)).hom =
      (α_ (dtbE8 d) (dtbC7 d) (dtbC1 d)).inv ≫ (dtbUT d).inv ▷ dtbC1 d ≫ (λ_ (dtbC1 d)).hom ≫
        (ρ_ (dtbC1 d)).inv ≫ dtbC1 d ◁ dtbCE d ≫ (α_ (dtbC1 d) (dtbEx d) (dtbE8 d)).inv ≫
        (dtbLT d).inv ▷ dtbE8 d ≫ (λ_ (dtbE8 d)).hom := by
  have h := conjugateEquiv_id_comp_transpose (dtbAdjC' d) (dtbAdjE' d) (dtbLT d).inv
  rw [dtbAdjC'_counit, dtbAdjE'_unit] at h
  rw [show (dtbAdjC' d).comp (dtbAdjE' d) = dtbAdjT d from rfl, hC] at h
  rw [← h]
  simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- The right dual-triangle square in events (`lem_dual_triangle_events_mirror`) from (C): `conjugateEquiv_comp_id_transpose` for the events dual
pairs, with `conjugateIsoEquiv` turning (C) into its mirror form. -/
theorem right_of_C (hC : conjugateEquiv (Adjunction.id _) (dtbAdjT d) (dtbLT d).inv = (dtbUT d).hom) :
    rdtLHS d = rdtRHS d := by
  have hI : conjugateIsoEquiv (Adjunction.id _) (dtbAdjT d) (dtbLT d).symm = dtbUT d := by
    ext; simpa using hC
  have hC' : conjugateEquiv (dtbAdjT d) (Adjunction.id _) (dtbLT d).hom = (dtbUT d).inv := by
    have := congrArg Iso.inv hI
    simpa using this
  have h := conjugateEquiv_comp_id_transpose (dtbAdjC' d) (dtbAdjE' d) (dtbLT d).hom
  rw [dtbAdjC'_counit, dtbAdjE'_unit] at h
  rw [show (dtbAdjC' d).comp (dtbAdjE' d) = dtbAdjT d from rfl, hC'] at h
  exact h


end TwoDualizableData

end Cattrace
