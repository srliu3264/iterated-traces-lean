import Cattrace.Paper.ThreeFoldTwistingMap
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.NecklaceSinkMoves
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.DualTriangleCompare
import Cattrace.Bicategory.Monoidal.DualTriangleCompareMirror

/-!
# `def_dual_triangle_events_cells`: the four dual-triangle events and their cells

The four canonical events of the stacking `S₀ = A ⊗ (A* ⊗ (A ⊗ A*))` on which both composites' bridges act — the left's segment
`E*_8, C*_7, C_1, E_x` at the head of `C2` after `C_c` (`lem_left_composite_dual_triangle_bridge`) and the right's tail `E*_y, C*_2, C_5, E_6`
of `twistWord3a` (`lem_right_composite_dual_triangle_bridge`) are the same four 1-cells (`dtbE8`, `dtbC7`, `dtbC1`, `dtbEx`) — with the
openings of the triangles into them (`dtbUT : U ≅ E*_8 ⊙ C*_7`, `dtbLT : U ≅ C_1 ⊙ E_x`), the unit of `E ⊣ E*` in events
(`dtbCE : U ⟶ E_x ⊙ E*_8`), the regrouping `dtbRg : S₀ ⟶ (A ⊗ (A* ⊗ A)) ⊗ A*` with its inverse `dtbRg'` and `dtbRgCancel`, the comparison
isos `rdtCmpC2`, `rdtCmpC5`, `rdtCmpE6`, `rdtCmpEy` (the squares' 1-cells `splitPStar, splitP, splitQ, splitQStar` of `DualTriangleCompare`,
rest `A`, tensored with `U_{A*}` and regrouped are the four events; built from `sinkRegroup`, `srcRegroup`, the tensorators and Stay's `μ`),
the transported cells `dtbPairCancelOfAdj`, `dtbCEOfAdj`, `dtbUTOfSplit`, `dtbLTOfSplit` (`adjP.counit ⊗ U`, `adjQ.unit ⊗ U`,
`(△* ≫ splitRightIso⁻¹) ⊗ U`, `(△ ≫ splitLeftIso⁻¹) ⊗ U` read on the events through the comparisons), and the two sides `rdtLHS`, `rdtRHS` of the
right square. Everything here is built, without `sorry`.

The theorems about these cells are the parts of this module, one node and one theorem each:

* `DualTriangleEvents.Counit` (`lem_dual_triangle_events_counit`): `dtb_pairCancel_eq`, `pairCancel` on `C*_7 ⊙ C_1` is `adjP.counit ⊗ U_{A*}`;
* `DualTriangleEvents.Unit` (`lem_dual_triangle_events_unit`): `dtb_CE_eq`, `dtbCE` is `adjQ.unit ⊗ U_{A*}`;
* `DualTriangleEvents.Upper` (`lem_dual_triangle_events_upper`): `dtb_UT_eq`, the opened `T*_A ⊗ U` is `(△* ≫ splitRightIso⁻¹) ⊗ U`;
* `DualTriangleEvents.Lower` (`lem_dual_triangle_events_lower`): `dtb_LT_eq`, the opened `T_A ⊗ U` is `(△ ≫ splitLeftIso⁻¹) ⊗ U`;
* `DualTriangleEvents.Left` (`lem_dual_triangle_events`): `leftDualTriangle_events` (the designer's `dtbSquare`), the dual-triangle square of
  `lem_dual_triangle_compare` read on the events — the brick (B0) of the left bridge: `P_C` on `C*_7 ⊙ C_1` under `E*_8` equals `E*_8 ⊙ C*_7`
  collapsed before `C_1` (`dtbUT⁻¹`), `C_E` inserted after `C_1`, `C_1 ⊙ E_x` collapsed (`dtbLT⁻¹`);
* `DualTriangleEvents.Right` (`lem_dual_triangle_events_mirror`): `rightDualTriangle_events`, the mirror square of
  `lem_dual_triangle_compare_mirror` read on the events — the brick (B0) of the right bridge: on `C*_2 ⟶ E_6`, "`C_E` then `(△*)⁻¹`" equals
  "`△` then `P_C`".

Names: `dtb*` are the designer's (its hand module drops its copies and imports this one), `rdt*` the right bridge's.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B} (d : TwoDualizableData A)

/-! ### The four events on `S₀ = A ⊗ (A* ⊗ (A ⊗ A*))` -/

/-- `E*_8` (the right's `E*_y`): the source `d.evDual` into `(A*, A)` under the top strand `A`, rest `A*`. -/
abbrev dtbE8 : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)

/-- `C*_7` (the right's `C*_2`): the sink `d.coevDual` on the top pair above the rest `A ⊗ A*`. -/
abbrev dtbC7 : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)

/-- `C_1` (the right's `C_5`): the source `d.coev` into the top pair above the rest `A ⊗ A*`. -/
abbrev dtbC1 : A ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)

/-- `E_x` (the right's `E_6`): the sink `d.ev` on `(A*, A)` under the top strand `A`, rest `A*`. -/
abbrev dtbEx : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)

/-- `△_A ⊗ U_{A*} : U ≅ T_A ⊗ U` (the left's `triangleTensor`, the right's `pentRTriangleTensor`, same text). -/
def dtbTriangleTensor : 𝟙 (A ⊗ d.dual) ≅ d.T ⊗ₘ 𝟙 d.dual :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangle (Iso.refl (𝟙 d.dual)))

/-- `△*_A ⊗ U_{A*} : U ≅ T*_A ⊗ U` (the left's `triangleStarTensor`, the right's `pentRTStarTensor`, same text). -/
def dtbTStarTensor : 𝟙 (A ⊗ d.dual) ≅ d.TStar ⊗ₘ 𝟙 d.dual :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫ (tensorFun B).map₂Iso (Iso.prod d.triangleStarIso (Iso.refl (𝟙 d.dual)))

/-- `T*_A ⊗ U` opened into `E*_8 ⊙ C*_7`, from the unit: `△* ⊗ U` then `upperTriangleOpen`. -/
def dtbUT : 𝟙 (A ⊗ d.dual) ≅ dtbE8 d ≫ dtbC7 d := dtbTStarTensor d ≪≫ upperTriangleOpen d d.dual

/-- `T_A ⊗ U` opened into `C_1 ⊙ E_x`, from the unit: `△ ⊗ U` then `lowerTriangleOpen`. -/
def dtbLT : 𝟙 (A ⊗ d.dual) ≅ dtbC1 d ≫ dtbEx d := dtbTriangleTensor d ≪≫ lowerTriangleOpen d d.dual

/-- The unit of `E ⊣ E*` on the pair `(A*, A)` under the top strand, as a 2-cell into the slot `a• ⊙ ((E ⊙ E*) ⊗ U) ⊙ a`: the unit slot
(`assocCounit⁻¹`, `tensorIdIso⁻¹`), then `d.evUnit`. -/
def dtbEvUnitSlot :
    𝟙 (d.dual ⊗ (A ⊗ d.dual)) ⟶
      assocInv d.dual A d.dual ≫ ((d.ev ≫ d.evDual) ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual :=
  (assocCounit d.dual A d.dual).inv ≫
    assocInv d.dual A d.dual ◁ ((λ_ (assoc d.dual A d.dual)).inv ≫ (tensorIdIso (d.dual ⊗ A) d.dual).inv ▷ assoc d.dual A d.dual) ≫
    assocInv d.dual A d.dual ◁
      ((tensorFun B).map₂ (a := (d.dual ⊗ A, d.dual)) (b := (d.dual ⊗ A, d.dual)) (d.evUnit ×ₘ 𝟙 (𝟙 d.dual)) ▷
        assoc d.dual A d.dual)

/-- `C_E` in events: `U_{S₀} ⟶ E_x ⊙ E*_8` — the unit box split off (`tensorIdIso⁻¹`), the unit slot and `d.evUnit` under `U_A ⊗ −`, the
slot split into the sink and the source (`slotSinkSrc` under `tlComp₁₂ A`). -/
def dtbCE : 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ dtbEx d ≫ dtbE8 d :=
  (tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))).inv ≫
    (tensorFun B).map₂ (a := (A, d.dual ⊗ (A ⊗ d.dual))) (b := (A, d.dual ⊗ (A ⊗ d.dual))) (𝟙 (𝟙 A) ×ₘ dtbEvUnitSlot d) ≫
    (tlComp₁₂ A (slotSinkSrc d.ev d.evDual d.dual)).hom

/-! ### The regrouping and the comparison with the squares' split 1-cells -/

/-- The regrouping `S₀ ⟶ (A ⊗ (A* ⊗ A)) ⊗ A*`: the top `A` and the pair `(A*, A)` read as the squares' `A ⊗ (A* ⊗ A)`, the rest `A*`
outside. -/
abbrev dtbRg : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ (A ⊗ (d.dual ⊗ A)) ⊗ d.dual :=
  (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual

/-- The regrouping read back. -/
abbrev dtbRg' : (A ⊗ (d.dual ⊗ A)) ⊗ d.dual ⟶ A ⊗ (d.dual ⊗ (A ⊗ d.dual)) :=
  assoc A (d.dual ⊗ A) d.dual ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)

/-- `rg ⊙ rg' ≅ U_{S₀}`: the counit of `a` twice, the tensorator and the unit constraint (`dtbRgCancel'` is the other order). -/
def dtbRgCancel : dtbRg d ≫ dtbRg' d ≅ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (assocCounit A (d.dual ⊗ A) d.dual) _ ≪≫ λ_ _) ≪≫
    tensorLeftComp A _ _ ≪≫ tlWhisk A (assocCounit d.dual A d.dual) ≪≫ tensorIdIso A (d.dual ⊗ (A ⊗ d.dual))

/-- `rg' ⊙ rg ≅ U_{(A ⊗ (A* ⊗ A)) ⊗ A*}`: the unit of `a` twice (`assocUnit`, under `U_A ⊗ −` through `whiskerLeftEquivUnit`), read backwards — the
other order of `dtbRgCancel`, written with the same explicit cells (no `rebr`). -/
def dtbRgCancel' : dtbRg' d ≫ dtbRg d ≅ 𝟙 ((A ⊗ (d.dual ⊗ A)) ⊗ d.dual) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftEquivUnit A (assocUnit d.dual A d.dual)).symm _ ≪≫ λ_ _) ≪≫
    (assocUnit A (d.dual ⊗ A) d.dual).symm

/-- `C*_7 = rg ⊙ (P* ⊗ U_{A*})` (`sinkRegroup`). -/
def rdtCmpC2 : dtbC7 d ≅ dtbRg d ≫ (d.splitPStar ⊗ₘ 𝟙 d.dual) := sinkRegroup d.coevDual A d.dual

/-- `C_1 = (P ⊗ U_{A*}) ⊙ rg'` (`srcRegroup`, then the bracketing of `splitP`). -/
def rdtCmpC5 : dtbC1 d ≅ (d.splitP ⊗ₘ 𝟙 d.dual) ≫ dtbRg' d :=
  srcRegroup d.coev A d.dual ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso
      (Iso.prod (α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).symm (Iso.refl (𝟙 d.dual)))) (dtbRg' d)

/-- `E_x = rg ⊙ (Q ⊗ U_{A*})`: the sink `E` under the top strand with its rest `A*` is `(U_A ⊗ E) ⊙ R_A` tensored with `U_{A*}`, after the
regrouping — `tensorLeftComp` twice, the naturality of `a` at `(U_A, E, U_{A*})` (through the counit of `a`), Stay's `μ_{A,A*}`
(`middleTwoUnitor`), `tensorRightComp`. -/
def rdtCmpE6 : dtbEx d ≅ dtbRg d ≫ (d.splitQ ⊗ₘ 𝟙 d.dual) :=
  (tensorLeftComp A (assocInv d.dual A d.dual) ((d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)).symm ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A d.dual) (tensorLeftComp A (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)).symm ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A d.dual)
      (whiskerRightIso (varTgtFirst (assocCounit A (d.dual ⊗ A) d.dual) (assocNat (𝟙 A) d.ev (𝟙 d.dual))).symm
        (𝟙 A ⊗ₘ lunit d.dual)) ≪⊗≫
    whiskerLeftIso (dtbRg d) (whiskerLeftIso ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) (middleTwoUnitor A d.dual).symm) ≪⊗≫
    whiskerLeftIso (dtbRg d) (tensorRightComp (𝟙 A ⊗ₘ d.ev) (runit A) d.dual) ≪⊗≫ Iso.refl _

/-- `E*_8 = (Q* ⊗ U_{A*}) ⊙ rg'`: the twin for the source under the top strand (`middleTwoUnitorRev'`, the naturality of `a` at
`(U_A, E*, U_{A*})`, `tensorRightComp`). -/
def rdtCmpEy : dtbE8 d ≅ (d.splitQStar ⊗ₘ 𝟙 d.dual) ≫ dtbRg' d :=
  (tensorLeftComp A (lunitInv d.dual) ((d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)).symm ≪⊗≫
    whiskerLeftIso (𝟙 A ⊗ₘ lunitInv d.dual) (tensorLeftComp A (d.evDual ⊗ₘ 𝟙 d.dual) (assoc d.dual A d.dual)).symm ≪⊗≫
    whiskerRightIso (middleTwoUnitorRev' A d.dual) ((𝟙 A ⊗ₘ (d.evDual ⊗ₘ 𝟙 d.dual)) ≫ (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≪⊗≫
    whiskerLeftIso (runitInv A ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso (assocNat (𝟙 A) d.evDual (𝟙 d.dual)).symm (𝟙 A ⊗ₘ assoc d.dual A d.dual)) ≪⊗≫
    whiskerRightIso (tensorRightComp (runitInv A) (𝟙 A ⊗ₘ d.evDual) d.dual) (dtbRg' d) ≪⊗≫ Iso.refl _

/-! ### The four bridging lemmas: the events' cells are the squares' cells tensored with `U_{A*}`

Each is stated as "the events' cell equals the conjugate, by the comparisons above, of `(tensorFun B).map₂ (cell ×ₘ 𝟙 (𝟙 A*))`"; the
lemmas themselves are the parts `Counit`, `Unit`, `Upper`, `Lower` (this module builds their right sides); their proofs are coherence computations for the constraint cells of `⊗` (the tensorators `tensorRightComp`,
`tensorLeftComp`, the unit constraints `tensorIdIso`, Stay's `λ`, `μ` and the pseudonaturality cells of `a`, `L`, `R`) around the one
non-invertible cell (`d.coevCounit`, `d.evUnit`) or the one triangle cell (`d.triangle`, `d.triangleStarIso`): unfold `pairCancel`
(`lunitUnitIso`, `tensorRightComp`, `⊗(coevCounit × 1)`, `assocCounit`), `Adjunction.comp_counit` of `adjP = (lunitInvAdj ∘ adjCoevRight) ∘
assocAdj` and `Pseudofunctor.mapAdjunction`'s counit, resp. `dtbCE` and `adjQ = adjEvLeft ∘ runitAdj`'s unit; move the non-invertible cell to
the same place by the naturality of the constraint cells (`tensorRightComp_natural_*`, `assocInvNat_natural_*`, `lunitNat_natural`,
`StrongTrans.naturality_naturality`); the remaining identity between two composites of constraint cells is the coherence of the monoidal
bicategory (Stay's axioms for `a`, `λ`, `μ`, `ρ` and the pseudofunctor axioms of `⊗`), finite for the given words. -/

/-- The `C*_7 ⊙ C_1 ⟶ U_{S₀}` of the squares' `ε_P` tensored with `U_{A*}`, read on the events: through `rdtCmpC2`, `rdtCmpC5`, the
tensorator, `(tensorFun B).map₂ (adjP.counit ×ₘ 𝟙)`, the unit constraint and `dtbRgCancel`. -/
noncomputable def dtbPairCancelOfAdj : dtbC7 d ≫ dtbC1 d ⟶ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) :=
  (rdtCmpC2 d).hom ▷ dtbC1 d ≫ (α_ _ _ _).hom ≫ dtbRg d ◁ ((d.splitPStar ⊗ₘ 𝟙 d.dual) ◁ (rdtCmpC5 d).hom) ≫
    dtbRg d ◁ (α_ _ _ _).inv ≫ dtbRg d ◁ ((tensorRightComp d.splitPStar d.splitP d.dual).hom ▷ dtbRg' d) ≫
    dtbRg d ◁ ((tensorFun B).map₂ (a := (A ⊗ (d.dual ⊗ A), d.dual)) (b := (A ⊗ (d.dual ⊗ A), d.dual))
      (d.adjP.counit ×ₘ 𝟙 (𝟙 d.dual)) ▷ dtbRg' d) ≫
    dtbRg d ◁ ((tensorIdIso (A ⊗ (d.dual ⊗ A)) d.dual).hom ▷ dtbRg' d) ≫ dtbRg d ◁ (λ_ (dtbRg' d)).hom ≫ (dtbRgCancel d).hom

/-- The `U_{S₀} ⟶ E_x ⊙ E*_8` of the squares' `η_Q` tensored with `U_{A*}`, read on the events. -/
noncomputable def dtbCEOfAdj : 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⟶ dtbEx d ≫ dtbE8 d :=
  (dtbRgCancel d).inv ≫ dtbRg d ◁ (λ_ (dtbRg' d)).inv ≫ dtbRg d ◁ ((tensorIdIso (A ⊗ (d.dual ⊗ A)) d.dual).inv ▷ dtbRg' d) ≫
    dtbRg d ◁ ((tensorFun B).map₂ (a := (A ⊗ (d.dual ⊗ A), d.dual)) (b := (A ⊗ (d.dual ⊗ A), d.dual))
      (d.adjQ.unit ×ₘ 𝟙 (𝟙 d.dual)) ▷ dtbRg' d) ≫
    dtbRg d ◁ ((tensorRightComp d.splitQ d.splitQStar d.dual).inv ▷ dtbRg' d) ≫ dtbRg d ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫
    (rdtCmpE6 d).inv ▷ _ ≫ dtbEx d ◁ (rdtCmpEy d).inv

/-- The opened `T*_A ⊗ U` of the squares' `△* ≫ splitRightIso⁻¹ : U ≅ Q* ⊙ P*` tensored with `U_{A*}`, read on the events. -/
noncomputable def dtbUTOfSplit : 𝟙 (A ⊗ d.dual) ≅ dtbE8 d ≫ dtbC7 d :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (d.triangleStarIso ≪≫ d.splitRightIso.symm) (Iso.refl (𝟙 d.dual))) ≪≫
    (tensorRightComp d.splitQStar d.splitPStar d.dual).symm ≪≫
    whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (dtbRgCancel' d).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (rdtCmpEy d).symm _ ≪≫ whiskerLeftIso _ (rdtCmpC2 d).symm

/-- The opened `T_A ⊗ U` of the squares' `△ ≫ splitLeftIso⁻¹ : U ≅ P ⊙ Q` tensored with `U_{A*}`, read on the events. -/
noncomputable def dtbLTOfSplit : 𝟙 (A ⊗ d.dual) ≅ dtbC1 d ≫ dtbEx d :=
  ((tensorFun B).mapId (A, d.dual)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (d.triangle ≪≫ d.splitLeftIso.symm) (Iso.refl (𝟙 d.dual))) ≪≫
    (tensorRightComp d.splitP d.splitQ d.dual).symm ≪≫
    whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (dtbRgCancel' d).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (rdtCmpC5 d).symm _ ≪≫ whiskerLeftIso _ (rdtCmpE6 d).symm

/-! ### The two sides of the right square (the squares themselves are the parts `Left`, `Right`) -/

/-- The right brick's left side, "`C_E` then `(△*)⁻¹`", as a 2-cell `C*_2 ⟶ E_6`. -/
abbrev rdtLHS : dtbC7 d ⟶ dtbEx d :=
  (λ_ (dtbC7 d)).inv ≫ dtbCE d ▷ dtbC7 d ≫ (α_ (dtbEx d) (dtbE8 d) (dtbC7 d)).hom ≫
    dtbEx d ◁ (dtbUT d).inv ≫ (ρ_ (dtbEx d)).hom

/-- The right brick's right side, "`△` then `P_C`" (the last three cells are `twistStage3b`'s on the tail). -/
abbrev rdtRHS : dtbC7 d ⟶ dtbEx d :=
  (ρ_ (dtbC7 d)).inv ≫ dtbC7 d ◁ (dtbLT d).hom ≫ (α_ (dtbC7 d) (dtbC1 d) (dtbEx d)).inv ≫
    pairCancel d.coevDual d.coev d.coevCounit ▷ dtbEx d ≫ (λ_ (dtbEx d)).hom

/-- The right side of the right square is `twistStage3b`'s cell on the tail (`(α_).inv ≫ pairCancel ▷ _ ≫ (λ_).hom`) after `△` opened. -/
example : (α_ (dtbC7 d) (dtbC1 d) (dtbEx d)).inv ≫ pairCancel d.coevDual d.coev d.coevCounit ▷ dtbEx d ≫
    (λ_ (dtbEx d)).hom = (α_ _ _ _).inv ≫ (pairCancel d.coevDual d.coev d.coevCounit ▷ _) ≫ (λ_ _).hom := rfl

end TwoDualizableData

end Cattrace
