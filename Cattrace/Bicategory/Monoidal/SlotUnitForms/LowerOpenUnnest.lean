import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlotBoxLowerNest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcBlockLaw
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkRegroupTensor

/-! # The two openings of the nested closed slot agree, lower triangle: the block laws (`LowerOpenUnnest`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3, a1c63, 2026-10-26; v2). The two block laws of item 4'
(`lowerTriangleOpen_boxLower_unnest`, whose statement and assembly live in `LowerOpenUnnestAssembly`), on the generic layer
`SlotBoxLowerNest` (`slotBoxLower'`, `slotBoxLower'_comp`, `slotBoxLower'_natural`, `nestAssoc`, `nestAssocInv`, the nest glue
`lowerOpen_nestGlue`). Writing `P = L• ⊙ (C ⊗ U_A) ⊙ a`, `Q = (U_A ⊗ E) ⊙ R_A` (`T_A ≅ P ⊙ Q`), `Φ_X = srcNest A A* A X`:

* `srcRegroupSplit d X` (`rdtCmpC5` at a general rest: `C_1(X) ≅ (P ⊗ U_X) ⊙ Φ_X`);
* `lowerOpen_srcBlock` (SH: the source block `P` — `srcRegroup d.coev A` at the rests `A*`, `A* ⊗ R` against the source half
  `slotSrcEventUnnest`; the instance of G4's generic `sh_core` at `(A, A*, coev, A, A*, R)`);
* `lowerOpen_sinkBlock` (SinkH: the sink block `Q` — `sinkRegroupR d.ev A` at the two rests against the sink half
  `slotSinkEventUnnest`; the instance of G1's generic `sinkRegroupR_tensor` at `(A, A*, A, A*, R, ev)`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : TwoDualizableData A) (R : B)

/-- `rdtCmpC5` at a general rest: `C_1(X) ≅ (P ⊗ U_X) ⊙ Φ_X` (`srcRegroup`, then the bracketing of `P`). -/
def srcRegroupSplit (X : B) :
    lunitInv (A ⊗ X) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ X)) ≫ assoc A d.dual (A ⊗ X) ≅
      (((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A) ⊗ₘ 𝟙 X) ≫ srcNest A d.dual A X :=
  srcRegroup d.coev A X ≪≫
    whiskerRightIso ((tensorFun B).map₂Iso
      (Iso.prod (α_ (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A)).symm (Iso.refl (𝟙 X)))) (srcNest A d.dual A X)

set_option hygiene false in
local notation "P" => ((lunitInv A ≫ (d.coev ⊗ₘ 𝟙 A)) ≫ assoc A d.dual A)
set_option hygiene false in
local notation "Q" => ((𝟙 A ⊗ₘ d.ev) ≫ runit A)
set_option hygiene false in
local notation "M" => (A ⊗ (d.dual ⊗ A))
set_option hygiene false in
local notation "N₀" => srcNest A d.dual A d.dual
set_option hygiene false in
local notation "N₀i" => srcNestInv A d.dual A d.dual
set_option hygiene false in
local notation "N" => srcNest A d.dual A (d.dual ⊗ R)
set_option hygiene false in
local notation "Ni" => srcNestInv A d.dual A (d.dual ⊗ R)
set_option hygiene false in
local notation "Φ" => (assoc A (d.dual ⊗ (A ⊗ d.dual)) R ≫ (𝟙 A ⊗ₘ assoc d.dual (A ⊗ d.dual) R) ≫
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ assoc A d.dual R)))

/-- **(SH) The source block law.** The source block `P ⊗ U_{A*}` with `Φ_{A*}`, tensored with `U_R` and followed by the three
associators of the deeper rest, regrouped at the pair rest (`srcRegroupSplit d A*`) and unnested (`slotSrcEventUnnest`),
equals: the nest coherence `ν`, the lowering of the box `P` (`slotBoxLower'`), the regroup at the full rest
(`srcRegroupSplit d (A* ⊗ R)`). Content: the associahedron on `(A, A*, A, A*, R)`, the pentagonator's modification axiom at
`coev`, Stay's `unit_IYZW` (`lunitInvTensor A (A* ⊗ R)` against `lunitInvTensor A A*`, `lunitInvTensor (A ⊗ A*) R`). -/
theorem lowerOpen_srcBlock :
    whiskerLeftIso (assocInv A d.dual R)
        (whiskerRightIso (tensorRightComp (P ⊗ₘ 𝟙 d.dual) N₀ R ≪≫ trWhisk (d.srcRegroupSplit d.dual).symm R) Φ) ≪≫
      d.slotSrcEventUnnest R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (assocInv A d.dual R ≫ ((P ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 R)) (nestAssoc A d.dual A d.dual R) ≪⊗≫
      whiskerRightIso (slotBoxLower' (y₂ := d.dual) P R) N ≪⊗≫
      (d.srcRegroupSplit (d.dual ⊗ R)).symm ≪⊗≫ Iso.refl _ := by
  unfold srcRegroupSplit slotSrcEventUnnest
  exact sh_core A d.dual d.coev A d.dual R

/-- **(SinkH) The sink block law.** `Φ_{A*}• ⊗ U_R` followed by the sink block `Q ⊗ U_{A*}` tensored with `U_R` and `a`, regrouped at
the pair rest (`sinkRegroupR d.ev A A*`) and unnested (`slotSinkEventUnnest`), equals: the unit of `a` at `(M, A*, R)`, the
lowering of the box `Q` (`slotBoxLower'`), the mate nest coherence `ν•`, the regroup at the full rest (`sinkRegroupR d.ev A (A* ⊗ R)`).
Content: the pentagonator's modification axiom at `ev`, Stay's `unit_XIZW` (`middleTwoUnitor A (A* ⊗ R)` against
`middleTwoUnitor A A*`). Proved by `exact sinkRegroupR_tensor A d.dual A d.dual R d.ev` (import `SlotUnitForms.SinkRegroupTensor`)
once G1's `SinkRegroupTensor`, node `lem_sink_regroup_tensor`, lands; until then node `lem_lower_open_sink_block`. -/
theorem lowerOpen_sinkBlock :
    whiskerRightIso (tensorRightComp N₀i (Q ⊗ₘ 𝟙 d.dual) R ≪≫ trWhisk (sinkRegroupR d.ev A d.dual).symm R)
        (assoc A d.dual R) ≪≫
      d.slotSinkEventUnnest R =
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (N₀i ⊗ₘ 𝟙 R)
        (whiskerRightIso (assocUnit M d.dual R) (((Q ⊗ₘ 𝟙 d.dual) ⊗ₘ 𝟙 R) ≫ assoc A d.dual R)) ≪⊗≫
      whiskerLeftIso ((N₀i ⊗ₘ 𝟙 R) ≫ assoc M d.dual R) (slotBoxLower' (y₂ := d.dual) Q R) ≪⊗≫
      whiskerRightIso (nestAssocInv A d.dual A d.dual R) (Q ⊗ₘ 𝟙 (d.dual ⊗ R)) ≪⊗≫
      whiskerLeftIso Φ (sinkRegroupR d.ev A (d.dual ⊗ R)).symm ≪⊗≫ Iso.refl _ := by
  exact sinkRegroupR_tensor A d.dual A d.dual R d.ev

end TwoDualizableData

end Cattrace
