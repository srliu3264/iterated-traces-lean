import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.StraighteningCore.ClosedGallery.NaturalTail
import Cattrace.Paper.CompareThreeShadowsPentagonBraid

/-!
# The naturality-first reduction of `lem_left_composite_closed_core` (route (A)): the NAT lemmas and the Σ-residue

The closed core (CC) `leftComposite_closed_core` (`Closed.lean`) carries exactly four duality 2-cells, matched on the loop segments
`P → N` (`△*_A`) and `N → E_x` (`△_A`): on the hand side inside `pentLEshT` (`twistTStarRemove⁻¹`, `twistTRemove⁻¹`), on the generated side
inside `conn` (`triangleStarTensor`, `triangleTensor`, each followed by its opening cast). Every other cell of (CC) is a Σ-cell (an
interchanger of two events on disjoint strands) or a cast. This module moves the two insertions to the FRONT of both sides, where they
are one and the same iso `lcnFrameIns` and cancel, and states what remains: the pure-Σ residue `lcnResidueStatement` (R2), an instance of
the Σ-gallery coherence theorem `lem_necklace_sigma_coherence` through the shared core-instance encoding kit (G3), proved elsewhere.
Nodes: `lem_left_composite_closed_core` (steps N1b, N1a, N0, cancel_epi, R2), `lem_left_composite_hand_natural_box` (N1a),
`lem_left_composite_closed_core_residue` (R2). Reading and data: `lean/.sandbox/G1/cores_A/LC/{CUT.md, HAND_CELLS.md, DATA.md}`.
Nothing of route (B): no fold engine, no rows, no cast calculus — three naturality identities of landed cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

noncomputable section

/-- `N' = T*_A ⊙ N ⊙ T_A`: the box `N` with the two triangle 1-cells of (CC) fused around it (G2's R1 draft). -/
abbrev lcnBoxN : A ⟶ A := d.TStar ≫ N ≫ d.T

/-- `insN : N ⟶ N'`, the insertion of `△*_A` before and `△_A` after the box `N`:
`l°⁻¹ ; (△*_A ▷ N) ; r°⁻¹ ; ((T* ⊙ N) ◁ △_A) ; α`. An iso (`△`, `△*` are). -/
def lcnInsN : N ⟶ lcnBoxN d N :=
  (λ_ N).inv ≫ d.triangleStarIso.hom ▷ N ≫ (ρ_ (d.TStar ≫ N)).inv ≫ (d.TStar ≫ N) ◁ d.triangle.hom ≫
    (α_ d.TStar N d.T).hom

/-- A 2-cell `β : N ⟶ N'` of the box whiskered into the frame `𝔚⁰(1) = W₊ ⊙ R• ⊙ (1 ⊗ C_1) ⊙ W⁰` at the factor `(N ⊗ U_{A*})` of
`W⁰ = a• ⊙ ((1 ⊗ M) ⊗ 1) ⊙ (a ⊗ 1) ⊙ ((1 ⊗ E_6) ⊗ 1) ⊙ (R_A ⊗ 1) ⊙ (N ⊗ 1) ⊙ b ⊙ E_x` (the five letters before it are `prefix₅`). -/
def lcnFrameMap {N N' : A ⟶ A} (β : N ⟶ N') :
    openFrameG1 d M N P (𝟙 (A ⊗ d.dual)) ⟶ openFrameG1 d M N' P (𝟙 (A ⊗ d.dual)) :=
  pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁
    (assocInv (A ⊗ d.dual) A d.dual ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ◁ ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁
      (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ◁ ((runit A ⊗ₘ 𝟙 d.dual) ◁
        ((tensorFun B).map₂ (β ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)))))))))

/-- `frameIns : 𝔚⁰(1)[N] ⟶ 𝔚⁰(1)[N']`: the two triangle insertions of (CC) at the front of both sides (G2's R0 draft at the unit slot);
an iso, since `insN` is. -/
def lcnFrameIns : openFrameG1 d M N P (𝟙 (A ⊗ d.dual)) ⟶ openFrameG1 d M (lcnBoxN d N) P (𝟙 (A ⊗ d.dual)) :=
  lcnFrameMap d M P (lcnInsN d N)

/-- `eshSplit : ⟨⟨P ⊙ N' ⊙ T ⊙ M⟩⟩ ≅ C5^T`, the pure-cast reading of the esh word at `N'` as `C5^{T_A}`: `pentLEshT` with its two triangle
cells replaced by two further tensorator splits (`eqToIso esh_obj`, five `tensorLeftComp⁻¹`, the associators of `⊙`). -/
def lcnEshSplit : d.esh.obj (P ≫ (lcnBoxN d N ≫ (d.T ≫ M))) ≅ twistC5Slot d M N P d.T :=
  eqToIso (d.esh_obj _) ≪≫
    whiskerLeftIso d.evDual (whiskerRightIso
      ((tensorLeftComp d.dual P (lcnBoxN d N ≫ (d.T ≫ M))).symm ≪≫
        whiskerLeftIso (𝟙 d.dual ⊗ₘ P) ((tensorLeftComp d.dual (lcnBoxN d N) (d.T ≫ M)).symm ≪≫
          whiskerRightIso ((tensorLeftComp d.dual d.TStar (N ≫ d.T)).symm ≪≫
              whiskerLeftIso (𝟙 d.dual ⊗ₘ d.TStar) (tensorLeftComp d.dual N d.T).symm)
            (𝟙 d.dual ⊗ₘ (d.T ≫ M)) ≪≫
          whiskerLeftIso ((𝟙 d.dual ⊗ₘ d.TStar) ≫ ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T)))
            (tensorLeftComp d.dual d.T M).symm))
      d.ev) ≪⊗≫ Iso.refl _

/-- `connOpen : W⁰[N'] ≅ W'`, the frame conversion WITHOUT its two triangle cells: `connHead` on the three-strand block, then the fused box
`(N' ⊗ U)` split by two `tensorRightComp⁻¹` and `T* ⊗ U`, `T ⊗ U` opened into the events `(E*_b, C*_a)`, `(C_c, E_d)` by
`upperTriangleOpen`, `lowerTriangleOpen` — casts only (G2's `connFused ≫ openN'`). -/
def lcnConnOpen : openW0 d M (lcnBoxN d N) ≅ pentLWprime d M N P :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (connHead d M) ((lcnBoxN d N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≪⊗≫
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))
    (whiskerRightIso
      ((tensorRightComp d.TStar (N ≫ d.T) d.dual).symm ≪≫
        whiskerLeftIso (d.TStar ⊗ₘ 𝟙 d.dual) (tensorRightComp N d.T d.dual).symm ≪≫
        whiskerRightIso (upperTriangleOpen d d.dual) ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (lowerTriangleOpen d d.dual)))
      (braid A d.dual ≫ d.ev)) ≪⊗≫
  Iso.refl _

/-- `insN` reassociated: `l°⁻¹ ; (△* ▷ N) ; (T* ◁ (r°⁻¹ ; (N ◁ △)))` (coherence). -/
private theorem nl_insN_eq :
    lcnInsN d N = (λ_ N).inv ≫ d.triangleStarIso.hom ▷ N ≫ d.TStar ◁ ((ρ_ N).inv ≫ N ◁ d.triangle.hom) := by
  unfold lcnInsN
  bicategory

/-- `twistTRemove⁻¹` on the nose: `ι⁻¹ ; (U ⊗ △_A)`. -/
private theorem nl_twistTRemove_inv :
    (twistTRemove d).inv =
      ((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangle.hom) := rfl

/-- `twistTStarRemove⁻¹` on the nose: `ι⁻¹ ; (U ⊗ △*_A)`. -/
private theorem nl_twistTStarRemove_inv :
    (twistTStarRemove d).inv =
      ((tensorFun B).mapId (d.dual, A)).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ d.triangleStarIso.hom) := rfl

/-- The `T`-side: `(U ⊗ (r°⁻¹ ; (N ◁ △))) ; tensorLeftComp⁻¹ = r°⁻¹ ; ((U ⊗ N) ◁ twistTRemove⁻¹)`. -/
private theorem nl_insT :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((ρ_ N).inv ≫ N ◁ d.triangle.hom)) ≫ (tensorLeftComp d.dual N d.T).inv =
      (ρ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (twistTRemove d).inv := by
  rw [← map₂_id_mkHom_comp, Category.assoc, tensorLeftComp_inv_natural_right, ← Category.assoc,
    tensorLeftComp_inv_unit, Category.assoc, ← whiskerLeft_comp, nl_twistTRemove_inv]

/-- The `T*`-side: `(U ⊗ (l°⁻¹ ; (△* ▷ N))) ; tensorLeftComp⁻¹ = l°⁻¹ ; (twistTStarRemove⁻¹ ▷ (U ⊗ N))`. -/
private theorem nl_insTStar :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ ((λ_ N).inv ≫ d.triangleStarIso.hom ▷ N)) ≫ (tensorLeftComp d.dual d.TStar N).inv =
      (λ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (twistTStarRemove d).inv ▷ (𝟙 d.dual ⊗ₘ N) := by
  rw [← map₂_id_mkHom_comp, Category.assoc, DualPair.tensorLeftComp_inv_natural_left, ← Category.assoc,
    tensorLeftComp_inv_unit_left, Category.assoc, ← comp_whiskerRight, nl_twistTStarRemove_inv]

/-- The key identity (K): `(U ⊗ insN) ; tensorLeftComp⁻¹ (T* | N ⊙ T) ; ((U ⊗ T*) ◁ tensorLeftComp⁻¹ (N | T))
= l°⁻¹ ; (twistTStarRemove⁻¹ ▷ (U ⊗ N)) ; ((U ⊗ T*) ◁ (r°⁻¹ ; ((U ⊗ N) ◁ twistTRemove⁻¹)))`. -/
private theorem nl_key :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ lcnInsN d N) ≫ (tensorLeftComp d.dual d.TStar (N ≫ d.T)).inv ≫
        (𝟙 d.dual ⊗ₘ d.TStar) ◁ (tensorLeftComp d.dual N d.T).inv =
      (λ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (twistTStarRemove d).inv ▷ (𝟙 d.dual ⊗ₘ N) ≫
        (𝟙 d.dual ⊗ₘ d.TStar) ◁ ((ρ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (twistTRemove d).inv) := by
  rw [nl_insN_eq, ← Category.assoc ((λ_ N).inv), ← map₂_id_mkHom_comp, Category.assoc,
    ← Category.assoc ((tensorFun B).map₂ (a := (d.dual, A)) (b := (d.dual, A)) (𝟙 (𝟙 d.dual) ×ₘ (d.TStar ◁ ((ρ_ N).inv ≫ N ◁ d.triangle.hom)))),
    tensorLeftComp_inv_natural_right, Category.assoc, ← whiskerLeft_comp, nl_insT, ← Category.assoc, nl_insTStar,
    Category.assoc]

/-- The esh-level identity: the insertion `U ⊗ (P ◁ (insN ▷ (T ⊙ M)))` pushed through the five splits of `eshSplit` is the three
splits of `pentLEshT` followed by the two triangle insertions on the `N` strand. -/
private theorem nl_main :
    (tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (P ◁ (lcnInsN d N ▷ (d.T ≫ M)))) ≫
      (tensorLeftComp d.dual P (lcnBoxN d N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁ ((tensorLeftComp d.dual (lcnBoxN d N) (d.T ≫ M)).inv ≫
        ((tensorLeftComp d.dual d.TStar (N ≫ d.T)).inv ≫ (𝟙 d.dual ⊗ₘ d.TStar) ◁ (tensorLeftComp d.dual N d.T).inv) ▷ (𝟙 d.dual ⊗ₘ (d.T ≫ M)) ≫
        ((𝟙 d.dual ⊗ₘ d.TStar) ≫ ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T))) ◁ (tensorLeftComp d.dual d.T M).inv) =
    (tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁ ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫
        (𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual d.T M).inv ≫
        ((λ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (twistTStarRemove d).inv ▷ (𝟙 d.dual ⊗ₘ N) ≫
          (𝟙 d.dual ⊗ₘ d.TStar) ◁ ((ρ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (twistTRemove d).inv)) ▷ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M))) := by
  rw [← Category.assoc, tensorLeftComp_inv_natural_right, Category.assoc, ← whiskerLeft_comp]
  congr 1
  rw [← Category.assoc, DualPair.tensorLeftComp_inv_natural_left, Category.assoc]
  congr 1
  congr 1
  rw [← Category.assoc, ← comp_whiskerRight, nl_key, ← whisker_exchange]

/-- `triangleStarTensor` on the nose: `ι⁻¹ ; (△* ⊗ U)`. -/
private theorem nl_triangleStarTensor_hom :
    (triangleStarTensor d).hom =
      ((tensorFun B).mapId (A, d.dual)).inv ≫ (tensorFun B).map₂ (d.triangleStarIso.hom ×ₘ 𝟙 (𝟙 d.dual)) := rfl

/-- The `T`-side on the frame: `((r°⁻¹ ; (N ◁ △)) ⊗ U) ; tensorRightComp⁻¹ = r°⁻¹ ; ((N ⊗ U) ◁ triangleTensor)`. -/
private theorem nl0_insT :
    (tensorFun B).map₂ (((ρ_ N).inv ≫ N ◁ d.triangle.hom) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp N d.T d.dual).inv =
      (ρ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (N ⊗ₘ 𝟙 d.dual) ◁ (triangleTensor d).hom := by
  rw [← map₂_mkHom_comp_id, Category.assoc, tensorRightComp_inv_natural_right, ← Category.assoc,
    tensorRightComp_inv_unit_right, Category.assoc, ← whiskerLeft_comp, triangleTensor_hom]

/-- The `T*`-side on the frame: `((l°⁻¹ ; (△* ▷ N)) ⊗ U) ; tensorRightComp⁻¹ = l°⁻¹ ; (triangleStarTensor ▷ (N ⊗ U))`. -/
private theorem nl0_insTStar :
    (tensorFun B).map₂ (((λ_ N).inv ≫ d.triangleStarIso.hom ▷ N) ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp d.TStar N d.dual).inv =
      (λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (triangleStarTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual) := by
  rw [← map₂_mkHom_comp_id, Category.assoc, tensorRightComp_inv_natural_left, ← Category.assoc,
    tensorRightComp_inv_unit, Category.assoc, ← comp_whiskerRight, nl_triangleStarTensor_hom]

/-- The key identity (K0), the frame mirror of (K): `(insN ⊗ U) ; tensorRightComp⁻¹ (T* | N ⊙ T) ; ((T* ⊗ U) ◁ tensorRightComp⁻¹ (N | T))
= l°⁻¹ ; (triangleStarTensor ▷ (N ⊗ U)) ; ((T* ⊗ U) ◁ (r°⁻¹ ; ((N ⊗ U) ◁ triangleTensor)))`. -/
private theorem nl0_key :
    (tensorFun B).map₂ (lcnInsN d N ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp d.TStar (N ≫ d.T) d.dual).inv ≫
        (d.TStar ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N d.T d.dual).inv =
      (λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (triangleStarTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual) ≫
        (d.TStar ⊗ₘ 𝟙 d.dual) ◁ ((ρ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (N ⊗ₘ 𝟙 d.dual) ◁ (triangleTensor d).hom) := by
  rw [nl_insN_eq, ← Category.assoc ((λ_ N).inv), ← map₂_mkHom_comp_id, Category.assoc,
    ← Category.assoc ((tensorFun B).map₂ (a := (A, d.dual)) (b := (A, d.dual)) ((d.TStar ◁ ((ρ_ N).inv ≫ N ◁ d.triangle.hom)) ×ₘ 𝟙 (𝟙 d.dual))),
    tensorRightComp_inv_natural_right, Category.assoc, ← whiskerLeft_comp, nl0_insT, ← Category.assoc, nl0_insTStar,
    Category.assoc]

/-- The box-level identity: `(insN ⊗ U)` followed by the two splits and the two openings of `connOpen` is the two triangle pieces
of `conn` (the `T` piece on the `N` strand), after passing `upperTriangleOpen` (interchange). -/
private theorem nl0_main :
    (tensorFun B).map₂ (lcnInsN d N ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp d.TStar (N ≫ d.T) d.dual).inv ≫
        (d.TStar ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N d.T d.dual).inv ≫
        (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ≫
        ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
            (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁
          ((N ⊗ₘ 𝟙 d.dual) ◁ (lowerTriangleOpen d d.dual).hom) =
      (λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (triangleStarTensor d).hom ▷ (N ⊗ₘ 𝟙 d.dual) ≫
        (upperTriangleOpen d d.dual).hom ▷ (N ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
            (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁
          ((ρ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ (N ⊗ₘ 𝟙 d.dual) ◁ ((triangleTensor d).hom ≫ (lowerTriangleOpen d d.dual).hom)) := by
  rw [reassoc_of% nl0_key d N, ← Category.assoc ((d.TStar ⊗ₘ 𝟙 d.dual) ◁ _), whisker_exchange]
  simp only [Category.assoc, whiskerLeft_comp]

/-- R0b on the frame `W⁰`: `conn` is the insertion `insN ⊗ U` on the `N` factor followed by the cast-only `connOpen`. -/
private theorem nl0_inner :
    (conn d M N P).hom =
      (assocInv (A ⊗ d.dual) A d.dual ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ◁ ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁
        (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ◁ ((runit A ⊗ₘ 𝟙 d.dual) ◁
          ((tensorFun B).map₂ (lcnInsN d N ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))))) ≫ (lcnConnOpen d M N P).hom := by
  have hL : (conn d M N P).hom = 𝟙 (openW0 d M N) ⊗≫
      (connHead d M).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ⊗≫
      (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁
        (((λ_ (N ⊗ₘ 𝟙 d.dual)).inv ≫ ((triangleStarTensor d).hom ≫ (upperTriangleOpen d d.dual).hom) ▷ (N ⊗ₘ 𝟙 d.dual)) ▷
          (braid A d.dual ≫ d.ev)) ⊗≫
      (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫
          (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
          (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual)) ◁
        ((λ_ (braid A d.dual ≫ d.ev)).inv ≫ ((triangleTensor d).hom ≫ (lowerTriangleOpen d d.dual).hom) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
      𝟙 (pentLWprime d M N P) := by
    simp only [conn, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  have hR : (assocInv (A ⊗ d.dual) A d.dual ◁ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ◁ ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ◁
        (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ◁ ((runit A ⊗ₘ 𝟙 d.dual) ◁
          ((tensorFun B).map₂ (lcnInsN d N ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))))))) ≫ (lcnConnOpen d M N P).hom =
      𝟙 (openW0 d M N) ⊗≫
      (connHead d M).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ⊗≫
      (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁
        (((tensorFun B).map₂ (lcnInsN d N ×ₘ 𝟙 (𝟙 d.dual)) ≫ (tensorRightComp d.TStar (N ≫ d.T) d.dual).inv ≫
            (d.TStar ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N d.T d.dual).inv ≫
            (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ≫
            ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
                (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁
              ((N ⊗ₘ 𝟙 d.dual) ◁ (lowerTriangleOpen d d.dual).hom)) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
      𝟙 (pentLWprime d M N P) := by
    calc _ = 𝟙 (openW0 d M N) ⊗≫
          ((assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
              ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)) ◁
              ((tensorFun B).map₂ (lcnInsN d N ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev)) ≫
            (connHead d M).hom ▷ ((lcnBoxN d N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) ⊗≫
          (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
              (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁
            (((tensorRightComp d.TStar (N ≫ d.T) d.dual).inv ≫
                (d.TStar ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp N d.T d.dual).inv ≫
                (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ≫
                ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
                    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁
                  ((N ⊗ₘ 𝟙 d.dual) ◁ (lowerTriangleOpen d d.dual).hom)) ▷ (braid A d.dual ≫ d.ev)) ⊗≫
          𝟙 (pentLWprime d M N P) := by
          simp only [lcnConnOpen, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
            Iso.refl_hom]
          bicategory
      _ = _ := by
          rw [whisker_exchange]
          bicategory
  rw [hL, hR, nl0_main]
  bicategory

/-- **N1b** (`lem_left_composite_closed_core`, step N1b): the esh reading `Y5 ≅ A6` is the insertion of the triangle pair into the box `N`
followed by the pure-cast split: `pentLEshT = ⟨⟨P ◁ (insN ▷ (T ⊙ M))⟩⟩ ; eshSplit`. Proof. Unfold both sides to `eqToIso esh_obj` followed
by whiskered tensorator cells: on the left the three `tensorLeftComp⁻¹` splits, then `λ⁻¹ ; twistTStarRemove⁻¹ ▷ (1 ⊗ N)` and
`λ⁻¹ ; twistTRemove⁻¹ ▷ …`, with `twistTStarRemove = map₂Iso (refl × △*⁻¹) ≪≫ mapId`, `twistTRemove = map₂Iso (refl × △⁻¹) ≪≫ mapId`
(ThreeFoldTwistingMap/Stages.lean); on the right `esh.map (P ◁ (insN ▷ (T ⊙ M))) = evDual ◁ (map₂ (𝟙 × (P ◁ (insN ▷ (T ⊙ M)))) ▷ ev)`
(`esh_map`), then the five splits. Push the `map₂` cell through the splits by `tensorLeftComp_inv_natural_left/right` (the tensorator is
natural in both arguments), split `insN` into its five factors (`PrelaxFunctor.map₂_comp`, `Prod.ext`), and compare factor by factor:
the unitors `λ_ N`, `ρ_ (T* ⊙ N)` against `tensorLeftComp_inv_unit_left` and the unit constraint `mapId` (`tensorLeftComp_inv_unit_left`),
the two triangle cells against `△* ▷ N`, `(T* ⊙ N) ◁ △` whiskered — the mirror of the landed `leftComposite_removeT_core`
(Bridges.lean l. 139–169) with both triangles and the inverse direction; the `⊗≫` glue by `bicategory`. -/
theorem pentLEshT_eq_insert_split :
    (pentLEshT d M N P).hom = d.esh.map (P ◁ (lcnInsN d N ▷ (d.T ≫ M))) ≫ (lcnEshSplit d M N P).hom := by
  have hL : (pentLEshT d M N P).hom = 𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
      d.evDual ◁ (((tensorLeftComp d.dual P (N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁
        ((tensorLeftComp d.dual N (d.T ≫ M)).inv ≫ (𝟙 d.dual ⊗ₘ N) ◁ (tensorLeftComp d.dual d.T M).inv)) ▷ d.ev) ⊗≫
      d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ (((λ_ (𝟙 d.dual ⊗ₘ N)).inv ≫ (twistTStarRemove d).inv ▷ (𝟙 d.dual ⊗ₘ N)) ▷
        ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))) ⊗≫
      d.evDual ◁ ((𝟙 d.dual ⊗ₘ P) ◁ ((𝟙 d.dual ⊗ₘ d.TStar) ◁ ((𝟙 d.dual ⊗ₘ N) ◁
        ((λ_ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev)).inv ≫
          (twistTRemove d).inv ▷ ((𝟙 d.dual ⊗ₘ d.T) ≫ (𝟙 d.dual ⊗ₘ M) ≫ d.ev))))) ⊗≫
      𝟙 (twistC5Slot d M N P d.T) := by
    simp only [pentLEshT, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      eqToIso.hom]
    rw [eqToHom_esh_comp]
    bicategory
  have hR : d.esh.map (P ◁ (lcnInsN d N ▷ (d.T ≫ M))) ≫ (lcnEshSplit d M N P).hom =
      𝟙 (d.evDual ≫ ((𝟙 d.dual ⊗ₘ (P ≫ (N ≫ (d.T ≫ M)))) ≫ d.ev)) ⊗≫
      d.evDual ◁ (((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ (P ◁ (lcnInsN d N ▷ (d.T ≫ M)))) ≫
        (tensorLeftComp d.dual P (lcnBoxN d N ≫ (d.T ≫ M))).inv ≫ (𝟙 d.dual ⊗ₘ P) ◁ ((tensorLeftComp d.dual (lcnBoxN d N) (d.T ≫ M)).inv ≫
          ((tensorLeftComp d.dual d.TStar (N ≫ d.T)).inv ≫ (𝟙 d.dual ⊗ₘ d.TStar) ◁ (tensorLeftComp d.dual N d.T).inv) ▷ (𝟙 d.dual ⊗ₘ (d.T ≫ M)) ≫
          ((𝟙 d.dual ⊗ₘ d.TStar) ≫ ((𝟙 d.dual ⊗ₘ N) ≫ (𝟙 d.dual ⊗ₘ d.T))) ◁ (tensorLeftComp d.dual d.T M).inv)) ▷ d.ev) ⊗≫
      𝟙 (twistC5Slot d M N P d.T) := by
    simp only [lcnEshSplit, esh_map, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      eqToIso.hom]
    rw [eqToHom_esh_comp]
    bicategory
  rw [hL, hR, nl_main]
  bicategory

/-- **N1a** (`lem_left_composite_hand_natural_box`): the hand straightening at the unit slot is natural in the box `N` — for ANY 2-cell
`β : N ⟶ N'`, `lcrHand d M N P ; ⟨⟨P ◁ (β ▷ (T ⊙ M))⟩⟩ = frameMap β ; lcrHand d M N' P`. Proof. `lcrHand = lcrStr0 ≫ α ≫ (evDual ◁ α) ≫
lcrLambdaTail`, `lcrStr0 = lcrTail W₊ 𝟙`, eight `⊗≫`-blocks (SlotCells.lean l. 183–192); prove one square per block, as `lcrTailNat`
(Reduction/Natural.lean l. 95–190) does for a 2-cell in the SLOT, here for the 2-cell `β` in the BOX, and compose them (`Category.assoc`).
The cells in which `N` occurs and their naturality: in `lcrKappaTail d M N` — `k9 N` (`runitNat N`: `StrongTrans.naturality_naturality`
of `runitEquiv` at `β`, under `tensorRightComp`), `k10 N` (`blockInterchange N ev` under `tensorRightComp`: `blockInterchange_natural_left`),
`k11 N` (`tensorIdRight N`, `assocNat N`: the naturality of `a` and of the unit constraint at `β`), `k12 N` (`assocInvNat (N ⊗ 𝟙)`),
`unitBlockMerge (N ⊗ 1) (M ⊗ 1)` (`unitBlockMerge_natural_left (β ⊗ 𝟙)`); in `lcrSigmaTail` — `s2 = (braidNat (M ⊗ 1) (N ⊗ 1)).symm`
(`braidNat_natural` in the second argument); in `(lcrKappaTail d N M).symm` — `k8 N` (`assocInvNat`), `unitBlockMerge (M ⊗ 1) (N ⊗ 1)`
(`unitBlockMerge_natural_right`), and the whiskering 1-cells `(N ⊗ 1) ⊗ (M ⊗ 1)`, `𝟙 ⊗ (N ⊗ 1)` around the `M`-cells (`whisker_exchange`);
in `lcrTailC2` — `k3 N` (`blockInterchange coev N`: `blockInterchange_natural_right`), `k2 N` (`lunitEquiv` naturality at `β`), `k1 N M`
(`tensorRightComp_inv_natural_left`); in `lcrLambdaTail` — `tensorRightMerge P (N ⊙ T ⊙ M)` (`tensorRightComp_natural_right` at
`β ▷ (T ⊙ M)`), `(braidNat 𝟙 (P ⊙ N ⊙ T ⊙ M)).inv` (`braidNat_natural`, second argument). Every other cell (`k8 M`, `k6`, `k14`,
`pentagonInvPair`, `k16`, `rightTwoUnitor`, `k18`, `unitBlockMerge ev ev`, `unitorsAgreeIso`, `cyclicShiftBraid`, `s4`, `lunitInvTensor`,
the slot cells at `𝟙`, `syllepsis`) does not involve `N` and commutes with the whiskered `β` by `whisker_exchange`; the `⊗≫` glue
associators and the two `α_` of `lcrHand` by `Bicategory.Strict`/associator naturality. (G2 left_core, 19:0xZ: no piecewise
box-naturality of these pieces is landed; `kappaLower_natural` covers the whole `κ` with its prefix, `lcrTail_natural` the slot.) -/
theorem lcrHand_natural_box {N N' : A ⟶ A} (β : N ⟶ N') :
    lcrHand d M N P ≫ d.esh.map (P ◁ (β ▷ (d.T ≫ M))) = lcnFrameMap d M P β ≫ lcrHand d M N' P := by
  exact lcnHand_natural_box d M P β

/-- **N0** (`lem_left_composite_closed_core`, step N0; G2's R0b): the frame conversion `conn` is the insertion `frameIns` followed by the
cast-only conversion `connOpen`: `W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ conn)) = frameIns ; W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ connOpen))`. Proof. Unfold `conn`
(OpeningCells.lean l. 169–183): `connHead` whiskered by `((N ⊗ 1) ≫ b ≫ ev)` commutes with any 2-cell on that factor (`whisker_exchange`),
so the insertion `map₂ (insN ×ₘ 𝟙)` may be moved before it; the two triangle pieces `(λ_ (N ⊗ 1))⁻¹ ; ((triangleStarTensor ≪≫
upperTriangleOpen) ▷ (N ⊗ 1))` and `(λ_ (b ≫ ev))⁻¹ ; ((triangleTensor ≪≫ lowerTriangleOpen) ▷ (b ≫ ev))` equal
`map₂ (insN ×ₘ 𝟙) ; tensorRightComp⁻¹ ; (T* ⊗ 1) ◁ tensorRightComp⁻¹ ; upperTriangleOpen ▷ _ ; _ ◁ lowerTriangleOpen` by
`triangleTensor_hom`, `triangleStarTensor_inv` (Bridges.lean l. 236–241), `tensorRightComp_inv_natural_left/right` and
`tensorRightComp_inv_unit`, `tensorRightComp_inv_unit_right` — the inverse-direction computation of `tStar_insert_split`
(OpeningCells.lean l. 190–197) and `leftComposite_removeTStar_core` (Bridges.lean l. 283–307), read with both triangles. -/
theorem conn_eq_frameIns_connOpen :
    (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) =
      lcnFrameIns d M N P ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (lcnConnOpen d M N P).hom))) := by
  rw [nl0_inner, lcnFrameIns, lcnFrameMap]
  simp only [whiskerLeft_comp]

/-- **R2, the Σ-residue** (`lem_left_composite_closed_core_residue`): the hand straightening read at the fused box `N'` and the generated
straightening agree as 2-cells `𝔚⁰(1)[N'] ⟶ C5^T` — two programs of Σ-moves and casts between the same necklace words on the events
`E*_8, P, C_1, M, E_6, E*_b, C*_a, N, C_c, E_d, E_x`, with NO duality cell. This is the statement the kit's `core_eq_of_routes` proves
(an instance of `lem_necklace_sigma_coherence`, clause A3); it is not proved in this module. -/
def lcnResidueStatement : Prop :=
  lcrHand d M (lcnBoxN d N) P ≫ (lcnEshSplit d M N P).hom =
    (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (lcnConnOpen d M N P).hom))) ≫
      (eqToIso (pentLFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫
      (pentLPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentLEB d M N P).hom ≫ (pentLB4ToC4Slot d M N P).hom ≫
      (gamma2Slot d M N P d.T).hom

/-- **The cut** (`lem_left_composite_closed_core`, step cancel_epi): (CC) follows from the Σ-residue R2 and the three NAT lemmas. Proof.
By N1b the left side of (CC) is `lcrHand d M N P ≫ esh.map (P ◁ (insN ▷ (T ⊙ M))) ≫ eshSplit`, by N1a at `β = insN` this is
`frameIns ≫ (lcrHand d M N' P ≫ eshSplit)`; by N0 the right side is `frameIns ≫ (W₊ ◁ (R• ◁ ((1 ⊗ C_1) ◁ connOpen)) ≫ …)`; the two
remainders are the two sides of R2 (`Category.assoc`). -/
theorem closed_core_of_residue (h : lcnResidueStatement d M N P) :
    lcrHand d M N P ≫ (pentLEshT d M N P).hom =
      (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) ≫
        (eqToIso (pentLFrameA_obj d M N P (𝟙 (A ⊗ d.dual)))).inv ≫
        (pentLPsi d M N P (𝟙 (A ⊗ d.dual))).hom ≫ (pentLEB d M N P).hom ≫ (pentLB4ToC4Slot d M N P).hom ≫
        (gamma2Slot d M N P d.T).hom := by
  rw [pentLEshT_eq_insert_split, ← Category.assoc, lcrHand_natural_box, conn_eq_frameIns_connOpen]
  simp only [Category.assoc]
  exact congrArg (fun z => lcnFrameMap d M P (lcnInsN d N) ≫ z) h

end

end TwoDualizableData

end Cattrace
