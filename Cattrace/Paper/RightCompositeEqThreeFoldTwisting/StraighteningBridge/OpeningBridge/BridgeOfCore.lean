import Cattrace.Paper.RightCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningBridge.Core

/-!
# `lem_right_composite_opening_bridge_of_core`, part `OpeningBridge.BridgeOfCore`: the bookkeeping (G1, stage 3)

`rightComposite_opening_bridge_of_core`: the right opening bridge follows from its core `openingCoreR_eq` (`…OpeningBridge.Core`).
The left side is brought to core form (`sopen_cancel`, `pre0R_eq`, `connR_eq`, `lhs_eq_coreForm`), the casts of `ι'⁻¹` and `coreR`
are cancelled on copies typed on the word (`iotaW`, `coreRW`, `cast_cancel`, `coreForm_eq_tail`), the tail after `E*_y ⊙ b'` is
compared (`tail_eq`: the removals of the triangles, the core-R cells and the re-insertions equal the generator's openings and the
core-R cells, by `insert_pass`, `t_insert_split` and the interchange law), and `pre'` is read in normal form (`pentRPre_eq_nf`).
-/
universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)
/-- The cast `S-open` on the second factor passes the cells on the first factor (the interchange law): the two casts
`(Q₊ ◁ S-open⁻¹)` and `(⟨⟨N ⊙ T' ⊙ P⟩⟩ ◁ S-open)` around `ι'⁻¹ ▷ ⟨M⟩` cancel, leaving `ι'⁻¹ ▷ S`. -/
theorem sopen_cancel :
    (pentRQplus d M N P ◁ (pentRSOpen d M N P).inv) ≫ ((pentRIota d M N P).inv ▷ d.sh.obj M) ≫
        (d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ◁ (pentRSOpen d M N P).hom) =
      (pentRIota d M N P).inv ▷ pentRS d M N P := by
  rw [← whisker_exchange, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- `pre⁰'` with `S-open` moved to the front (the interchange law): `pre⁰' = (⟨⟨N ⊙ T' ⊙ P⟩⟩ ◁ S-open) ; (κ' ▷ S) ; u'`. -/
theorem pre0R_eq :
    pre0R d M N P =
      (d.dsh.obj (N ≫ (d.upperShadowDatum.T ≫ P)) ◁ (pentRSOpen d M N P).hom) ≫
        ((kappaHeadR d N P).hom ▷ pentRS d M N P) ⊗≫
        (openW0R d N P ◁ ((slotAssemblyR d.coevDual d.coevDual d.coev).hom ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫
        𝟙 (openFrameR d M N P (d.coevDual ≫ d.coev)) := by
  simp only [pre0R, bicategoricalComp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- (R1a') The insertion of `T_A` into the block `T' ⊗ U` (the third piece of `ι'`) followed by the splitting of the block
(`tensorRightComp`) is: split off a unit on the left, create `T_A ⊗ U` there (`pentRTriangleTensor`), and read `T'` as `T*`
(`pentRTStar`) in the second factor: the naturality of the tensorator in both arguments and its left unit axiom. -/
theorem t_insert_split :
    (tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫
        whiskerLeftIso d.T (pentRTStar d)) d.dual).hom ≫ (tensorRightComp d.T d.TStar d.dual).inv =
      (λ_ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual)).inv ≫ (pentRTriangleTensor d).hom ▷ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫
        (d.T ⊗ₘ 𝟙 d.dual) ◁ (tensorRightIso₁₁ (pentRTStar d) d.dual).hom := by
  simp only [tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, pentRTriangleTensor, comp_whiskerRight, Category.assoc]
  rw [← map₂_mkHom_comp_id, ← map₂_mkHom_comp_id]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [tensorRightComp_inv_natural_right]
  slice_lhs 2 3 => rw [tensorRightComp_inv_natural_left]
  slice_lhs 1 2 => rw [tensorRightComp_inv_unit]
  simp only [Category.assoc]

/-- `pre'` in normal form: `Q₊` opened, then on the second half the two sink slides and the un-nesting, each whiskered into its
place (the definition of `pentRPre` with the `whiskerLeftIso` nests written as whiskerings). -/
theorem pentRPre_eq_nf :
    pentRPre d M N P =
      ((pentRQplusOpen d M N P).hom ▷ pentRS d M N P) ⊗≫
        (d.evDual ◁ (braid d.dual A ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁
          ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))))))))))) ⊗≫
        (d.evDual ◁ (braid d.dual A ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁
          ((sinkTopEmptyPast d.coevDual d.coevDual).inv ▷ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))))))))))))) ⊗≫
        (d.evDual ◁ (braid d.dual A ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ◁ ((𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁
          ((topSinkUnnest A d.dual d.coevDual).hom ▷ (d.coevDual ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))))))))))))) ⊗≫
        𝟙 (pentRWplus d M N P ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫
          (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)) := by
  simp only [pentRPre, pentRA4Open, pentRPreStep1, pentRPreStep2, bicategoricalIsoComp, bicategoricalComp,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Category.id_comp]
  bicategory

/-! ### The bookkeeping of `rightComposite_opening_bridge_of_core` -/

section InsertPass

variable {C : Type u} [Bicategory.{w, v} C]

/-- An insertion `λ⁻¹ ; (φ ▷ t')` of a 1-cell `f` (by `φ : 𝟙 ⟶ f`) after a cell `ψ : t ⟶ t'` on the tail equals the insertion
before `ψ` followed by `f ◁ ψ` (the naturality of `λ` and the interchange law). -/
@[reassoc]
theorem insert_pass {a b : C} {f : a ⟶ a} (φ : 𝟙 a ⟶ f) {t t' : a ⟶ b} (ψ : t ⟶ t') :
    ψ ≫ (λ_ t').inv ≫ φ ▷ t' = (λ_ t).inv ≫ φ ▷ t ≫ f ◁ ψ := by
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange]

end InsertPass

/-- The frame conversion is the identity cast (`pentRFrameA_obj` is `rfl`). -/
theorem frameAOpenR_inv : (frameAOpenR d M N P).inv = 𝟙 _ := rfl

/-- The left side of the bridge in core form: `(ι'⁻¹ ▷ S) ; (coreL ▷ (X_M ⊙ b ⊙ E_6)) ; (ins15 ▷ rest) ; (ins16 ▷ rest) ;
frame-open⁻¹` up to the associators of `B` (`pre0R_eq`, `sopen_cancel`, `connR_eq`). -/
theorem lhs_eq_coreForm :
    (pentRQplus d M N P ◁ (pentRSOpen d M N P).inv) ≫ ((pentRIota d M N P).inv ▷ d.sh.obj M) ≫ pre0R d M N P ≫
        ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ≫ (frameAOpenR d M N P).inv =
      ((pentRIota d M N P).inv ▷ pentRS d M N P) ⊗≫ (coreL d N P ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        ((ins15R d N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫ ((ins16R d N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        (frameAOpenR d M N P).inv := by
  rw [pre0R_eq]
  slice_lhs 1 3 => rw [sopen_cancel]
  rw [connR_eq]
  simp only [coreL, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, comp_whiskerRight,
    Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-! ### The bookkeeping at the level of the tail after `E*_y ⊙ b'`

Every remaining cell of the bridge is `(E*_y ⊙ b') ◁ (−)`; with a generic passive rest `R'` in place of `X_M ⊙ b ⊙ E_6`, the tails
are 1-cells `A ⊗ A* ⟶ I` and the insertions pass the other cells by `insert_pass`. -/

section Tail

variable (R' : A ⊗ d.dual ⟶ unitObj B)

/-- `C*_2 ⊙ C_1 ⊙ R'`, the end of every tail. -/
abbrev tEnd : A ⊗ d.dual ⟶ unitObj B := d.coevDual ≫ d.coev ≫ R'

/-- `ι'₁` on the tail: `X_{N ⊙ T' ⊙ P}` split into `X_N ⊙ X_{T'} ⊙ X_P`. -/
def tIota1 : ((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' ≅ (N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' :=
  whiskerRightIso ((tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).symm ≪≫
    whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp d.upperShadowDatum.T P d.dual).symm) (tEnd d R') ≪⊗≫ Iso.refl _

/-- `ι'₂` on the tail: `T*_A ⊗ U` inserted in front (`λ⁻¹`, `pentRTStarTensor`). -/
def tIota2 : (N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' ≅ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' :=
  (λ_ _).symm ≪≫ whiskerRightIso (pentRTStarTensor d) _

/-- `ι'₃` on the tail: `T_A` inserted into `X_{T'}`, read as `X_{T ⊙ T*}`. -/
def tIota3 : (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' ≅ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' :=
  whiskerLeftIso (d.TStar ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (whiskerRightIso (tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual) ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')))

/-- The insertion of `T*_A` (as events) at the front of the tail (`ins15` on the tail). -/
def tIns15 (w : A ⊗ d.dual ⟶ unitObj B) : w ≅ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ w :=
  (λ_ w).symm ≪≫ whiskerRightIso (pentRTStarTensor d ≪≫ upperTriangleOpen d d.dual) w

/-- The insertion of `T_A` (as events) at the front of a tail (`ins16` on the tail, under `(E*_b ⊙ C*_a) ⊙ X_N ◁`). -/
def tIns16 (w : A ⊗ d.dual ⟶ unitObj B) : w ≅ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ w :=
  (λ_ w).symm ≪≫ whiskerRightIso (pentRTriangleTensor d ≪≫ lowerTriangleOpen d d.dual) w

/-- The tail of `W'_+ ⊙ (1 ⊗ C*_2) ⊙ R ⊙ C*_7 ⊙ C_1 ⊙ R'`. -/
abbrev tW : A ⊗ d.dual ⟶ unitObj B :=
  ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R'

/-- The left side on the tail: `ι'⁻¹` (its three pieces), the core-R cells (`ι'₁`, `openTp`, the sinks, the un-nesting), then
the two insertions. -/
noncomputable def tL : (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' ⟶ tW d N P R' :=
  (tIota3 d N P R').inv ≫ (tIota2 d N P R').inv ≫ (tIota1 d N P R').inv ≫ (tIota1 d N P R').hom ⊗≫
    ((N ⊗ₘ 𝟙 d.dual) ◁ ((openTp d).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R'))) ⊗≫
    ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ tEnd d R'))) ⊗≫
    ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((sinkTopEmptyPast d.coevDual d.coevDual).inv ▷ (d.coev ≫ R'))))) ⊗≫
    ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((topSinkUnnest A d.dual d.coevDual).hom ▷ (d.coevDual ≫ d.coev ≫ R'))))) ⊗≫
    (tIns15 d ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')).hom ⊗≫
    (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (tIns16 d ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')).hom)) ⊗≫
    𝟙 (tW d N P R')

/-- The right side on the tail: the two pieces of `pentRQplusOpen`, the sinks, the un-nesting. -/
noncomputable def tR : (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R' ⟶ tW d N P R' :=
  ((upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')) ⊗≫
    (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (((tensorRightComp d.T d.TStar d.dual).symm ≪≫
      whiskerRightIso (lowerTriangleOpen d d.dual) (d.TStar ⊗ₘ 𝟙 d.dual) ≪≫ whiskerLeftIso _ (upperTriangleOpen d d.dual)).hom ▷
        ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')))) ⊗≫
    (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ tEnd d R'))))) ⊗≫
    (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁
      ((sinkTopEmptyPast d.coevDual d.coevDual).inv ▷ (d.coev ≫ R'))))))) ⊗≫
    (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁
      ((topSinkUnnest A d.dual d.coevDual).hom ▷ (d.coevDual ≫ d.coev ≫ R'))))))) ⊗≫
    𝟙 (tW d N P R')

/-- The core-R cells after `openTp`, on the tail after `X_{T'}`: the sinks and the un-nesting. -/
noncomputable def tPsi'' : (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (((assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (P ⊗ₘ 𝟙 d.dual)) ≫ tEnd d R') ⟶ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R') :=
  ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ tEnd d R')) ⊗≫
    ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((sinkTopEmptyPast d.coevDual d.coevDual).inv ▷ (d.coev ≫ R')))) ⊗≫
    ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((topSinkUnnest A d.dual d.coevDual).hom ▷ (d.coevDual ≫ d.coev ≫ R')))) ⊗≫
    𝟙 ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')

/-- The core-R cells on the tail after `X_N`: `openTp`, then `tPsi''`. -/
noncomputable def tPsi' : (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R') ⟶ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R') :=
  ((openTp d).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')) ⊗≫ tPsi'' d P R'

/-- (L1) `tL` with `ι'₁⁻¹ ; ι'₁` cancelled and the core-R cells grouped as `X_N ◁ tPsi'`. -/
theorem tL_eq_L1 :
    tL d N P R' =
      (tIota3 d N P R').inv ≫ (tIota2 d N P R').inv ≫
        (((N ⊗ₘ 𝟙 d.dual) ◁ tPsi' d P R') ≫ (λ_ ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')).inv ≫ (pentRTStarTensor d ≪≫ upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')) ≫
        (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ (tIns16 d ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')).hom)) := by
  simp only [tL, tPsi', tPsi'', tIns15, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  bicategory

/-- (L3) `ι'₂⁻¹` followed by the re-insertion of `T*_A` as events is the opening of `X_{T*}`. -/
@[reassoc]
theorem iota2_inv_ins :
    (tIota2 d N P R').inv ≫ (λ_ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')).inv ≫ (pentRTStarTensor d ≪≫ upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R') = (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R') := by
  simp only [tIota2, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc, comp_whiskerRight, inv_hom_whiskerRight_assoc]

/-- (L4) `ι'₃⁻¹` passes the opening of `X_{T*}` (the interchange law). -/
@[reassoc]
theorem iota3_inv_pass :
    (tIota3 d N P R').inv ≫ (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R') =
      (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R') ≫
        (((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))) ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')))) := by
  simp only [tIota3, whiskerLeftIso_inv, whiskerRightIso_inv]
  rw [whisker_exchange]

/-- (L5a) The insertion of `T_A` into `X_{T'}` (`ι'₃`), undone, then re-inserted after `X_N` as `(C_c, E_d)` and `T'` opened as
`T*`, is the splitting and opening of `X_{T ⊙ T*}` (`t_insert_split`, the interchange law). -/
theorem dsplit_eq :
    (tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual).inv ≫ (λ_ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual)).inv ≫ (pentRTriangleTensor d ≪≫ lowerTriangleOpen d d.dual).hom ▷ (d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫
        (((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ (openTp d).hom) = ((tensorRightComp d.T d.TStar d.dual).symm ≪≫ whiskerRightIso (lowerTriangleOpen d d.dual) (d.TStar ⊗ₘ 𝟙 d.dual) ≪≫ whiskerLeftIso ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) (upperTriangleOpen d d.dual)).hom := by
  have h := t_insert_split d
  rw [← Iso.eq_inv_comp] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, openTp, Category.assoc,
    comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [h]
  simp only [Category.assoc]
  conv_lhs => rw [← whisker_exchange_assoc]

/-- (L5) After `X_N`: the removal of `T_A` from `X_{T'}`, the core-R cells and the insertion of `T_A` as events equal the second
piece of `pentRQplusOpen` followed by the core-R cells after `openTp` (`insert_pass` twice, `dsplit_eq`). -/
theorem inner_eq :
    ((tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫ whiskerLeftIso d.T (pentRTStar d)) d.dual).inv ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')) ≫ tPsi' d P R' ≫ (tIns16 d ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ≫ (assocInv A d.dual (A ⊗ d.dual) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ d.coevDual ≫ d.coev ≫ R')).hom =
      (((tensorRightComp d.T d.TStar d.dual).symm ≪≫ whiskerRightIso (lowerTriangleOpen d d.dual) (d.TStar ⊗ₘ 𝟙 d.dual) ≪≫ whiskerLeftIso ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) (upperTriangleOpen d d.dual)).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ tEnd d R')) ⊗≫ (((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ◁ tPsi'' d P R') := by
  rw [← dsplit_eq]
  simp only [tPsi', tIns16, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [insert_pass, insert_pass_assoc, insert_pass_assoc]
  bicategory

/-- **The bookkeeping on the tail**: the removals of the triangles, the core-R cells and the re-insertions equal the generator's
openings and the core-R cells (`insert_pass` twice, `t_insert_split`, the interchange law, coherence). -/
theorem tail_eq : tL d N P R' = tR d N P R' := by
  rw [tL_eq_L1, insert_pass]
  simp only [Category.assoc]
  rw [iota2_inv_ins_assoc, iota3_inv_pass_assoc]
  simp only [← Bicategory.whiskerLeft_comp]
  rw [inner_eq]
  simp only [tR, tPsi'', bicategoricalComp, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  bicategory

end Tail


/-! ### The casts of `ι'⁻¹` and `coreR`

`pentRIota` begins and `coreR` begins with the conversion `eqToIso (d.dsh_obj _)` between the functor's value `⟨⟨N ⊙ T' ⊙ P⟩⟩` and
the word; the two cancel. They are cancelled on copies typed directly on the word (`rfl`), so that no `simp` call meets a cast
whose implicit arguments are only definitionally correct. -/

/-- `ι'` without its first cast: the three pieces, typed on the word. -/
def iotaW : (d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≅ pentRQplus d M N P :=
  whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerRightIso
      ((tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).symm ≪≫
        whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp d.upperShadowDatum.T P d.dual).symm)
      d.coevDual)) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerRightIso
      ((λ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫ whiskerRightIso (pentRTStarTensor d) (N ⊗ₘ 𝟙 d.dual))
      ((d.upperShadowDatum.T ⊗ₘ 𝟙 d.dual) ≫ (P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≪⊗≫
    whiskerLeftIso d.evDual (whiskerLeftIso (braid d.dual A) (whiskerLeftIso (d.TStar ⊗ₘ 𝟙 d.dual) (whiskerLeftIso (N ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso
        (tensorRightIso₁₁ ((λ_ d.upperShadowDatum.T).symm ≪≫ whiskerRightIso d.triangle d.upperShadowDatum.T ≪≫
          whiskerLeftIso d.T (pentRTStar d)) d.dual)
        ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))))) ≪⊗≫
    Iso.refl _

theorem pentRIota_inv_eq :
    (pentRIota d M N P).inv = (iotaW d M N P).inv ≫ eqToHom (d.dsh_obj (N ≫ (d.upperShadowDatum.T ≫ P))).symm := rfl

/-- `coreR` without its first cast, typed on the word. -/
noncomputable def coreRW : (d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ d.coev ⟶ coreTgt d N P :=
  (⊗𝟙 : (d.evDual ≫ (braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))) ≫ d.coev ≅ d.evDual ≫ braid d.dual A ≫ (((N ≫ (d.upperShadowDatum.T ≫ P)) ⊗ₘ 𝟙 d.dual) ≫ (d.coevDual ≫ d.coev))).hom ≫
    (d.evDual ◁ (braid d.dual A ◁ (((tensorRightComp N (d.upperShadowDatum.T ≫ P) d.dual).symm ≪≫
      whiskerLeftIso (N ⊗ₘ 𝟙 d.dual) (tensorRightComp d.upperShadowDatum.T P d.dual).symm).hom ▷ (d.coevDual ≫ d.coev)))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((openTp d).hom ▷ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual ≫ d.coev))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((sinkBottomPast d.coevDual (P ⊗ₘ 𝟙 d.dual)).inv ▷ (d.coevDual ≫ d.coev)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((sinkTopEmptyPast d.coevDual d.coevDual).inv ▷ d.coev)))))) ⊗≫
    (d.evDual ◁ (braid d.dual A ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ◁ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 d.dual))) ◁ ((topSinkUnnest A d.dual d.coevDual).hom ▷ (d.coevDual ≫ d.coev))))))) ⊗≫
    𝟙 (coreTgt d N P)

theorem coreR_eq_W : coreR d N P = (eqToHom (d.dsh_obj (N ≫ (d.upperShadowDatum.T ≫ P))) ▷ d.coev) ≫ coreRW d N P := rfl

section CastCancel

variable {C : Type u} [Bicategory.{w, v} C]

/-- A cast `eqToHom h⁻¹` on the first factor followed (up to the associator) by the cast `eqToHom h` on it cancels. -/
theorem cast_cancel {a b c e : C} {X Y : a ⟶ b} (h : X = Y) (f : b ⟶ c) (g : c ⟶ e) {Z : a ⟶ e} (x : (Y ≫ f) ≫ g ⟶ Z) :
    eqToHom h.symm ▷ (f ≫ g) ≫ (⊗𝟙 : X ≫ f ≫ g ≅ (X ≫ f) ≫ g).hom ≫ (eqToHom h ▷ f) ▷ g ≫ x = (α_ Y f g).inv ≫ x := by
  subst h
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp]
  bicategory

end CastCancel

/-- The core form of the left side, with `coreR`, is `E*_y ◁ b' ◁ tL` (the casts of `ι'⁻¹` and `coreR` cancel, the associators
of `B`). -/
theorem coreForm_eq_tail :
    ((pentRIota d M N P).inv ▷ pentRS d M N P) ⊗≫ (coreR d N P ▷ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ⊗≫
        ((ins15R d N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫ ((ins16R d N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫ (frameAOpenR d M N P).inv =
      𝟙 (pentRQplus d M N P ≫ pentRS d M N P) ⊗≫
        (d.evDual ◁ (braid d.dual A ◁ tL d N P ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))) ⊗≫ (frameAOpenR d M N P).inv := by
  rw [pentRIota_inv_eq, coreR_eq_W]
  simp only [comp_whiskerRight, bicategoricalComp, Category.assoc]
  rw [cast_cancel]
  simp only [iotaW, coreRW, ins15R, ins16R, tL, tIota1, tIota2, tIota3, tIns15, tIns16, openTp,
    bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  bicategory

/-- **The bridge from the core**: `rightComposite_opening_bridge` follows from `openingCoreR_eq`. Proof: by `pre0R_eq` and
`sopen_cancel` the left side is `(ι'⁻¹ ▷ S) ; (coreL ▷ (X_M ⊙ b ⊙ E_6)) ; (ins15 ▷ rest) ; (ins16 ▷ rest) ; frame-open⁻¹`
(`connR_eq`, the associators of `B`); by the core it is the same with `coreR`; `ι'⁻¹`'s last cast cancels `coreR`'s first, `ι'`'s first
piece (the splitting) cancels `coreR`'s splitting, and the two insertions pass the opening of `T'`, the sink slides and the
un-nesting by the interchange law (disjoint factors) to stand right after `ι'⁻¹`'s removals, where `ι'₂⁻¹ ; ins15 = upperTriangleOpen`
(the removal and the insertion of `T*_A` cancel, `pentRTStarTensor`) and `ι'₃⁻¹ ; ins16 ; openTp = tensorRightComp⁻¹ ;
lowerTriangleOpen ▷ ; ◁ upperTriangleOpen` (`t_insert_split` and the interchange law): exactly the two pieces of `pentRQplusOpen`;
the result is `pentRPre_eq_nf`. -/
theorem rightComposite_opening_bridge_of_core (hcore : coreL d N P = coreR d N P) :
    (pentRQplus d M N P ◁ (pentRSOpen d M N P).inv) ≫ ((pentRIota d M N P).inv ▷ d.sh.obj M) ≫ pre0R d M N P ≫
        ((connR d M N P).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ d.coevDual) ≫ runit (A ⊗ d.dual)) ≫ (d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫
          (braid A d.dual ≫ d.ev))) ≫ (frameAOpenR d M N P).inv =
      pentRPre d M N P := by
  rw [lhs_eq_coreForm, hcore, coreForm_eq_tail, tail_eq, pentRPre_eq_nf, frameAOpenR_inv]
  simp only [tR, pentRQplusOpen, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Category.comp_id, Category.id_comp]
  bicategory

end TwoDualizableData

end Cattrace
