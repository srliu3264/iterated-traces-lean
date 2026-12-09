import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart.MMove
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart.C5Move
import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningHeart.ThreeStrand
import Cattrace.Paper.PairSwapStrandTransportDefs

/-!
# `lem_left_composite_opening_bridge`

The opening bridge of the left straightening bridge (region (F11) of Figure 7.2 with the identification of `pre⁰` and `pre`):
`(Q ◁ ι⁻¹) ; pre⁰ ; (W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) = pre` as 2-cells `A4 ⟶ 𝔚_A(Z₀)`, proved. Its cells are in `OpeningCells`, the
cells of its heart in `OpeningHeart`; the heart `openingPref_eq` (G1's and the generator's openings of the prefix agree) is proved
here from its three pieces `lem_left_opening_m_move` (`g1M_eq`), `lem_left_opening_c5_move` (`c5Move_eq`) and
`lem_left_opening_three_strand` (`connHead_eq`), the only stated-unproved inputs the theorem depends on.

The proof in this module is bookkeeping, in three layers: (1) the two sides in their own normal forms — `lhs_eq_nf'` reads
`(Q ◁ ι⁻¹) ; pre⁰ ; conn` as the removal of the inserted triangles, the splitting of `X_{T ⊙ T*}`, G1's opening of the prefix
(`openingPrefG1`) and `conn`'s insertions on the rest (`iota_inv_kappaHead`, `slotAssemblyL_hom`); `pentLPre_eq_nf''` reads the
generator's `pre` as the splitting, `lowerTriangleOpen`, the opening of the other triangles and the generator's opening of the prefix
(`openingPrefG4'`); (2) the heart, from the three pieces by the regroupings `g1Head_hom`, `lowerTriangleOpen_hom`, the cancellation
of the naturality of `a•` at `(U_R, M, U)` against its inverse and three interchanges of the `C`-cells with the `M`-cells; (3) the
assembly: `rm_tailIns` (removing and reinserting the triangles opened is opening them) and three interchanges (`rmT` past the
tensorator split, the removals past the opening of the prefix, `openRest` past `openingPrefG4'`). Each coherence step is `bicategory`.
The first half of `lem_left_composite_straightening_bridge`, the other half being `lem_left_composite_straightening_core` (G4);
G1's twin of `rightComposite_opening_bridge`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)



/-! ### The heart, at the level of the prefix `C*_2 ⊙ C_1 ⊙ X_M ⊙ X_T : A ⊗ A* ⟶ A ⊗ A*`

Every cell of `pre⁰` other than the removal/insertion of the triangles `T*_A`, `T_A` after `N`, and every cell of `pre` other
than their openings, acts on the prefix `C*_2 ⊙ C_1 ⊙ X_M ⊙ X_T` of the word, whiskered on the right by the rest; the
bridge therefore reduces to an identity between two isomorphisms `prefix0 ≅ prefixEnd` of 1-cells `A ⊗ A* ⟶ A ⊗ A*`:
G1's opening (`openingPrefG1`) against the generator's (`openingPrefG4`). No triangle 2-cell and no braiding occurs in it. -/

section Prefix

/-- `kappaHead` is `kappaHeadD`, definitionally (`lowerDatum` is the datum `d`, field for field). -/
theorem kappaHead_hom_eq : (kappaHead d M N).hom = (kappaHeadD d M N).hom := rfl


/-- (B3) The assembly `u = slotAssemblyL C_1 Pi C*_2 C_5` of `lem_slot_generic_cells_decompose` is `uPref` whiskered by
`Pi`, up to the associators of `B`. -/
theorem slotAssemblyL_hom (Pi : (A ⊗ d.dual) ⊗ (A ⊗ d.dual) ⟶ unitObj B) :
    (slotAssemblyL d.coev Pi d.coevDual d.coev).hom =
      𝟙 (d.coevDual ≫ (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ Pi))) ⊗≫ ((uPref d).hom ▷ Pi) ⊗≫
        𝟙 (runitInv (A ⊗ d.dual) ≫ (((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ Pi)) := by
  simp only [slotAssemblyL, slotAssembly, SlotContext.postcompose, SlotContext.tensorRightCtx, runitInvPrefix,
    uPref, bicategoricalComp, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- `k6` typed on `d` is the `k6`-type cell of `lowerTriangleOpen` (the naturality of `a•` at `(C_5, U, U)` with `tensorIdRight`). -/
theorem kA6_hom : (kA6 d).hom =
    ((assocInvNat d.coev (𝟙 A) (𝟙 d.dual)).symm ≪≫
      whiskerRightIso (tensorIdRight d.coev A d.dual) (assocInv (A ⊗ d.dual) A d.dual)).hom := rfl

/-- `lowerTriangleOpen d A*` is `lto₁` followed by `ltoTail` under `L•_R ⊙ (C_5 ⊗ U_R)`. -/
theorem lowerTriangleOpen_hom :
    (lowerTriangleOpen d d.dual).hom =
      (lto₁ d).hom ⊗≫ (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁ (ltoTail d).hom ⊗≫
        𝟙 ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫
          (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) := by
  simp only [lowerTriangleOpen, lto₁, ltoTail, triangleFivefold, tensorRightFivefold, bicategoricalIsoComp,
    bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, Category.id_comp, Category.comp_id]
  rw [kA6_hom]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  bicategory

/-- `g1Head` is `g1M` under `C_1` followed by `g1C` (the `C`-cells `(k2c)`, `unitBlockMerge` after the `M`-cells: one interchange of
`(k2c)` past `k6`). -/
theorem g1Head_hom :
    (g1Head d M).hom =
      𝟙 (d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫ d.coev ◁ (g1M d M).hom ⊗≫
        (g1C d).hom ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) ⊗≫
        𝟙 (lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≫ w0pref d M) := by
  simp only [g1Head, g1M, g1C, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 (d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        d.coev ◁ (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        d.coev ◁ ((kA2 d M).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        d.coev ◁ (lunitInv A ⊗ₘ 𝟙 d.dual) ◁ ((kA3 d M).hom ▷ blk d) ⊗≫
        d.coev ◁ ((lunitInvTensor A d.dual).hom ▷
          (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        ((kA5 d).hom ▷ ((assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual)) ≫
            ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) ≫
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev)) ◁
            ((kA6 d).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d))) ⊗≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ w0pref d M) ⊗≫
        𝟙 (lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≫ w0pref d M) := by
        bicategory
    _ = 𝟙 (d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ⊗≫
        d.coev ◁ (M ⊗ₘ 𝟙 d.dual) ◁ (triangleFivefold d).hom ⊗≫
        d.coev ◁ ((kA2 d M).hom ▷ (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        d.coev ◁ (lunitInv A ⊗ₘ 𝟙 d.dual) ◁ ((kA3 d M).hom ▷ blk d) ⊗≫
        d.coev ◁ ((lunitInvTensor A d.dual).hom ▷
          (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        ((d.coev ≫ lunitInv (A ⊗ d.dual)) ◁
            ((kA6 d).hom ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ≫
          (kA5 d).hom ▷ (((d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual) ≫
            ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ⊗≫
        lunitInv (unitObj B) ◁ ((unitBlockMerge d.coev d.coev).hom ▷ w0pref d M) ⊗≫
        𝟙 (lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≫ w0pref d M) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- The source of `g1C`: `C_1 ⊙ L•_R ⊙ (C_5 ⊗ U_R)`. -/
abbrev cPre : unitObj B ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  d.coev ≫ lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))

/-- The target of `uPref`: `R•_R ⊙ ((C*_2 ⊙ C_5) ⊗ C_1)`. -/
abbrev gEnd : A ⊗ d.dual ⟶ (A ⊗ d.dual) ⊗ (A ⊗ d.dual) :=
  runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev)

/-- `U_A ⊗ (a• ⊙ (E_6 ⊗ U) ⊙ L_{A*})`, the tail of `ltoTgt`. -/
abbrev tailU : A ⊗ (d.dual ⊗ (A ⊗ d.dual)) ⟶ A ⊗ d.dual :=
  𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)

/-- The `C`-cells of the heart as one 2-cell: `(C*_2 ◁ g1C) ; uPref`. -/
def cMove : d.coevDual ≫ cPre d ⟶ gEnd d := (whiskerLeftIso d.coevDual (g1C d) ≪⊗≫ uPref d).hom

/-- `X_M` carried past `L•_R` and `C_5 ⊗ U_R` (the first two cells of `srcBottomPast C_5 X_M`). -/
def mOut : (M ⊗ₘ 𝟙 d.dual) ≫ lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ⟶
    lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) :=
  𝟙 ((M ⊗ₘ 𝟙 d.dual) ≫ lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ⊗≫
    (lunitInvNaturality (M ⊗ₘ 𝟙 d.dual)).hom ▷ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ⊗≫
    lunitInv (A ⊗ d.dual) ◁ (blockInterchange d.coev (M ⊗ₘ 𝟙 d.dual)).hom ⊗≫
    𝟙 (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))

/-- `X_M` carried past `a_{A,A*,R}` (the last cell of `srcBottomPast C_5 X_M`). -/
def mIn : (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual) ⟶
    assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) :=
  (tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).inv ▷ assoc A d.dual (A ⊗ d.dual) ≫
    (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)).hom

/-- `lem_left_opening_c5_move` at the level of 2-cells, in the form the assembly uses. -/
theorem cMove_whiskerRight :
    cMove d ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫
        𝟙 (runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual)) =
      𝟙 ((d.coevDual ≫ cPre d) ≫ assoc A d.dual (A ⊗ d.dual)) ⊗≫
        d.coevDual ◁ (srcEmptyPast d.coev d.coev).hom ⊗≫ (pairAssembly d.coevDual d.coev d.coev).hom := by
  have h := congrArg Iso.hom (c5Move_eq d)
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.id_comp, Category.comp_id] at h
  simp only [cMove, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, whiskerLeftIso_hom,
    Category.id_comp, Category.comp_id]
  calc _ = _ := ?_
    _ = _ := h
    _ = _ := ?_
  · bicategory
  · bicategory

/-- **The heart of the opening bridge**: G1's and the generator's openings of the prefix agree, from the three pieces
`lem_left_opening_m_move` (`g1M_eq`), `lem_left_opening_c5_move` (`c5Move_eq`), `lem_left_opening_three_strand` (`connHead_eq`)
by bookkeeping: `g1Head_hom`, `lowerTriangleOpen_hom`, the cancellation of the naturality of `a•` at `(U_R, M, U)` against its
inverse, and three interchanges of the `C`-cells with the `M`-cells. -/
theorem openingPref_eq : openingPrefG1 d M = openingPrefG4 d M := by
  ext
  simp only [openingPrefG1, openingPrefG4, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  rw [g1Head_hom, connHead_eq, lowerTriangleOpen_hom, g1M_eq]
  simp only [srcBottomPast, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
    comp_whiskerRight]
  -- F1: the naturality of `a•` at `(U_R, M, U)` moved past the `C`-cells
  calc _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (d.coevDual ≫ d.coev) ◁ (mOut d M ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ blk d)) ⊗≫
        ((d.coevDual ≫ cPre d) ◁ ((assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).hom ▷ blk d) ≫
          cMove d ▷ ((assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual)) ≫ blk d) ≫
          gEnd d ◁ ((assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d)) ⊗≫
        gEnd d ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (ltoTail d).hom) ⊗≫
        gEnd d ◁ (mIn d M ▷ tailU d) ⊗≫
        𝟙 (prefixEnd d M) := by
        simp only [mOut, mIn, cMove, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom,
          whiskerLeftIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (d.coevDual ≫ d.coev) ◁ (mOut d M ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ blk d)) ⊗≫
        (cMove d ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual) ≫ blk d) ≫
          gEnd d ◁ ((assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).hom ▷ blk d) ≫
          gEnd d ◁ ((assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).inv ▷ blk d)) ⊗≫
        gEnd d ◁ ((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ◁ (ltoTail d).hom) ⊗≫
        gEnd d ◁ (mIn d M ▷ tailU d) ⊗≫
        𝟙 (prefixEnd d M) := by
        rw [whisker_exchange_assoc]
    -- F3: the cancellation, and `ltoTail` moved before the `M`- and `C`-cells
    _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (((d.coevDual ≫ d.coev) ◁ mOut d M ⊗≫ cMove d ▷ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ▷ (assocInv (A ⊗ d.dual) A d.dual ≫ blk d) ≫
          (gEnd d ≫ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ◁ (ltoTail d).hom) ⊗≫
        gEnd d ◁ (mIn d M ▷ tailU d) ⊗≫
        𝟙 (prefixEnd d M) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id,
          comp_whiskerRight, whiskerLeft_hom_inv_whiskerRight_assoc]
        bicategory
    _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (((d.coevDual ≫ d.coev) ≫ (M ⊗ₘ 𝟙 d.dual) ≫ lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁
            (ltoTail d).hom ≫
          ((d.coevDual ≫ d.coev) ◁ mOut d M ⊗≫ cMove d ▷ (𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ▷ (assoc A d.dual (A ⊗ d.dual) ≫ tailU d)) ⊗≫
        gEnd d ◁ (mIn d M ▷ tailU d) ⊗≫
        𝟙 (prefixEnd d M) := by
        rw [← whisker_exchange]
    -- F5: `X_M` past `a` moved before the `C`-cells
    _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) ◁
          ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁ (ltoTail d).hom) ⊗≫
        (d.coevDual ≫ d.coev) ◁ (mOut d M ▷ (assoc A d.dual (A ⊗ d.dual) ≫ tailU d)) ⊗≫
        (cMove d ▷ (((𝟙 (A ⊗ d.dual) ⊗ₘ (M ⊗ₘ 𝟙 d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫ tailU d) ≫ gEnd d ◁ (mIn d M ▷ tailU d)) ⊗≫
        𝟙 (prefixEnd d M) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) ◁
          ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁ (ltoTail d).hom) ⊗≫
        (d.coevDual ≫ d.coev) ◁ (mOut d M ▷ (assoc A d.dual (A ⊗ d.dual) ≫ tailU d)) ⊗≫
        ((d.coevDual ≫ cPre d) ◁ (mIn d M ▷ tailU d) ≫
          cMove d ▷ ((assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual)))) ≫ tailU d)) ⊗≫
        𝟙 (prefixEnd d M) := by
        rw [← whisker_exchange]
    -- F7: the `C`-cells as `cMove ▷ a`, then `lem_left_opening_c5_move`
    _ = 𝟙 (prefix0 d M) ⊗≫
        (d.coevDual ≫ d.coev) ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (lto₁ d).hom) ⊗≫
        (d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) ◁
          ((lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual))) ◁ (ltoTail d).hom) ⊗≫
        (d.coevDual ≫ d.coev) ◁ (mOut d M ▷ (assoc A d.dual (A ⊗ d.dual) ≫ tailU d)) ⊗≫
        (d.coevDual ≫ cPre d) ◁ (mIn d M ▷ tailU d) ⊗≫
        (cMove d ▷ assoc A d.dual (A ⊗ d.dual) ⊗≫
            𝟙 (runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual))) ▷
          ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫ tailU d) ⊗≫
        𝟙 (prefixEnd d M) := by
        simp only [bicategoricalComp, Category.assoc, Category.id_comp, Category.comp_id,
          comp_whiskerRight]
        bicategory
    _ = _ := by
        rw [cMove_whiskerRight]
        simp only [mOut, mIn, bicategoricalComp,
          Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp, comp_whiskerRight]
        bicategory

end Prefix

/-! ### The bookkeeping: both sides of the bridge in the normal form `Q ◁ splitD ; Q ◁ (prefix0 ◁ openRest) ; W₊ ◁ (X ▷ restEv)` -/

/-- `Q` as a word (`d.dsh.obj P` unfolded, `dsh_obj`). -/
abbrev qWord : unitObj B ⟶ unitObj B := d.evDual ≫ (braid d.dual A ≫ ((P ⊗ₘ 𝟙 d.dual) ≫ d.coevDual))

/-- The rest of `S` after the first triangle, with `T*_A` and the `T_A` after `N` as blocks. -/
abbrev restBlk : A ⊗ d.dual ⟶ unitObj B :=
  (d.TStar ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev

/-- The rest of `⟨M ⊙ T ⊙ N⟩` after the first triangle: no `T*_A`, no `T_A` after `N`. -/
abbrev rest0 : A ⊗ d.dual ⟶ unitObj B := (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev

/-- The rest of `W'` after its three-strand block: `T*_A` and the `T_A` after `N` as events. -/
abbrev restEv : A ⊗ d.dual ⟶ unitObj B :=
  (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual) ≫
    (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫ braid A d.dual ≫ d.ev

/-- `S` with the block `X_{T ⊙ T*}` split by the tensorator (the first piece of `pentLSOpen`). -/
def splitD : pentLS d M N P ≅ d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ restBlk d N :=
  whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
    (whiskerRightIso (tensorRightComp d.T d.TStar d.dual).symm
      ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))) ≪⊗≫ Iso.refl _

/-- The two blocks opened into events (`upperTriangleOpen`, `lowerTriangleOpen`), the rest of `pentLSOpen`. -/
def openRest : restBlk d N ≅ restEv d N :=
  whiskerRightIso (upperTriangleOpen d d.dual) ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≪⊗≫
    whiskerLeftIso ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
        (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual))
      (whiskerRightIso (lowerTriangleOpen d d.dual) (braid A d.dual ≫ d.ev)) ≪⊗≫ Iso.refl _

/-- `openingPrefG4` is `lowerTriangleOpen` on `X_T` followed by `openingPrefG4'`. -/
theorem openingPrefG4_eq :
    openingPrefG4 d M =
      Iso.refl _ ≪⊗≫ whiskerLeftIso (d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) (lowerTriangleOpen d d.dual) ≪⊗≫
        openingPrefG4' d M := by
  ext
  simp only [openingPrefG4, openingPrefG4', bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- (hR'') `pre` in its own order: split `X_{T ⊙ T*}`, `lowerTriangleOpen`, open the two other triangles, then
`srcBottomPast`, `srcEmptyPast`, `pairAssembly` on the prefix. -/
theorem pentLPre_eq_nf'' :
    pentLPre d M N P =
      (qWord d P ◁ (splitD d M N P).hom) ⊗≫
        (pentLWplus d M N P ◁ ((d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) ◁
          ((lowerTriangleOpen d d.dual).hom ▷ restBlk d N))) ⊗≫
        (pentLWplus d M N P ◁ ((d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ltoTgt d) ◁ (openRest d N).hom)) ⊗≫
        (pentLWplus d M N P ◁ ((openingPrefG4' d M).hom ▷ restEv d N)) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
  simp only [pentLPre, pentLA4Open, pentLSOpen, pentLPreStep1, pentLPreStep2, openingPrefG4', splitD, openRest,
    bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, eqToIso.hom, Category.assoc, Category.id_comp, Category.comp_id]
  erw [show eqToHom (d.dsh_obj P) = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp]
  bicategory

/-- The removal of the `T_A` after `N` (the inverse of the third piece of `pentLIota`): `X_N ⊙ X_T ⊙ b ⊙ E ≅ X_N ⊙ b ⊙ E`. -/
def rmT : (N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev ≅ rest0 d N :=
  whiskerLeftIso (N ⊗ₘ 𝟙 d.dual)
    (whiskerRightIso (triangleTensor d).symm (braid A d.dual ≫ d.ev) ≪≫ λ_ (braid A d.dual ≫ d.ev))

/-- The removal of `T*_A ⊗ U` in front of `rest0` (`triangleStarTensor⁻¹`, `l°`). -/
def rmTs : (d.TStar ⊗ₘ 𝟙 d.dual) ≫ rest0 d N ≅ rest0 d N :=
  whiskerRightIso (triangleStarTensor d).symm (rest0 d N) ≪≫ λ_ (rest0 d N)

/-- `X_{T ⊙ T*}` split by the tensorator on the word without the `T_A` after `N`. -/
def splitD' : d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ≫ rest0 d N ≅
    d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual) ≫ rest0 d N :=
  whiskerLeftIso d.coev (whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
    (whiskerRightIso (tensorRightComp d.T d.TStar d.dual).symm (rest0 d N))) ≪⊗≫ Iso.refl _

/-- `conn`'s two insertion pieces read on `rest0`: `T*_A` inserted and opened as `(E*_b, C*_a)`, `T_A` inserted after `N` and
opened as `(C_c, E_d)`: `rest0 ≅ restEv`. -/
def tailIns : rest0 d N ≅ restEv d N :=
  whiskerRightIso ((λ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫
      whiskerRightIso (triangleStarTensor d ≪≫ upperTriangleOpen d d.dual) (N ⊗ₘ 𝟙 d.dual))
    (braid A d.dual ≫ d.ev) ≪⊗≫
  whiskerLeftIso ((𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
      (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual))
    ((λ_ (braid A d.dual ≫ d.ev)).symm ≪≫
      whiskerRightIso (triangleTensor d ≪≫ lowerTriangleOpen d d.dual) (braid A d.dual ≫ d.ev)) ≪⊗≫
  Iso.refl _

/-- The target of `upperTriangleOpen d A*`: `T*_A` as the events `(E*_b, C*_a)`. -/
abbrev utoTgt : A ⊗ d.dual ⟶ A ⊗ d.dual :=
  (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual))

/-- Removing the `T_A` after `N` and reinserting it cancels: `rmT ; (X_N ◁ (l°⁻¹ ; triangleTensor ▷ _ ; X)) = X_N ◁ X`. -/
theorem rmT_hom_comp {Z : A ⊗ d.dual ⟶ A ⊗ d.dual}
    (X : (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev ⟶ Z ≫ braid A d.dual ≫ d.ev) :
    (rmT d N).hom ≫ (N ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (braid A d.dual ≫ d.ev)).inv ≫
        (triangleTensor d).hom ▷ (braid A d.dual ≫ d.ev) ≫ X) =
      (N ⊗ₘ 𝟙 d.dual) ◁ X := by
  simp only [rmT, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, ← whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]

/-- Removing the two triangles and reinserting them opened is opening them: `rmT ; rmTs ; tailIns = openRest` (the
removal and the insertion of each triangle cancel; `T*_A`'s opening passes the insertion of `T_A` by the interchange law). -/
theorem rm_tailIns :
    ((d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom) ≫ (rmTs d N).hom ≫ (tailIns d N).hom = (openRest d N).hom := by
  calc _ = (d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫
        ((triangleStarTensor d).inv ≫ (triangleStarTensor d).hom) ▷ rest0 d N ≫
        (upperTriangleOpen d d.dual).hom ▷ rest0 d N ≫
        utoTgt d ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (braid A d.dual ≫ d.ev)).inv ≫
          (triangleTensor d).hom ▷ (braid A d.dual ≫ d.ev) ≫
          (lowerTriangleOpen d d.dual).hom ▷ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (restEv d N) := by
        simp only [rmTs, tailIns, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id]
        bicategory
    _ = (d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫ (upperTriangleOpen d d.dual).hom ▷ rest0 d N ≫
        utoTgt d ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (braid A d.dual ≫ d.ev)).inv ≫
          (triangleTensor d).hom ▷ (braid A d.dual ≫ d.ev) ≫
          (lowerTriangleOpen d d.dual).hom ▷ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (restEv d N) := by
        rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    _ = (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≫
        utoTgt d ◁ ((rmT d N).hom ≫ (N ⊗ₘ 𝟙 d.dual) ◁ ((λ_ (braid A d.dual ≫ d.ev)).inv ≫
          (triangleTensor d).hom ▷ (braid A d.dual ≫ d.ev) ≫
          (lowerTriangleOpen d d.dual).hom ▷ (braid A d.dual ≫ d.ev))) ⊗≫ 𝟙 (restEv d N) := by
        simp only [bicategoricalComp, Category.comp_id]
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
    _ = (upperTriangleOpen d d.dual).hom ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≫
        utoTgt d ◁ ((N ⊗ₘ 𝟙 d.dual) ◁ ((lowerTriangleOpen d d.dual).hom ▷ (braid A d.dual ≫ d.ev))) ⊗≫
          𝟙 (restEv d N) := by
        rw [rmT_hom_comp]
    _ = _ := by
        simp only [openRest, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Category.comp_id]
        bicategory

/-- (L1) `ι⁻¹ ; kappaHead`: the first piece of `ι` and the first two tensorators of `(k1)` cancel; what remains is the
removal of the `T_A` after `N`, the splitting of `X_{T ⊙ T*}`, the removal of `T*_A ⊗ U` (`tStar_insert_inv`) and
`g1Head` on the prefix. -/
theorem iota_inv_kappaHead :
    (pentLIota d M N P).inv ≫ (kappaHead d M N).hom =
      𝟙 (pentLS d M N P) ⊗≫ ((d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual)) ◁ (rmT d N).hom) ⊗≫
        (splitD' d M N).hom ⊗≫ ((d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ◁ (rmTs d N).hom) ⊗≫
        ((g1Head d M).hom ▷ rest0 d N) ⊗≫
        𝟙 (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N)) := by
  rw [kappaHead_hom_eq]
  simp only [pentLIota, kappaHeadD, kA1, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, Iso.inv_hom_id_assoc, tStar_insert_inv, Category.assoc, Category.id_comp, Category.comp_id]
  calc _ = 𝟙 (pentLS d M N P) ⊗≫ ((d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual)) ◁ (rmT d N).hom) ⊗≫
        (splitD' d M N).hom ⊗≫ ((d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)) ◁ (rmTs d N).hom) ⊗≫
        (d.coev ◁ (((M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.T N d.dual).hom ≫ (tensorRightComp M (d.T ≫ N) d.dual).hom ≫
          (tensorRightComp M (d.T ≫ N) d.dual).inv ≫ (M ⊗ₘ 𝟙 d.dual) ◁ (tensorRightComp d.T N d.dual).inv) ▷
            (braid A d.dual ≫ d.ev))) ⊗≫
        ((g1Head d M).hom ▷ rest0 d N) ⊗≫
        𝟙 (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N)) := by
        simp only [rmT, rmTs, splitD', g1Head, triangleFivefold, tensorRightFivefold, bicategoricalIsoComp,
          bicategoricalComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Category.assoc, Category.id_comp, Category.comp_id]
        bicategory
    _ = _ := by
        rw [Iso.hom_inv_id_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, whiskerLeft_id]
        bicategory

/-- (hL') The left side of the bridge in its own order: remove the `T_A` after `N`, split `X_{T ⊙ T*}`, remove `T*_A ⊗ U`,
G1's opening of the prefix, then `conn`'s insertions on the rest. -/
theorem lhs_eq_nf' :
    (qWord d P ◁ (pentLIota d M N P).inv) ≫ pre0 d M N P ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
          (((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) =
      𝟙 (qWord d P ≫ pentLS d M N P) ⊗≫
        (qWord d P ◁ ((d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual)) ◁ (rmT d N).hom)) ⊗≫
        (qWord d P ◁ (splitD' d M N).hom) ⊗≫
        (pentLWplus d M N P ◁ (prefix0 d M ◁ (rmTs d N).hom)) ⊗≫
        (pentLWplus d M N P ◁ ((openingPrefG1 d M).hom ▷ rest0 d N)) ⊗≫
        (pentLWplus d M N P ◁ (prefixEnd d M ◁ (tailIns d N).hom)) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
  simp only [pre0, bicategoricalComp]
  erw [show eqToHom (d.dsh_obj P) = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp]
  dsimp only [pentLQplus, dsh_obj]
  simp only [Category.assoc]
  erw [← whiskerLeft_comp_assoc, iota_inv_kappaHead, slotAssemblyL_hom]
  simp only [conn, openingPrefG1, tailIns, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- `C*_2 ⊙ C_1 ⊙ X_M`, the prefix before `X_T`. -/
abbrev pfx : A ⊗ d.dual ⟶ A ⊗ d.dual := d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)

/-- The generator's opening of the prefix as one cell on `pfx ⊙ X_T`: `lowerTriangleOpen` on `X_T`, then `openingPrefG4'`. -/
def openG4X : pfx d M ≫ (d.T ⊗ₘ 𝟙 d.dual) ⟶ prefixEnd d M :=
  pfx d M ◁ (lowerTriangleOpen d d.dual).hom ⊗≫ (openingPrefG4' d M).hom

/-- **`lem_left_composite_opening_bridge`** (region (F11) of Figure 7.2 with the identification of `pre⁰` and `pre`; steps 2 and 4,
first half, of `lem_left_composite_straightening_bridge`): `(Q ◁ ι⁻¹) ; pre⁰ ; (W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) = pre` as 2-cells
`A4 = Q ⊙ S ⟶ 𝔚_A(Z₀)` of `B(I, I)`, `Z₀ = C*_2 ⊙ C_5`. Proof. REDUCTION TO THE PREFIX: the first piece of `ι` (the two tensorators
splitting `X_{M ⊙ (T ⊙ N)}`) is literally the beginning of `(k1)`, so `ι⁻¹ ; kappaHead` is the removal of the `T_A` after `N`
(`triangleTensor⁻¹`, `r°`), the undoing of the insertion of `T*_A` inside `X_{T ⊙ T*}`, the five-fold splitting of `X_T`, `(k2a)`,
`(k2b)`, `lunitInvTensor`, `(k2c)`, `k6`, `unitBlockMerge`; by the naturality of the tensorator in its second argument and its right
unit axiom (`tStar_insert_split`), undoing that insertion is splitting `X_{T ⊙ T*}` by the tensorator (the first piece of `pentLSOpen`)
and killing `X_{T*}` by `triangleStarTensor⁻¹`, `r°`. The removal cells and `conn`'s insertions act on segments disjoint from every
other cell, as do the openings `upperTriangleOpen`, `lowerTriangleOpen` of `pentLSOpen`: by the interchange law they move to the end,
where removal ; insertion and opening ; closing are identities. What remains is an identity of two isomorphisms
`C*_2 ⊙ C_1 ⊙ X_M ⊙ X_T ≅ R• ⊙ ((C*_2 ⊙ C_5) ⊗ C_1) ⊙ a ⊙ (U ⊗ (U ⊗ X_M)) ⊙ (U ⊗ (a• ⊙ (E_6 ⊗ U) ⊙ L_{A*}))` of 1-cells
`A ⊗ A* ⟶ A ⊗ A*`, whiskered by the rest: G1's opening against the generator's. THE M-MOVE: `(k2a) ; lunitInvTensor` against
`lunitInvTensor ; lunitInvNaturality (X_M) ; a•-naturality` by the modification axiom of Stay's `λ` for `L•` (the `IsModif` calculus of
`ModificationAxioms`); `(k2b) ; k6` against `k6 ; blockInterchange C_5 (M ⊗ U)` with `tensorIdLeft` and the naturality of `a`
(`srcBottomPast`) by the associativity axiom of `⊗` and the naturality of `a•`. THE `C_5`-MOVE AND THE ASSEMBLY: `(k2c) ;
unitBlockMerge ; u` against `srcEmptyPast C_1 C_5 ; pairAssembly C*_2 C_5 C_1` by the composition axiom of `R•` at `C*_2 ⊙ C_5`, the
pseudofunctor axioms of `⊗` and Stay's `ρ` for `R•`. THE THREE-STRAND BLOCK: `connHead` against the tail of `lowerTriangleOpen` with
`X_M` carried through: `connPent` and `pentVar₂Mirror` are two `a•`-forms of the pentagonator, `middleTwoUnitorMirror` is `μ` mirrored,
and the cells on `X_M` pass by the naturality of `a•`, `a` and the unit constraint. No braiding and no triangle 2-cell occurs after the
reduction: a finite coherence computation with the constraint cells of `⊗`, `a`, `a•`, `L•`, `R•`, the pentagonator and the 2-unitors.
In Lean: both sides to one `⊗≫` normal form in region lemmas (the reduction, the heart at the level of the prefix in three pieces, the
three-strand block). -/
theorem leftComposite_opening_bridge :
    (pentLQplus d M N P ◁ (pentLIota d M N P).inv) ≫ pre0 d M N P ≫
        (pentLWplus d M N P ◁ (runitInv (A ⊗ d.dual) ◁
          (((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ◁ (conn d M N P).hom))) =
      pentLPre d M N P := by
  refine (lhs_eq_nf' d M N P).trans ?_
  rw [pentLPre_eq_nf'', openingPref_eq, openingPrefG4_eq]
  -- the three exchanges: `rmT` past the tensorator split, `rm` past the opening of the prefix, `openRest` past `openingPrefG4'`
  calc _ = qWord d P ◁ (d.coev ◁ (M ⊗ₘ 𝟙 d.dual) ◁
          (((d.T ≫ d.TStar) ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫ (tensorRightComp d.T d.TStar d.dual).inv ▷ rest0 d N)) ⊗≫
        pentLWplus d M N P ◁ ((pfx d M ≫ (d.T ⊗ₘ 𝟙 d.dual)) ◁ (rmTs d N).hom ≫ openG4X d M ▷ rest0 d N) ⊗≫
        pentLWplus d M N P ◁ (prefixEnd d M ◁ (tailIns d N).hom) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
        simp only [splitD', openG4X, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
        bicategory
    _ = qWord d P ◁ (d.coev ◁ (M ⊗ₘ 𝟙 d.dual) ◁
          ((tensorRightComp d.T d.TStar d.dual).inv ▷ ((N ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≫
            ((d.T ⊗ₘ 𝟙 d.dual) ≫ (d.TStar ⊗ₘ 𝟙 d.dual)) ◁ (rmT d N).hom)) ⊗≫
        pentLWplus d M N P ◁ ((pfx d M ≫ (d.T ⊗ₘ 𝟙 d.dual)) ◁ (rmTs d N).hom ≫ openG4X d M ▷ rest0 d N) ⊗≫
        pentLWplus d M N P ◁ (prefixEnd d M ◁ (tailIns d N).hom) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
        rw [whisker_exchange (tensorRightComp d.T d.TStar d.dual).inv (rmT d N).hom]
    _ = qWord d P ◁ (splitD d M N P).hom ⊗≫
        pentLWplus d M N P ◁ ((pfx d M ≫ (d.T ⊗ₘ 𝟙 d.dual)) ◁ ((d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫ (rmTs d N).hom) ≫
          openG4X d M ▷ rest0 d N) ⊗≫
        pentLWplus d M N P ◁ (prefixEnd d M ◁ (tailIns d N).hom) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
        simp only [splitD, bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Category.comp_id, whiskerLeft_comp]
        bicategory
    _ = qWord d P ◁ (splitD d M N P).hom ⊗≫
        pentLWplus d M N P ◁ (openG4X d M ▷ restBlk d N ≫
          prefixEnd d M ◁ ((d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫ (rmTs d N).hom)) ⊗≫
        pentLWplus d M N P ◁ (prefixEnd d M ◁ (tailIns d N).hom) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
        rw [whisker_exchange (openG4X d M) ((d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫ (rmTs d N).hom)]
    _ = qWord d P ◁ (splitD d M N P).hom ⊗≫
        pentLWplus d M N P ◁ ((pfx d M ◁ (lowerTriangleOpen d d.dual).hom) ▷ restBlk d N) ⊗≫
        pentLWplus d M N P ◁ ((openingPrefG4' d M).hom ▷ restBlk d N ≫
          prefixEnd d M ◁ ((d.TStar ⊗ₘ 𝟙 d.dual) ◁ (rmT d N).hom ≫ (rmTs d N).hom ≫ (tailIns d N).hom)) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
        simp only [openG4X, bicategoricalComp, Category.assoc, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = qWord d P ◁ (splitD d M N P).hom ⊗≫
        pentLWplus d M N P ◁ ((pfx d M ◁ (lowerTriangleOpen d d.dual).hom) ▷ restBlk d N) ⊗≫
        pentLWplus d M N P ◁ ((d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ltoTgt d) ◁ (openRest d N).hom ≫
          (openingPrefG4' d M).hom ▷ restEv d N) ⊗≫
        𝟙 (pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ pentLWprime d M N P) := by
        rw [rm_tailIns, ← whisker_exchange (openingPrefG4' d M).hom (openRest d N).hom]
    _ = _ := by
        simp only [bicategoricalComp, Category.assoc, Category.comp_id, whiskerLeft_comp]
        bicategory

end TwoDualizableData

end Cattrace
