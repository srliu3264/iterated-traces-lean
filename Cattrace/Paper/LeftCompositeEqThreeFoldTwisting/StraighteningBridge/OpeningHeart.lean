import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.StraighteningBridge.OpeningCells
import Cattrace.Paper.PairSwapStrandTransportDefs

/-!
# The cells of the heart of the left opening bridge (`def_left_opening_heart_cells`)

The identification of G1's opening `pre⁰` with the generator's opening `pre` (`lem_left_composite_opening_bridge`) reduces, after the
bookkeeping of the triangles, to an identity between two isomorphisms `prefix0 ≅ prefixEnd` of 1-cells `A ⊗ A* ⟶ A ⊗ A*`,
`prefix0 = C*_2 ⊙ C_1 ⊙ X_M ⊙ X_T` and `prefixEnd = R• ⊙ ((C*_2 ⊙ C_5) ⊗ C_1) ⊙ a ⊙ (U ⊗ (U ⊗ X_M)) ⊙ (U ⊗ (a• ⊙ (E_6 ⊗ U) ⊙ L_{A*}))`:
G1's opening `openingPrefG1` (the cells `(k1)`, `(k2a)`, `(k2b)`, `lunitInvTensor`, `(k2c)`, `k6`, `unitBlockMerge` of `kappaLower`, the
assembly `uPref` of `lem_slot_generic_cells_decompose`, and `connHead`) against the generator's `openingPrefG4` (`lowerTriangleOpen`,
`srcBottomPast`, `srcEmptyPast`, `pairAssembly`). This module holds the words and the cells, all complete: the cells of `kappaLower`
typed on `d` (`kA1`–`kA6`, `kappaHeadD`), the two openings, and the regroupings in which the heart splits into its three pieces
(`lem_left_opening_m_move`, `lem_left_opening_c5_move`, `lem_left_opening_three_strand`): `g1M` (G1's cells on `X_M ⊙ X_T`), `g1C` (on
`C_1 ⊙ L• ⊙ (C_5 ⊗ U)`), `lto₁` and `ltoTail` (the two halves of `lowerTriangleOpen`), `blk` (the three-strand block without `M`),
`openingPrefG4'` (the generator's opening after `lowerTriangleOpen`). No braiding and no triangle 2-cell occurs in any of them.
Names: `C_1` is the outer coevaluation of `S` (`d.coev` of `(Z ⊗ C_1)`), `C_5` the coevaluation of the first triangle `T_A` of `S`,
`E_6` its evaluation, `C*_2` the sink of `Q`; `R = A ⊗ A*`. Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-- The common source `C*_2 ⊙ C_1 ⊙ X_M ⊙ X_T`. -/
abbrev prefix0 : A ⊗ d.dual ⟶ A ⊗ d.dual :=
  d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual)

/-- The common target `R• ⊙ ((C*_2 ⊙ C_5) ⊗ C_1) ⊙ a_{A,A*,A⊗A*} ⊙ (U ⊗ (U ⊗ X_M)) ⊙ (U ⊗ (a• ⊙ (E_6 ⊗ U) ⊙ L_{A*}))`, the
`A`-frame's reading of the prefix (`pentLFrameA.obj Z₀` before `(N ⊗ U)`). -/
abbrev prefixEnd : A ⊗ d.dual ⟶ A ⊗ d.dual :=
  runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) ≫ assoc A d.dual (A ⊗ d.dual) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))

/-- The three-strand block of `W⁰` (G1's reading), as a 1-cell `(A ⊗ A*) ⊗ (A ⊗ A*) ⟶ A ⊗ A*`. -/
abbrev w0pref : (A ⊗ d.dual) ⊗ (A ⊗ d.dual) ⟶ A ⊗ d.dual :=
  assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
    ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)

/-- The five-fold splitting of `T_A ⊗ U` (the cell of `k1`, and the first piece of `lowerTriangleOpen`). -/
abbrev triangleFivefold : d.T ⊗ₘ 𝟙 d.dual ≅
    (lunitInv A ⊗ₘ 𝟙 d.dual) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
      ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) :=
  tensorRightFivefold (lunitInv A) (d.coev ⊗ₘ 𝟙 A) (assoc A d.dual A) (𝟙 A ⊗ₘ d.ev) (runit A) d.dual

/-- `(k2a)` of `kappaLower` at the lower datum, typed on `d`: the naturality of `L•` at `M` under `− ⊗ U`. -/
def kA2 : (M ⊗ₘ 𝟙 d.dual) ≫ (lunitInv A ⊗ₘ 𝟙 d.dual) ≅
    (lunitInv A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) :=
  ShadowDatum.k2 (lowerDatum d) M

/-- `(k2b)` of `kappaLower`, typed on `d`: the interchange of `C_5` and `M` under `− ⊗ U`. -/
def kA3 : ((𝟙 (unitObj B) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≅
    ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) :=
  ShadowDatum.k3 (lowerDatum d) (lowerDatum d) M

/-- `(k2c)` of `kappaLower`, the naturality of `L•` at `C_1`, typed on `d`. -/
def kA5 : d.coev ≫ lunitInv (A ⊗ d.dual) ≅ lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev) :=
  ShadowDatum.k5 (lowerDatum d)

/-- `k6` of `kappaLower`, the naturality of `a•` at `(C_5, U, U)` with the unit constraint, typed on `d`. -/
def kA6 : assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≅
    (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual :=
  ShadowDatum.k6 (lowerDatum d) (lowerDatum d)

/-- The assembly `u` of `lem_slot_generic_cells_decompose` without its suffix `Pi`: `C*_2 ⊙ L•_I ⊙ (C_5 ⊗ C_1) ≅
R•_{A⊗A*} ⊙ ((C*_2 ⊙ C_5) ⊗ C_1)` (`υ_I` on the adjoint inverses, the pseudonaturality of `R•` at `C*_2`, the tensorator
`χ⁻¹_{(C*_2,U_I),(C_5,C_1)}`, `1 ⊗ l°_{C_1}`); `slotAssemblyL C_1 Pi C*_2 C_5` is `uPref` whiskered by `Pi`. -/
def uPref : d.coevDual ≫ lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≅
    runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev) :=
  whiskerLeftIso d.coevDual (whiskerRightIso lunitInvIsoRunitInv (d.coev ⊗ₘ d.coev)) ≪⊗≫
    whiskerRightIso (runitInvNatIso d.coevDual) (d.coev ⊗ₘ d.coev) ≪⊗≫
    whiskerLeftIso (runitInv (A ⊗ d.dual))
      (((tensorFun B).mapComp (d.coevDual ×ₘ 𝟙 (unitObj B)) (d.coev ×ₘ d.coev)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Iso.refl (d.coevDual ≫ d.coev)) (λ_ d.coev)))

/-- The seven cells `(k1), (k2a), (k2b), lunitInvTensor, (k2c), k6, unitBlockMerge` of `kappaLower` at the level of the prefix
`C_1 ⊙ X_M ⊙ X_T`: `C_1 ⊙ X_M ⊙ X_T ≅ L•_I ⊙ (C_5 ⊗ C_1) ⊙ W⁰_pref` (`kappaHead` is this cell whiskered by `rest0`). -/
def g1Head : d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≅
    lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) ≫ w0pref d M :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) (triangleFivefold d) ≪⊗≫
  whiskerLeftIso d.coev (whiskerRightIso (kA2 d M)
    (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫
      (runit A ⊗ₘ 𝟙 d.dual))) ≪⊗≫
  whiskerLeftIso (d.coev ≫ (lunitInv A ⊗ₘ 𝟙 d.dual)) (whiskerRightIso (kA3 d M)
    ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual))) ≪⊗≫
  whiskerLeftIso d.coev (whiskerRightIso (lunitInvTensor A d.dual)
    (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
      ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual))) ≪⊗≫
  whiskerRightIso (kA5 d)
    (assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫
      (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)) ≪⊗≫
  whiskerLeftIso (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ d.coev)) (whiskerRightIso (kA6 d)
    (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫
      (runit A ⊗ₘ 𝟙 d.dual))) ≪⊗≫
  whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge d.coev d.coev) (w0pref d M)) ≪⊗≫
  Iso.refl _

/-- `(k1)` of `kappaLower` typed on `d`: the two tensorators splitting `X_{M ⊙ (T ⊙ N)}` into `X_M ⊙ X_T ⊙ X_N` and the five-fold
splitting of `X_T` (definitionally `ShadowDatum.k1 (lowerDatum d) (lowerDatum d) M N`). -/
def kA1 : (M ≫ (d.T ≫ N)) ⊗ₘ 𝟙 d.dual ≅
    (M ⊗ₘ 𝟙 d.dual) ≫ (lunitInv A ⊗ₘ 𝟙 d.dual) ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
      ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) :=
  ((tensorRightComp M (d.T ≫ N) d.dual).symm ≪≫
    whiskerLeftIso (M ⊗ₘ 𝟙 d.dual)
      ((tensorRightComp d.T N d.dual).symm ≪≫ whiskerRightIso (triangleFivefold d) (N ⊗ₘ 𝟙 d.dual))) ≪⊗≫
    Iso.refl _

/-- `kappaHead` written on `d` (its cells `kA2`, `kA3`, `kA5`, `kA6`, `triangleFivefold`, the words in `d.coev`, `d.dual`, `d.ev`,
`d.T`, the first factor `eqToIso (d.sh_obj _)`): definitionally equal to `kappaHead` (`kappaHead_hom_eq`), and the form in which the
proofs read it, since `simp` cannot see through the `lowerDatum` projections in implicit arguments. -/
def kappaHeadD : d.sh.obj (M ≫ (d.T ≫ N)) ≅ lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N) :=
  eqToIso (d.sh_obj (M ≫ (d.T ≫ N))) ≪⊗≫
    whiskerLeftIso d.coev
      (whiskerRightIso (kA1 d M N) (braid A d.dual ≫ d.ev)) ≪⊗≫
    whiskerLeftIso d.coev (whiskerRightIso (kA2 d M)
      (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫
        (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) ≪⊗≫
    whiskerLeftIso d.coev (whiskerLeftIso (lunitInv A ⊗ₘ 𝟙 d.dual)
      (whiskerRightIso (kA3 d M)
        ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫
          (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))) ≪⊗≫
    whiskerLeftIso d.coev (whiskerRightIso (lunitInvTensor A d.dual)
      (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev)) ≪⊗≫
    whiskerRightIso (kA5 d)
      (assocInv (unitObj B) A d.dual ≫ ((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫
        (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫
        (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ d.coev)
      (whiskerRightIso (kA6 d)
        (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫
          (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge d.coev d.coev)
      (assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev))

/-- G1's opening of the prefix: `g1Head` under `C*_2`, the assembly `uPref`, and `connHead` on the three-strand block. -/
def openingPrefG1 : prefix0 d M ≅ prefixEnd d M :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso d.coevDual (g1Head d M) ≪⊗≫
  whiskerRightIso (uPref d) (w0pref d M) ≪⊗≫
  whiskerLeftIso (runitInv (A ⊗ d.dual) ≫ ((d.coevDual ≫ d.coev) ⊗ₘ d.coev)) (connHead d M) ≪⊗≫
  Iso.refl _

/-- The generator's opening of the prefix (`pentLPre` without `Q`'s prefix and without the opening of the other triangles):
`lowerTriangleOpen` on `X_T`, `srcBottomPast` (`C_5` past `M`), `srcEmptyPast` (`C_5` past `C_1`), `pairAssembly`. -/
def openingPrefG4 : prefix0 d M ≅ prefixEnd d M :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual)) (lowerTriangleOpen d d.dual) ≪⊗≫
  whiskerLeftIso (d.coevDual ≫ d.coev) (whiskerRightIso (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual))
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≪⊗≫
  whiskerLeftIso d.coevDual (whiskerRightIso (srcEmptyPast d.coev d.coev)
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≪⊗≫
  whiskerRightIso (pairAssembly d.coevDual d.coev d.coev)
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≪⊗≫
  Iso.refl _

/-- The target of `lowerTriangleOpen d A*`: the first triangle as the events `(C_5, E_6)`. -/
abbrev ltoTgt : A ⊗ d.dual ⟶ A ⊗ d.dual :=
  (lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assoc A d.dual (A ⊗ d.dual)) ≫
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))

/-- The generator's opening of the prefix after `lowerTriangleOpen`: `srcBottomPast`, `srcEmptyPast`, `pairAssembly`. -/
def openingPrefG4' : d.coevDual ≫ d.coev ≫ (M ⊗ₘ 𝟙 d.dual) ≫ ltoTgt d ≅ prefixEnd d M :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (d.coevDual ≫ d.coev) (whiskerRightIso (srcBottomPast d.coev (M ⊗ₘ 𝟙 d.dual))
    (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≪⊗≫
  whiskerLeftIso d.coevDual (whiskerRightIso (srcEmptyPast d.coev d.coev)
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≪⊗≫
  whiskerRightIso (pairAssembly d.coevDual d.coev d.coev)
    ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual))) ≪⊗≫
  Iso.refl _

/-- The three-strand block without `M`: `(a_{A,A*,A} ⊗ U) ⊙ ((U_A ⊗ E_6) ⊗ U) ⊙ (R_A ⊗ U)`. -/
abbrev blk : ((A ⊗ d.dual) ⊗ A) ⊗ d.dual ⟶ A ⊗ d.dual :=
  (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)

/-- G1's cells on `X_M ⊙ X_T`: the five-fold splitting of `X_T`, `(k2a)` (`M` past `L•_A ⊗ U`), `(k2b)` (`M` past
`(C_5 ⊗ U_A) ⊗ U`), `lunitInvTensor`, `k6`: `X_M ⊙ X_T ≅ L•_R ⊙ (C_5 ⊗ U_R) ⊙ a•_{R,A,A*} ⊙ ((U_R ⊗ M) ⊗ U) ⊙ blk`. -/
def g1M : (M ⊗ₘ 𝟙 d.dual) ≫ (d.T ⊗ₘ 𝟙 d.dual) ≅
    lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫
      ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d :=
  whiskerLeftIso (M ⊗ₘ 𝟙 d.dual) (triangleFivefold d) ≪⊗≫
  whiskerRightIso (kA2 d M) (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ≪⊗≫
  whiskerLeftIso (lunitInv A ⊗ₘ 𝟙 d.dual) (whiskerRightIso (kA3 d M) (blk d)) ≪⊗≫
  whiskerRightIso (lunitInvTensor A d.dual)
    (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d) ≪⊗≫
  whiskerLeftIso (lunitInv (A ⊗ d.dual)) (whiskerRightIso (kA6 d) (((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ blk d)) ≪⊗≫
  Iso.refl _

/-- G1's cells on `C_1 ⊙ L•_R ⊙ (C_5 ⊗ U_R)`: `(k2c)` (`C_1` past `L•`) and `unitBlockMerge`: `≅ L•_I ⊙ (C_5 ⊗ C_1)`. -/
def g1C : d.coev ≫ lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≅
    lunitInv (unitObj B) ≫ (d.coev ⊗ₘ d.coev) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (kA5 d) (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≪⊗≫
  whiskerLeftIso (lunitInv (unitObj B)) (unitBlockMerge d.coev d.coev)

/-- The first three pieces of `lowerTriangleOpen d A*` (the five-fold splitting, `lunitInvTensor`, the `k6`-type cell):
`X_T ≅ L•_R ⊙ (C_5 ⊗ U_R) ⊙ a•_{R,A,A*} ⊙ blk`. -/
def lto₁ : d.T ⊗ₘ 𝟙 d.dual ≅
    lunitInv (A ⊗ d.dual) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ blk d :=
  triangleFivefold d ≪⊗≫
  whiskerRightIso (lunitInvTensor A d.dual) (((d.coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 d.dual) ≫ blk d) ≪⊗≫
  whiskerLeftIso (lunitInv (A ⊗ d.dual)) (whiskerRightIso (kA6 d) (blk d)) ≪⊗≫
  Iso.refl _

/-- The last four pieces of `lowerTriangleOpen d A*` (`pentVar₂Mirror`, the naturality of `a•` at `(U_A, E_6, U)`,
`middleTwoUnitorMirror⁻¹`, `tensorLeftComp₃`): `a•_{R,A,A*} ⊙ blk ≅ a_{A,A*,R} ⊙ (U_A ⊗ (a• ⊙ (E_6 ⊗ U) ⊙ L_{A*}))`. -/
def ltoTail : assocInv (A ⊗ d.dual) A d.dual ≫ blk d ≅
    assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (pentVar₂Mirror A d.dual A d.dual) (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)) ≪⊗≫
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A d.dual)
    (whiskerRightIso (assocInvNat (𝟙 A) d.ev (𝟙 d.dual)).symm (runit A ⊗ₘ 𝟙 d.dual))) ≪⊗≫
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual)) (whiskerLeftIso (𝟙 A ⊗ₘ assocInv d.dual A d.dual)
    (whiskerLeftIso (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)) (middleTwoUnitorMirror A d.dual).symm)) ≪⊗≫
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual))
    (tensorLeftComp₃ A (assocInv d.dual A d.dual) (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)) ≪⊗≫
  Iso.refl _

end TwoDualizableData

end Cattrace
