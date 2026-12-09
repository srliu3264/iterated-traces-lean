import Cattrace.Paper.LeftCompositeEqThreeFoldTwisting.Bridges

/-!
# The cells of the left opening bridge (`lem_left_composite_opening_bridge`, definitions part)

G1's reading of the first half of `lem_left_composite_straightening_bridge` (regions (F11) and the identification of the two openings,
its steps 2 and 4), split off on G4's designer's decision; the statement `leftComposite_opening_bridge` is in `OpeningBridge`,
`(Q ◁ ι⁻¹) ; pre⁰ ; (W₊ ◁ (R• ◁ ((Z₀ ⊗ C_1) ◁ conn))) = pre`, where

* `pre = pentLPre` is the generator's opening of `S` (`pentLSOpen`, `srcBottomPast`, `srcEmptyPast`, `pairAssembly`;
  `Cattrace.Paper.CompareThreeShadowsPentagonWords`), landing in the `A`-frame `𝔚_A(Z₀) = W₊ ⊙ R• ⊙ (Z₀ ⊗ C_1) ⊙ W'`;
* `pre⁰ = (Q ◁ kappaHead) ; u` is G1's opening: the first seven cells `(k1), (k2a), (k2b), lunitInvTensor, (k2c), k6,
  unitBlockMerge` of `kappaLower` (`ShadowDatum.kappaLower`, `Cattrace.Bicategory.Monoidal.ShadowRearrangement`) under `Q`,
  then the assembly `u = slotAssemblyL` of `lem_slot_generic_cells_decompose`, landing in G1's frame
  `𝔚⁰(Z₀) = W₊ ⊙ R• ⊙ (Z₀ ⊗ C_1) ⊙ W⁰` (`openFrameG1`);
* `conn : W⁰ ≅ W'` is the connecting constraint isomorphism of the two frames (`connHead` on the three-strand block, then
  the insertion of `T*_A` as the events `(E*_b, C*_a)` and of `T_A` after `N` as the events `(C_c, E_d)`).

This module holds the words and the cells (`openW0`, `openFrameG1`, `kappaHead`, `pre0`, `connPent`, `connHead`, `conn`), all
complete, and the proved helper `tStar_insert_split` with its inverse form; `lem_left_composite_straightening_core` (G4) states its
core against them. Names: `C_1` is the outer coevaluation of `S` (the `d.coev` of `(Z ⊗ C_1)`; `dR.coev` of `kappaLower`), `C_5` the
coevaluation of the first triangle `T_A` of `S` (`dS.coev`), `E_6` its evaluation, `C*_2` the sink of `Q = W₊ ⊙ C*_2`.
Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`); `≪⊗≫` inserts the associators and unitors of `B`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}
  (d : TwoDualizableData A) (M N P : A ⟶ A)

/-! ### The opening bridge: words -/

/-- `W⁰`: G1's reading of the rest of the word after the cells `(k1)-(k7)` of `kappaLower` (the source of
`kappaTail₈` after `L•_I ⊙ (C_5 ⊗ C_1)`), on the stack `(A ⊗ A*) ⊗ (A ⊗ A*)`: `a•`, `M` on the third strand, `a ⊗ 1`,
`E_6`, `R_A ⊗ 1`, `N`, `b`, `E_x`. -/
abbrev openW0 : (A ⊗ d.dual) ⊗ (A ⊗ d.dual) ⟶ unitObj B :=
  assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
    ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≫ (N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev

/-- G1's frame `𝔚⁰(Z) = W₊ ⊙ R•_{A⊗A*} ⊙ (Z ⊗ C_1) ⊙ W⁰`. -/
abbrev openFrameG1 (Z : A ⊗ d.dual ⟶ A ⊗ d.dual) : unitObj B ⟶ unitObj B :=
  pentLWplus d M N P ≫ runitInv (A ⊗ d.dual) ≫ (Z ⊗ₘ d.coev) ≫ openW0 d M N

/-! ### The opening bridge: cells -/

/-- The first seven cells of `kappaLower (lowerDatum d) (lowerDatum d) M N`: `(k1)`, `(k2a) = k2`, `(k2b) = k3`,
`lunitInvTensor`, `(k2c) = k5`, `k6`, `unitBlockMerge` (the node's `(k1) ; (k2)`), ending at `L•_I ⊙ (C_5 ⊗ C_1) ⊙ W⁰`. -/
def kappaHead : d.sh.obj (M ≫ (d.T ≫ N)) ≅
    lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N) :=
  eqToIso (ShadowDatum.shadowFunctor_lower_obj (lowerDatum d) (M ≫ ((lowerDatum d).T ≫ N))) ≪⊗≫
    whiskerLeftIso (lowerDatum d).coev
      (whiskerRightIso (ShadowDatum.k1 (lowerDatum d) (lowerDatum d) M N)
        (braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫
    whiskerLeftIso (lowerDatum d).coev (whiskerRightIso (ShadowDatum.k2 (lowerDatum d) M)
      ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫
    whiskerLeftIso (lowerDatum d).coev (whiskerLeftIso (lunitInv A ⊗ₘ 𝟙 (lowerDatum d).dual)
      (whiskerRightIso (ShadowDatum.k3 (lowerDatum d) (lowerDatum d) M)
        ((assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ≪⊗≫
    whiskerLeftIso (lowerDatum d).coev (whiskerRightIso (lunitInvTensor A (lowerDatum d).dual)
      ((((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev)) ≪⊗≫
    whiskerRightIso (ShadowDatum.k5 (lowerDatum d))
      (assocInv (unitObj B) A (lowerDatum d).dual ≫ (((lowerDatum d).coev ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ (lowerDatum d).coev)
      (whiskerRightIso (ShadowDatum.k6 (lowerDatum d) (lowerDatum d))
        (((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
          (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerRightIso (unitBlockMerge (lowerDatum d).coev (lowerDatum d).coev)
      (assocInv (A ⊗ (lowerDatum d).dual) A (lowerDatum d).dual ≫
        ((𝟙 (A ⊗ (lowerDatum d).dual) ⊗ₘ M) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (assoc A (lowerDatum d).dual A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        ((𝟙 A ⊗ₘ (lowerDatum d).ev) ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ (runit A ⊗ₘ 𝟙 (lowerDatum d).dual) ≫
        (N ⊗ₘ 𝟙 (lowerDatum d).dual) ≫ braid A (lowerDatum d).dual ≫ (lowerDatum d).ev))

/-- `pre⁰ : Q ⊙ ⟨M ⊙ T ⊙ N⟩ ⟶ 𝔚⁰(C*_2 ⊙ C_5)`: `kappaHead` under `Q`, then the assembly `u = slotAssemblyL` of `C*_2 ⊙ C_5`
under `C_1` (`υ_I` on the adjoint inverses, the pseudonaturality of `R•` at `C*_2`, the tensorator, `1 ⊗ l°_{C_1}`). -/
noncomputable def pre0 : pentLQplus d M N P ≫ d.sh.obj (M ≫ (d.T ≫ N)) ⟶ openFrameG1 d M N P (d.coevDual ≫ d.coev) :=
  (pentLQplus d M N P ◁ (kappaHead d M N).hom) ≫
    (eqToHom (d.dsh_obj P) ▷ (lunitInv (unitObj B) ≫ ((d.coev ⊗ₘ d.coev) ≫ openW0 d M N))) ⊗≫
    (pentLWplus d M N P ◁ (slotAssemblyL d.coev (openW0 d M N) d.coevDual d.coev).hom)

/-- The pentagonator `π_{A,A*,A,A*}` in the `a•`-form the two frames need:
`a•_{A,A*,A⊗A*} ⊙ a•_{A⊗A*,A,A*} ⊙ (a_{A,A*,A} ⊗ U) ≅ (U_A ⊗ a•_{A*,A,A*}) ⊙ a•_{A,A*⊗A,A*}`, by the unit of `a` at
`(A, A*⊗A, A*)`, the unit of `U_A ⊗ a_{A*,A,A*}`, `π`, and the counits of `a` at `(A⊗A*, A, A*)`, `(A, A*, A⊗A*)`. -/
def connPent :
    assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≅
      (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual :=
  Iso.refl _ ≪⊗≫
  whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual))
    (assocUnit A (d.dual ⊗ A) d.dual) ≪⊗≫
  whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
      assoc A (d.dual ⊗ A) d.dual)
    (whiskerRightIso (whiskerLeftEquivUnit A (assocUnit d.dual A d.dual)) (assocInv A (d.dual ⊗ A) d.dual)) ≪⊗≫
  whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual) ≫ assocInv (A ⊗ d.dual) A d.dual)
    (whiskerRightIso (pentagonator A d.dual A d.dual)
      ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual)) ≪⊗≫
  whiskerLeftIso (assocInv A d.dual (A ⊗ d.dual))
    (whiskerRightIso (assocCounit (A ⊗ d.dual) A d.dual)
      (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual)) ≪⊗≫
  whiskerRightIso (assocCounit A d.dual (A ⊗ d.dual))
    ((𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ assocInv A (d.dual ⊗ A) d.dual) ≪⊗≫
  Iso.refl _

/-- `connHead`: the three-strand block of `W⁰` read as that of `W'`:
`a•_{R,A,A*} ⊙ ((U_R ⊗ M) ⊗ U) ⊙ (a ⊗ U) ⊙ ((U_A ⊗ E_6) ⊗ U) ⊙ (R_A ⊗ U) ≅
 a_{A,A*,R} ⊙ (U_A ⊗ (U_{A*} ⊗ (M ⊗ U))) ⊙ (U_A ⊗ (a• ⊙ (E_6 ⊗ U) ⊙ L_{A*}))` (`R = A ⊗ A*`): the naturality of `a•` at
`(U_R, M, U)`, the unit constraint and the naturality of `a` at `(U_A, U_{A*}, M ⊗ U)` with the unit of `a`, `connPent`,
the naturality of `a•` at `(U_A, E_6, U)`, the middle 2-unitor `μ_{A,A*}` with the counit of `a_{A,I,A*}`, and the
tensorator merging the three `U_A ⊗ −` factors. -/
def connHead :
    assocInv (A ⊗ d.dual) A d.dual ≫ ((𝟙 (A ⊗ d.dual) ⊗ₘ M) ⊗ₘ 𝟙 d.dual) ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫
        ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual) ≅
      assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
        (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) :=
  -- c1: `a• ; ((U_R ⊗ M) ⊗ U) ≅ (U_R ⊗ (M ⊗ U)) ; a•`
  Iso.refl _ ≪⊗≫
  whiskerRightIso (assocInvNat (𝟙 (A ⊗ d.dual)) M (𝟙 d.dual)).symm
    ((assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual)) ≪⊗≫
  -- c2: `U_R ⊗ X ≅ (U_A ⊗ U_{A*}) ⊗ X ≅ a ; (U_A ⊗ (U_{A*} ⊗ X)) ; a•`
  whiskerRightIso
    ((tensorIdLeft A d.dual (M ⊗ₘ 𝟙 d.dual)).symm ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso _ (assocUnit A d.dual (A ⊗ d.dual)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocNat (𝟙 A) (𝟙 d.dual) (M ⊗ₘ 𝟙 d.dual)) (assocInv A d.dual (A ⊗ d.dual)))
    (assocInv (A ⊗ d.dual) A d.dual ≫ (assoc A d.dual A ⊗ₘ 𝟙 d.dual) ≫ ((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫
      (runit A ⊗ₘ 𝟙 d.dual)) ≪⊗≫
  -- c3: the pentagonator in `a•`-form
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))
    (whiskerRightIso (connPent d) (((𝟙 A ⊗ₘ d.ev) ⊗ₘ 𝟙 d.dual) ≫ (runit A ⊗ₘ 𝟙 d.dual))) ≪⊗≫
  -- c4: `a•_{A,A*⊗A,A*} ; ((U_A ⊗ E_6) ⊗ U) ≅ (U_A ⊗ (E_6 ⊗ U)) ; a•_{A,I,A*}`
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ assocInv d.dual A d.dual))
    (whiskerRightIso (assocInvNat (𝟙 A) d.ev (𝟙 d.dual)).symm (runit A ⊗ₘ 𝟙 d.dual)) ≪⊗≫
  -- c5: `a•_{A,I,A*} ; (R_A ⊗ U) ≅ a• ; a ; (U_A ⊗ L_{A*}) ≅ U_A ⊗ L_{A*}`
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ assocInv d.dual A d.dual) ≫ (𝟙 A ⊗ₘ (d.ev ⊗ₘ 𝟙 d.dual)))
    (whiskerLeftIso (assocInv A (unitObj B) d.dual) (middleTwoUnitor A d.dual) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (assocCounit A (unitObj B) d.dual) (𝟙 A ⊗ₘ lunit d.dual) ≪≫ λ_ _) ≪⊗≫
  -- merge: `(U_A ⊗ a•) ; (U_A ⊗ (E_6 ⊗ U)) ; (U_A ⊗ L_{A*}) ≅ U_A ⊗ (a• ; (E_6 ⊗ U) ; L_{A*})`
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))))
    (tensorLeftComp₃ A (assocInv d.dual A d.dual) (d.ev ⊗ₘ 𝟙 d.dual) (lunit d.dual)) ≪⊗≫
  Iso.refl _

/-- `conn : W⁰ ≅ W'`: `connHead` on the three-strand block, then `T*_A` inserted after it as the events `(E*_b, C*_a)`
(`triangleStarTensor`, `upperTriangleOpen`) and `T_A` after `N` as the events `(C_c, E_d)` (`triangleTensor`,
`lowerTriangleOpen`). -/
def conn : openW0 d M N ≅ pentLWprime d M N P :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (connHead d M) ((N ⊗ₘ 𝟙 d.dual) ≫ braid A d.dual ≫ d.ev) ≪⊗≫
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))
    (whiskerRightIso ((λ_ (N ⊗ₘ 𝟙 d.dual)).symm ≪≫
        whiskerRightIso (triangleStarTensor d ≪≫ upperTriangleOpen d d.dual) (N ⊗ₘ 𝟙 d.dual))
      (braid A d.dual ≫ d.ev)) ≪⊗≫
  whiskerLeftIso (assoc A d.dual (A ⊗ d.dual) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 d.dual))) ≫
      (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)) ≫
      (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
      (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫ (N ⊗ₘ 𝟙 d.dual))
    ((λ_ (braid A d.dual ≫ d.ev)).symm ≪≫
      whiskerRightIso (triangleTensor d ≪≫ lowerTriangleOpen d d.dual) (braid A d.dual ≫ d.ev)) ≪⊗≫
  Iso.refl _

/-! ### Region lemmas -/

/-- (R1a) Inserting `T*_A` inside the block `T_A ⊗ U` (the second piece of `pentLIota`) and then splitting the block
(`tensorRightComp`) equals splitting off a unit and creating `T*_A ⊗ U` there (`triangleStarTensor`): the naturality of
the tensorator in its second argument and its right unit axiom (`tensorRightComp_inv_unit_right`). -/
theorem tStar_insert_split :
    (tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).hom ≫
        (tensorRightComp d.T d.TStar d.dual).inv =
      (ρ_ (d.T ⊗ₘ 𝟙 d.dual)).inv ≫ (d.T ⊗ₘ 𝟙 d.dual) ◁ (triangleStarTensor d).hom := by
  simp only [tensorRightIso₁₁, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Iso.refl_hom, triangleStarTensor]
  rw [← map₂_mkHom_comp_id, Category.assoc, tensorRightComp_inv_natural_right, ← Category.assoc,
    tensorRightComp_inv_unit_right, Category.assoc, ← whiskerLeft_comp]

/-- (R1a') The inverse form: undoing the insertion of `T*_A` inside the block `T_A ⊗ U` is splitting the block, killing
`T*_A ⊗ U` by `triangleStarTensor⁻¹` and `r°`. -/
theorem tStar_insert_inv :
    (tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).inv =
      (tensorRightComp d.T d.TStar d.dual).inv ≫ (d.T ⊗ₘ 𝟙 d.dual) ◁ (triangleStarTensor d).inv ≫
        (ρ_ (d.T ⊗ₘ 𝟙 d.dual)).hom := by
  rw [← cancel_epi (tensorRightIso₁₁ ((ρ_ d.T).symm ≪≫ whiskerLeftIso d.T d.triangleStarIso) d.dual).hom,
    Iso.hom_inv_id, ← Category.assoc, tStar_insert_split, Category.assoc, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

end TwoDualizableData

end Cattrace
