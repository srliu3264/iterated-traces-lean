import Cattrace.Bicategory.Monoidal.SlotUnitForms
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.Monoidal.TensorInterchangeUnit
import Cattrace.Bicategory.Monoidal.TensorInterchangeLeft
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# The jump vocabulary of the Ξ-stretch (`SlotUnitForms.Jump`)

The 1-cells, coherence words and hexagon merges in which the generated jumps of `def_3_fold_twisting_gamma1` (steps
g1sAStep13-18, gamma1JStep6-20) and G4's bricks `g1eASrcAcross1/2` are read, and the proved lemmas of the bundle jump.
Strands: `S : I → z₁ ⊗ z₂` the pair source, `w`/`u`/`t` the 0-cells crossed, `T` (or a word `Tw : Obj B`) the stacking.

* Vocabulary: `srcIns`, `srcTop`, `crossUnder`, `crossTop`, `crossBlock₂/₃/₄`, `crossBlock₂T/₃T/₄T`; the words
  `wCrossUnder`, `wCrossTop`, `wHexR`, `wBlock₂/₃/₄`, `wBlock₂T/₃T/₄T`; the merges `mergeTop₂/₃/₄`, `mergeUnder₂/₃/₄`
  (stacking by a word `Tw`), `mergeBlockTop₂`, defined literally as the generated steps' cells (`rebr … ≪≫ … (hexRVar₁
  …).symm …`), so that the identifications with `g1sAAux1`/`gamma1JAux1-3` and `g1sAAux2`/`gamma1JAux4-6` are `rfl`.
  Merge associativity (L2, `mergeTop_assoc`) is `SlotUnitForms.MergeAssoc`.
* The whiskered single jump: `jumpUnderCellL`, `tlComp₂₃_jumpUnderCell` (`U_W ⊗ −` on `jumpUnderCell t S` is the jump
  with each cell whiskered), with the tensorator lemmas `map₂_id_prod_comp/_rightUnitor_inv/_counit_inv/_associator_hom/
  _associator_inv/_whiskerLeft/_whiskerRight/_square/_merge` and the generic `iso_rightUnitor_inv_whiskerLeft_cancel`,
  `whiskerLeft_assoc_cancel`, `whiskerLeft_assocInv_exchange_cancel`.
* Structure cells as bookkeeping cells (`…_eq_rebr`), the round trips of the variations (V1), (V3)
  (`varSrcFirst_whiskerLeft_cancel`, `varSrcLast_whiskerRight_cancel`), and L1a: the syllepsis of a bundle
  `syllepsis_tensor_var₁ : syllepsis (u ⊗ t) Z = syllepsisVar₁Split u t Z` (through `bundleSyllepsisFrame_inv_eq`,
  `syllepsis_tensor_hom_eq`, `braidNat_id_tensor_eq`, `hexSVar₁_demate`, `hexSVarFirst_demate`, `hexRVar₁_demate`,
  `zigzag_repair`, `pass_counit`, `split_theta_eq`).

No `sorry`: `rebr` carries the two coherence sorries of `ThreeFoldBraidCompat.Words` into the merges' axioms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

noncomputable section

/-- The canonical insertion of a source `S : I → z₁ ⊗ z₂` at the bottom of the stacking `T`. -/
abbrev srcIns (T : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : T ⟶ z₁ ⊗ (z₂ ⊗ T) :=
  lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T

/-- The source `S` on top of the strand `w` (the generated `runitInv w ≫ (𝟙 w ⊗ₘ S)`). -/
abbrev srcTop (w : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) : w ⟶ w ⊗ (z₁ ⊗ z₂) := runitInv w ≫ (𝟙 w ⊗ₘ S)

/-- The single crossing `⟦(z₁ z₂) ▷ w⟧` with `T` above, as `jumpUnderStrand` leaves it. -/
abbrev crossUnder (z₁ z₂ w T : B) : z₁ ⊗ (z₂ ⊗ (w ⊗ T)) ⟶ w ⊗ (z₁ ⊗ (z₂ ⊗ T)) :=
  assocInv z₁ z₂ (w ⊗ T) ≫ assocInv (z₁ ⊗ z₂) w T ≫ (braid (z₁ ⊗ z₂) w ⊗ₘ 𝟙 T) ≫ assoc w (z₁ ⊗ z₂) T ≫
    (𝟙 w ⊗ₘ assoc z₁ z₂ T)

/-- The single crossing of the top strand, as `jumpUnderTop` leaves it. -/
abbrev crossTop (z₁ z₂ w : B) : z₁ ⊗ (z₂ ⊗ w) ⟶ w ⊗ (z₁ ⊗ z₂) := assocInv z₁ z₂ w ≫ braid (z₁ ⊗ z₂) w

/-- The block crossing `⟦Z ▷ (u t)⟧` of two top strands (the merged word's shape, γ₁'s `beta1^Z`). -/
abbrev crossBlock₂ (z₁ z₂ u t : B) : z₁ ⊗ (z₂ ⊗ (u ⊗ t)) ⟶ u ⊗ (t ⊗ (z₁ ⊗ z₂)) :=
  assocInv z₁ z₂ (u ⊗ t) ≫ (braid (z₁ ⊗ z₂) (u ⊗ t) ≫ assoc u t (z₁ ⊗ z₂))

/-- The block crossing `⟦Z ▷ (u t r)⟧` of three top strands, right-bracketed (γ₁'s word after Jumps 12). -/
abbrev crossBlock₃ (z₁ z₂ u t r : B) : z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ r))) ⟶ u ⊗ (t ⊗ (r ⊗ (z₁ ⊗ z₂))) :=
  assocInv z₁ z₂ (u ⊗ (t ⊗ r)) ≫ (braid (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) ≫
    (assoc u (t ⊗ r) (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ assoc t r (z₁ ⊗ z₂))))

/-- The block crossing `⟦Z ▷ (u t r q)⟧` of four top strands, right-bracketed (γ₁'s `beta1`). -/
abbrev crossBlock₄ (z₁ z₂ u t r q : B) : z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ (r ⊗ q)))) ⟶ u ⊗ (t ⊗ (r ⊗ (q ⊗ (z₁ ⊗ z₂)))) :=
  assocInv z₁ z₂ (u ⊗ (t ⊗ (r ⊗ q))) ≫ (braid (z₁ ⊗ z₂) (u ⊗ (t ⊗ (r ⊗ q))) ≫
    (assoc u (t ⊗ (r ⊗ q)) (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ (assoc t (r ⊗ q) (z₁ ⊗ z₂) ≫ (𝟙 t ⊗ₘ assoc r q (z₁ ⊗ z₂))))))

/-- The stacked block crossing `⟦Z ▷ (u t)⟧ ⊗ U_T` with the stacking `T` above (the slot's word after step 18, γ₁'s after
Jumps 18): associators down to `(Z ⊗ (u ⊗ t)) ⊗ T`, `b_{Z,u⊗t} ⊗ U_T`, associators back. -/
abbrev crossBlock₂T (z₁ z₂ u t T : B) : z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ T))) ⟶ u ⊗ (t ⊗ (z₁ ⊗ (z₂ ⊗ T))) :=
  (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t T)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) T) ≫
    ((braid (z₁ ⊗ z₂) (u ⊗ t) ⊗ₘ 𝟙 T) ≫ (assoc (u ⊗ t) (z₁ ⊗ z₂) T ≫
      (assoc u t ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ T)))))

/-- The stacked block crossing of three strands (γ₁'s word after Jumps 19). -/
abbrev crossBlock₃T (z₁ z₂ u t r T : B) : z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ (r ⊗ T)))) ⟶ u ⊗ (t ⊗ (r ⊗ (z₁ ⊗ (z₂ ⊗ T)))) :=
  (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 u ⊗ₘ assocInv t r T) ≫ assocInv u (t ⊗ r) T))) ≫
      assocInv z₁ z₂ ((u ⊗ (t ⊗ r)) ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) T) ≫
    ((braid (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) ⊗ₘ 𝟙 T) ≫ (assoc (u ⊗ (t ⊗ r)) (z₁ ⊗ z₂) T ≫
      (assoc u (t ⊗ r) ((z₁ ⊗ z₂) ⊗ T) ≫
        (𝟙 u ⊗ₘ (assoc t r ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 t ⊗ₘ (𝟙 r ⊗ₘ assoc z₁ z₂ T)))))))

/-- The stacked block crossing of four strands (γ₁'s `beta4`, the word after Jumps 20). -/
abbrev crossBlock₄T (z₁ z₂ u t r q T : B) :
    z₁ ⊗ (z₂ ⊗ (u ⊗ (t ⊗ (r ⊗ (q ⊗ T))))) ⟶ u ⊗ (t ⊗ (r ⊗ (q ⊗ (z₁ ⊗ (z₂ ⊗ T))))) :=
  (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ assocInv r q T) ≫ assocInv t (r ⊗ q) T)) ≫ assocInv u (t ⊗ (r ⊗ q)) T))) ≫
      assocInv z₁ z₂ ((u ⊗ (t ⊗ (r ⊗ q))) ⊗ T)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ (t ⊗ (r ⊗ q))) T) ≫
    ((braid (z₁ ⊗ z₂) (u ⊗ (t ⊗ (r ⊗ q))) ⊗ₘ 𝟙 T) ≫ (assoc (u ⊗ (t ⊗ (r ⊗ q))) (z₁ ⊗ z₂) T ≫
      (assoc u (t ⊗ (r ⊗ q)) ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 u ⊗ₘ (assoc t (r ⊗ q) ((z₁ ⊗ z₂) ⊗ T) ≫
        (𝟙 t ⊗ₘ (assoc r q ((z₁ ⊗ z₂) ⊗ T) ≫ (𝟙 r ⊗ₘ (𝟙 q ⊗ₘ assoc z₁ z₂ T)))))))))

/-! ### The generated coherence words
The `Word`s of the generated steps' `rebr` cells, with the strands as variables (`Obj.atom`); `rfl` against the
generated terms (`g1sAAux1 = gamma1JAux1`, `gamma1JAux2`, `gamma1JAux3`; `g1sAAux2 = gamma1JAux4`, `gamma1JAux5`,
`gamma1JAux6`) after `A, d.dual` are substituted. `Z` below is the pair word `z₁.tensor z₂`. -/

/-- The word of `crossUnder z₁ z₂ u T`. -/
abbrev wCrossUnder (z₁ z₂ u T : Obj B) : Word (z₁.tensor (z₂.tensor (u.tensor T))) (u.tensor (z₁.tensor (z₂.tensor T))) :=
  .comp (.assocInv z₁ z₂ (u.tensor T)) (.comp (.assocInv (z₁.tensor z₂) u T)
    (.comp (.whiskerR (.braid (z₁.tensor z₂) u) T) (.comp (.assoc u (z₁.tensor z₂) T) (.whiskerL u (.assoc z₁ z₂ T)))))

/-- The word of `crossTop z₁ z₂ t`. -/
abbrev wCrossTop (z₁ z₂ t : Obj B) : Word (z₁.tensor (z₂.tensor t)) (t.tensor (z₁.tensor z₂)) :=
  .comp (.assocInv z₁ z₂ t) (.braid (z₁.tensor z₂) t)

/-- The word of the target of `hexRVar₁ Z u t`: `a• ⊙ (b_{Z,u} ⊗ t) ⊙ a ⊙ (u ⊗ b_{Z,t}) ⊙ a•`. -/
abbrev wHexR (Z u t : Obj B) : Word (Z.tensor (u.tensor t)) ((u.tensor t).tensor Z) :=
  .comp (.assocInv Z u t) (.comp (.whiskerR (.braid Z u) t) (.comp (.assoc u Z t)
    (.comp (.whiskerL u (.braid Z t)) (.assocInv u t Z))))

/-- A block word of two strands around a crossing word `c` of `Z` with `u ⊗ t`: `a• ⊙ c ⊙ a`. -/
abbrev wBlock₂ (z₁ z₂ u t : Obj B) (c : Word ((z₁.tensor z₂).tensor (u.tensor t)) ((u.tensor t).tensor (z₁.tensor z₂))) :
    Word (z₁.tensor (z₂.tensor (u.tensor t))) (u.tensor (t.tensor (z₁.tensor z₂))) :=
  .comp (.assocInv z₁ z₂ (u.tensor t)) (.comp c (.assoc u t (z₁.tensor z₂)))

/-- A block word of three strands around a crossing word `c`. -/
abbrev wBlock₃ (z₁ z₂ u t r : Obj B)
    (c : Word ((z₁.tensor z₂).tensor (u.tensor (t.tensor r))) ((u.tensor (t.tensor r)).tensor (z₁.tensor z₂))) :
    Word (z₁.tensor (z₂.tensor (u.tensor (t.tensor r)))) (u.tensor (t.tensor (r.tensor (z₁.tensor z₂)))) :=
  .comp (.assocInv z₁ z₂ (u.tensor (t.tensor r))) (.comp c (.comp (.assoc u (t.tensor r) (z₁.tensor z₂))
    (.whiskerL u (.assoc t r (z₁.tensor z₂)))))

/-- A block word of four strands around a crossing word `c`. -/
abbrev wBlock₄ (z₁ z₂ u t r q : Obj B)
    (c : Word ((z₁.tensor z₂).tensor (u.tensor (t.tensor (r.tensor q))))
      ((u.tensor (t.tensor (r.tensor q))).tensor (z₁.tensor z₂))) :
    Word (z₁.tensor (z₂.tensor (u.tensor (t.tensor (r.tensor q))))) (u.tensor (t.tensor (r.tensor (q.tensor (z₁.tensor z₂))))) :=
  .comp (.assocInv z₁ z₂ (u.tensor (t.tensor (r.tensor q)))) (.comp c (.comp (.assoc u (t.tensor (r.tensor q)) (z₁.tensor z₂))
    (.whiskerL u (.comp (.assoc t (r.tensor q) (z₁.tensor z₂)) (.whiskerL t (.assoc r q (z₁.tensor z₂)))))))

/-- A stacked block word of two strands around a crossing word `c`, the stacking `T` carried along:
`(Z ⊗ a•) ⊙ a• ⊙ a• ⊙ (c ⊗ T) ⊙ a ⊙ a ⊙ (u ⊗ (t ⊗ a))`. -/
abbrev wBlock₂T (z₁ z₂ u t T : Obj B)
    (c : Word ((z₁.tensor z₂).tensor (u.tensor t)) ((u.tensor t).tensor (z₁.tensor z₂))) :
    Word (z₁.tensor (z₂.tensor (u.tensor (t.tensor T)))) (u.tensor (t.tensor (z₁.tensor (z₂.tensor T)))) :=
  .comp (.comp (.comp (.whiskerL z₁ (.whiskerL z₂ (.assocInv u t T))) (.assocInv z₁ z₂ ((u.tensor t).tensor T)))
      (.assocInv (z₁.tensor z₂) (u.tensor t) T))
    (.comp (.whiskerR c T) (.comp (.assoc (u.tensor t) (z₁.tensor z₂) T)
      (.comp (.assoc u t ((z₁.tensor z₂).tensor T)) (.whiskerL u (.whiskerL t (.assoc z₁ z₂ T))))))

/-- A stacked block word of three strands around a crossing word `c`. -/
abbrev wBlock₃T (z₁ z₂ u t r T : Obj B)
    (c : Word ((z₁.tensor z₂).tensor (u.tensor (t.tensor r))) ((u.tensor (t.tensor r)).tensor (z₁.tensor z₂))) :
    Word (z₁.tensor (z₂.tensor (u.tensor (t.tensor (r.tensor T))))) (u.tensor (t.tensor (r.tensor (z₁.tensor (z₂.tensor T))))) :=
  .comp (.comp (.comp (.whiskerL z₁ (.whiskerL z₂ (.comp (.whiskerL u (.assocInv t r T)) (.assocInv u (t.tensor r) T))))
      (.assocInv z₁ z₂ ((u.tensor (t.tensor r)).tensor T))) (.assocInv (z₁.tensor z₂) (u.tensor (t.tensor r)) T))
    (.comp (.whiskerR c T) (.comp (.assoc (u.tensor (t.tensor r)) (z₁.tensor z₂) T)
      (.comp (.assoc u (t.tensor r) ((z₁.tensor z₂).tensor T))
        (.whiskerL u (.comp (.assoc t r ((z₁.tensor z₂).tensor T)) (.whiskerL t (.whiskerL r (.assoc z₁ z₂ T))))))))

/-- A stacked block word of four strands around a crossing word `c`. -/
abbrev wBlock₄T (z₁ z₂ u t r q T : Obj B)
    (c : Word ((z₁.tensor z₂).tensor (u.tensor (t.tensor (r.tensor q))))
      ((u.tensor (t.tensor (r.tensor q))).tensor (z₁.tensor z₂))) :
    Word (z₁.tensor (z₂.tensor (u.tensor (t.tensor (r.tensor (q.tensor T))))))
      (u.tensor (t.tensor (r.tensor (q.tensor (z₁.tensor (z₂.tensor T)))))) :=
  .comp (.comp (.comp (.whiskerL z₁ (.whiskerL z₂ (.comp (.whiskerL u (.comp (.whiskerL t (.assocInv r q T))
        (.assocInv t (r.tensor q) T))) (.assocInv u (t.tensor (r.tensor q)) T))))
      (.assocInv z₁ z₂ ((u.tensor (t.tensor (r.tensor q))).tensor T)))
      (.assocInv (z₁.tensor z₂) (u.tensor (t.tensor (r.tensor q))) T))
    (.comp (.whiskerR c T) (.comp (.assoc (u.tensor (t.tensor (r.tensor q))) (z₁.tensor z₂) T)
      (.comp (.assoc u (t.tensor (r.tensor q)) ((z₁.tensor z₂).tensor T))
        (.whiskerL u (.comp (.assoc t (r.tensor q) ((z₁.tensor z₂).tensor T))
          (.whiskerL t (.comp (.assoc r q ((z₁.tensor z₂).tensor T)) (.whiskerL r (.whiskerL q (.assoc z₁ z₂ T))))))))))

/-! ### The hexagon merges, literally the generated steps' cells
Each is `rebr W₁ W₂ ≪≫ (R₁(Z, u, block)⁻¹ in its context)`, with `W₁ W₂` the generated words: the identifications with the
generated `…Aux… ≪≫ whiskerLeftIso … (whiskerRightIso (hexRVar₁ …).symm …)` are `rfl`. The `rebr` cells take their data
from the (blocked) `threeFoldBraid_quasistrictBookkeeping`, as the generated steps do; `rebr_eq_cell` replaces each by an
explicit coherence cell in the proofs. -/

/-- Jumps 11 / slot step 15 (`gamma1JAux1 = g1sAAux1`): the two single crossings `⟦Z ▷ u⟧ ⊗ U_t`, `u ⊗ ⟦Z ▷ t⟧` rebracketed
to the split block, then `R₁(Z,u,t)⁻¹` under `a•_{z₁,z₂,u⊗t}` and over `a_{u,t,Z}`. -/
def mergeTop₂ (z₁ z₂ u t : B) : crossUnder z₁ z₂ u t ≫ (𝟙 u ⊗ₘ crossTop z₁ z₂ t) ≅ crossBlock₂ z₁ z₂ u t :=
  rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) (.atom t))
        (.whiskerL (.atom u) (wCrossTop (.atom z₁) (.atom z₂) (.atom t))))
      (wBlock₂ (.atom z₁) (.atom z₂) (.atom u) (.atom t)
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) (.atom t))) ≪≫
    whiskerLeftIso (assocInv z₁ z₂ (u ⊗ t)) (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) u t).symm (assoc u t (z₁ ⊗ z₂)))

/-- Jumps 12 (`gamma1JAux2`): a crossing with the block crossing of the two strands above it, then `R₁(Z,u,t⊗r)⁻¹`. -/
def mergeTop₃ (z₁ z₂ u t r : B) :
    crossUnder z₁ z₂ u (t ⊗ r) ≫ (𝟙 u ⊗ₘ crossBlock₂ z₁ z₂ t r) ≅ crossBlock₃ z₁ z₂ u t r :=
  rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor (.atom r)))
        (.whiskerL (.atom u) (wBlock₂ (.atom z₁) (.atom z₂) (.atom t) (.atom r)
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom t).tensor (.atom r))))))
      (wBlock₃ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r)
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) ((Obj.atom t).tensor (.atom r)))) ≪≫
    whiskerLeftIso (assocInv z₁ z₂ (u ⊗ (t ⊗ r))) (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) u (t ⊗ r)).symm
      (assoc u (t ⊗ r) (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ assoc t r (z₁ ⊗ z₂))))

/-- Jumps 13 (`gamma1JAux3`): a crossing with the block of three, then `R₁(Z,u,t⊗(r⊗q))⁻¹`. -/
def mergeTop₄ (z₁ z₂ u t r q : B) :
    crossUnder z₁ z₂ u (t ⊗ (r ⊗ q)) ≫ (𝟙 u ⊗ₘ crossBlock₃ z₁ z₂ t r q) ≅ crossBlock₄ z₁ z₂ u t r q :=
  rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (.atom q))))
        (.whiskerL (.atom u) (wBlock₃ (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.atom q)
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom t).tensor ((Obj.atom r).tensor (.atom q)))))))
      (wBlock₄ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) (.atom q)
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (.atom q))))) ≪≫
    whiskerLeftIso (assocInv z₁ z₂ (u ⊗ (t ⊗ (r ⊗ q)))) (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) u (t ⊗ (r ⊗ q))).symm
      (assoc u (t ⊗ (r ⊗ q)) (z₁ ⊗ z₂) ≫ (𝟙 u ⊗ₘ (assoc t (r ⊗ q) (z₁ ⊗ z₂) ≫ (𝟙 t ⊗ₘ assoc r q (z₁ ⊗ z₂))))))

/-- Jumps 18 / slot step 18 (`gamma1JAux4 = g1sAAux2`), stacked: the two single crossings with the stacking `T` above
rebracketed to the split stacked block, then `R₁(Z,u,t)⁻¹ ⊗ U_T` in its context. The stacking is a coherence word
`Tw : Obj B` (its 0-cell `Tw.eval`), because in the instances it is the two-strand pair `c1 = A ⊗ A*`
(`(Obj.atom A).tensor (.atom d.dual)`), and the identification with the generated `rebr` is `rfl` only for the same word;
a one-strand stacking is `Obj.atom T`. -/
def mergeUnder₂ (z₁ z₂ u t : B) (Tw : Obj B) :
    crossUnder z₁ z₂ u (t ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ crossUnder z₁ z₂ t Tw.eval) ≅ crossBlock₂T z₁ z₂ u t Tw.eval :=
  rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor Tw))
        (.whiskerL (.atom u) (wCrossUnder (.atom z₁) (.atom z₂) (.atom t) Tw)))
      (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) Tw
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) (.atom t))) ≪≫
    whiskerLeftIso (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t Tw.eval)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ t) Tw.eval)
      (whiskerRightIso (trWhisk (hexRVar₁ (z₁ ⊗ z₂) u t).symm Tw.eval)
        (assoc (u ⊗ t) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u t ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ assoc z₁ z₂ Tw.eval)))))

/-- Jumps 19 (`gamma1JAux5`), stacked: a crossing with the stacked block of the two strands above it. -/
def mergeUnder₃ (z₁ z₂ u t r : B) (Tw : Obj B) :
    crossUnder z₁ z₂ u (t ⊗ (r ⊗ Tw.eval)) ≫ (𝟙 u ⊗ₘ crossBlock₂T z₁ z₂ t r Tw.eval) ≅ crossBlock₃T z₁ z₂ u t r Tw.eval :=
  rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor Tw)))
        (.whiskerL (.atom u) (wBlock₂T (.atom z₁) (.atom z₂) (.atom t) (.atom r) Tw
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom t).tensor (.atom r))))))
      (wBlock₃T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) Tw
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) ((Obj.atom t).tensor (.atom r)))) ≪≫
    whiskerLeftIso (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 u ⊗ₘ assocInv t r Tw.eval) ≫ assocInv u (t ⊗ r) Tw.eval))) ≫
        assocInv z₁ z₂ ((u ⊗ (t ⊗ r)) ⊗ Tw.eval)) ≫ assocInv (z₁ ⊗ z₂) (u ⊗ (t ⊗ r)) Tw.eval)
      (whiskerRightIso (trWhisk (hexRVar₁ (z₁ ⊗ z₂) u (t ⊗ r)).symm Tw.eval)
        (assoc (u ⊗ (t ⊗ r)) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u (t ⊗ r) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
          (𝟙 u ⊗ₘ (assoc t r ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫ (𝟙 t ⊗ₘ (𝟙 r ⊗ₘ assoc z₁ z₂ Tw.eval)))))))

/-- Jumps 20 (`gamma1JAux6`), stacked: a crossing with the stacked block of three. -/
def mergeUnder₄ (z₁ z₂ u t r q : B) (Tw : Obj B) :
    crossUnder z₁ z₂ u (t ⊗ (r ⊗ (q ⊗ Tw.eval))) ≫ (𝟙 u ⊗ₘ crossBlock₃T z₁ z₂ t r q Tw.eval) ≅ crossBlock₄T z₁ z₂ u t r q Tw.eval :=
  rebr (.comp (wCrossUnder (.atom z₁) (.atom z₂) (.atom u)
          ((Obj.atom t).tensor ((Obj.atom r).tensor ((Obj.atom q).tensor Tw))))
        (.whiskerL (.atom u) (wBlock₃T (.atom z₁) (.atom z₂) (.atom t) (.atom r) (.atom q) Tw
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom t).tensor ((Obj.atom r).tensor (.atom q)))))))
      (wBlock₄T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r) (.atom q) Tw
        (wHexR ((Obj.atom z₁).tensor (.atom z₂)) (.atom u) ((Obj.atom t).tensor ((Obj.atom r).tensor (.atom q))))) ≪≫
    whiskerLeftIso (((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 u ⊗ₘ ((𝟙 t ⊗ₘ assocInv r q Tw.eval) ≫ assocInv t (r ⊗ q) Tw.eval)) ≫
          assocInv u (t ⊗ (r ⊗ q)) Tw.eval))) ≫ assocInv z₁ z₂ ((u ⊗ (t ⊗ (r ⊗ q))) ⊗ Tw.eval)) ≫
        assocInv (z₁ ⊗ z₂) (u ⊗ (t ⊗ (r ⊗ q))) Tw.eval)
      (whiskerRightIso (trWhisk (hexRVar₁ (z₁ ⊗ z₂) u (t ⊗ (r ⊗ q))).symm Tw.eval)
        (assoc (u ⊗ (t ⊗ (r ⊗ q))) (z₁ ⊗ z₂) Tw.eval ≫ (assoc u (t ⊗ (r ⊗ q)) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
          (𝟙 u ⊗ₘ (assoc t (r ⊗ q) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
            (𝟙 t ⊗ₘ (assoc r q ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫ (𝟙 r ⊗ₘ (𝟙 q ⊗ₘ assoc z₁ z₂ Tw.eval)))))))))

/-! ### The block merge
The merge of the stacked block crossing with the top crossing of the next strand, the second half of merge
associativity (`SlotUnitForms.MergeAssoc`). -/

/-- The merge of the stacked block crossing `⟦Z ▷ (u t)⟧ ⊗ U_r` with the top crossing of `r`: bookkeeping to
`a• ⊙ R₁(Z, u⊗t, r)-split ⊙ a ⊙ a` on the block word `(u t)`, the hexagon `R₁(Z,u⊗t,r)⁻¹`, and the rebracketing
`b_{Z,(u⊗t)⊗r} → b_{Z,u⊗(t⊗r)}` (a `rebr`: `braidNatR` along `a•_{u,t,r}` is a formal cell). -/
def mergeBlockTop₂ (z₁ z₂ u t r : B) :
    crossBlock₂T z₁ z₂ u t r ≫ (𝟙 u ⊗ₘ (𝟙 t ⊗ₘ crossTop z₁ z₂ r)) ≅ crossBlock₃ z₁ z₂ u t r :=
  rebr (.comp (wBlock₂T (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r)
          (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t))))
        (.whiskerL (.atom u) (.whiskerL (.atom t) (wCrossTop (.atom z₁) (.atom z₂) (.atom r)))))
      (.comp (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) (.atom r))))
          (.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r))))
        (.comp (wHexR ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor (.atom t)) (.atom r))
          (.comp (.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))
            (.assoc (.atom u) (.atom t) ((Obj.atom r).tensor ((Obj.atom z₁).tensor (.atom z₂))))))) ≪≫
    whiskerLeftIso ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv u t r)) ≫ assocInv z₁ z₂ ((u ⊗ t) ⊗ r))
      (whiskerRightIso (hexRVar₁ (z₁ ⊗ z₂) (u ⊗ t) r).symm
        (assoc (u ⊗ t) r (z₁ ⊗ z₂) ≫ assoc u t (r ⊗ (z₁ ⊗ z₂)))) ≪≫
    rebr (.comp (.comp (.whiskerL (.atom z₁) (.whiskerL (.atom z₂) (.assocInv (.atom u) (.atom t) (.atom r))))
          (.assocInv (.atom z₁) (.atom z₂) (((Obj.atom u).tensor (.atom t)).tensor (.atom r))))
        (.comp (.braid ((Obj.atom z₁).tensor (.atom z₂)) (((Obj.atom u).tensor (.atom t)).tensor (.atom r)))
          (.comp (.assoc ((Obj.atom u).tensor (.atom t)) (.atom r) ((Obj.atom z₁).tensor (.atom z₂)))
            (.assoc (.atom u) (.atom t) ((Obj.atom r).tensor ((Obj.atom z₁).tensor (.atom z₂)))))))
      (wBlock₃ (.atom z₁) (.atom z₂) (.atom u) (.atom t) (.atom r)
        (.braid ((Obj.atom z₁).tensor (.atom z₂)) ((Obj.atom u).tensor ((Obj.atom t).tensor (.atom r)))))

/-! ### The whiskered single jump, distributed
`𝟙 W ⊗ −` applied to `jumpUnderCell t S` equals the jump with each cell whiskered (`whiskerLeftEquivCounit`,
`whiskerNatLeft (𝟙 W)`, `tlComp₂₁ W`), the form the bundle inputs produce. The pseudofunctor `⊗` carries the unitor and
associator of the jump to tensorators (`tensorLeftMerge_id_right`, `tensorLeftMerge_assoc`). -/

section ExchangeHelpers

variable {C : Type u} [Bicategory.{w, v} C]

/-- An isomorphism `η : f ≅ g` entering before `(ρ_ g)⁻¹` passes two cells whiskered by `g` and cancels its
inverse whiskered on the right. -/
theorem iso_rightUnitor_inv_whiskerLeft_cancel {a b : C} {f g : a ⟶ b} (η : f ≅ g) {h k : b ⟶ b}
    (θ : 𝟙 b ⟶ h) (θ' : h ⟶ k) {m : a ⟶ b} (rest : f ≫ k ⟶ m) :
    η.hom ≫ (ρ_ g).inv ≫ g ◁ θ ≫ g ◁ θ' ≫ η.inv ▷ k ≫ rest = (ρ_ f).inv ≫ f ◁ θ ≫ f ◁ θ' ≫ rest := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    hom_inv_whiskerRight_assoc]

/-- A cell whiskered by `f ≫ g` passes the associator and cancels its inverse whiskered by `f` and `g`. -/
theorem whiskerLeft_assoc_cancel {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (θ : h ≅ h')
    {m : a ⟶ d} (rest : f ≫ g ≫ h ⟶ m) :
    (f ≫ g) ◁ θ.hom ≫ (α_ f g h').hom ≫ f ◁ g ◁ θ.inv ≫ rest = (α_ f g h).hom ≫ rest := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, whiskerLeft_id, Category.id_comp]

/-- A cell whiskered by `f` and `g` passes the inverse associator and a cell `η ▷ _`, and cancels its inverse
whiskered by the target of `η`. -/
theorem whiskerLeft_assocInv_exchange_cancel {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (θ : h ≅ h')
    {k : a ⟶ c} (η : f ≫ g ⟶ k) :
    f ◁ g ◁ θ.hom ≫ (α_ f g h').inv ≫ η ▷ h' ≫ k ◁ θ.inv = (α_ f g h).inv ≫ η ▷ h := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]

end ExchangeHelpers

end

end BraidedMonoidalBicategory
end Cattrace

/-! ## The `U_W ⊗ −` distribution lemmas (`map₂_id_prod_*`), under the monoidal structure only -/

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

noncomputable section

section WhiskeredJump

variable (W : B)

theorem map₂_id_prod_comp {Y Y' : B} {f g h : Y ⟶ Y'} (c₁ : f ⟶ g) (c₂ : g ⟶ h) :
    (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ (c₁ ≫ c₂) : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ h))) =
      (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ c₁ : (𝟙 W ×ₘ f) ⟶ (𝟙 W ×ₘ g))) ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 W) ×ₘ c₂ : (𝟙 W ×ₘ g) ⟶ (𝟙 W ×ₘ h))) := by
  rw [← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) rfl

/-- `map₂ (𝟙 ×ₘ ρ⁻¹)` through the tensorator (`tensorLeftMerge_id_right` inverted). -/
theorem map₂_id_prod_rightUnitor_inv {Y Z : B} (f : Y ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).inv) =
      (ρ_ (𝟙 W ⊗ₘ f)).inv ≫ (𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).inv ≫ (tensorLeftComp W f (𝟙 Z)).hom := by
  have h := tensorLeftMerge_id_right (B := B) f W
  rw [tensorLeftMerge_eq_tensorLeftComp_hom] at h
  have h' : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) =
      (tensorLeftComp W f (𝟙 Z)).inv ≫ ((𝟙 W ⊗ₘ f) ◁ ((tensorFun B).mapId (W, Z)).hom ≫ (ρ_ (𝟙 W ⊗ₘ f)).hom) := by
    rw [← h, Iso.inv_hom_id_assoc]
  let Mρ : (tensorFun B).map (𝟙 W ×ₘ (f ≫ 𝟙 Z)) ≅ (tensorFun B).map (𝟙 W ×ₘ f) :=
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (ρ_ f) : (𝟙 W ×ₘ (f ≫ 𝟙 Z)) ≅ (𝟙 W ×ₘ f))
  have hi : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).inv) = Mρ.inv := rfl
  have hh : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (ρ_ f).hom) = Mρ.hom := rfl
  rw [hi]
  apply Iso.inv_ext
  rw [← hh, h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, Iso.inv_hom_id]

/-- `map₂ (𝟙 ×ₘ ε⁻¹)` for a counit `ε : s' ≫ s ≅ 𝟙`, through `whiskerLeftEquivCounit`. -/
theorem map₂_id_prod_counit_inv {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε.inv) =
      ((tensorFun B).mapId (W, Z)).hom ≫ (whiskerLeftEquivCounit W ε).inv ≫ (tensorLeftComp W s' s).hom := by
  simp [whiskerLeftEquivCounit]

/-- `map₂ (𝟙 ×ₘ α⁻¹)` through the tensorators (`tensorLeftMerge_assoc`). -/
theorem map₂_id_prod_associator_inv {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).inv) =
      (tensorLeftComp W f (g ≫ h)).inv ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).inv ≫
        (α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ h)).inv ≫ (tensorLeftComp W f g).hom ▷ (𝟙 W ⊗ₘ h) ≫
        (tensorLeftComp W (f ≫ g) h).hom := by
  have H := tensorLeftMerge_assoc (B := B) f g h W
  simp only [tensorLeftMerge_eq_tensorLeftComp_hom] at H
  rw [← cancel_epi ((α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ h)).hom ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).hom ≫
    (tensorLeftComp W f (g ≫ h)).hom)]
  simp only [Category.assoc]
  rw [← H]
  simp only [whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]

theorem map₂_id_prod_associator_hom {A₀ A₁ A₂ A₃ : B} (f : A₀ ⟶ A₁) (g : A₁ ⟶ A₂) (h : A₂ ⟶ A₃) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).hom) =
      (tensorLeftComp W (f ≫ g) h).inv ≫ (tensorLeftComp W f g).inv ▷ (𝟙 W ⊗ₘ h) ≫
        (α_ (𝟙 W ⊗ₘ f) (𝟙 W ⊗ₘ g) (𝟙 W ⊗ₘ h)).hom ≫ (𝟙 W ⊗ₘ f) ◁ (tensorLeftComp W g h).hom ≫
        (tensorLeftComp W f (g ≫ h)).hom := by
  let Mi : (tensorFun B).map (𝟙 W ×ₘ ((f ≫ g) ≫ h)) ≅ (tensorFun B).map (𝟙 W ×ₘ (f ≫ g ≫ h)) :=
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (α_ f g h) : (𝟙 W ×ₘ ((f ≫ g) ≫ h)) ≅ (𝟙 W ×ₘ (f ≫ g ≫ h)))
  have hi : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).inv) = Mi.inv := rfl
  have hh : (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (α_ f g h).hom) = Mi.hom := rfl
  rw [hh, ← cancel_mono Mi.inv, Iso.hom_inv_id, ← hi, map₂_id_prod_associator_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id]

/-- `map₂ (𝟙 ×ₘ (x ◁ η))` through the tensorator (`tensorLeftComp_natural_right`). -/
theorem map₂_id_prod_whiskerLeft {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (η : y ⟶ y') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (x ◁ η)) =
      (tensorLeftComp W x y).inv ≫ (𝟙 W ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ≫ (tensorLeftComp W x y').hom := by
  rw [DualPair.tensorLeftComp_natural_right, Iso.inv_hom_id_assoc]

/-- `map₂ (𝟙 ×ₘ (η ▷ y))` through the tensorator (`tensorLeftComp_natural_left`). -/
theorem map₂_id_prod_whiskerRight {X' Y' Z : B} {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (η ▷ y)) =
      (tensorLeftComp W x y).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ y) ≫ (tensorLeftComp W x' y).hom := by
  rw [DualPair.tensorLeftComp_natural_left, Iso.inv_hom_id_assoc]

/-- `map₂ (𝟙 ×ₘ n.hom)` for a square `n : x ≫ s' ≅ s ≫ y`, through `whiskerNatLeft (𝟙 W) n` (`whiskerNatLeft_id_hom`). -/
theorem map₂_id_prod_square {X' Y' Z Z' : B} {x : X' ⟶ Y'} {s' : Y' ⟶ Z'} {s : X' ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ n.hom) =
      (tensorLeftComp W x s').inv ≫ (whiskerNatLeft (𝟙 W) n).hom ≫ (tensorLeftComp W s y).hom := by
  rw [whiskerNatLeft_id_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `map₂ (𝟙 ×ₘ h.hom)` for `h : a ≫ b ≅ c`, through `tlComp₂₁ W h`. -/
theorem map₂_id_prod_merge {Y Z V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {c : Y ⟶ V} (h : a ≫ b ≅ c) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ h.hom) = (tensorLeftComp W a b).inv ≫ (tlComp₂₁ W h).hom := by
  simp only [tlComp₂₁, tlWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.inv_hom_id_assoc]
  rfl

end WhiskeredJump

end

end BraidedMonoidalBicategory
end Cattrace

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

noncomputable section

section WhiskeredJump

variable (W : B)

/-- The jump under `t` whiskered by `U_W ⊗ −`, cell by cell: the inserted syllepsis `whiskerLeftEquivCounit`, the
pseudonaturality `whiskerNatLeft (𝟙 W) (braidNat (𝟙 t) S)`, the unit cell `tlComp₂₁ W (braidUnitInvZeta t)`. -/
def jumpUnderCellL (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (𝟙 W ⊗ₘ runitInv t) ≫ (𝟙 W ⊗ₘ (𝟙 t ⊗ₘ S)) ≅
      (𝟙 W ⊗ₘ lunitInv t) ≫ (𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 t)) ≫ (𝟙 W ⊗ₘ braid (z₁ ⊗ z₂) t) :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso ((𝟙 W ⊗ₘ runitInv t) ≫ (𝟙 W ⊗ₘ (𝟙 t ⊗ₘ S))) (whiskerLeftEquivCounit W (syllepsis t (z₁ ⊗ z₂))).symm ≪⊗≫
    whiskerLeftIso (𝟙 W ⊗ₘ runitInv t)
      (whiskerRightIso (whiskerNatLeft (𝟙 W) (braidNat (𝟙 t) S)) (𝟙 W ⊗ₘ braid (z₁ ⊗ z₂) t)) ≪⊗≫
    whiskerRightIso (tlComp₂₁ W (braidUnitInvZeta t)) ((𝟙 W ⊗ₘ (S ⊗ₘ 𝟙 t)) ≫ (𝟙 W ⊗ₘ braid (z₁ ⊗ z₂) t)) ≪⊗≫
    Iso.refl _

/-- **The whiskered jump distributes**: `U_W ⊗ −` on `jumpUnderCell t S` is `jumpUnderCellL W t S`. -/
theorem tlComp₂₃_jumpUnderCell (t : B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    tlComp₂₃ W (jumpUnderCell t S) = jumpUnderCellL W t S := by
  apply Iso.ext
  simp only [tlComp₂₃, tlWhisk, tensorLeftComp₃, jumpUnderCell, jumpUnderCellL, bicategoricalIsoComp,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc]
  repeat rw [map₂_id_prod_comp]
  repeat (first | rw [map₂_id_prod_whiskerLeft] | rw [map₂_id_prod_whiskerRight])
  rw [map₂_id_prod_rightUnitor_inv, map₂_id_prod_counit_inv]
  repeat (first | rw [map₂_id_prod_associator_hom] | rw [map₂_id_prod_associator_inv])
  rw [map₂_id_prod_square, map₂_id_prod_merge]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc,
    whiskerLeft_inv_hom_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_whiskerRight_assoc]
  rw [iso_rightUnitor_inv_whiskerLeft_cancel, whiskerLeft_assoc_cancel, whiskerLeft_assocInv_exchange_cancel]

end WhiskeredJump

/-! ### Structure cells are bookkeeping cells
Each (E3) generator of `Cell`, evaluated, is the `rebr` between its two words (`rebr_eq_cell` with the one-constructor
cell). Stated on `Obj`-arguments so that compound strands (`(u t)`) are words; use with `erw` (the 0-cells are `Obj.eval`s
up to unfolding). -/

section RebrLemmas

theorem pentagonator_eq_rebr (s t r q : Obj B) :
    pentagonator s.eval t.eval r.eval q.eval =
      rebr (((Word.assoc s t r).whiskerR q).comp ((Word.assoc s (t.tensor r) q).comp (Word.whiskerL s (Word.assoc t r q))))
        ((Word.assoc (s.tensor t) r q).comp (Word.assoc s t (r.tensor q))) :=
  (rebr_eq_cell (Cell.pentagon s t r q) rfl).symm

theorem assocUnit_eq_rebr (s t r : Obj B) :
    assocUnit s.eval t.eval r.eval =
      rebr (Word.id ((s.tensor t).tensor r)) ((Word.assoc s t r).comp (Word.assocInv s t r)) :=
  (rebr_eq_cell (Cell.assocUnit s t r) rfl).symm

theorem assocCounit_eq_rebr (s t r : Obj B) :
    assocCounit s.eval t.eval r.eval =
      rebr ((Word.assocInv s t r).comp (Word.assoc s t r)) (Word.id (s.tensor (t.tensor r))) :=
  (rebr_eq_cell (Cell.assocCounit s t r) rfl).symm

theorem assocNat_id_id_eq_rebr (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B)
    (h : ((Word.whiskerR (Word.whiskerL s v) r).comp (Word.assoc s t' r)).braids =
      ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerR v r))).braids) :
    assocNat (𝟙 s.eval) v.eval (𝟙 r.eval) =
      rebr ((Word.whiskerR (Word.whiskerL s v) r).comp (Word.assoc s t' r))
        ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerR v r))) h :=
  (rebr_eq_cell (Cell.assocNatM s v r) h).symm

theorem braidNat_id_eq_rebr (s : Obj B) {t t' : Obj B} (v : Word t t') (hv : v.braids = [])
    (h : ((Word.whiskerL s v).comp (Word.braid s t')).braids = ((Word.braid s t).comp (Word.whiskerR v s)).braids) :
    braidNat (𝟙 s.eval) v.eval =
      rebr ((Word.whiskerL s v).comp (Word.braid s t')) ((Word.braid s t).comp (Word.whiskerR v s)) h :=
  (rebr_eq_cell (Cell.braidNatR s v hv) h).symm

theorem tensorLeftComp_eq_rebr (p : Obj B) {s t r : Obj B} (u : Word s t) (v : Word t r)
    (h : ((Word.whiskerL p u).comp (Word.whiskerL p v)).braids = (Word.whiskerL p (u.comp v)).braids) :
    tensorLeftComp p.eval u.eval v.eval =
      rebr ((Word.whiskerL p u).comp (Word.whiskerL p v)) (Word.whiskerL p (u.comp v)) h :=
  (rebr_eq_cell (Cell.whiskerLComp p u v) h).symm

theorem tensorRightComp_eq_rebr {s t r : Obj B} (u : Word s t) (v : Word t r) (q : Obj B)
    (h : ((Word.whiskerR u q).comp (Word.whiskerR v q)).braids = (Word.whiskerR (u.comp v) q).braids) :
    tensorRightComp u.eval v.eval q.eval =
      rebr ((Word.whiskerR u q).comp (Word.whiskerR v q)) (Word.whiskerR (u.comp v) q) h :=
  (rebr_eq_cell (Cell.whiskerRComp u v q) h).symm

theorem associator_eq_rebr {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q)
    (h : ((u.comp v).comp w).braids = (u.comp (v.comp w)).braids) :
    α_ u.eval v.eval w.eval = rebr ((u.comp v).comp w) (u.comp (v.comp w)) h :=
  (rebr_eq_cell (Cell.compAssoc u v w) h).symm

theorem leftUnitor_eq_rebr {s t : Obj B} (w : Word s t) (h : ((Word.id s).comp w).braids = w.braids) :
    λ_ w.eval = rebr ((Word.id s).comp w) w h :=
  (rebr_eq_cell (Cell.idComp w) h).symm

theorem rightUnitor_eq_rebr {s t : Obj B} (w : Word s t) (h : (w.comp (Word.id t)).braids = w.braids) :
    ρ_ w.eval = rebr (w.comp (Word.id t)) w h :=
  (rebr_eq_cell (Cell.compId w) h).symm

theorem mapId_eq_rebr (p s : Obj B) :
    (tensorFun B).mapId (p.eval, s.eval) = rebr (Word.whiskerL p (Word.id s)) (Word.id (p.tensor s)) :=
  (rebr_eq_cell (Cell.whiskerLId p s) rfl).symm

end RebrLemmas

end

end BraidedMonoidalBicategory
end Cattrace

/-! ## Round trips of the variations (V1), (V3) along an adjoint equivalence -/

namespace Cattrace

section VariationRoundTrips

variable {C : Type u} [Bicategory.{w, v} C] {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X}

/-- `e ◁ ε.inv` through the left triangle (as in `whiskerLeft_leftCancel`). -/
theorem whiskerLeft_counit_inv_of_triangle (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    e ◁ ε.inv = (ρ_ e).hom ≫ (λ_ e).inv ≫ η.hom ▷ e ≫ (α_ e e' e).hom := by
  rw [← cancel_mono (e ◁ ε.hom), whiskerLeft_inv_hom]
  calc 𝟙 (e ≫ 𝟙 Y) = (ρ_ e).hom ≫ (λ_ e).inv ≫ ((λ_ e).hom ≫ (ρ_ e).inv) := by simp
    _ = (ρ_ e).hom ≫ (λ_ e).inv ≫ (η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) := by rw [hLT]
    _ = _ := by simp

/-- (V1) round trip: whiskering `varSrcFirst ε θ : F' ≅ e' ≫ G` by `e` and cancelling `e ≫ e'` by `η⁻¹` gives
back `θ : e ≫ F' ≅ G`. -/
theorem varSrcFirst_whiskerLeft_cancel (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {F' : Y ⟶ W} {G : X ⟶ W} (θ : e ≫ F' ≅ G) :
    e ◁ (varSrcFirst ε θ).hom ≫ (α_ e e' G).inv ≫ η.inv ▷ G ≫ (λ_ G).hom = θ.hom := by
  have hε := whiskerLeft_counit_inv_of_triangle η ε hLT
  calc e ◁ (varSrcFirst ε θ).hom ≫ (α_ e e' G).inv ≫ η.inv ▷ G ≫ (λ_ G).hom
      = 𝟙 _ ⊗≫ (e ◁ ε.inv) ▷ F' ⊗≫ (e ≫ e') ◁ θ.hom ⊗≫ η.inv ▷ G ⊗≫ 𝟙 _ := by
        simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          Category.assoc, whiskerLeft_comp]
        bicategory
    _ = 𝟙 _ ⊗≫ (η.hom ▷ (e ≫ F') ≫ (e ≫ e') ◁ θ.hom) ⊗≫ η.inv ▷ G ⊗≫ 𝟙 _ := by
        rw [hε]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ◁ θ.hom ≫ η.hom ▷ G) ⊗≫ η.inv ▷ G ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ 𝟙 X ◁ θ.hom ⊗≫ (η.hom ▷ G ≫ η.inv ▷ G) ⊗≫ 𝟙 _ := by
        bicategory
    _ = θ.hom := by
        rw [hom_inv_whiskerRight]; bicategory

/-- (V3) round trip: whiskering `varSrcLast η θ : F' ≅ G ≫ e'` by `e` and cancelling `e' ≫ e` by `ε` gives
back `θ : F' ≫ e ≅ G`. -/
theorem varSrcLast_whiskerRight_cancel (η : 𝟙 X ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 Y)
    (hLT : η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {F' : W ⟶ X} {G : W ⟶ Y} (θ : F' ≫ e ≅ G) :
    (varSrcLast η θ).hom ▷ e ≫ (α_ G e' e).hom ≫ G ◁ ε.hom ≫ (ρ_ G).hom = θ.hom := by
  calc (varSrcLast η θ).hom ▷ e ≫ (α_ G e' e).hom ≫ G ◁ ε.hom ≫ (ρ_ G).hom
      = 𝟙 _ ⊗≫ F' ◁ (η.hom ▷ e ≫ (α_ e e' e).hom) ⊗≫ (θ.hom ▷ (e' ≫ e) ≫ G ◁ ε.hom) ⊗≫ 𝟙 _ := by
        simp only [varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
          Category.assoc, comp_whiskerRight]
        bicategory
    _ = 𝟙 _ ⊗≫ F' ◁ (η.hom ▷ e ≫ (α_ e e' e).hom) ⊗≫ ((F' ≫ e) ◁ ε.hom ≫ θ.hom ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ F' ◁ (η.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ ε.hom) ⊗≫ θ.hom ▷ 𝟙 Y ⊗≫ 𝟙 _ := by
        bicategory
    _ = θ.hom := by rw [hLT]; bicategory

end VariationRoundTrips

end Cattrace

/-! ## The proof of S1 (`jumpUnderCell_tensor`), under the full sylleptic structure (L1a needs the axioms). -/

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section AssocTriangles

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The right triangle of the associator's adjoint equivalence: `a• ◁ η ≫ α⁻¹ ≫ ε ▷ a• = ρ ≫ λ⁻¹`. -/
theorem assoc_right_triangle (X Y Z : B) :
    assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
  (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).adj.right_triangle_explicit

/-- The right triangle of `a`, inverted: `ε⁻¹ ▷ a• ≫ α ≫ a• ◁ η⁻¹ = λ ≫ ρ⁻¹` — the left triangle of the pair
`(a•, a)` with unit `ε⁻¹` and counit `η⁻¹`. -/
theorem assoc_right_triangle' (X Y Z : B) :
    (assocCounit X Y Z).inv ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).inv =
      (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv := by
  have R := assoc_right_triangle X Y Z
  rw [← cancel_mono ((ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv), Category.assoc, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, ← R, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
    inv_hom_whiskerRight]

variable (u t Z : B)

/-- The outer unit/counit of `a_{u,t,Z}` re-paired: cancelling the inner `a ≫ a•` by `η⁻¹` and the outer `a• ≫ a`
by `ε` equals cancelling the two `a• ≫ a` pairs by `ε`, `ε` (the right triangle of `a`). -/
theorem zigzag_repair :
    assocInv u t Z ◁ ((assocUnit u t Z).inv ▷ assoc u t Z) ≫ assocInv u t Z ◁ (λ_ (assoc u t Z)).hom ≫
        (assocCounit u t Z).hom =
      (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ assoc u t Z ≫ (α_ _ _ _).hom ≫
        (assocCounit u t Z).hom ▷ (assocInv u t Z ≫ assoc u t Z) ≫ (λ_ _).hom ≫ (assocCounit u t Z).hom := by
  have R := assoc_right_triangle' u t Z
  have hη : assocInv u t Z ◁ (assocUnit u t Z).inv =
      (α_ _ _ _).inv ≫ (assocCounit u t Z).hom ▷ assocInv u t Z ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [← cancel_epi ((assocCounit u t Z).inv ▷ assocInv u t Z ≫ (α_ _ _ _).hom), Category.assoc, R,
      Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ (assocInv u t Z ◁ (assocUnit u t Z).inv) ▷ assoc u t Z ⊗≫ (assocCounit u t Z).hom := by
        bicategory
    _ = _ := by rw [hη]; bicategory

/-- The outer counit `ε_{u,t,Z} ▷ −` passes an inner cell `a• ◁ ((a ◁ θ) ▷ a)` (whisker exchange). -/
theorem pass_counit {K K' : u ⊗ (t ⊗ Z) ⟶ (u ⊗ t) ⊗ Z} (θ : K ⟶ K') :
    assocInv u t Z ◁ ((assoc u t Z ◁ θ) ▷ assoc u t Z) ⊗≫ (assocCounit u t Z).hom ▷ (K' ≫ assoc u t Z) =
      𝟙 (assocInv u t Z ≫ (assoc u t Z ≫ K) ≫ assoc u t Z) ⊗≫ (assocCounit u t Z).hom ▷ (K ≫ assoc u t Z) ⊗≫
        θ ▷ assoc u t Z ⊗≫ 𝟙 (𝟙 (u ⊗ (t ⊗ Z)) ≫ K' ≫ assoc u t Z) := by
  calc _ = 𝟙 _ ⊗≫ ((assocInv u t Z ≫ assoc u t Z) ◁ (θ ▷ assoc u t Z) ≫
        (assocCounit u t Z).hom ▷ (K' ≫ assoc u t Z)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((assocCounit u t Z).hom ▷ (K ≫ assoc u t Z) ≫ 𝟙 _ ◁ (θ ▷ assoc u t Z)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

end AssocTriangles

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section S1Proof

variable (u t Z : B)

/-- L1a inverted: the bundle frame's inverse through the strands' frame and the two hexagons. -/
theorem bundleSyllepsisFrame_inv_eq :
    (bundleSyllepsisFrame u t Z).inv =
      (strandsSyllepsisFrame u t Z).inv ≫ hexSTgt u t Z ◁ (hexR Z u t).inv ≫ (hexS u t Z).inv ▷ hexRSrc Z u t := by
  symm
  apply Iso.inv_ext'
  rw [← syllepsis_tensor_left u t Z]
  simp

/-- The pieces of `bundleSyllepsisFrame u t Z` around `ν_{u⊗t,Z}`: the four cells before `a•_{u,t,Z} ◁ Θ`, as an iso. -/
abbrev bundlePrefix :
    hexSSrc u t Z ≫ hexRSrc Z u t ≅ assocInv u t Z ≫ (braid (u ⊗ t) Z ≫ (braid Z (u ⊗ t) ≫ assoc u t Z)) :=
  whiskerRightIso (α_ (assocInv u t Z) (braid (u ⊗ t) Z) (assocInv Z u t)).symm (hexRSrc Z u t) ≪≫
    α_ (assocInv u t Z ≫ braid (u ⊗ t) Z) (assocInv Z u t) (hexRSrc Z u t) ≪≫
    whiskerLeftIso (assocInv u t Z ≫ braid (u ⊗ t) Z)
      ((α_ (assocInv Z u t) (assoc Z u t) (braid Z (u ⊗ t) ≫ assoc u t Z)).symm ≪≫
        whiskerRightIso (assocCounit Z u t) (braid Z (u ⊗ t) ≫ assoc u t Z) ≪≫ λ_ (braid Z (u ⊗ t) ≫ assoc u t Z)) ≪≫
    α_ (assocInv u t Z) (braid (u ⊗ t) Z) (braid Z (u ⊗ t) ≫ assoc u t Z)

theorem bundleSyllepsisFrame_hom_eq :
    (bundleSyllepsisFrame u t Z).hom =
      (bundlePrefix u t Z).hom ≫
        assocInv u t Z ◁ ((α_ (braid (u ⊗ t) Z) (braid Z (u ⊗ t)) (assoc u t Z)).inv ≫
          (syllepsis (u ⊗ t) Z).hom ▷ assoc u t Z ≫ (λ_ (assoc u t Z)).hom) ≫
        (assocCounit u t Z).hom := by
  simp only [bundleSyllepsisFrame, compCounit₂, bundlePrefix, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp]

/-- `a•_{u,t,Z} ◁ Θ`, the `ν`-bearing factor of the bundle frame, from the frame. -/
theorem assocInv_whiskerLeft_theta :
    assocInv u t Z ◁ ((α_ (braid (u ⊗ t) Z) (braid Z (u ⊗ t)) (assoc u t Z)).inv ≫
        (syllepsis (u ⊗ t) Z).hom ▷ assoc u t Z ≫ (λ_ (assoc u t Z)).hom) =
      (bundlePrefix u t Z).inv ≫ (bundleSyllepsisFrame u t Z).hom ≫ (assocCounit u t Z).inv := by
  rw [bundleSyllepsisFrame_hom_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `ν_{u⊗t,Z}` recovered from the bundle frame by the two cancellations along `a_{u,t,Z}`. -/
theorem syllepsis_tensor_hom_eq :
    (syllepsis (u ⊗ t) Z).hom =
      Bicategory.rightCancel (assocUnit u t Z)
        ((α_ (braid (u ⊗ t) Z) (braid Z (u ⊗ t)) (assoc u t Z)).hom ≫
          Bicategory.leftCancel (assocUnit u t Z).symm
            ((bundlePrefix u t Z).inv ≫ (bundleSyllepsisFrame u t Z).hom ≫ (assocCounit u t Z).inv) ≫
          (λ_ (assoc u t Z)).inv) := by
  rw [← assocInv_whiskerLeft_theta, Bicategory.leftCancel_whiskerLeft]
  simp only [Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Bicategory.rightCancel_whiskerRight]

/-- `b_{(U_{u⊗t},S)}` through the hexagon `Ŝ` (`hexSVar₁_isModif (𝟙 u) (𝟙 t) S` with the unit constraints). -/
theorem braidNat_id_tensor_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    (braidNat (𝟙 (u ⊗ t)) S).hom =
      (tensorIdLeft u t S).inv ▷ braid (u ⊗ t) (z₁ ⊗ z₂) ≫
        ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ◁ (hexSVar₁ u t (z₁ ⊗ z₂)).hom ≫
        (compNat (assocNat (𝟙 u) (𝟙 t) S) (compNat (whiskerNatLeft (𝟙 u) (braidNat (𝟙 t) S))
          (compNat (assocInvNat (𝟙 u) S (𝟙 t)) (compNat (whiskerNatRight (braidNat (𝟙 u) S) (𝟙 t))
            (assocNat S (𝟙 u) (𝟙 t)))))).hom ≫
        (hexSVar₁ u t (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) ≫
        braid (u ⊗ t) (unitObj B) ◁ (tensorIdRight S u t).hom := by
  have H := (hexSVar₁_isModif (𝟙 u) (𝟙 t) S).eq
  have N := braidNat_natural (B := B) ((tensorFun B).mapId (u, t)).hom (𝟙 S)
  have hB : (braidNat (𝟙 u ⊗ₘ 𝟙 t) S).hom =
      ((𝟙 u ⊗ₘ 𝟙 t) ⊗ₘ S) ◁ (hexSVar₁ u t (z₁ ⊗ z₂)).hom ≫
        (compNat (assocNat (𝟙 u) (𝟙 t) S) (compNat (whiskerNatLeft (𝟙 u) (braidNat (𝟙 t) S))
          (compNat (assocInvNat (𝟙 u) S (𝟙 t)) (compNat (whiskerNatRight (braidNat (𝟙 u) S) (𝟙 t))
            (assocNat S (𝟙 u) (𝟙 t)))))).hom ≫
        (hexSVar₁ u t (unitObj B)).inv ▷ (S ⊗ₘ (𝟙 u ⊗ₘ 𝟙 t)) := by
    rw [← Category.assoc, H, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have N' : (tensorIdLeft u t S).hom ▷ braid (u ⊗ t) (z₁ ⊗ z₂) ≫ (braidNat (𝟙 (u ⊗ t)) S).hom =
      (braidNat (𝟙 u ⊗ₘ 𝟙 t) S).hom ≫ braid (u ⊗ t) (unitObj B) ◁ (tensorIdRight S u t).hom := N
  rw [← cancel_epi ((tensorIdLeft u t S).hom ▷ braid (u ⊗ t) (z₁ ⊗ z₂)), N', hB]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]


/-- **L1a in the `Ŝ`/`R̂` form**: `ν_{u⊗t,Z}` as the splits `Ŝ(u,t,Z) ▷ b_{Z,u⊗t}`, `Ŝ-target ◁ R̂(Z,u,t)`, then the
cancellations in the split word `a (u ⊗ b_{t,Z}) a• (b_{u,Z} ⊗ t) a a• (b_{Z,u} ⊗ t) a (u ⊗ b_{Z,t}) a•`: the unit of
`a_{Z,u,t}` backwards, `ν_{u,Z} ⊗ U_t`, the counit of `a_{u,Z,t}`, `U_u ⊗ ν_{t,Z}`, the unit of `a_{u,t,Z}` backwards. -/
def syllepsisVar₁Split : braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≅ 𝟙 ((u ⊗ t) ⊗ Z) :=
  whiskerRightIso (hexSVar₁ u t Z) (braid Z (u ⊗ t)) ≪⊗≫
    whiskerLeftIso (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t)
      (hexRVar₁ Z u t) ≪⊗≫
    whiskerLeftIso (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t))
      (whiskerRightIso (assocUnit Z u t).symm
        ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)) ≪⊗≫
    whiskerLeftIso (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t)
      (whiskerRightIso (whiskerRightEquivCounit (syllepsis u Z) t)
        (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)) ≪⊗≫
    whiskerLeftIso (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z))
      (whiskerRightIso (assocCounit u Z t) ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)) ≪⊗≫
    whiskerLeftIso (assoc u t Z)
      (whiskerRightIso (whiskerLeftEquivCounit u (syllepsis t Z)) (assocInv u t Z)) ≪⊗≫
    (assocUnit u t Z).symm

/-- Two 2-cells `b_{u⊗t,Z} ⊙ b_{Z,u⊗t} ⇒ U` agree once they agree after `a• ◁ (α⁻¹ ≫ − ▷ a ≫ λ)`. -/
theorem eq_of_assocInv_whiskerLeft_eq {θ₁ θ₂ : braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ⟶ 𝟙 ((u ⊗ t) ⊗ Z)}
    (h : assocInv u t Z ◁ ((α_ (braid (u ⊗ t) Z) (braid Z (u ⊗ t)) (assoc u t Z)).inv ≫ θ₁ ▷ assoc u t Z ≫
        (λ_ (assoc u t Z)).hom) =
      assocInv u t Z ◁ ((α_ (braid (u ⊗ t) Z) (braid Z (u ⊗ t)) (assoc u t Z)).inv ≫ θ₂ ▷ assoc u t Z ≫
        (λ_ (assoc u t Z)).hom)) : θ₁ = θ₂ := by
  have h' := congrArg (Bicategory.leftCancel (assocUnit u t Z).symm) h
  rw [Bicategory.leftCancel_whiskerLeft, Bicategory.leftCancel_whiskerLeft, cancel_epi, cancel_mono] at h'
  have h'' := congrArg (Bicategory.rightCancel (assocUnit u t Z)) h'
  rwa [Bicategory.rightCancel_whiskerRight, Bicategory.rightCancel_whiskerRight] at h''

/-- `Ŝ(u,t,Z)` whiskered by `a•_{Z,u,t}` and closed by `η_{Z,u,t}⁻¹` is `S'_1(u,t,Z)` (`hexSVarFirst`): the (V3) round trip. -/
theorem hexSVar₁_demate :
    (hexSVar₁ u t Z).hom ▷ assocInv Z u t ⊗≫
        (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁ (assocUnit Z u t).inv ⊗≫
        𝟙 _ =
      (hexSVarFirst u t Z).hom := by
  have H := Cattrace.varSrcLast_whiskerRight_cancel (assocCounit Z u t).symm (assocUnit Z u t).symm
    (assoc_right_triangle' Z u t) (hexSVarFirst u t Z)
  simp only [Iso.symm_hom] at H
  rw [← H]
  simp only [hexSVar₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, comp_whiskerRight]
  bicategory

/-- `S'_1(u,t,Z)` whiskered by `a•_{u,t,Z}` and closed by `ε_{u,t,Z}` is `S(u,t,Z)`: the (V1) round trip. -/
theorem hexSVarFirst_demate :
    assocInv u t Z ◁ (hexSVarFirst u t Z).hom ⊗≫ (assocCounit u t Z).hom ▷ hexSTgt u t Z ⊗≫ 𝟙 _ =
      (hexS u t Z).hom := by
  have H := Cattrace.varSrcFirst_whiskerLeft_cancel (assocCounit u t Z).symm (assocUnit u t Z).symm
    (assoc_right_triangle' u t Z) (hexS u t Z)
  simp only [Iso.symm_inv] at H
  rw [← H]
  simp only [hexSVarFirst]
  bicategory

/-- `R̂(Z,u,t)` whiskered by `a_{u,t,Z}` and closed by `ε_{u,t,Z}` is `varSrcFirst (assocCounit Z u t) (hexR Z u t)`:
the (V3) round trip. -/
theorem hexRVar₁_demate :
    (hexRVar₁ Z u t).hom ▷ assoc u t Z ⊗≫
        (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁ (assocCounit u t Z).hom ⊗≫
        𝟙 _ =
      (varSrcFirst (assocCounit Z u t) (hexR Z u t)).hom := by
  have H := Cattrace.varSrcLast_whiskerRight_cancel (assocUnit u t Z) (assocCounit u t Z)
    (assoc_left_triangle u t Z) (varSrcFirst (assocCounit Z u t) (hexR Z u t))
  rw [← H]
  simp only [hexRVar₁, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, comp_whiskerRight]
  bicategory

set_option maxHeartbeats 1600000 in
/-- The core computation for L1a': `a• ◁ (α⁻¹ ≫ Split ▷ a ≫ λ) ≫ ε` equals the bundle frame's `pre⁻¹ ≫ (L1a right side)`. -/
theorem split_theta_eq :
    assocInv u t Z ◁ ((α_ (braid (u ⊗ t) Z) (braid Z (u ⊗ t)) (assoc u t Z)).inv ≫
        (syllepsisVar₁Split u t Z).hom ▷ assoc u t Z ≫ (λ_ (assoc u t Z)).hom) ≫ (assocCounit u t Z).hom =
      (bundlePrefix u t Z).inv ≫
        ((hexS u t Z).hom ▷ hexRSrc Z u t ≫ hexSTgt u t Z ◁ (hexR Z u t).hom ≫
          (strandsSyllepsisFrame u t Z).hom) := by
  calc _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((hexSVar₁ u t Z).hom ▷ braid Z (u ⊗ t) ≫
          (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t) ≫ assoc Z u t) ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ◁
          ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((assoc u t Z ◁ ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z)) ▷
          assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((assocUnit u t Z).inv ▷ assoc u t Z) ⊗≫ (assocCounit u t Z).hom := by
        simp only [syllepsisVar₁Split, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
          whiskerLeftIso_hom, whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ◁
          ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((assoc u t Z ◁ ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z)) ▷
          assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((assocUnit u t Z).inv ▷ assoc u t Z) ⊗≫ (assocCounit u t Z).hom := by
        rw [← whisker_exchange]
    -- step 2: re-pair the outer unit/counit of `a_{u,t,Z}` (zigzag)
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ◁
          ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((assoc u t Z ◁ ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z)) ▷
          assoc u t Z) ⊗≫
        (assocInv u t Z ◁ ((assocUnit u t Z).inv ▷ assoc u t Z) ≫ assocInv u t Z ◁ (λ_ (assoc u t Z)).hom ≫
          (assocCounit u t Z).hom) := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ◁
          ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((assoc u t Z ◁ ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z)) ▷
          assoc u t Z) ⊗≫
        (assocCounit u t Z).hom ▷ (assocInv u t Z ≫ assoc u t Z) ⊗≫ (assocCounit u t Z).hom := by
        rw [zigzag_repair]; bicategory
    -- step 3a: the outer counit passes the `U_u ⊗ ν_{t,Z}` cell
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ◁
          ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        (assocInv u t Z ◁ ((assoc u t Z ◁ ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z)) ▷
          assoc u t Z) ⊗≫
          (assocCounit u t Z).hom ▷ ((𝟙 (u ⊗ (t ⊗ Z)) ≫ assocInv u t Z) ≫ assoc u t Z)) ⊗≫
        (assocCounit u t Z).hom := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z)) ◁
          ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        ((assocCounit u t Z).hom ▷ ((((𝟙 u ⊗ₘ braid t Z) ≫ (𝟙 u ⊗ₘ braid Z t)) ≫ assocInv u t Z) ≫ assoc u t Z) ⊗≫
          ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z) ⊗≫
        (assocCounit u t Z).hom := by
        rw [pass_counit]; bicategory
    -- step 3b: the outer counit passes the counit cell of `a_{u,Z,t}`
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        (assocInv u t Z ◁ ((assoc u t Z ◁ ((𝟙 u ⊗ₘ braid t Z) ◁
            ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)))) ▷ assoc u t Z) ⊗≫
          (assocCounit u t Z).hom ▷
            (((𝟙 u ⊗ₘ braid t Z) ≫ (𝟙 (u ⊗ (Z ⊗ t)) ≫ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ≫ assoc u t Z)) ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
          ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
            (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z) ⊗≫
        (assocCounit u t Z).hom ▷
          (((𝟙 u ⊗ₘ braid t Z) ≫ ((assocInv u Z t ≫ assoc u Z t) ≫ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ≫
            assoc u t Z) ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        rw [pass_counit]; bicategory
    -- step 3c: the outer counit passes the `ν_{u,Z} ⊗ U_t` cell
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        (assocInv u t Z ◁ ((assoc u t Z ◁ (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁
            ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)))) ▷ assoc u t Z) ⊗≫
          (assocCounit u t Z).hom ▷
            ((((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ≫
              (𝟙 ((u ⊗ Z) ⊗ t) ≫ (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ≫ assoc u t Z)) ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom ≫
          (hexSVar₁ u t Z).hom ▷ (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫
            assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁
          ((assocUnit Z u t).inv ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷
            assoc u t Z) ⊗≫
        (assocCounit u t Z).hom ▷
          ((((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ≫
            (((braid u Z ⊗ₘ 𝟙 t) ≫ (braid Z u ⊗ₘ 𝟙 t)) ≫ (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ≫
            assoc u t Z) ⊗≫
        (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
          (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        rw [pass_counit]; bicategory
    -- step 4a: `Ŝ` and `η_{Z,u,t}⁻¹` demate to `S'_1(u,t,Z)`
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((((hexSVar₁ u t Z).hom ▷ assocInv Z u t ⊗≫
            (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t)) ◁ (assocUnit Z u t).inv ⊗≫
            𝟙 (assoc u t Z ≫ (𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t ≫ (braid u Z ⊗ₘ 𝟙 t))) ▷
          ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        (assocCounit u t Z).hom ▷ ((((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ≫
            (((braid u Z ⊗ₘ 𝟙 t) ≫ (braid Z u ⊗ₘ 𝟙 t)) ≫ (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ≫
            assoc u t Z) ⊗≫
        (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
          (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (((hexSVarFirst u t Z).hom ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z)) ▷ assoc u t Z) ⊗≫
        (assocCounit u t Z).hom ▷ ((((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ≫
            (((braid u Z ⊗ₘ 𝟙 t) ≫ (braid Z u ⊗ₘ 𝟙 t)) ≫ (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ≫
            assoc u t Z) ⊗≫
        (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
          (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        rw [hexSVar₁_demate]
    -- step 4b: `S'_1(u,t,Z)` and the outer counit demate to `S(u,t,Z)`
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        ((assocInv u t Z ◁ (hexSVarFirst u t Z).hom ⊗≫ (assocCounit u t Z).hom ▷ hexSTgt u t Z ⊗≫
            𝟙 (hexSTgt u t Z)) ▷
          ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z ≫ assoc u t Z)) ⊗≫
        (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
          (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        (hexS u t Z).hom ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z ≫ assoc u t Z) ⊗≫
        (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
          (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ ((𝟙 u ⊗ₘ braid Z t) ≫ assocInv u t Z))) ▷ assoc u t Z ⊗≫
        ((whiskerLeftEquivCounit u (syllepsis t Z)).hom ▷ assocInv u t Z) ▷ assoc u t Z ⊗≫
        (assocCounit u t Z).hom := by
        rw [hexSVarFirst_demate]
    -- step 5: the last counit passes the whole prefix (one whisker exchange)
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        (((hexS u t Z).hom ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ⊗≫
            (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ (𝟙 u ⊗ₘ braid Z t))) ⊗≫
            (whiskerLeftEquivCounit u (syllepsis t Z)).hom) ▷ (assocInv u t Z ≫ assoc u t Z) ≫ 𝟙 (u ⊗ (t ⊗ Z)) ◁ (assocCounit u t Z).hom) ⊗≫
        𝟙 (𝟙 (u ⊗ (t ⊗ Z))) := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ ((braid (u ⊗ t) Z ◁ (hexRVar₁ Z u t).hom) ▷ assoc u t Z) ⊗≫
        (((assocInv u t Z ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ≫ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t))) ◁ (assocCounit u t Z).hom ≫ ((hexS u t Z).hom ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ⊗≫
            (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ (𝟙 u ⊗ₘ braid Z t))) ⊗≫
            (whiskerLeftEquivCounit u (syllepsis t Z)).hom) ▷ 𝟙 (u ⊗ (t ⊗ Z))) ⊗≫ 𝟙 (𝟙 (u ⊗ (t ⊗ Z))) := by
        rw [← whisker_exchange]
    -- step 5c: `R̂` and the counit demate to `varSrcFirst (assocCounit Z u t) (hexR Z u t)`
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (braid (u ⊗ t) Z ◁ ((hexRVar₁ Z u t).hom ▷ assoc u t Z ⊗≫
          (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ◁ (assocCounit u t Z).hom ⊗≫
          𝟙 (assocInv Z u t ≫ (braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
        ((hexS u t Z).hom ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ⊗≫
            (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ (𝟙 u ⊗ₘ braid Z t))) ⊗≫
            (whiskerLeftEquivCounit u (syllepsis t Z)).hom) ▷ 𝟙 (u ⊗ (t ⊗ Z)) ⊗≫ 𝟙 (𝟙 (u ⊗ (t ⊗ Z))) := by
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (braid (u ⊗ t) Z ◁ (varSrcFirst (assocCounit Z u t) (hexR Z u t)).hom) ⊗≫
        ((hexS u t Z).hom ▷ ((braid Z u ⊗ₘ 𝟙 t) ≫ assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)) ⊗≫
            (((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ (𝟙 u ⊗ₘ braid Z t))) ⊗≫
            (whiskerLeftEquivCounit u (syllepsis t Z)).hom) ▷ 𝟙 (u ⊗ (t ⊗ Z)) ⊗≫ 𝟙 (𝟙 (u ⊗ (t ⊗ Z))) := by
        rw [hexRVar₁_demate]
    -- step 6: the hexagons in the order of L1a's frame
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (braid (u ⊗ t) Z ◁ ((λ_ (braid Z (u ⊗ t) ≫ assoc u t Z)).inv ≫
          (assocCounit Z u t).inv ▷ (braid Z (u ⊗ t) ≫ assoc u t Z) ≫
          (α_ (assocInv Z u t) (assoc Z u t) (braid Z (u ⊗ t) ≫ assoc u t Z)).hom)) ⊗≫
        ((assocInv u t Z ≫ braid (u ⊗ t) Z ≫ assocInv Z u t) ◁ (hexR Z u t).hom ≫
          (hexS u t Z).hom ▷ hexRTgt Z u t) ⊗≫
        ((((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ (𝟙 u ⊗ₘ braid Z t))) ⊗≫
            (whiskerLeftEquivCounit u (syllepsis t Z)).hom) ⊗≫ 𝟙 (𝟙 (u ⊗ (t ⊗ Z))) := by
        simp only [varSrcFirst, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
        bicategory
    _ = 𝟙 (assocInv u t Z ≫ braid (u ⊗ t) Z ≫ braid Z (u ⊗ t) ≫ assoc u t Z) ⊗≫
        assocInv u t Z ◁ (braid (u ⊗ t) Z ◁ ((λ_ (braid Z (u ⊗ t) ≫ assoc u t Z)).inv ≫
          (assocCounit Z u t).inv ▷ (braid Z (u ⊗ t) ≫ assoc u t Z) ≫
          (α_ (assocInv Z u t) (assoc Z u t) (braid Z (u ⊗ t) ≫ assoc u t Z)).hom)) ⊗≫
        ((hexS u t Z).hom ▷ hexRSrc Z u t ≫ hexSTgt u t Z ◁ (hexR Z u t).hom) ⊗≫
        ((((𝟙 u ⊗ₘ braid t Z) ≫ assocInv u Z t) ◁ ((whiskerRightEquivCounit (syllepsis u Z) t).hom ▷
              (assoc u Z t ≫ (𝟙 u ⊗ₘ braid Z t)))) ⊗≫
            ((𝟙 u ⊗ₘ braid t Z) ◁ ((assocCounit u Z t).hom ▷ (𝟙 u ⊗ₘ braid Z t))) ⊗≫
            (whiskerLeftEquivCounit u (syllepsis t Z)).hom) ⊗≫ 𝟙 (𝟙 (u ⊗ (t ⊗ Z))) := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [bundlePrefix, strandsSyllepsisFrame, compCounit₂, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv,
          whiskerLeftIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
        bicategory

/-- **L1a in the `Ŝ`/`R̂` form**: `ν_{u⊗t,Z} = syllepsisVar₁Split u t Z`, from `syllepsis_tensor_left` by `split_theta_eq` and the
cancellations along `a_{u,t,Z}`. -/
theorem syllepsis_tensor_var₁ : syllepsis (u ⊗ t) Z = syllepsisVar₁Split u t Z := by
  apply Iso.ext
  apply eq_of_assocInv_whiskerLeft_eq
  rw [← cancel_mono (assocCounit u t Z).hom, split_theta_eq, assocInv_whiskerLeft_theta, ← syllepsis_tensor_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]


end S1Proof

end

end BraidedMonoidalBicategory
end Cattrace
