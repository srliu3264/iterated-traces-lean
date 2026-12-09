import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.Halves
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.DPassLetters

/-!
# Brick TΞ, junction J_D (first part): the cut of the `D`-pass of the half-opened word

DAG node `lem_three_block_xi_pass_cut` (a junction of region SqB of `lem_three_block_xi_associativity`; G2 hand tx, 2026-12-02;
`lean/.sandbox/G2/txi_tx/REGIONS.md` §5). Source: Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`, the braiding as a pseudonatural
transformation (l. 1119: its composition axiom and its 2-naturality); the statements are the agent's.

In the brick the block `D` passes the half-opened word `xiMid C A B` of `Ξ_{C,A,B}` as a whole (ONE pseudonaturality cell
`b_{(xiMid C A B, U_D)}`: this is what makes the 2-naturality of the braiding at `Ξ_{C,A,B}` — the tetrahedron — a single citation), while on the other
side of the junction `D` has passed its letters one group at a time. This module states the cut, in generic letters:

* `xiSwaps P Q R = (b_{Q,P} ⊗ R) ⊙ a_{P,Q,R} ⊙ (P ⊗ b_{Q,R}) : (Q ⊗ P) ⊗ R → P ⊗ (R ⊗ Q)` — the two swaps of the half-opened word with the
  associator between them (in `xiMid X Y Z` they are the letters `(b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b_{Z,Y}) = xiSwaps X Z Y`);
* `braidNat_xiSwaps_eq_pass`: the pass of `xiSwaps P Q R` is the pasting `xiSwapsPass` of the passes of its three letters;
* `braidNat_xiMid_eq_pass`: the pass of `xiMid X Y Z` is the pasting `xiMidPass` of the pass of the rotation `b_{Y,Z⊗X}` (closed by `R_1(Y,Z,X)⁻¹`),
  the pass of `xiSwaps X Z Y` and the pass of `a•_{X,Y,Z}`.

SECOND PART of J_D (not stated yet: it needs the vertex words of the middle square, `REGIONS.md` §5): the three letter passes of `xiSwapsPass P Q R D`
in OPENED form, with `(P,Q,R) = (C,B,A)` in the brick — `b_{(b_{Q,P} ⊗ U_R, U_D)}` by `braidNat_tensor_fst_right (braid Q P) R D`
(`BraidingNaturalityTensorFactor`: the single slide `b_{(b_{Q,P},U_D)} ⊗ R` between the openings `S_1(P⊗Q,R,D)`, `S_1(Q⊗P,R,D)` — the frame's
`S_{B⊗C,A,D}`), `b_{(U_P ⊗ b_{Q,R}, U_D)}` by `braidNat_tensor_fst_left (braid Q R) P D` (the single slide `P ⊗ b_{(b_{Q,R},U_D)}` between
`S_1(P,Q⊗R,D)`, `S_1(P,R⊗Q,D)` — the frame's `S_{C,A⊗B,D}`), and `b_{(a_{P,Q,R},U_D)}` by `braidNatR_assoc_eq_free P Q R D`
(`CyclicShiftSyllepsisMate.BrickSlideRAssocFree`: Stay's (3,1) at `(P,Q,R,D)` solved for the slide; equivalently
`blockStrand_openNested_eq_openAssoc P Q R D`, the two merge orders `RD·(QD·PD)` and `(RD·QD)·PD` of the three `D`-crossings).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section Words

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- The two swaps of a half-opened word with the associator between them: `(b_{Q,P} ⊗ R) ⊙ a_{P,Q,R} ⊙ (P ⊗ b_{Q,R})`. -/
abbrev xiSwaps (P Q R : B) : (Q ⊗ P) ⊗ R ⟶ P ⊗ (R ⊗ Q) :=
  (braid Q P ⊗ₘ 𝟙 R) ≫ assoc P Q R ≫ (𝟙 P ⊗ₘ braid Q R)

/-- The pass of `xiSwaps P Q R` letter by letter: the tensorator splitting `xiSwaps ⊗ D`, the pseudonaturality cells of `b_{−,D}` at
`P ⊗ b_{Q,R}`, at `a_{P,Q,R}` and at `b_{Q,P} ⊗ R`, the tensorator merging `D ⊗ xiSwaps`. -/
def xiSwapsPass (P Q R D : B) :
    (xiSwaps P Q R ⊗ₘ 𝟙 D) ≫ braid (P ⊗ (R ⊗ Q)) D ≅ braid ((Q ⊗ P) ⊗ R) D ≫ (𝟙 D ⊗ₘ xiSwaps P Q R) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (braid Q P ⊗ₘ 𝟙 R) (assoc P Q R) (𝟙 P ⊗ₘ braid Q R) D).symm (braid (P ⊗ (R ⊗ Q)) D) ≪⊗≫
    whiskerLeftIso (((braid Q P ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 D) ≫ (assoc P Q R ⊗ₘ 𝟙 D)) (braidNat (𝟙 P ⊗ₘ braid Q R) (𝟙 D)) ≪⊗≫
    whiskerLeftIso ((braid Q P ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 D)
      (whiskerRightIso (braidNat (assoc P Q R) (𝟙 D)) (𝟙 D ⊗ₘ (𝟙 P ⊗ₘ braid Q R))) ≪⊗≫
    whiskerRightIso (braidNat (braid Q P ⊗ₘ 𝟙 R) (𝟙 D)) ((𝟙 D ⊗ₘ assoc P Q R) ≫ (𝟙 D ⊗ₘ (𝟙 P ⊗ₘ braid Q R))) ≪⊗≫
    whiskerLeftIso (braid ((Q ⊗ P) ⊗ R) D) (tensorLeftComp₃ D (braid Q P ⊗ₘ 𝟙 R) (assoc P Q R) (𝟙 P ⊗ₘ braid Q R)) ≪⊗≫
    Iso.refl _

/-- The half-opened word with its first rotation closed again: `xiMid X Y Z ≅ b_{Y,Z⊗X} ⊙ xiSwaps X Z Y ⊙ a•_{X,Y,Z}` by `R_1(Y,Z,X)⁻¹`. -/
def xiMidClose (X Y Z : B) : xiMid X Y Z ≅ braid Y (Z ⊗ X) ≫ xiSwaps X Z Y ≫ assocInv X Y Z :=
  Iso.refl _ ≪⊗≫ whiskerRightIso (hexRVar₁ Y Z X).symm (xiSwaps X Z Y ≫ assocInv X Y Z) ≪⊗≫ Iso.refl _

/-- The pass of `xiMid X Y Z` in three groups: the first rotation closed (`R_1(Y,Z,X)⁻¹ ⊗ D`), the tensorator, the pseudonaturality cells of
`b_{−,D}` at `a•_{X,Y,Z}`, at `xiSwaps X Z Y` and at `b_{Y,Z⊗X}`, the tensorator, the first rotation reopened under `D ⊗ −`. -/
def xiMidPass (X Y Z D : B) :
    (xiMid X Y Z ⊗ₘ 𝟙 D) ≫ braid ((X ⊗ Y) ⊗ Z) D ≅ braid (Y ⊗ (Z ⊗ X)) D ≫ (𝟙 D ⊗ₘ xiMid X Y Z) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (tensorRightIso₁₁ (xiMidClose X Y Z) D) (braid ((X ⊗ Y) ⊗ Z) D) ≪⊗≫
    whiskerRightIso (tensorRightComp₃ (braid Y (Z ⊗ X)) (xiSwaps X Z Y) (assocInv X Y Z) D).symm (braid ((X ⊗ Y) ⊗ Z) D) ≪⊗≫
    whiskerLeftIso ((braid Y (Z ⊗ X) ⊗ₘ 𝟙 D) ≫ (xiSwaps X Z Y ⊗ₘ 𝟙 D)) (braidNat (assocInv X Y Z) (𝟙 D)) ≪⊗≫
    whiskerLeftIso (braid Y (Z ⊗ X) ⊗ₘ 𝟙 D)
      (whiskerRightIso (braidNat (xiSwaps X Z Y) (𝟙 D)) (𝟙 D ⊗ₘ assocInv X Y Z)) ≪⊗≫
    whiskerRightIso (braidNat (braid Y (Z ⊗ X)) (𝟙 D)) ((𝟙 D ⊗ₘ xiSwaps X Z Y) ≫ (𝟙 D ⊗ₘ assocInv X Y Z)) ≪⊗≫
    whiskerLeftIso (braid (Y ⊗ (Z ⊗ X)) D) (tensorLeftComp₃ D (braid Y (Z ⊗ X)) (xiSwaps X Z Y) (assocInv X Y Z)) ≪⊗≫
    whiskerLeftIso (braid (Y ⊗ (Z ⊗ X)) D) (tensorLeftIso₁₁ D (xiMidClose X Y Z).symm) ≪⊗≫
    Iso.refl _

end Words

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **Junction J_D of brick TΞ, the cut of the two swaps** (DAG node `lem_three_block_xi_pass_cut`): the pseudonaturality cell of the braiding
`b_{−,D}` at the composite `xiSwaps P Q R = (b_{Q,P} ⊗ R) ⊙ a_{P,Q,R} ⊙ (P ⊗ b_{Q,R})` is the pasting of the cells at its three letters.

Proof (in words). The composition axiom of the pseudonatural transformation `b` (`Pseudofunctor.StrongTrans.naturality_comp`), in the landed form
`braidNat_comp_hom' f f' g g'` (`SlotGenericCells`): `b_{(f ⊙ f', g ⊙ g')}` is the tensorator, `(f ⊗ g) ◁ b_{(f',g')}`, `b_{(f,g)} ▷ (g' ⊗ f')`, the
inverse tensorator. Apply it twice (at `f = b_{Q,P} ⊗ R`, `f' = a_{P,Q,R} ⊙ (P ⊗ b_{Q,R})`, then inside at `a_{P,Q,R}`, `P ⊗ b_{Q,R}`), with
`g = g' = U_D` after replacing `U_D` by `U_D ⊙ U_D` through the 2-naturality `braidNat_natural (𝟙 _) (λ_ (𝟙 D)).inv` (`BraidingNaturality`); the
tensorators `tensor.mapComp` at `(−, U_D)` with the unitor of `U_D` are `tensorRightComp`, `tensorLeftComp` (`Struct`), and two of them compose to
`tensorRightComp₃`, `tensorLeftComp₃` by definition; `whisker_exchange`; coherence (`Iso.ext`, unfold `xiSwapsPass`, `bicategory` on the short
word). -/
theorem braidNat_xiSwaps_eq_pass (P Q R D : B) : braidNat (xiSwaps P Q R) (𝟙 D) = xiSwapsPass P Q R D := by
  exact braidNat_comp₃_unit_eq_pass D (braid Q P ⊗ₘ 𝟙 R) (assoc P Q R) (𝟙 P ⊗ₘ braid Q R)

/-- **Junction J_D of brick TΞ, the cut of the half-opened word** (DAG node `lem_three_block_xi_pass_cut`): the pseudonaturality cell of the
braiding `b_{−,D}` at `xiMid X Y Z` is the pasting `xiMidPass` — the first rotation closed, the cells at `b_{Y,Z⊗X}`, at `xiSwaps X Z Y` and at
`a•_{X,Y,Z}`, the first rotation reopened.

Proof (in words). (1) The 2-naturality of the braiding at the 2-cell `xiMidClose X Y Z : xiMid X Y Z ≅ b_{Y,Z⊗X} ⊙ xiSwaps X Z Y ⊙ a•_{X,Y,Z}`
(`braidNat_natural (xiMidClose X Y Z).hom (𝟙 (𝟙 D))`): `b_{(xiMid,U_D)}` is `(xiMidClose ⊗ D)`, the cell at the closed word, `(D ⊗ xiMidClose⁻¹)`
(`tensorRightIso₁₁`, `tensorLeftIso₁₁` are `⊗` applied to `(θ, 𝟙)`, `(𝟙, θ)`). (2) The cell at the closed word is cut by the composition axiom
`braidNat_comp_hom'` twice, as in `braidNat_xiSwaps_eq_pass`. `Iso.ext`, `whisker_exchange`, coherence on the three-letter word. -/
theorem braidNat_xiMid_eq_pass (X Y Z D : B) : braidNat (xiMid X Y Z) (𝟙 D) = xiMidPass X Y Z D := by
  exact braidNat_conj_comp₃_unit_eq_pass D (xiMidClose X Y Z)

end BraidedMonoidalBicategory

end Cattrace
