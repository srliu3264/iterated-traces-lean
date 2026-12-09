import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideAssocUnkillM2

/-!
# The un-kill through the type-A strand slide — moves 7–9 of 10

Part module of the brick `strandSlideAssocUnkill_eq_Block` (BrickStrandSlideAssocUnkill; G1 hand RB2, 2026-12-02, with SU2's move
engine; used by `lem_cyclic_shift_braiding_syllepsis_compat`, Stage 3, HEAD block, the normal form of the `P'`-side, Region6f5a: the
designer's condition that the un-kill of `S×R` stand in block form), generic in a symmetric monoidal bicategory and in the letters
`X P Q T`. A strand `X` crosses `P` and `Q`, in the bracketing `R(X; P, Q, T)` up to the letter `P ⊗ a_{Q,X,T}`; its crossing with `T` is created by
an un-kill of the pair `b_{X,T} b_{T,X}` behind that letter, and `X` then slides across `a_{P,Q,T}` (LA's type-A cell `strandSlideAssoc X P Q T`,
after the inverse counits of `P ⊗ a_{Q,T,X}` and `a_{P,Q⊗T,X}` have inserted the last two letters of `R(X; P, Q, T)` with their partners). The
un-kill comes in the nested form `(whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T)))⁻¹` (a strand of
`syllepsisHexRStrandsW`); the slide carries the first letter of the pair back across `a_{P,Q,X⊗T}`. By SL-La in block form the same 2-cell is:
the head of the slide `strandSlideAssocHead X P Q T` (its first ten cells: they do not touch the third crossing), the un-kill in BLOCK form
`(whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T))⁻¹` in front of `a_{P,Q,X⊗T}` — the form in which BRK-N
(`braid_kill_through_interchange_right_eq`) states a kill — the second letter of the pair carried across `a_{P,Q,X⊗T}`
(`(tensorIdLeft P Q (braid T X))⁻¹`, `assocNat (𝟙 P) (𝟙 Q) (braid T X)`), and one pentagon cell, the first variation
`varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm` of `π⁻¹_{P,Q,T,X}` (what remains of the two inserted pairs, `pentVar₂ P Q T X`
and the last unit removal of the slide after two zigzags).
This module: a part of the hom-level move chain from the nested form (four cells) to the block form (five cells) on the bare
window. A move is the rewrite of a window of consecutive cells (a definition unfolded, SL-La, a zigzag removed) or the exchange of
two groups of cells that act on disjoint letters (one `whisker_exchange`); each theorem is a calc through the pinned forms of its
moves.

Names of the cells in the docstrings: `sA` is `strandSlideAssoc X P Q T` (fourteen cells), `sAh` its head `strandSlideAssocHead X P Q T`
(the first ten cells), and `c1f3b⁻¹ c1f3a⁻¹ p2b c1u3⁻¹` its last four cells (`c1f3a c1f3b` the `a`-square at the crossing with `T`, `p2b`
`pentVar₂ P Q T X`, `c1u3` the unit of `a_{P,Q⊗T,X}`); `kN` is the nested kill `whiskerLeftEquivCounit P (whiskerLeftEquivCounit Q (syllepsis X T))`,
`kB` the block kill `whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)`; `tIs` is `(tensorIdLeft P Q (braid T X))⁻¹`, `aNs` is
`assocNat (𝟙 P) (𝟙 Q) (braid T X)`; `eT`, `eB` are the counits of `P ⊗ a_{Q,T,X}` and of `a_{P,Q⊗T,X}`, `c1u4` the unit of `P ⊗ a_{Q,T,X}`; `F0p` is
`varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm`; `⁻¹` marks the inverse cell.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- Moves 7–9 of the boundary between the nested form and the block form of the un-kill: `eB⁻¹` and `F0p c1u4⁻¹` are exchanged; `eT⁻¹` and `F0p` are exchanged; the zigzag `eT⁻¹ c1u4⁻¹` is removed by `whiskerLeft_assoc_counitInv_unitInv_window`. -/
theorem strandSlideAssocUnkill_moves₃ (X P Q T : B) :
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assoc P Q (T ⊗ X)) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ (((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ (assocInv P (Q ⊗ T) X ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) =
    𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ (((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := by
  calc _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assoc P Q (T ⊗ X)) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((_ ◁ (assocCounit P (Q ⊗ T) X).inv ≫ (𝟙 (assoc P Q (T ⊗ X) ≫ (𝟙 P ⊗ₘ assocInv Q T X)) ⊗≫
            ((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ assocInv Q T X)) ⊗≫
            (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv) ⊗≫
            𝟙 (assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X)) ▷ _) ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := by bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((_ ◁ (whiskerLeftEquivCounit P (assocCounit Q T X)).inv ≫ ((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ _) ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = 𝟙 ((𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T)) ⊗≫
        (strandSlideAssocHead X P Q T).hom ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ◁ ((whiskerLeftEquivCounit (P ⊗ Q) (syllepsis X T)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((tensorIdLeft P Q (braid T X)).inv ▷ (assoc P Q (X ⊗ T))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ ((assocNat (𝟙 P) (𝟙 Q) (braid T X)).hom) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T)) ◁ (((varSrcFirst (assocCounit (P ⊗ Q) T X) (pentagonator P Q T X).symm)).hom ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((𝟙 ((𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
            ((𝟙 P ⊗ₘ assoc Q T X)) ◁ ((whiskerLeftEquivCounit P (assocCounit Q T X)).inv) ⊗≫
            (whiskerLeftEquivUnit P (assocUnit Q T X)).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X)) ⊗≫
            𝟙 ((𝟙 P ⊗ₘ assoc Q T X))) ▷ ((𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X) ◁ ((assocCounit P (Q ⊗ T) X).inv ▷ ((𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ◁ ((assocUnit P (Q ⊗ T) X).inv ▷ (assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X)))) ⊗≫
        𝟙 (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≫ (assoc P Q T ⊗ₘ 𝟙 X) ≫ assoc P (Q ⊗ T) X ≫ (𝟙 P ⊗ₘ assoc Q T X) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid T X))) := by
      conv_lhs => rw [whisker_exchange]
      bicategory
    _ = _ := by
      conv_lhs => rw [Cattrace.MonoidalBicategory.whiskerLeft_assoc_counitInv_unitInv_window P Q T X]
      bicategory

end BraidedMonoidalBicategory
end Cattrace
