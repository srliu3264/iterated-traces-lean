import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickStrandSlideCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.AssocInvNatSymmVmateWeak
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.PentRevOtherHand

/-!
# The slide cell of type A′ is the vertical mate of the slide cell of type A

Part module of the slide identity of type A′ (`strandSlideAssocInv_eq`, `BrickStrandSlideAi`) of the word-level tetrahedron brick of
`lem_cyclic_shift_braiding_syllepsis_compat` (G3 hand KT on loan to G1, 2026-12-02; cells and words: `BrickStrandSlideCells`, G1 hand LA).
Generic in `X P Q T`; a frame identity on the open words — no axiom of the braiding is used (the crossings `b_{X,P}`, `b_{X,Q}`, `b_{X,T}` enter
only through the naturality of `a` and `a•`).

**Statement.** `strandSlideAssoc X P Q T : A ⊙ R ≅ L ⊙ B` (fourteen cells) and `strandSlideAssocInv X P Q T : A• ⊙ L ≅ R ⊙ B•` (eleven cells), with
`A = X ⊗ a_{P,Q,T}`, `B = a_{P,Q,T} ⊗ X` and `L`, `R` the two open words of the block crossing, are vertical mates:
`strandSlideAssocInv_eq_vmate : strandSlideAssocInv X P Q T = vmate (X ⊗ ε_a) (η_a ⊗ X) (strandSlideAssoc X P Q T)` (up to the associators that
bracket `L` and `R`).

**Proof.** Type A is a pasting (`compNat`) of seven squares `m_{k-1} ⊙ s_k ≅ t_k ⊙ m_k` along the moving letter
`m_0 = A`, `m_1 = a_{X⊗P,Q,T}`, `m_2 = a_{P⊗X,Q,T}`, `m_3 = a_{P,X⊗Q,T}`, `m_4 = a_{P,Q⊗X,T}`, `m_5 = a_{P,Q,X⊗T}`, `m_6 = a_{P,Q,T⊗X}`, `m_7 = B`
(`s_k`: letters of `R`, `t_k`: letters of `L`), and type A′ is the pasting of seven squares `m•_{k-1} ⊙ t_k ≅ s_k ⊙ m•_k` — both by coherence
alone, the cells being in the same order ((D-A), (D-I)). The vertical mate of a pasting is the pasting of the vertical mates (`vmate_compNat`,
through the left triangle of each intermediate `m_k ⊣ m•_k`), and the squares are mated one by one:

* (B1) head: `(assocCounit (X ⊗ P) Q T)⁻¹`, `(pentRev X P Q T)⁻¹`, `(whiskerLeftEquivUnit X (assocUnit P Q T))⁻¹` ↦ `pentRev X P Q T` — two
  zigzags (the right triangles of `X ⊗ a ⊣ X ⊗ a•` and of `m_1 ⊣ m•_1`);
* (B2), (B4), (B6) the three crossings: the `a`-square at `b_{X,P}` / `b_{X,Q}` / `b_{X,T}` ↦ the `a•`-square
  (`assocInvNat_symm_eq_vmate_weak`), the unit constraints `tensorIdRight` / `tensorIdLeft` passing to the other side
  (`vmate_whiskerLeftIso_trans`, `vmate_trans_whiskerRightIso`);
* (B3) `pentVar₂ P X Q T`, `(assocUnit (P ⊗ X) Q T)⁻¹` ↦ `assocUnit P (X ⊗ Q) T`, `(pentVar₂ P X Q T)⁻¹` — one zigzag (`m_2`);
* (B5) `(assocCounit P Q (X ⊗ T))⁻¹`, `(pentVar₁ P Q X T)⁻¹` ↦ `pentVar₁ P Q X T`, `assocCounit P (Q ⊗ X) T` — one zigzag (`m_5`);
* (B7) tail: `pentVar₂ P Q T X`, `(assocUnit P (Q ⊗ T) X)⁻¹` ↦ the full reversal of `π⁻¹_{P,Q,T,X}` with the counit of `a_{P⊗Q,T,X} ⊙ a_{P,Q,T⊗X}`
  and the unit of `(a_{P,Q,T} ⊗ X) ⊙ a_{P,Q⊗T,X} ⊙ (P ⊗ a_{Q,T,X})` (the same six cells in the same order: coherence), which is
  `(pentRev P Q T X)⁻¹` — the OTHER HAND of the pentagon cell, `pentRev_symm_eq_fullMate` (`PentRevOtherHand`; no zigzag: a full turn).

So the zigzags are the right triangles of `X ⊗ a`, `m_1`, `m_2`, `m_5` ((B1), (B3), (B5)); the crossings need nothing beyond
`assocInvNat_symm_eq_vmate_weak`; the last cell needs the two hands of `π•` — as G1's letter check found (`xcheck_LAi.py`: the cells 1–10 agree with
the mate up to zigzags, the last cell has the other hand). The cell list of `strandSlideAssocInv` is exactly the mate: no unit or counit is placed
otherwise. The generic zigzag lemmas (Z1)–(Z4) below are stated in an arbitrary bicategory. Binder `[BraidedMonoidalBicategoryHexStructWeak B]`
(that of the slide cells). Mirror (BB): the mirror identity.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory

/-! ### Generic: the vertical mate of a square built from a variation with a unit or a counit (zigzags) -/

/-- (Z1) A (V2)-variation along `e' ⊣ e` (counit `η⁻¹`) followed by the vertical mate along `e ⊣ e'` is a (V3)-variation: the two cells at
`e`, `e'` cancel by the right triangle `hT` of `e ⊣ e'` (one interchange). -/
private theorem vmate_varTgtFirst_unit_symm {C : Type u} [Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (η : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P') (hT : e' ◁ η.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {y : S ⟶ R} {y' : R ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (θ : s ≅ e' ≫ t ≫ y) :
    vmate ε ηy (varTgtFirst η.symm θ) = varSrcLast ηy (α_ e' t y ≪≫ θ.symm) := by
  ext
  simp only [vmate_hom, varTgtFirst, varSrcLast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ ηy.hom ⊗≫ (e' ◁ (η.hom ▷ (t ≫ y))) ▷ y' ⊗≫ ((e' ≫ e) ◁ θ.inv ≫ ε.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ ηy.hom ⊗≫ (e' ◁ (η.hom ▷ (t ≫ y))) ▷ y' ⊗≫ (ε.hom ▷ (e' ≫ t ≫ y) ≫ 𝟙 P' ◁ θ.inv) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ ηy.hom ⊗≫ ((e' ◁ η.hom ⊗≫ ε.hom ▷ e') ▷ (t ≫ y)) ▷ y' ⊗≫ θ.inv ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- (Z2) A (V3)-variation along `y' ⊣ y` (unit `εy⁻¹`) followed by the vertical mate along `y ⊣ y'` is a (V2)-variation: the two cells at
`y`, `y'` cancel by the right triangle `hT` of `y ⊣ y'` (one interchange). -/
private theorem vmate_varSrcLast_counit_symm {C : Type u} [Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 R)
    (hT : y' ◁ ηy.hom ⊗≫ εy.hom ▷ y' = (ρ_ y').hom ≫ (λ_ y').inv) {s : P' ⟶ R} {t : P ⟶ S} (θ : t ≅ e ≫ s ≫ y') :
    vmate ε ηy (varSrcLast εy.symm (α_ e s y' ≪≫ θ.symm)) = varTgtFirst ε θ := by
  ext
  simp only [vmate_hom, varTgtFirst, varSrcLast, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ e' ◁ (t ◁ ηy.hom ≫ θ.hom ▷ (y ≫ y')) ⊗≫ (e' ≫ e ≫ s) ◁ (εy.hom ▷ y') ⊗≫ ε.hom ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ e' ◁ (θ.hom ▷ 𝟙 S ≫ (e ≫ s ≫ y') ◁ ηy.hom) ⊗≫ (e' ≫ e ≫ s) ◁ (εy.hom ▷ y') ⊗≫ ε.hom ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ e' ◁ θ.hom ⊗≫ (e' ≫ e ≫ s) ◁ (y' ◁ ηy.hom ⊗≫ εy.hom ▷ y') ⊗≫ ε.hom ▷ (s ≫ y') ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- (Z3) The (V2)-variation along `e ⊣ e'` (counit `ε`) of the inverse of a (V2)-variation along `e' ⊣ e` (counit `η⁻¹`) is the cell itself
(the right triangle `hT` of `e ⊣ e'`; one interchange). -/
private theorem varTgtFirst_varTgtFirst_symm {C : Type u} [Bicategory.{w, v} C] {P P' W : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (η : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P') (hT : e' ◁ η.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {t : P ⟶ W} {G' : P' ⟶ W} (θ : e' ≫ t ≅ G') :
    varTgtFirst ε (varTgtFirst η.symm θ.symm).symm = θ := by
  ext
  simp only [varTgtFirst, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ e' ◁ (η.hom ▷ t) ⊗≫ ((e' ≫ e) ◁ θ.hom ≫ ε.hom ▷ G') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ e' ◁ (η.hom ▷ t) ⊗≫ (ε.hom ▷ (e' ≫ t) ≫ 𝟙 P' ◁ θ.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ◁ η.hom ⊗≫ ε.hom ▷ e') ▷ t ⊗≫ θ.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- (Z4) A square `θ : e' ≫ t ≅ s ≫ y'` re-mated to `e ≫ s ≅ t ≫ y` by the unit of `e ⊣ e'` inverted and the counit of `y ⊣ y'` inverted, then
mated back along the counit of `e` and the unit of `y`, is `θ` (the right triangles of both equivalences: (Z2), then (Z3)). -/
private theorem vmate_varSrcLast_varTgtFirst_symm {C : Type u} [Bicategory.{w, v} C] {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P}
    (η : 𝟙 P ≅ e ≫ e') (ε : e' ≫ e ≅ 𝟙 P') (hTe : e' ◁ η.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv)
    {y : S ⟶ R} {y' : R ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 R)
    (hTy : y' ◁ ηy.hom ⊗≫ εy.hom ▷ y' = (ρ_ y').hom ≫ (λ_ y').inv) {s : P' ⟶ R} {t : P ⟶ S} (θ : e' ≫ t ≅ s ≫ y') :
    vmate ε ηy (varSrcLast εy.symm (α_ e s y' ≪≫ varTgtFirst η.symm θ.symm)) = θ :=
  (vmate_varSrcLast_counit_symm ε ηy εy hTy (varTgtFirst η.symm θ.symm).symm).trans
    (varTgtFirst_varTgtFirst_symm η ε hTe θ)

/-! ### The seven squares and their mates -/

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- (B1) The head: the mate of `(assocCounit (X ⊗ P) Q T)⁻¹`, `(pentRev X P Q T)⁻¹`, `(whiskerLeftEquivUnit X (assocUnit P Q T))⁻¹` is
`pentRev X P Q T` (the right triangles of `X ⊗ a ⊣ X ⊗ a•` and of `a_{X⊗P,Q,T} ⊣ a•_{X⊗P,Q,T}`). -/
private theorem strandSlideAi_head_vmate (X P Q T : B) :
    vmate (whiskerLeftEquivCounit X (assocCounit P Q T)) (assocUnit (X ⊗ P) Q T)
        (varSrcLast (assocCounit (X ⊗ P) Q T).symm
          (α_ (𝟙 X ⊗ₘ assoc P Q T) (assocInv X P (Q ⊗ T)) (assocInv (X ⊗ P) Q T) ≪≫
            varTgtFirst (whiskerLeftEquivUnit X (assocUnit P Q T)).symm (pentRev X P Q T).symm)) =
      pentRev X P Q T :=
  vmate_varSrcLast_varTgtFirst_symm (whiskerLeftEquivUnit X (assocUnit P Q T)) (whiskerLeftEquivCounit X (assocCounit P Q T))
    (right_triangle_comp_of_explicit _ _ (whiskerLeftEquiv_assocUnit_assocCounit_right X P Q T))
    (assocUnit (X ⊗ P) Q T) (assocCounit (X ⊗ P) Q T)
    (right_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_right (X ⊗ P) Q T)) (pentRev X P Q T)

/-- (B2) The crossing `b_{X,P}`: the mate of the `a`-square with `tensorIdRight` is the `a•`-square with `tensorIdRight`. -/
private theorem strandSlideAi_crossP_vmate (X P Q T : B) :
    vmate (assocCounit (X ⊗ P) Q T) (assocUnit (P ⊗ X) Q T)
        (whiskerLeftIso (assoc (X ⊗ P) Q T) (tensorIdRight (braid X P) Q T).symm ≪≫ (assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm) =
      (assocInvNat (braid X P) (𝟙 Q) (𝟙 T)).symm ≪≫
        whiskerRightIso (tensorIdRight (braid X P) Q T).symm.symm (assocInv (P ⊗ X) Q T) := by
  rw [vmate_whiskerLeftIso_trans, ← assocInvNat_symm_eq_vmate_weak]

/-- (B3) The mate of `pentVar₂ P X Q T`, `(assocUnit (P ⊗ X) Q T)⁻¹` is `assocUnit P (X ⊗ Q) T`, `(pentVar₂ P X Q T)⁻¹` (the right triangle of
`a_{P⊗X,Q,T} ⊣ a•_{P⊗X,Q,T}`). -/
private theorem strandSlideAi_pentVar₂_vmate (X P Q T : B) :
    vmate (assocCounit (P ⊗ X) Q T) (assocUnit P (X ⊗ Q) T)
        (varTgtFirst (assocUnit (P ⊗ X) Q T).symm (pentVar₂ P X Q T)) =
      varSrcLast (assocUnit P (X ⊗ Q) T) (α_ (assocInv (P ⊗ X) Q T) (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) ≪≫ (pentVar₂ P X Q T).symm) :=
  vmate_varTgtFirst_unit_symm (assocUnit (P ⊗ X) Q T) (assocCounit (P ⊗ X) Q T)
    (right_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_right (P ⊗ X) Q T)) (assocUnit P (X ⊗ Q) T) (pentVar₂ P X Q T)

/-- (B5) The mate of `(assocCounit P Q (X ⊗ T))⁻¹`, `(pentVar₁ P Q X T)⁻¹` is `pentVar₁ P Q X T`, `assocCounit P (Q ⊗ X) T` (the right triangle
of `a_{P,Q,X⊗T} ⊣ a•_{P,Q,X⊗T}`). -/
private theorem strandSlideAi_pentVar₁_vmate (X P Q T : B) :
    vmate (assocCounit P (Q ⊗ X) T) (assocUnit P Q (X ⊗ T))
        (varSrcLast (assocCounit P Q (X ⊗ T)).symm
          (α_ (assoc P (Q ⊗ X) T) (𝟙 P ⊗ₘ assoc Q X T) (assocInv P Q (X ⊗ T)) ≪≫ (pentVar₁ P Q X T).symm)) =
      varTgtFirst (assocCounit P (Q ⊗ X) T) (pentVar₁ P Q X T) :=
  vmate_varSrcLast_counit_symm (assocCounit P (Q ⊗ X) T) (assocUnit P Q (X ⊗ T)) (assocCounit P Q (X ⊗ T))
    (right_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_right P Q (X ⊗ T))) (pentVar₁ P Q X T)

/-- (B6) The crossing `b_{X,T}`: the mate of the `a`-square with `tensorIdLeft` is the `a•`-square with `tensorIdLeft`. -/
private theorem strandSlideAi_crossT_vmate (X P Q T : B) :
    vmate (assocCounit P Q (X ⊗ T)) (assocUnit P Q (T ⊗ X))
        ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).symm ≪≫ whiskerRightIso (tensorIdLeft P Q (braid X T)) (assoc P Q (T ⊗ X))) =
      whiskerLeftIso (assocInv P Q (X ⊗ T)) (tensorIdLeft P Q (braid X T)).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 Q) (braid X T)).symm := by
  rw [vmate_trans_whiskerRightIso, ← assocInvNat_symm_eq_vmate_weak]

/-- (B7) The tail: the mate of `pentVar₂ P Q T X`, `(assocUnit P (Q ⊗ T) X)⁻¹` is the full reversal of `π⁻¹_{P,Q,T,X}` with the counit of
`a_{P⊗Q,T,X} ⊙ a_{P,Q,T⊗X}` and the unit of `(a ⊗ X) ⊙ a ⊙ (P ⊗ a)` — the same six cells in the same order (coherence only) — which is the
OTHER HAND of `(pentRev P Q T X)⁻¹`: `pentRev_symm_eq_fullMate` (PentRevOtherHand). -/
private theorem strandSlideAi_tail_vmate (X P Q T : B) :
    vmate (assocCounit P Q (T ⊗ X)) (whiskerRightEquivUnit (assocUnit P Q T) X)
        ((α_ (assoc P Q (T ⊗ X)) (𝟙 P ⊗ₘ assocInv Q T X) (assocInv P (Q ⊗ T) X)).symm ≪≫
          varTgtLast (assocUnit P (Q ⊗ T) X)
            (pentVar₂ P Q T X ≪≫ (α_ (assocInv (P ⊗ Q) T X) (assoc P Q T ⊗ₘ 𝟙 X) (assoc P (Q ⊗ T) X)).symm)) =
      (pentRev P Q T X).symm ≪≫ (α_ (𝟙 P ⊗ₘ assocInv Q T X) (assocInv P (Q ⊗ T) X) (assocInv P Q T ⊗ₘ 𝟙 X)).symm := by
  rw [pentRev_symm_eq_fullMate]
  ext
  simp only [vmate_hom, fullMate, pentVar₂, varTgtLast, varSrcFirst, compUnit₂, compCounit₂, bicategoricalIsoComp, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

/-- (★) The mate of the pasting of the seven squares of type A is the pasting of the seven squares of type A′: `vmate_compNat` at the six
intermediate letters `a_{X⊗P,Q,T}`, `a_{P⊗X,Q,T}`, `a_{P,X⊗Q,T}`, `a_{P,Q⊗X,T}`, `a_{P,Q,X⊗T}`, `a_{P,Q,T⊗X}` (their left triangles), then
(B1)–(B7); the middle crossing `b_{X,Q}` is `assocInvNat_symm_eq_vmate_weak` itself. -/
private theorem strandSlideAi_blocks_vmate (X P Q T : B) :
    vmate (whiskerLeftEquivCounit X (assocCounit P Q T)) (whiskerRightEquivUnit (assocUnit P Q T) X)
        (compNat (varSrcLast (assocCounit (X ⊗ P) Q T).symm
          (α_ (𝟙 X ⊗ₘ assoc P Q T) (assocInv X P (Q ⊗ T)) (assocInv (X ⊗ P) Q T) ≪≫
            varTgtFirst (whiskerLeftEquivUnit X (assocUnit P Q T)).symm (pentRev X P Q T).symm))
          (compNat (whiskerLeftIso (assoc (X ⊗ P) Q T) (tensorIdRight (braid X P) Q T).symm ≪≫ (assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm)
          (compNat (varTgtFirst (assocUnit (P ⊗ X) Q T).symm (pentVar₂ P X Q T))
          (compNat ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).symm)
          (compNat (varSrcLast (assocCounit P Q (X ⊗ T)).symm
          (α_ (assoc P (Q ⊗ X) T) (𝟙 P ⊗ₘ assoc Q X T) (assocInv P Q (X ⊗ T)) ≪≫ (pentVar₁ P Q X T).symm))
          (compNat ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).symm ≪≫ whiskerRightIso (tensorIdLeft P Q (braid X T)) (assoc P Q (T ⊗ X)))
          ((α_ (assoc P Q (T ⊗ X)) (𝟙 P ⊗ₘ assocInv Q T X) (assocInv P (Q ⊗ T) X)).symm ≪≫
          varTgtLast (assocUnit P (Q ⊗ T) X)
            (pentVar₂ P Q T X ≪≫ (α_ (assocInv (P ⊗ Q) T X) (assoc P Q T ⊗ₘ 𝟙 X) (assoc P (Q ⊗ T) X)).symm)))))))) =
      compNat (pentRev X P Q T)
        (compNat ((assocInvNat (braid X P) (𝟙 Q) (𝟙 T)).symm ≪≫
        whiskerRightIso (tensorIdRight (braid X P) Q T).symm.symm (assocInv (P ⊗ X) Q T))
        (compNat (varSrcLast (assocUnit P (X ⊗ Q) T) (α_ (assocInv (P ⊗ X) Q T) (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) ≪≫ (pentVar₂ P X Q T).symm))
        (compNat ((assocInvNat (𝟙 P) (braid X Q) (𝟙 T)).symm)
        (compNat (varTgtFirst (assocCounit P (Q ⊗ X) T) (pentVar₁ P Q X T))
        (compNat (whiskerLeftIso (assocInv P Q (X ⊗ T)) (tensorIdLeft P Q (braid X T)).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 Q) (braid X T)).symm)
        ((pentRev P Q T X).symm ≪≫ (α_ (𝟙 P ⊗ₘ assocInv Q T X) (assocInv P (Q ⊗ T) X) (assocInv P Q T ⊗ₘ 𝟙 X)).symm)))))) := by
  rw [vmate_compNat _ (whiskerRightEquivUnit (assocUnit P Q T) X) (assocUnit (X ⊗ P) Q T) (assocCounit (X ⊗ P) Q T)
      (left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left (X ⊗ P) Q T)),
    vmate_compNat _ (whiskerRightEquivUnit (assocUnit P Q T) X) (assocUnit (P ⊗ X) Q T) (assocCounit (P ⊗ X) Q T)
      (left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left (P ⊗ X) Q T)),
    vmate_compNat _ (whiskerRightEquivUnit (assocUnit P Q T) X) (assocUnit P (X ⊗ Q) T) (assocCounit P (X ⊗ Q) T)
      (left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left P (X ⊗ Q) T)),
    vmate_compNat _ (whiskerRightEquivUnit (assocUnit P Q T) X) (assocUnit P (Q ⊗ X) T) (assocCounit P (Q ⊗ X) T)
      (left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left P (Q ⊗ X) T)),
    vmate_compNat _ (whiskerRightEquivUnit (assocUnit P Q T) X) (assocUnit P Q (X ⊗ T)) (assocCounit P Q (X ⊗ T))
      (left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left P Q (X ⊗ T))),
    vmate_compNat _ (whiskerRightEquivUnit (assocUnit P Q T) X) (assocUnit P Q (T ⊗ X)) (assocCounit P Q (T ⊗ X))
      (left_triangle_comp_of_explicit _ _ (assocUnit_assocCounit_left P Q (T ⊗ X))),
    strandSlideAi_head_vmate, strandSlideAi_crossP_vmate, strandSlideAi_pentVar₂_vmate,
    ← assocInvNat_symm_eq_vmate_weak (𝟙 P) (braid X Q) (𝟙 T), strandSlideAi_pentVar₁_vmate, strandSlideAi_crossT_vmate,
    strandSlideAi_tail_vmate]

/-! ### The two pastings and the mate identity -/

/-- (D-A) The slide cell of type A is the pasting of its seven squares (the fourteen cells in the same order; coherence only): the head
`c1 c2 c3`, the crossing `b_{X,P}` (`c4 c5`), `pentVar₂ P X Q T` with its unit (`c6 c7`), the crossing `b_{X,Q}` (`c8`), `pentVar₁ P Q X T`
with its counit (`c9 c10`), the crossing `b_{X,T}` (`c11 c12`), the tail `pentVar₂ P Q T X` with its unit (`c13 c14`). -/
private theorem strandSlideAssoc_eq_compNat (X P Q T : B) :
    (strandSlideAssoc X P Q T ≪⊗≫ Iso.refl _ :
          (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) =
      whiskerLeftIso (𝟙 X ⊗ₘ assoc P Q T)
        (⊗𝟙 :
          assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
            assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X) ≪≫
      compNat (varSrcLast (assocCounit (X ⊗ P) Q T).symm
          (α_ (𝟙 X ⊗ₘ assoc P Q T) (assocInv X P (Q ⊗ T)) (assocInv (X ⊗ P) Q T) ≪≫
            varTgtFirst (whiskerLeftEquivUnit X (assocUnit P Q T)).symm (pentRev X P Q T).symm))
      (compNat (whiskerLeftIso (assoc (X ⊗ P) Q T) (tensorIdRight (braid X P) Q T).symm ≪≫ (assocNat (braid X P) (𝟙 Q) (𝟙 T)).symm)
      (compNat (varTgtFirst (assocUnit (P ⊗ X) Q T).symm (pentVar₂ P X Q T))
      (compNat ((assocNat (𝟙 P) (braid X Q) (𝟙 T)).symm)
      (compNat (varSrcLast (assocCounit P Q (X ⊗ T)).symm
          (α_ (assoc P (Q ⊗ X) T) (𝟙 P ⊗ₘ assoc Q X T) (assocInv P Q (X ⊗ T)) ≪≫ (pentVar₁ P Q X T).symm))
      (compNat ((assocNat (𝟙 P) (𝟙 Q) (braid X T)).symm ≪≫ whiskerRightIso (tensorIdLeft P Q (braid X T)) (assoc P Q (T ⊗ X)))
      ((α_ (assoc P Q (T ⊗ X)) (𝟙 P ⊗ₘ assocInv Q T X) (assocInv P (Q ⊗ T) X)).symm ≪≫
          varTgtLast (assocUnit P (Q ⊗ T) X)
            (pentVar₂ P Q T X ≪≫ (α_ (assocInv (P ⊗ Q) T X) (assoc P Q T ⊗ₘ 𝟙 X) (assoc P (Q ⊗ T) X)).symm))))))) ≪≫
      whiskerRightIso
        (⊗𝟙 :
          (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≅
            assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X)
        (assoc P Q T ⊗ₘ 𝟙 X) := by
  ext
  simp only [strandSlideAssoc, compNat, varSrcLast, varTgtFirst, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- (D-I) The slide cell of type A′ is the pasting of its seven squares (the eleven cells in the same order; coherence only): `pentRev X P Q T`,
the crossing `b_{X,P}` (`d2 d3`), `assocUnit P (X ⊗ Q) T` with `(pentVar₂ P X Q T)⁻¹` (`d4 d5`), the crossing `b_{X,Q}` (`d6`),
`pentVar₁ P Q X T` with `assocCounit P (Q ⊗ X) T` (`d7 d8`), the crossing `b_{X,T}` (`d9 d10`), `(pentRev P Q T X)⁻¹` (`d11`). -/
private theorem strandSlideAssocInv_eq_compNat (X P Q T : B) :
    strandSlideAssocInv X P Q T =
      Iso.refl _ ≪⊗≫
      ((whiskerLeftIso (𝟙 X ⊗ₘ assocInv P Q T)
        (⊗𝟙 :
          (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T)) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ ((assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T) ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X ≅
            assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X).symm ≪≫
      compNat (pentRev X P Q T)
      (compNat ((assocInvNat (braid X P) (𝟙 Q) (𝟙 T)).symm ≪≫
        whiskerRightIso (tensorIdRight (braid X P) Q T).symm.symm (assocInv (P ⊗ X) Q T))
      (compNat (varSrcLast (assocUnit P (X ⊗ Q) T) (α_ (assocInv (P ⊗ X) Q T) (assoc P X Q ⊗ₘ 𝟙 T) (assoc P (X ⊗ Q) T) ≪≫ (pentVar₂ P X Q T).symm))
      (compNat ((assocInvNat (𝟙 P) (braid X Q) (𝟙 T)).symm)
      (compNat (varTgtFirst (assocCounit P (Q ⊗ X) T) (pentVar₁ P Q X T))
      (compNat (whiskerLeftIso (assocInv P Q (X ⊗ T)) (tensorIdLeft P Q (braid X T)).symm ≪≫ (assocInvNat (𝟙 P) (𝟙 Q) (braid X T)).symm)
      ((pentRev P Q T X).symm ≪≫ (α_ (𝟙 P ⊗ₘ assocInv Q T X) (assocInv P (Q ⊗ T) X) (assocInv P Q T ⊗ₘ 𝟙 X)).symm))))))) ≪≫
      whiskerRightIso
        (⊗𝟙 :
          assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
            assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ (assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T)) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X).symm
        (assocInv P Q T ⊗ₘ 𝟙 X)) ≪⊗≫ Iso.refl _ := by
  ext
  simp only [strandSlideAssocInv, compNat, varSrcLast, varTgtFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- **The slide cell of type A′ is the vertical mate of the slide cell of type A** along `X ⊗ a ⊣ X ⊗ a•` (counit
`whiskerLeftEquivCounit X (assocCounit P Q T)`) and `a ⊗ X ⊣ a• ⊗ X` (unit `whiskerRightEquivUnit (assocUnit P Q T) X`): the eleven cells of
`strandSlideAssocInv X P Q T` are the fourteen cells of `strandSlideAssoc X P Q T` inverted between that unit and that counit. A frame
identity on the open words (no braiding axiom): the seven squares of the pasting are mated one by one (module docstring). -/
theorem strandSlideAssocInv_eq_vmate (X P Q T : B) :
    strandSlideAssocInv X P Q T =
      Iso.refl _ ≪⊗≫
        vmate (whiskerLeftEquivCounit X (assocCounit P Q T)) (whiskerRightEquivUnit (assocUnit P Q T) X)
        (strandSlideAssoc X P Q T ≪⊗≫ Iso.refl _ :
          (𝟙 X ⊗ₘ assoc P Q T) ≫ assocInv X P (Q ⊗ T) ≫ (braid X P ⊗ₘ 𝟙 (Q ⊗ T)) ≫ assoc P X (Q ⊗ T) ≫ (𝟙 P ⊗ₘ assocInv X Q T) ≫ (𝟙 P ⊗ₘ (braid X Q ⊗ₘ 𝟙 T)) ≫ (𝟙 P ⊗ₘ assoc Q X T) ≫ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X T)) ≫ (𝟙 P ⊗ₘ assocInv Q T X) ≫ assocInv P (Q ⊗ T) X ≅
            (assocInv X (P ⊗ Q) T ≫ (assocInv X P Q ⊗ₘ 𝟙 T) ≫ ((braid X P ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 T) ≫ (assoc P X Q ⊗ₘ 𝟙 T) ≫ ((𝟙 P ⊗ₘ braid X Q) ⊗ₘ 𝟙 T) ≫ (assocInv P Q X ⊗ₘ 𝟙 T) ≫ assoc (P ⊗ Q) X T ≫ (𝟙 (P ⊗ Q) ⊗ₘ braid X T) ≫ assocInv (P ⊗ Q) T X) ≫ (assoc P Q T ⊗ₘ 𝟙 X)) ≪⊗≫ Iso.refl _ := by
  rw [strandSlideAssoc_eq_compNat, vmate_whiskerLeftIso_trans, vmate_trans_whiskerRightIso, strandSlideAi_blocks_vmate]
  exact strandSlideAssocInv_eq_compNat X P Q T

end BraidedMonoidalBicategory
end Cattrace
