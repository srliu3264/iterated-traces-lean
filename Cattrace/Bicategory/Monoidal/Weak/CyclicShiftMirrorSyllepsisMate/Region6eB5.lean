import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region5a
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region5t
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# Region 6e, brick (B5)ᵐ of the upper (mirror) mate identity: Mᵐ's opening of `Pᵐ` by `R_{R',S,Zᵐ}` is node G's first stage

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (mirror chain; G1 hand SU2, 2026-11-18; BB's plan after the lower B5, DICTIONARY.md).
Letters `Zᵐ = S' ⊗ R`, `Qᵐ = R' ⊗ S`, `Wᵐ = R ⊗ R'`, `Vᵐ = S ⊗ S'`;
`Pᵐ = cyclicShiftMirror R R' S S' = a_{R',S,Zᵐ} ⊙ b_{R',S⊗Zᵐ} ⊙ a_{S,Zᵐ,R'} ⊙ (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`, `Tᵐ = (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}` its tail.
NOT a letter substitution of the lower B5 (BB's finding): the lower brick compares with node G′ (`blockStrandFramedToHalf`: `pentRev`, `hexS`) and its
chain cells R0/R3 are variations of the pentagonator; the mirror compares with node G (`strandBlockFramedToHalf`: `pentagonator` at L1/L3/L6, `hexR`)
and its chain cells `cyclicShiftMirrorPentR0/R3` are variations of `pentRev`. So (T)ᵐ/(H)ᵐ compare `pentRev`-variations against the raw `π`, the
demate lemma used is the right-whisker one (`fullMate_whiskerRight_demate`), and the triangles are the mirror ones.

* `cyclicShiftMirrorOpenP R R' S S' : Pᵐ ≅ a_{R',S,Zᵐ} ⊙ a•_{R',S,Zᵐ} ⊙ hexRTgt R' S Zᵐ ⊙ Tᵐ` — Mᵐ's L2ᵐ, `varSrcFirst ε_{R',S,Zᵐ} (hexR R' S Zᵐ)`
  in `Pᵐ`'s frame (`ε⁻¹_{R',S,Zᵐ}` inserted after `Pᵐ`'s first letter, then `R_{R',S,Zᵐ}` on `a_{R',S,Zᵐ} ⊙ b_{R',S⊗Zᵐ} ⊙ a_{S,Zᵐ,R'}`); its inverse is
  the cell L2ᵐ⁻¹ of BB's `cyclicShiftMirrorLambdaLCore` (mirror Region6e2).
* `strandBlockFramedToHex X Y Z W` (node G's L1–L4: `π⁻¹_{Y,Z,W,X}`, `b_{(U_X,a_{Y,Z,W})}⁻¹`, `π_{X,Y,Z,W}`, `R_{X,Y,Z⊗W}`), `strandBlockHexToHalf` (L5–L6),
  `strandBlockFramedToHalf_eq_hex` — the G twins of the lower split.
* CLAIM `cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex`: `cyclicShiftMirrorOpenP = (cyclicShiftMirrorFramedLast ≪≫ a•_{Qᵐ,S',R} ◁ strandBlockFramedToHex R' S S' R ▷ a•_{S,S',Wᵐ})
  ≪⊗≫ ε_{Qᵐ,S',R} ▷ _ ≪⊗≫ η_{R',S,Zᵐ} ▷ _` — two unit frame cells, mirror of the lower (`η⁻¹ ↦ ε`, `ε⁻¹ ↦ η`).
* (T)ᵐ `cyclicShiftMirrorPentR0_symm_pentagonator_symm`: on `Pᵐ`'s tail, R0ᵐ⁻¹, `η_{S,S',Wᵐ}`, L1ᵐ = `π⁻¹_{S,S',R,R'}` is the insertion of the
  counit pair of `a_{S,S',R} ⊗ R'` (`whiskerRightEquivCounit (assocCounit S S' R) R'`, inverted) in front of the tail.
* (H)ᵐ `cyclicShiftMirrorPentR3_pentagonator`: on `Pᵐ`'s head `a_{R',S,Zᵐ}`: the counit pairs of `R' ⊗ a_{S,S',R}` and `a_{R',Vᵐ,R}` inserted, then
  R3ᵐ = `cyclicShiftMirrorPentR3 S S' R R'`, then L3ᵐ = `π_{R',S,S',R}` is `ε⁻¹_{Qᵐ,S',R} ▷ a_{R',S,Zᵐ}`.
* (B)ᵐ `braidNat_id_inv_symm_braidNat_id_symm` (generic, first slot `U_W`): `b_{(U_W,e')}⁻¹ ▷ (e ⊗ W) ; (W ⊗ e') ◁ b_{(U_W,e)}⁻¹ = b ◁ ε_{e⊗W} ; ε⁻¹_{W⊗e} ▷ b`
  — from CR's `braidNat_inv_eq_vmate_weak` (Region5t), `vmate_inv`, the left triangle of `W ⊗ e`, two interchanges, one cancellation.

Mirror of the lower module's proofs: (H)ᵐ by `fullMate_whiskerRight_demate` at `pentRev R' S S' R` (the three insertions are its `εF⁻¹`), the left
triangle of `a_{R',S,Zᵐ}` (`zigzag_inv_of_left_triangle`); (T)ᵐ by the same demate lemma at `pentRev S S' R R'` with `pentRev ▷ F ; G' ◁ π` turned
into `F' ◁ π ; pentRev ▷ G` by one interchange, the left triangles of `a_{S,Zᵐ,R'}` and `S ⊗ a_{S',R,R'}`, the inverse right triangle of `a_{S,S',Wᵐ}`.
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory

section FirstStage

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- Node G's first stage up to the hexagon: the cells L1–L4 of `strandBlockFramedToHalf X Y Z W` — `π⁻¹_{Y,Z,W,X}`, the naturality of `b` at
`(U_X, a_{Y,Z,W})` inverted, `π_{X,Y,Z,W}`, `R_{X,Y,Z⊗W}` — from the framed braiding to `a_{X⊗Y,Z,W} ⊙ hexRTgt X Y (Z⊗W) ⊙ (Y ⊗ a_{Z,W,X})`. -/
def strandBlockFramedToHex (X Y Z W : B) :
    strandBlockFramed X Y Z W ≅ assoc (X ⊗ Y) Z W ≫ hexRTgt X Y (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assoc Z W X) :=
  Iso.refl _ ≪⊗≫
    -- L1
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W ≫ braid X ((Y ⊗ Z) ⊗ W))
      (pentagonator Y Z W X).symm ≪⊗≫
    -- L2
    whiskerLeftIso ((assoc X Y Z ⊗ₘ 𝟙 W) ≫ assoc X (Y ⊗ Z) W)
      (whiskerRightIso (braidNat (𝟙 X) (assoc Y Z W)).symm
        (assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
    -- L3
    whiskerRightIso (pentagonator X Y Z W)
      (braid X (Y ⊗ (Z ⊗ W)) ≫ assoc Y (Z ⊗ W) X ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    -- L4
    whiskerLeftIso (assoc (X ⊗ Y) Z W)
      (whiskerRightIso (hexR X Y (Z ⊗ W)) (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    Iso.refl _

/-- The frame moves after the hexagon: the cells L5–L6 of `strandBlockFramedToHalf X Y Z W` — the unit constraint and the inverse naturality of
`a` at `(b_{X,Y}, U_Z, U_W)`, `π⁻¹_{Y,X,Z,W}` — from `a_{X⊗Y,Z,W} ⊙ hexRTgt X Y (Z⊗W) ⊙ (Y ⊗ a_{Z,W,X})` to `strandBlockHalf X Y Z W`. -/
def strandBlockHexToHalf (X Y Z W : B) :
    assoc (X ⊗ Y) Z W ≫ hexRTgt X Y (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ assoc Z W X) ≅ strandBlockHalf X Y Z W :=
  Iso.refl _ ≪⊗≫
    -- L5
    whiskerRightIso
      (whiskerLeftIso (assoc (X ⊗ Y) Z W) (tensorIdRight (braid X Y) Z W).symm ≪≫
        (assocNat (braid X Y) (𝟙 Z) (𝟙 W)).symm)
      (assoc Y X (Z ⊗ W) ≫ (𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X)) ≪⊗≫
    -- L6
    whiskerLeftIso ((braid X Y ⊗ₘ 𝟙 Z) ⊗ₘ 𝟙 W)
      (whiskerRightIso (pentagonator Y X Z W).symm
        ((𝟙 Y ⊗ₘ braid X (Z ⊗ W)) ≫ (𝟙 Y ⊗ₘ assoc Z W X))) ≪⊗≫
    Iso.refl _

/-- `strandBlockFramedToHalf` is its first stage followed by the frame moves (the same six cells; coherence). -/
theorem strandBlockFramedToHalf_eq_hex (X Y Z W : B) :
    strandBlockFramedToHalf X Y Z W = strandBlockFramedToHex X Y Z W ≪≫ strandBlockHexToHalf X Y Z W := by
  ext
  simp only [strandBlockFramedToHalf, strandBlockFramedToHex, strandBlockHexToHalf, bicategoricalIsoComp, Iso.trans_hom,
    Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end FirstStage

section BraidNatInverse

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- (B)ᵐ The braiding's square at the adjoint inverse `e'` inverted, then its square at `e` inverted (first slot `U_W`), is the exchange of the
counit pairs: `b_{(U_W,e')}⁻¹ ▷ (e ⊗ W) ; (W ⊗ e') ◁ b_{(U_W,e)}⁻¹ = b_{W,Y'} ◁ ε_{e⊗W} ; ε⁻¹_{W⊗e} ▷ b_{W,Y'}` — `braidNat_inv_eq_vmate_weak` unfolded
(`vmate_inv`), the left triangle of `U_W ⊗ e` (`whiskerLeftEquiv_left_triangle`), two interchanges, `b_{(U_W,e)}` against its inverse. -/
theorem braidNat_id_inv_symm_braidNat_id_symm (W : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (ηe : 𝟙 Y ≅ e ≫ e')
    (εe : e' ≫ e ≅ 𝟙 Y') (tri : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (braidNat (𝟙 W) e').symm (e ⊗ₘ 𝟙 W) ≪⊗≫
        whiskerLeftIso (𝟙 W ⊗ₘ e') (braidNat (𝟙 W) e).symm ≪⊗≫ Iso.refl _ :
      braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W) ≅ (𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ≫ braid W Y') =
      whiskerLeftIso (braid W Y') (whiskerRightEquivCounit εe W) ≪⊗≫
        whiskerRightIso (whiskerLeftEquivCounit W εe).symm (braid W Y') ≪⊗≫ Iso.refl _ := by
  -- `b_{(U_W,e')}` as the vertical mate of `b_{(U_W,e)}` (CR's Region5t), and the left triangle of `e ⊗ U_W`
  have hv := braidNat_inv_eq_vmate_weak W ηe εe tri
  have htri := whiskerRightEquiv_left_triangle ηe εe tri W
  have hη : (whiskerRightEquivUnit ηe W).inv ▷ (e ⊗ₘ 𝟙 W) = (α_ (e ⊗ₘ 𝟙 W) (e' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W)).hom ≫ (e ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit εe W).hom ≫ (ρ_ (e ⊗ₘ 𝟙 W)).hom ≫ (λ_ (e ⊗ₘ 𝟙 W)).inv := by
    rw [← cancel_epi ((whiskerRightEquivUnit ηe W).hom ▷ (e ⊗ₘ 𝟙 W)), hom_inv_whiskerRight]
    calc 𝟙 (𝟙 (Y ⊗ W) ≫ (e ⊗ₘ 𝟙 W)) = ((λ_ (e ⊗ₘ 𝟙 W)).hom ≫ (ρ_ (e ⊗ₘ 𝟙 W)).inv) ≫ (ρ_ (e ⊗ₘ 𝟙 W)).hom ≫ (λ_ (e ⊗ₘ 𝟙 W)).inv := by simp
      _ = ((whiskerRightEquivUnit ηe W).hom ▷ (e ⊗ₘ 𝟙 W) ≫ (α_ (e ⊗ₘ 𝟙 W) (e' ⊗ₘ 𝟙 W) (e ⊗ₘ 𝟙 W)).hom ≫ (e ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit εe W).hom) ≫ (ρ_ (e ⊗ₘ 𝟙 W)).hom ≫ (λ_ (e ⊗ₘ 𝟙 W)).inv := by rw [htri]
      _ = _ := by simp only [Category.assoc]
  ext
  rw [hv]
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, vmate_inv]
  calc _ = 𝟙 (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫ (whiskerLeftEquivCounit W εe).inv ▷ (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 W ⊗ₘ e') ◁ ((braidNat (𝟙 W) e).hom ▷ ((e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W))) ⊗≫
        ((𝟙 W ⊗ₘ e') ≫ braid W Y) ◁ ((whiskerRightEquivUnit ηe W).inv ▷ (e ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 W ⊗ₘ e') ◁ (braidNat (𝟙 W) e).inv ⊗≫ 𝟙 ((𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ≫ braid W Y') := by
        bicategory
    -- the left triangle of `e ⊗ U_W`: `η⁻¹ ▷ (e ⊗ W) = (e ⊗ W) ◁ ε`
    _ = 𝟙 (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫ (whiskerLeftEquivCounit W εe).inv ▷ (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫
        (𝟙 W ⊗ₘ e') ◁ ((braidNat (𝟙 W) e).hom ▷ ((e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ≫ (braid W Y ≫ (e ⊗ₘ 𝟙 W)) ◁ (whiskerRightEquivCounit εe W).hom) ⊗≫
        (𝟙 W ⊗ₘ e') ◁ (braidNat (𝟙 W) e).inv ⊗≫ 𝟙 ((𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ≫ braid W Y') := by
        rw [hη]; bicategory
    -- the counit passes `b_{(U_W,e)}`; `b_{(U_W,e)}` against its inverse
    _ = 𝟙 (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫
        ((whiskerLeftEquivCounit W εe).inv ▷ (braid W Y' ≫ ((e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W))) ≫ ((𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e)) ◁ (braid W Y' ◁ (whiskerRightEquivCounit εe W).hom)) ⊗≫
        𝟙 ((𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ≫ braid W Y') := by
        rw [← whisker_exchange (braidNat (𝟙 W) e).hom (whiskerRightEquivCounit εe W).hom]
        calc _ = 𝟙 (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫ (whiskerLeftEquivCounit W εe).inv ▷ (braid W Y' ≫ (e' ⊗ₘ 𝟙 W) ≫ (e ⊗ₘ 𝟙 W)) ⊗≫
              ((𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ≫ braid W Y') ◁ (whiskerRightEquivCounit εe W).hom ⊗≫ (𝟙 W ⊗ₘ e') ◁ ((braidNat (𝟙 W) e).hom ≫ (braidNat (𝟙 W) e).inv) ⊗≫ 𝟙 ((𝟙 W ⊗ₘ e') ≫ (𝟙 W ⊗ₘ e) ≫ braid W Y') := by
              bicategory
          _ = _ := by rw [Iso.hom_inv_id]; bicategory
    -- the two counit cells act on disjoint factors
    _ = _ := by
        rw [← whisker_exchange (whiskerLeftEquivCounit W εe).inv (braid W Y' ◁ (whiskerRightEquivCounit εe W).hom)]; bicategory

end BraidNatInverse

section Brick

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- Mᵐ's opening of `Pᵐ = cyclicShiftMirror R R' S S'` by L2ᵐ, `R_{R',S,Zᵐ}` (`Zᵐ = S' ⊗ R`), in `Pᵐ`'s frame: `ε⁻¹_{R',S,Zᵐ}` inserted after `Pᵐ`'s
first letter `a_{R',S,Zᵐ}`, then the hexagon on `a_{R',S,Zᵐ} ⊙ b_{R',S⊗Zᵐ} ⊙ a_{S,Zᵐ,R'}` — `varSrcFirst ε_{R',S,Zᵐ} (hexR R' S Zᵐ)` whiskered by
`a_{R',S,Zᵐ}` and by `Pᵐ`'s tail. Its inverse is the cell L2ᵐ⁻¹ of BB's `cyclicShiftMirrorLambdaLCore` (mirror Region6e2). -/
def cyclicShiftMirrorOpenP (R R' S S' : B) :
    cyclicShiftMirror R R' S S' ≅
      assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫
        assocInv S S' (R ⊗ R') :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc R' S (S' ⊗ R))
      (whiskerRightIso (varSrcFirst (assocCounit R' S (S' ⊗ R)) (hexR R' S (S' ⊗ R)))
        ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≪⊗≫
    Iso.refl _

/-- (T)ᵐ On `Pᵐ`'s tail `a_{S,Zᵐ,R'} ⊙ (S ⊗ a_{S',R,R'}) ⊙ a•_{S,S',Wᵐ}`: R0ᵐ⁻¹ (`cyclicShiftMirrorPentR0 S S' R R'` inverted), the insertion of
`η_{S,S',Wᵐ}`, then L1ᵐ = `π⁻¹_{S,S',R,R'}` is the insertion of the counit pair of `a_{S,S',R} ⊗ R'` in front of the tail. `cyclicShiftMirrorPentR0`
is `pentRev S S' R R'` by (V1), (V1), (V4); `pentRev` is the full mate of `π_{S,S',R,R'}`. -/
theorem cyclicShiftMirrorPentR0_symm_pentagonator_symm (R R' S S' : B) :
    ((cyclicShiftMirrorPentR0 S S' R R').symm ≪⊗≫
        whiskerLeftIso ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') (assocUnit S S' (R ⊗ R')) ≪⊗≫
        whiskerLeftIso (assocInv S S' R ⊗ₘ 𝟙 R')
          (whiskerRightIso (pentagonator S S' R R').symm (assocInv S S' (R ⊗ R'))) ≪⊗≫ Iso.refl _ :
      assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≅
        (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫
          assocInv S S' (R ⊗ R')) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (whiskerRightEquivCounit (assocCounit S S' R) R').symm
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫ Iso.refl _ := by
  -- the left triangle of `G₀ = a_{Vᵐ,R,R'} ⊙ a_{S,S',Wᵐ}` (the target of `π_{S,S',R,R'}`)
  have triG := compUnit₂_left_triangle (assocUnit (S ⊗ S') R R') (assocCounit (S ⊗ S') R R') (assocUnit S S' (R ⊗ R'))
    (assocCounit S S' (R ⊗ R')) (assocUnit_assocCounit_left (S ⊗ S') R R') (assocUnit_assocCounit_left S S' (R ⊗ R'))
  -- `F'' ◁ π ; π• ▷ G₀ = εF ; εG₀⁻¹` (the right-whisker demate of `pentRev S S' R R'`, after one interchange)
  have hkey : (((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ◁ (pentagonator S S' R R').hom ≫ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit S S' R) R') (compCounit₂ (assocCounit S (S' ⊗ R) R') (whiskerLeftEquivCounit S (assocCounit S' R R')))) (compUnit₂ (assocUnit (S ⊗ S') R R') (assocUnit S S' (R ⊗ R'))) (pentagonator S S' R R')).hom ▷ (assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R')) = (compCounit₂ (whiskerRightEquivCounit (assocCounit S S' R) R') (compCounit₂ (assocCounit S (S' ⊗ R) R') (whiskerLeftEquivCounit S (assocCounit S' R R')))).hom ≫ (compCounit₂ (assocCounit (S ⊗ S') R R') (assocCounit S S' (R ⊗ R'))).inv := by
    rw [whisker_exchange (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit S S' R) R') (compCounit₂ (assocCounit S (S' ⊗ R) R') (whiskerLeftEquivCounit S (assocCounit S' R R')))) (compUnit₂ (assocUnit (S ⊗ S') R R') (assocUnit S S' (R ⊗ R'))) (pentagonator S S' R R')).hom (pentagonator S S' R R').hom, ← cancel_mono (compCounit₂ (assocCounit (S ⊗ S') R R') (assocCounit S S' (R ⊗ R'))).hom]
    simp only [Category.assoc]
    rw [fullMate_whiskerRight_demate (compCounit₂ (whiskerRightEquivCounit (assocCounit S S' R) R') (compCounit₂ (assocCounit S (S' ⊗ R) R') (whiskerLeftEquivCounit S (assocCounit S' R R')))) (compUnit₂ (assocUnit (S ⊗ S') R R') (assocUnit S S' (R ⊗ R'))) (compCounit₂ (assocCounit (S ⊗ S') R R') (assocCounit S S' (R ⊗ R'))) triG (pentagonator S S' R R'), Iso.inv_hom_id, Category.comp_id]
  -- the left triangles of `a_{S,Zᵐ,R'}` and `S ⊗ a_{S',R,R'}`, the inverse right triangle of `a_{S,S',Wᵐ}`
  have hL₁ := assocUnit_assocCounit_left S (S' ⊗ R) R'
  have hL₂ := whiskerLeftEquiv_left_triangle S (assocUnit S' R R') (assocCounit S' R R') (assocUnit_assocCounit_left S' R R')
  have hR := left_triangle_inv_of_left (assocUnit S S' (R ⊗ R')) (assocCounit S S' (R ⊗ R')) (assocUnit_assocCounit_left S S' (R ⊗ R'))
  rw [← Iso.symm_eq_iff]
  ext
  simp only [cyclicShiftMirrorPentR0, varTgtLast, varSrcFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        ((𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ◁ (𝟙 (((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ⊗≫ (pentagonator S S' R R').hom ▷ assocInv S S' (R ⊗ R') ⊗≫ assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).inv ⊗≫ 𝟙 (assoc (S ⊗ S') R R')) ≫ ((𝟙 (𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ⊗≫ (assocUnit S (S' ⊗ R) R').hom ⊗≫ assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ assocInv S (S' ⊗ R) R') ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R')) ▷ (assocInv S S' R ⊗ₘ 𝟙 R')) ▷ assoc (S ⊗ S') R R') ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((pentRev S S' R R').hom ▷ assoc (S ⊗ S') R R') ⊗≫ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ (assocCounit (S ⊗ S') R R').hom ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        bicategory
    -- the two unit insertions of R0ᵐ pass `π` and `η_{S,S',Wᵐ}` (disjoint factors)
    _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (𝟙 (𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ⊗≫ (assocUnit S (S' ⊗ R) R').hom ⊗≫ assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ assocInv S (S' ⊗ R) R') ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R')) ▷ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ◁ ((pentagonator S S' R R').hom ▷ assocInv S S' (R ⊗ R'))) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ◁ (assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).inv) ≫ (pentRev S S' R R').hom ▷ (assoc (S ⊗ S') R R' ≫ 𝟙 ((S ⊗ S') ⊗ (R ⊗ R')))) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ (assocCounit (S ⊗ S') R R').hom ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [whisker_exchange ((𝟙 (𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ⊗≫ (assocUnit S (S' ⊗ R) R').hom ⊗≫ assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ assocInv S (S' ⊗ R) R') ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R')) ▷ (assocInv S S' R ⊗ₘ 𝟙 R')) (𝟙 (((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')) ⊗≫ (pentagonator S S' R R').hom ▷ assocInv S S' (R ⊗ R') ⊗≫ assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).inv ⊗≫ 𝟙 (assoc (S ⊗ S') R R'))]
        bicategory
    -- `η⁻¹_{S,S',Wᵐ}` passes `π•` (disjoint factors)
    _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (𝟙 (𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ⊗≫ (assocUnit S (S' ⊗ R) R').hom ⊗≫ assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ assocInv S (S' ⊗ R) R') ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R')) ▷ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (((((𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R') ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ◁ (pentagonator S S' R R').hom ≫ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit S S' R) R') (compCounit₂ (assocCounit S (S' ⊗ R) R') (whiskerLeftEquivCounit S (assocCounit S' R R')))) (compUnit₂ (assocUnit (S ⊗ S') R R') (assocUnit S S' (R ⊗ R'))) (pentagonator S S' R R')).hom ▷ (assoc (S ⊗ S') R R' ≫ assoc S S' (R ⊗ R'))) ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R') ◁ (assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).inv) ⊗≫ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ (assocCounit (S ⊗ S') R R').hom ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [whisker_exchange (pentRev S S' R R').hom (assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).inv)]
        simp only [pentRev, Iso.trans_hom, Iso.symm_hom]
        bicategory
    -- the demate relation
    _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (𝟙 (𝟙 ((S ⊗ (S' ⊗ R)) ⊗ R')) ⊗≫ (assocUnit S (S' ⊗ R) R').hom ⊗≫ assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ assocInv S (S' ⊗ R) R') ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R') ≫ assocInv S (S' ⊗ R) R')) ▷ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ (((compCounit₂ (whiskerRightEquivCounit (assocCounit S S' R) R') (compCounit₂ (assocCounit S (S' ⊗ R) R') (whiskerLeftEquivCounit S (assocCounit S' R R')))).hom ≫ (compCounit₂ (assocCounit (S ⊗ S') R R') (assocCounit S S' (R ⊗ R'))).inv) ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R') ◁ (assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).inv) ⊗≫ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ (assocCounit (S ⊗ S') R R').hom ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [hkey]
    -- the counits unfolded; `S ⊗ η_{S',R,R'}` is placed after the kill of `a•_{S,Zᵐ,R'} ⊙ a_{S,Zᵐ,R'}`
    _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit S (S' ⊗ R) R').hom ▷ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ (assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ ((𝟙 S ⊗ₘ assoc S' R R') ≫ (𝟙 S ⊗ₘ assocInv S' R R')) ◁ (𝟙 (assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ assocInv S (S' ⊗ R) R' ◁ ((whiskerRightEquivCounit (assocCounit S S' R) R').hom ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit S (S' ⊗ R) R').hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((whiskerLeftEquivCounit S (assocCounit S' R R')).hom ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((assocCounit S S' (R ⊗ R')).inv ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ ((assocCounit (S ⊗ S') R R').inv ▷ (assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R') ≫ assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ◁ (assocUnit S S' (R ⊗ R')).inv ⊗≫ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ (assocCounit (S ⊗ S') R R').hom ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        simp only [compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        ((assocUnit S (S' ⊗ R) R').hom ▷ (((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) ≫ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ (assoc S (S' ⊗ R) R' ≫ assocInv S (S' ⊗ R) R') ◁ ((whiskerRightEquivCounit (assocCounit S S' R) R').hom ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫
        assoc S (S' ⊗ R) R' ◁ ((assocCounit S (S' ⊗ R) R').hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        assoc S (S' ⊗ R) R' ◁ ((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((whiskerLeftEquivCounit S (assocCounit S' R R')).hom ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((assocCounit S S' (R ⊗ R')).inv ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ ((assocCounit (S ⊗ S') R R').inv ▷ (assoc S S' (R ⊗ R') ≫ assocInv S S' (R ⊗ R')) ≫ (assocInv (S ⊗ S') R R' ≫ assoc (S ⊗ S') R R') ◁ (assocUnit S S' (R ⊗ R')).inv) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ (assocCounit (S ⊗ S') R R').hom ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [← whisker_exchange (whiskerLeftEquivUnit S (assocUnit S' R R')).hom (𝟙 (assocInv S (S' ⊗ R) R' ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ assocInv S (S' ⊗ R) R' ◁ ((whiskerRightEquivCounit (assocCounit S S' R) R').hom ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit S (S' ⊗ R) R').hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))]
        bicategory
    -- the result counit first; the remaining pairs are triangles and one cancellation
    _ = 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (whiskerRightEquivCounit (assocCounit S S' R) R').hom ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        ((assocUnit S (S' ⊗ R) R').hom ▷ assoc S (S' ⊗ R) R' ≫ (α_ (assoc S (S' ⊗ R) R') (assocInv S (S' ⊗ R) R') (assoc S (S' ⊗ R) R')).hom ≫ assoc S (S' ⊗ R) R' ◁ (assocCounit S (S' ⊗ R) R').hom) ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        assoc S (S' ⊗ R) R' ◁ (((whiskerLeftEquivUnit S (assocUnit S' R R')).hom ▷ (𝟙 S ⊗ₘ assoc S' R R') ≫ (α_ (𝟙 S ⊗ₘ assoc S' R R') (𝟙 S ⊗ₘ assocInv S' R R') (𝟙 S ⊗ₘ assoc S' R R')).hom ≫ (𝟙 S ⊗ₘ assoc S' R R') ◁ (whiskerLeftEquivCounit S (assocCounit S' R R')).hom) ▷ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ◁ ((assocCounit S S' (R ⊗ R')).inv ▷ assocInv S S' (R ⊗ R') ≫ (α_ (assocInv S S' (R ⊗ R')) (assoc S S' (R ⊗ R')) (assocInv S S' (R ⊗ R'))).hom ≫ assocInv S S' (R ⊗ R') ◁ (assocUnit S S' (R ⊗ R')).inv) ⊗≫
        (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ◁ ((assocCounit (S ⊗ S') R R').inv ≫ (assocCounit (S ⊗ S') R R').hom) ⊗≫ 𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [← whisker_exchange (assocUnit S (S' ⊗ R) R').hom ((whiskerRightEquivCounit (assocCounit S S' R) R').hom ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))), ← whisker_exchange (assocCounit (S ⊗ S') R R').inv (assocUnit S S' (R ⊗ R')).inv]
        bicategory
    _ = _ := by
        rw [hL₁, hL₂, hR, Iso.inv_hom_id]
        bicategory

/-- (H)ᵐ On `Pᵐ`'s head `a_{R',S,Zᵐ}`: the counit pairs of `R' ⊗ a_{S,S',R}` and of `a_{R',Vᵐ,R}` inserted, then R3ᵐ = `cyclicShiftMirrorPentR3 S S' R R'`
((V2), (V3) of `pentRev R' S S' R`), then L3ᵐ = `π_{R',S,S',R}` is `ε⁻¹_{Qᵐ,S',R} ▷ a_{R',S,Zᵐ}` — `fullMate_whiskerRight_demate` at `pentRev R' S S' R`,
whose `εF⁻¹` is exactly the three insertions, and the left triangle of `a_{R',S,Zᵐ}`. -/
theorem cyclicShiftMirrorPentR3_pentagonator (R R' S S' : B) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (assoc R' S (S' ⊗ R)) (whiskerLeftEquivCounit R' (assocCounit S S' R)).symm ≪⊗≫
        whiskerLeftIso (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R))
          (whiskerRightIso (assocCounit R' (S ⊗ S') R).symm (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
        whiskerRightIso (cyclicShiftMirrorPentR3 S S' R R') (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ≪⊗≫
        whiskerLeftIso (assocInv (R' ⊗ S) S' R) (pentagonator R' S S' R) ≪⊗≫ Iso.refl _ :
      assoc R' S (S' ⊗ R) ≅ assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) =
      Iso.refl _ ≪⊗≫ whiskerRightIso (assocCounit (R' ⊗ S) S' R).symm (assoc R' S (S' ⊗ R)) ≪⊗≫ Iso.refl _ := by
  -- the left triangle of `G = a_{Qᵐ,S',R} ⊙ a_{R',S,Zᵐ}` (the target of `π_{R',S,S',R}`)
  have triG := compUnit₂_left_triangle (assocUnit (R' ⊗ S) S' R) (assocCounit (R' ⊗ S) S' R) (assocUnit R' S (S' ⊗ R))
    (assocCounit R' S (S' ⊗ R)) (assocUnit_assocCounit_left (R' ⊗ S) S' R) (assocUnit_assocCounit_left R' S (S' ⊗ R))
  -- `π• ▷ F ; G' ◁ π = εF ; εG⁻¹` (the right-whisker demate of `pentRev R' S S' R`)
  have hkey : (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))) (compUnit₂ (assocUnit (R' ⊗ S) S' R) (assocUnit R' S (S' ⊗ R))) (pentagonator R' S S' R)).hom ▷ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ≫ (assocInv R' S (S' ⊗ R) ≫ assocInv (R' ⊗ S) S' R) ◁ (pentagonator R' S S' R).hom = (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).hom ≫ (compCounit₂ (assocCounit (R' ⊗ S) S' R) (assocCounit R' S (S' ⊗ R))).inv := by
    rw [← cancel_mono (compCounit₂ (assocCounit (R' ⊗ S) S' R) (assocCounit R' S (S' ⊗ R))).hom]
    simp only [Category.assoc]
    rw [fullMate_whiskerRight_demate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))) (compUnit₂ (assocUnit (R' ⊗ S) S' R) (assocUnit R' S (S' ⊗ R))) (compCounit₂ (assocCounit (R' ⊗ S) S' R) (assocCounit R' S (S' ⊗ R))) triG (pentagonator R' S S' R), Iso.inv_hom_id, Category.comp_id]
  ext
  simp only [cyclicShiftMirrorPentR3, varSrcLast, varTgtFirst, pentRev, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).inv ⊗≫ (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))) (compUnit₂ (assocUnit (R' ⊗ S) S' R) (assocUnit R' S (S' ⊗ R))) (pentagonator R' S S' R)).hom ▷ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R))) ⊗≫
        ((assocUnit R' S (S' ⊗ R)).inv ▷ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ≫ 𝟙 ((R' ⊗ S) ⊗ (S' ⊗ R)) ◁ (assocInv (R' ⊗ S) S' R ◁ (pentagonator R' S S' R).hom)) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) := by
        simp only [compCounit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    -- `η⁻¹_{R',S,Zᵐ}` passes `π` (disjoint factors)
    _ = 𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).inv ⊗≫ ((fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))) (compUnit₂ (assocUnit (R' ⊗ S) S' R) (assocUnit R' S (S' ⊗ R))) (pentagonator R' S S' R)).hom ▷ ((assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ≫ (assocInv R' S (S' ⊗ R) ≫ assocInv (R' ⊗ S) S' R) ◁ (pentagonator R' S S' R).hom)) ⊗≫
        (assocUnit R' S (S' ⊗ R)).inv ▷ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) := by
        rw [← whisker_exchange (assocUnit R' S (S' ⊗ R)).inv (assocInv (R' ⊗ S) S' R ◁ (pentagonator R' S S' R).hom)]
        bicategory
    -- the demate relation
    _ = 𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).inv ⊗≫ ((compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).hom ≫ (compCounit₂ (assocCounit (R' ⊗ S) S' R) (assocCounit R' S (S' ⊗ R))).inv)) ⊗≫
        (assocUnit R' S (S' ⊗ R)).inv ▷ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) := by
        rw [hkey]
    _ = 𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ (((compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).inv ≫ (compCounit₂ (whiskerRightEquivCounit (assocCounit R' S S') R) (compCounit₂ (assocCounit R' (S ⊗ S') R) (whiskerLeftEquivCounit R' (assocCounit S S' R)))).hom) ⊗≫ (compCounit₂ (assocCounit (R' ⊗ S) S' R) (assocCounit R' S (S' ⊗ R))).inv) ⊗≫
        (assocUnit R' S (S' ⊗ R)).inv ▷ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) := by
        bicategory
    -- `εG⁻¹ = ε⁻¹_{R',S,Zᵐ} ; a•_{R',S,Zᵐ} ◁ ε⁻¹_{Qᵐ,S',R} ▷ a_{R',S,Zᵐ}`; `η⁻¹_{R',S,Zᵐ}` passes `ε⁻¹_{Qᵐ,S',R}`
    _ = 𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ (assocCounit R' S (S' ⊗ R)).inv ⊗≫
        ((assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R)) ◁ ((assocCounit (R' ⊗ S) S' R).inv ▷ assoc R' S (S' ⊗ R)) ≫ (assocUnit R' S (S' ⊗ R)).inv ▷ ((assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ≫ assoc R' S (S' ⊗ R))) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) := by
        rw [Iso.inv_hom_id]
        simp only [compCounit₂, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ (assoc R' S (S' ⊗ R) ◁ (assocCounit R' S (S' ⊗ R)).inv ≫ (α_ (assoc R' S (S' ⊗ R)) (assocInv R' S (S' ⊗ R)) (assoc R' S (S' ⊗ R))).inv ≫ (assocUnit R' S (S' ⊗ R)).inv ▷ assoc R' S (S' ⊗ R)) ⊗≫
        (assocCounit (R' ⊗ S) S' R).inv ▷ assoc R' S (S' ⊗ R) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R)) := by
        rw [whisker_exchange (assocUnit R' S (S' ⊗ R)).inv ((assocCounit (R' ⊗ S) S' R).inv ▷ assoc R' S (S' ⊗ R))]
        bicategory
    _ = _ := by
        rw [zigzag_inv_of_left_triangle (assocUnit R' S (S' ⊗ R)) (assocCounit R' S (S' ⊗ R)) (assocUnit_assocCounit_left R' S (S' ⊗ R))]
        bicategory

/-- (B5)ᵐ Mᵐ's opening of `Pᵐ` is node G's first stage in G's frame, up to the two unit cells `ε_{Qᵐ,S',R}`, `η_{R',S,Zᵐ}` in front of
`hexRTgt R' S Zᵐ ⊙ Tᵐ`: `cyclicShiftMirrorFramedLast ; L1ᵐ ; L2ᵐ ; L3ᵐ = ε⁻¹_{Qᵐ,S',R} ▷ Pᵐ`, then the common hexagon. -/
theorem cyclicShiftMirrorOpenP_eq_strandBlockFramedToHex (R R' S S' : B) :
    cyclicShiftMirrorOpenP R R' S S' =
      (cyclicShiftMirrorFramedLast R R' S S' ≪≫
          whiskerLeftIso (assocInv (R' ⊗ S) S' R)
            (whiskerRightIso (strandBlockFramedToHex R' S S' R) (assocInv S S' (R ⊗ R')))) ≪⊗≫
        whiskerRightIso (assocCounit (R' ⊗ S) S' R)
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        whiskerRightIso (assocUnit R' S (S' ⊗ R))
          (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≪⊗≫
        Iso.refl _ := by
  -- the three sub-bricks in hom form, as blocks of `⊗≫` with identity ends
  have hT' : (𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (cyclicShiftMirrorPentR0 S S' R R').inv ⊗≫ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ◁ (assocUnit S S' (R ⊗ R')).hom ⊗≫ (assocInv S S' R ⊗ₘ 𝟙 R') ◁ ((pentagonator S S' R R').inv ▷ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) = (𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (whiskerRightEquivCounit (assocCounit S S' R) R').inv ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) := by
    have h := congrArg Iso.hom (cyclicShiftMirrorPentR0_symm_pentagonator_symm R R' S S')
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact (Eq.trans (by bicategory) h).trans (by bicategory)
  have hB' : (𝟙 (braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) ⊗≫ (braidNat (𝟙 R') (assocInv S S' R)).inv ▷ (assoc S S' R ⊗ₘ 𝟙 R') ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ (braidNat (𝟙 R') (assoc S S' R)).inv ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)))) = (𝟙 (braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) ⊗≫ braid R' (S ⊗ (S' ⊗ R)) ◁ (whiskerRightEquivCounit (assocCounit S S' R) R').hom ⊗≫ (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ▷ braid R' (S ⊗ (S' ⊗ R)) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)))) := by
    have h := congrArg Iso.hom
      (braidNat_id_inv_symm_braidNat_id_symm R' (assocUnit S S' R) (assocCounit S S' R) (assocUnit_assocCounit_left S S' R))
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact (Eq.trans (by bicategory) h).trans (by bicategory)
  have hH' : (𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ ((assocCounit R' (S ⊗ S') R).inv ▷ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ assocInv (R' ⊗ S) S' R ◁ (pentagonator R' S S' R).hom ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R))) = (𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ (assocCounit (R' ⊗ S) S' R).inv ▷ assoc R' S (S' ⊗ R) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R))) := by
    have h := congrArg Iso.hom (cyclicShiftMirrorPentR3_pentagonator R R' S S')
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    exact (Eq.trans (by bicategory) h).trans (by bicategory)
  -- `η_{R',S,Zᵐ} ▷ a = a ◁ ε⁻¹_{R',S,Zᵐ}` (the left triangle of `a_{R',S,Zᵐ}`)
  have hηε : (assocUnit R' S (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R) ≫ (α_ (assoc R' S (S' ⊗ R)) (assocInv R' S (S' ⊗ R)) (assoc R' S (S' ⊗ R))).hom = (λ_ (assoc R' S (S' ⊗ R))).hom ≫ (ρ_ (assoc R' S (S' ⊗ R))).inv ≫ assoc R' S (S' ⊗ R) ◁ (assocCounit R' S (S' ⊗ R)).inv := by
    have h := assocUnit_assocCounit_left R' S (S' ⊗ R)
    rw [← cancel_mono (assoc R' S (S' ⊗ R) ◁ (assocCounit R' S (S' ⊗ R)).hom)]
    simp only [Category.assoc]
    rw [h, whiskerLeft_inv_hom, Category.comp_id]
  ext
  simp only [cyclicShiftMirrorOpenP, varSrcFirst, cyclicShiftMirrorFramedLast, strandBlockFramedToHex, bicategoricalIsoComp,
    Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  symm
  calc _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁ (cyclicShiftMirrorPentR0 S S' R R').inv ⊗≫
        ((𝟙 (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ⊗≫ assoc R' S (S' ⊗ R) ◁ (braidNat (𝟙 R') (assocInv S S' R)).inv ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ ((assocCounit R' (S ⊗ S') R).inv ▷ braid R' ((S ⊗ S') ⊗ R)) ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ (assoc R' (S ⊗ S') R ≫ braid R' ((S ⊗ S') ⊗ R)) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ braid R' ((S ⊗ S') ⊗ R))) ▷ assoc (S ⊗ S') R R' ≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ braid R' ((S ⊗ S') ⊗ R)) ◁ (𝟙 (assoc (S ⊗ S') R R') ⊗≫ assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).hom ⊗≫ (pentagonator S S' R R').inv ▷ assocInv S S' (R ⊗ R') ⊗≫ 𝟙 (((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')))) ⊗≫
        (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ◁ ((braidNat (𝟙 R') (assoc S S' R)).inv ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assocInv (R' ⊗ S) S' R ◁ ((pentagonator R' S S' R).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        bicategory
    -- the tail block (`η_{S,S',Wᵐ}`, L1ᵐ) passes the prefix block (R1ᵐ⁻¹, `ε⁻¹_{R',Vᵐ,R}`, R3ᵐ): disjoint factors
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁ (𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (cyclicShiftMirrorPentR0 S S' R R').inv ⊗≫ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ◁ (assocUnit S S' (R ⊗ R')).hom ⊗≫ (assocInv S S' R ⊗ₘ 𝟙 R') ◁ ((pentagonator S S' R R').inv ▷ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((braidNat (𝟙 R') (assocInv S S' R)).inv ▷ ((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        ((𝟙 (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ (assocCounit R' (S ⊗ S') R).inv ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ assoc R' (S ⊗ S') R ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R)) ▷ ((braid R' ((S ⊗ S') ⊗ R) ≫ (assoc S S' R ⊗ₘ 𝟙 R')) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R) ◁ ((braidNat (𝟙 R') (assoc S S' R)).inv ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((pentagonator R' S S' R).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [← whisker_exchange (𝟙 (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R')) ⊗≫ assoc R' S (S' ⊗ R) ◁ (braidNat (𝟙 R') (assocInv S S' R)).inv ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ ((assocCounit R' (S ⊗ S') R).inv ▷ braid R' ((S ⊗ S') ⊗ R)) ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ (assoc R' (S ⊗ S') R ≫ braid R' ((S ⊗ S') ⊗ R)) ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R ≫ braid R' ((S ⊗ S') ⊗ R))) (𝟙 (assoc (S ⊗ S') R R') ⊗≫ assoc (S ⊗ S') R R' ◁ (assocUnit S S' (R ⊗ R')).hom ⊗≫ (pentagonator S S' R R').inv ▷ assocInv S S' (R ⊗ R') ⊗≫ 𝟙 (((assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R')) ≫ assocInv S S' (R ⊗ R')))]
        bicategory
    -- L2ᵐ passes `ε⁻¹_{R',Vᵐ,R}`, R3ᵐ (disjoint factors)
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁ (𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (cyclicShiftMirrorPentR0 S S' R R').inv ⊗≫ ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ assoc (S ⊗ S') R R') ◁ (assocUnit S S' (R ⊗ R')).hom ⊗≫ (assocInv S S' R ⊗ₘ 𝟙 R') ◁ ((pentagonator S S' R R').inv ▷ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((𝟙 (braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) ⊗≫ (braidNat (𝟙 R') (assocInv S S' R)).inv ▷ (assoc S S' R ⊗ₘ 𝟙 R') ⊗≫ (𝟙 R' ⊗ₘ assocInv S S' R) ◁ (braidNat (𝟙 R') (assoc S S' R)).inv ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)))) ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (𝟙 (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ (assocCounit R' (S ⊗ S') R).inv ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ assoc R' (S ⊗ S') R ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R)) ▷ ((𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((pentagonator R' S S' R).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [← whisker_exchange (𝟙 (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ (assocCounit R' (S ⊗ S') R).inv ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ assoc R' (S ⊗ S') R ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R)) ((braidNat (𝟙 R') (assoc S S' R)).inv ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))]
        bicategory
    -- (T)ᵐ and (B)ᵐ
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁ (𝟙 (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (whiskerRightEquivCounit (assocCounit S S' R) R').inv ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 ((assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R') ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ assoc R' S (S' ⊗ R) ◁ ((𝟙 (braid R' (S ⊗ (S' ⊗ R)) ≫ (assocInv S S' R ⊗ₘ 𝟙 R') ≫ (assoc S S' R ⊗ₘ 𝟙 R')) ⊗≫ braid R' (S ⊗ (S' ⊗ R)) ◁ (whiskerRightEquivCounit (assocCounit S S' R) R').hom ⊗≫ (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ▷ braid R' (S ⊗ (S' ⊗ R)) ⊗≫ 𝟙 ((𝟙 R' ⊗ₘ assocInv S S' R) ≫ (𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)))) ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (𝟙 (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ (assocCounit R' (S ⊗ S') R).inv ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ assoc R' (S ⊗ S') R ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ (assoc R' S S' ⊗ₘ 𝟙 R) ≫ assoc R' (S ⊗ S') R)) ▷ ((𝟙 R' ⊗ₘ assoc S S' R) ≫ braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        assocInv (R' ⊗ S) S' R ◁ ((pentagonator R' S S' R).hom ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [hT', hB']
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (assoc R' S (S' ⊗ R) ≫ braid R' (S ⊗ (S' ⊗ R))) ◁ (((whiskerRightEquivCounit (assocCounit S S' R) R').inv ≫ (whiskerRightEquivCounit (assocCounit S S' R) R').hom) ▷ (assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (𝟙 (assoc R' S (S' ⊗ R)) ⊗≫ assoc R' S (S' ⊗ R) ◁ (whiskerLeftEquivCounit R' (assocCounit S S' R)).inv ⊗≫ (assoc R' S (S' ⊗ R) ≫ (𝟙 R' ⊗ₘ assocInv S S' R)) ◁ ((assocCounit R' (S ⊗ S') R).inv ▷ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ (cyclicShiftMirrorPentR3 S S' R R').hom ▷ (assoc R' (S ⊗ S') R ≫ (𝟙 R' ⊗ₘ assoc S S' R)) ⊗≫ assocInv (R' ⊗ S) S' R ◁ (pentagonator R' S S' R).hom ⊗≫ 𝟙 (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R ≫ assoc R' S (S' ⊗ R))) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        bicategory
    -- the counit of `a_{S,S',R} ⊗ R'` cancels; (H)ᵐ
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ ((assocCounit (R' ⊗ S) S' R).inv ▷ (hexRSrc R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (assocInv (R' ⊗ S) S' R ≫ assoc (R' ⊗ S) S' R) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))) ⊗≫
        (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, hH']
        bicategory
    -- `ε⁻¹_{Qᵐ,S',R}` passes the hexagon and cancels against `ε_{Qᵐ,S',R}`
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ ((assocCounit (R' ⊗ S) S' R).inv ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ≫ (assocCounit (R' ⊗ S) S' R).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫
        (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [← whisker_exchange (assocCounit (R' ⊗ S) S' R).inv ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))]
        bicategory
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ (𝟙 ((R' ⊗ S) ⊗ (S' ⊗ R)) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ≫ (assocUnit R' S (S' ⊗ R)).hom ▷ (hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
        bicategory
    -- `η_{R',S,Zᵐ}` before the hexagon, then `η ▷ a = a ◁ ε⁻¹`
    _ = 𝟙 (cyclicShiftMirror R R' S S') ⊗≫ ((assocUnit R' S (S' ⊗ R)).hom ▷ assoc R' S (S' ⊗ R) ≫ (α_ (assoc R' S (S' ⊗ R)) (assocInv R' S (S' ⊗ R)) (assoc R' S (S' ⊗ R))).hom) ▷ (braid R' (S ⊗ (S' ⊗ R)) ≫ assoc S (S' ⊗ R) R' ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) ⊗≫
        (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R)) ◁ ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R'))) ⊗≫ 𝟙 (assoc R' S (S' ⊗ R) ≫ assocInv R' S (S' ⊗ R) ≫ hexRTgt R' S (S' ⊗ R) ≫ (𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')) := by
        rw [whisker_exchange (assocUnit R' S (S' ⊗ R)).hom ((hexR R' S (S' ⊗ R)).hom ▷ ((𝟙 S ⊗ₘ assoc S' R R') ≫ assocInv S S' (R ⊗ R')))]
        bicategory
    _ = _ := by
        rw [hηε]
        bicategory

end Brick

end BraidedMonoidalBicategory
end Cattrace
