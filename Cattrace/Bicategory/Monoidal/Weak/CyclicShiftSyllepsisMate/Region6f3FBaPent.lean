import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBa
import Cattrace.Bicategory.Monoidal.BraidingUnitAgreeWeak.FullMateVarCommute
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# Frame cell (A) in the pentagon vocabulary: `cyclicShiftFrontFrame = pentVar₂ ▷ a• ≪⊗≫ η⁻¹`

G1 hand SU2, 2026-11-18 (the lead's item after FBΘ; CS's Stage 3 rule: every frame cell expressed in unit cells and named pentagon cells).

`cyclicShiftFrontFrame R R' S S'` (Region6f3FBa) is B1's head cell `blockBraidFrontHalfRHead` read through the counit of
`a_{R,S',S} ⊗ R'` — a cell built from `pentVar₁ R S' S R'` and the unit `u` of `Front`. This module proves that it is the (V4) mate of
`pentVar₂ R S' S R'` along `a_{R,S'⊗S,R'}`:

`cyclicShiftFrontFrame R R' S S' = refl ≪⊗≫ pentVar₂ R S' S R' ▷ a•_{R,S'⊗S,R'} ≪⊗≫ (a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')) ◁ η⁻¹_{R,S'⊗S,R'} ≪⊗≫ refl`
(`cyclicShiftFrontFrame_eq_pentVar₂`).

Both sides are mates of `π⁻¹_{R,S',S,R'}`, but around opposite sides of the node: the identity is a full rotation of `π⁻¹`, which the
triangle identities alone do not give. It is proved from the generic **`frame_mate_pivot`**, for any `Γ : e ≫ A ≅ P ≫ D` between
adjoint equivalences in a bicategory: the frame `varSrcLast ε_P⁻¹ (varSrcLast η_e (F ◁ Ψ ≪≫ ε_F) ≪≫ λ)` built from the `pentVar₁`-type mate
`Ψ = varSrcLast η_A (α ≪≫ varTgtFirst ε_P Γ)` (`P` reversed to the source, `A` to the target, then the inverse word `F = A ⊙ D'` closed by
its counit, then `e`, `P'` reversed to the target) equals the `pentVar₂`-type mate `varTgtLast η_D (varSrcFirst ε_e Γ ≪≫ α⁻¹)` (`e` reversed to
the target, `D` to the source). Proof: the left side is `fullMate ε_{D⊙A'} η_{P'⊙e} Ψ⁻¹` letter for letter (coherence); the landed inverse law
`fullMate_symm` (FullMateVarCommute — the pivotal content) turns it into `(fullMate ε_{P'⊙e} η_{D⊙A'} Ψ)⁻¹`; and that full mate, unfolded,
is the right side inverted after three whisker exchanges and the two inverse zigzags `A ◁ ε_A⁻¹ ≫ α⁻¹ ≫ η_A⁻¹ ▷ A = ρ ≫ λ⁻¹`,
`P ◁ ε_P⁻¹ ≫ α⁻¹ ≫ η_P⁻¹ ▷ P = ρ ≫ λ⁻¹` (`zigzag_inv_of_left_triangle`, BraidNatMate). The composite left triangles come from
`compUnit₂_leftZigzag` (TriangleKitLean).

The instance: `e = a_{Z,S,R'}`, `A = a_{R,S',S⊗R'}`, `P = a_{R,S',S} ⊗ R'`, `D = a_{R,S'⊗S,R'} ⊙ (R ⊗ a_{S',S,R'})` (unit `compUnit₂`,
counit `compCounit₂` of the two letters), `Γ = π⁻¹_{R,S',S,R'}`; `pentVar₁ R S' S R' = Ψ ≪≫ α` by definition, `blockBraidFrontUnit` is
`(compCounit₂ ε_D η_A⁻¹)⁻¹` up to coherence, and the right side is the stated form with `pentVar₂` unfolded one level (coherence).
-/

universe w v u

open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The frame pivot.** For `Γ : e ≫ A ≅ P ≫ D` between adjoint equivalences `(e, e')`, `(A, A')`, `(P, P')`, `(D, D')` with left
triangles: the frame built from the `pentVar₁`-type mate `Ψ := varSrcLast η_A (α ≪≫ varTgtFirst ε_P Γ) : P' ≫ e ≅ D ≫ A'` — `(A ≫ D') ◁ Ψ`
closed by the counit `compCounit₂ ε_D η_A⁻¹` of `A ≫ D'`, then `e` reversed to the target by (V3) along `η_e` and `P'` by (V3) along
`ε_P⁻¹` — is the `pentVar₂`-type mate `varTgtLast η_D (varSrcFirst ε_e Γ ≪≫ α⁻¹) : A ≫ D' ≅ e' ≫ P`. The two mates go around the node on
opposite sides; the identity is the full rotation of `Γ`, from the inverse law of full mates `fullMate_symm`. -/
theorem frame_mate_pivot {X₀ X₁ X₂ Y₁ : C}
    {e : X₀ ⟶ X₁} {e' : X₁ ⟶ X₀} (ηe : 𝟙 X₀ ≅ e ≫ e') (εe : e' ≫ e ≅ 𝟙 X₁)
    (hTe : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {A : X₁ ⟶ X₂} {A' : X₂ ⟶ X₁} (ηA : 𝟙 X₁ ≅ A ≫ A') (εA : A' ≫ A ≅ 𝟙 X₂)
    (hTA : ηA.hom ▷ A ≫ (α_ A A' A).hom ≫ A ◁ εA.hom = (λ_ A).hom ≫ (ρ_ A).inv)
    {P : X₀ ⟶ Y₁} {P' : Y₁ ⟶ X₀} (ηP : 𝟙 X₀ ≅ P ≫ P') (εP : P' ≫ P ≅ 𝟙 Y₁)
    (hTP : ηP.hom ▷ P ≫ (α_ P P' P).hom ≫ P ◁ εP.hom = (λ_ P).hom ≫ (ρ_ P).inv)
    {D : Y₁ ⟶ X₂} {D' : X₂ ⟶ Y₁} (ηD : 𝟙 Y₁ ≅ D ≫ D') (εD : D' ≫ D ≅ 𝟙 X₂)
    (hTD : ηD.hom ▷ D ≫ (α_ D D' D).hom ≫ D ◁ εD.hom = (λ_ D).hom ≫ (ρ_ D).inv)
    (Γ : e ≫ A ≅ P ≫ D) :
    varSrcLast εP.symm
        (varSrcLast ηe
            (α_ (A ≫ D') P' e ≪≫
              whiskerLeftIso (A ≫ D') (varSrcLast ηA (α_ P' e A ≪≫ varTgtFirst εP Γ)) ≪≫
              compCounit₂ εD ηA.symm) ≪≫
          λ_ e') =
      varTgtLast ηD (varSrcFirst εe Γ ≪≫ (α_ e' P D).symm) := by
  set Ψ := varSrcLast ηA (α_ P' e A ≪≫ varTgtFirst εP Γ) with hΨ
  have hTA' := left_triangle_inv_of_left ηA εA hTA
  have hTP' := left_triangle_inv_of_left ηP εP hTP
  have hT4A := zigzag_inv_of_left_triangle ηA εA hTA
  have hT4P := zigzag_inv_of_left_triangle ηP εP hTP
  -- the left triangles of the composites `D ≫ A'` (inverse `A ≫ D'`) and `P' ≫ e` (inverse `e' ≫ P`)
  have hX : (compUnit₂ ηD εA.symm).hom ▷ (D ≫ A') ≫ (α_ _ _ _).hom ≫ (D ≫ A') ◁ (compCounit₂ εD ηA.symm).hom =
      (λ_ (D ≫ A')).hom ≫ (ρ_ (D ≫ A')).inv :=
    (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag ηD εD εA.symm ηA.symm hTD hTA')
  have hY : (compUnit₂ εP.symm ηe).hom ▷ (P' ≫ e) ≫ (α_ _ _ _).hom ≫ (P' ≫ e) ◁ (compCounit₂ ηP.symm εe).hom =
      (λ_ (P' ≫ e)).hom ≫ (ρ_ (P' ≫ e)).inv :=
    (leftZigzag_eq_explicit _ _).symm.trans (compUnit₂_leftZigzag εP.symm ηP.symm ηe εe hTP' hTe)
  -- the left side is the full mate of `Ψ⁻¹` along `(D ≫ A', P' ≫ e)`, letter for letter
  have h1 : varSrcLast εP.symm
      (varSrcLast ηe (α_ (A ≫ D') P' e ≪≫ whiskerLeftIso (A ≫ D') Ψ ≪≫ compCounit₂ εD ηA.symm) ≪≫ λ_ e') =
      fullMate (compCounit₂ εD ηA.symm) (compUnit₂ εP.symm ηe) Ψ.symm := by
    ext
    simp only [varSrcLast, fullMate, compUnit₂, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc]
    bicategory
  -- the inverse law of full mates
  have h2 := fullMate_symm (compUnit₂ ηD εA.symm) (compCounit₂ εD ηA.symm) hX (compUnit₂ εP.symm ηe)
    (compCounit₂ ηP.symm εe) hY Ψ.symm
  rw [Iso.symm_symm_eq] at h2
  -- the full mate of `Ψ` along `(P' ≫ e, D ≫ A')` is the right side inverted: three exchanges, two inverse zigzags
  have h3 : fullMate (compCounit₂ ηP.symm εe) (compUnit₂ ηD εA.symm) Ψ =
      (varTgtLast ηD (varSrcFirst εe Γ ≪≫ (α_ e' P D).symm)).symm := by
    ext
    simp only [hΨ, fullMate, compUnit₂, compCounit₂, varSrcLast, varTgtFirst, varTgtLast, varSrcFirst, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc]
    calc _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫
          (e' ≫ P) ◁ ((𝟙 Y₁ ≫ D) ◁ εA.inv ≫ (εP.inv ▷ D) ▷ (A' ≫ A)) ▷ D' ⊗≫
          (e' ≫ P ≫ P') ◁ (Γ.inv ▷ (A' ≫ A)) ▷ D' ⊗≫
          (e' ≫ P ≫ P' ≫ e) ◁ (ηA.inv ▷ (A ≫ D')) ⊗≫
          e' ◁ (ηP.inv ▷ (e ≫ A ≫ D')) ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by bicategory
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫
          (e' ≫ P) ◁ ((εP.inv ▷ D) ▷ 𝟙 X₂ ≫ ((P' ≫ P) ≫ D) ◁ εA.inv) ▷ D' ⊗≫
          (e' ≫ P ≫ P') ◁ (Γ.inv ▷ (A' ≫ A)) ▷ D' ⊗≫
          (e' ≫ P ≫ P' ≫ e) ◁ (ηA.inv ▷ (A ≫ D')) ⊗≫
          e' ◁ (ηP.inv ▷ (e ≫ A ≫ D')) ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by rw [whisker_exchange]
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫ (e' ≫ P) ◁ (εP.inv ▷ (D ≫ D')) ⊗≫
          (e' ≫ P ≫ P') ◁ ((P ≫ D) ◁ εA.inv ≫ Γ.inv ▷ (A' ≫ A)) ▷ D' ⊗≫
          (e' ≫ P ≫ P' ≫ e) ◁ (ηA.inv ▷ (A ≫ D')) ⊗≫
          e' ◁ (ηP.inv ▷ (e ≫ A ≫ D')) ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by bicategory
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫ (e' ≫ P) ◁ (εP.inv ▷ (D ≫ D')) ⊗≫
          (e' ≫ P ≫ P') ◁ (Γ.inv ▷ 𝟙 X₂ ≫ (e ≫ A) ◁ εA.inv) ▷ D' ⊗≫
          (e' ≫ P ≫ P' ≫ e) ◁ (ηA.inv ▷ (A ≫ D')) ⊗≫
          e' ◁ (ηP.inv ▷ (e ≫ A ≫ D')) ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by rw [whisker_exchange]
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫ (e' ≫ P) ◁ (εP.inv ▷ (D ≫ D')) ⊗≫
          (e' ≫ P ≫ P') ◁ (Γ.inv ▷ D') ⊗≫
          (e' ≫ P ≫ P' ≫ e) ◁ (A ◁ εA.inv ≫ (α_ A A' A).inv ≫ ηA.inv ▷ A) ▷ D' ⊗≫
          e' ◁ (ηP.inv ▷ (e ≫ A ≫ D')) ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by bicategory
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫ (e' ≫ P) ◁ (εP.inv ▷ (D ≫ D')) ⊗≫
          (e' ≫ P ≫ P') ◁ (Γ.inv ▷ D') ⊗≫
          (e' ≫ P ≫ P' ≫ e) ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ▷ D' ⊗≫
          e' ◁ (ηP.inv ▷ (e ≫ A ≫ D')) ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by rw [hT4A]
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫ (e' ≫ P) ◁ (εP.inv ▷ (D ≫ D')) ⊗≫
          e' ◁ ((P ≫ P') ◁ Γ.inv ≫ ηP.inv ▷ (e ≫ A)) ▷ D' ⊗≫
          εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by bicategory
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫ (e' ≫ P) ◁ (εP.inv ▷ (D ≫ D')) ⊗≫
          e' ◁ (ηP.inv ▷ (P ≫ D) ≫ 𝟙 X₀ ◁ Γ.inv) ▷ D' ⊗≫
          εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by rw [whisker_exchange]
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫
          e' ◁ (P ◁ εP.inv ≫ (α_ P P' P).inv ≫ ηP.inv ▷ P) ▷ (D ≫ D') ⊗≫
          e' ◁ (Γ.inv ▷ D') ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by bicategory
      _ = 𝟙 (e' ≫ P) ⊗≫ (e' ≫ P) ◁ ηD.hom ⊗≫
          e' ◁ ((ρ_ P).hom ≫ (λ_ P).inv) ▷ (D ≫ D') ⊗≫
          e' ◁ (Γ.inv ▷ D') ⊗≫ εe.hom ▷ (A ≫ D') ⊗≫ 𝟙 (A ≫ D') := by rw [hT4P]
      _ = _ := by bicategory
  rw [h3] at h2
  rw [h1]
  exact Iso.symm_eq_iff.mp h2

end Generic

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
open SyllepticMonoidalBicategory

/-- **Frame cell (A) in the pentagon vocabulary.** `cyclicShiftFrontFrame R R' S S'` is `pentVar₂ R S' S R'` whiskered by `a•_{R,S'⊗S,R'}`
and closed by the unit `η⁻¹_{R,S'⊗S,R'}` behind `a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')` — the (V4) mate of `pentVar₂` along `a_{R,S'⊗S,R'}`. The
instance of `frame_mate_pivot` at `Γ = π⁻¹_{R,S',S,R'}`, `e = a_{Z,S,R'}`, `A = a_{R,S',S⊗R'}`, `P = a_{R,S',S} ⊗ R'`,
`D = a_{R,S'⊗S,R'} ⊙ (R ⊗ a_{S',S,R'})`; `pentVar₁ = Ψ ≪≫ α` by definition and `blockBraidFrontUnit` is the composite counit inverted
(coherence on both sides). -/
theorem cyclicShiftFrontFrame_eq_pentVar₂ (R R' S S' : B) :
    cyclicShiftFrontFrame R R' S S' =
      Iso.refl _ ≪⊗≫ whiskerRightIso (pentVar₂ R S' S R') (assocInv R (S' ⊗ S) R') ≪⊗≫
        whiskerLeftIso (assocInv (R ⊗ S') S R' ≫ (assoc R S' S ⊗ₘ 𝟙 R')) (assocUnit R (S' ⊗ S) R').symm ≪⊗≫
        Iso.refl _ := by
  have hTe := assocUnit_assocCounit_left (R ⊗ S') S R'
  have hTA := assocUnit_assocCounit_left R S' (S ⊗ R')
  have hTP := whiskerRightEquiv_assoc_left_triangle R S' S R'
  have hTD := (leftZigzag_eq_explicit _ _).symm.trans
    (compUnit₂_leftZigzag (assocUnit R (S' ⊗ S) R') (assocCounit R (S' ⊗ S) R')
      (whiskerLeftEquivUnit R (assocUnit S' S R')) (whiskerLeftEquivCounit R (assocCounit S' S R'))
      (assocUnit_assocCounit_left R (S' ⊗ S) R') (whiskerLeftEquiv_assoc_left_triangle R S' S R'))
  have key := frame_mate_pivot (assocUnit (R ⊗ S') S R') (assocCounit (R ⊗ S') S R') hTe
    (assocUnit R S' (S ⊗ R')) (assocCounit R S' (S ⊗ R')) hTA
    (whiskerRightEquivUnit (assocUnit R S' S) R') (whiskerRightEquivCounit (assocCounit R S' S) R') hTP
    (compUnit₂ (assocUnit R (S' ⊗ S) R') (whiskerLeftEquivUnit R (assocUnit S' S R')))
    (compCounit₂ (assocCounit R (S' ⊗ S) R') (whiskerLeftEquivCounit R (assocCounit S' S R'))) hTD
    (pentagonator R S' S R').symm
  -- B1's head-cell argument `α ≪≫ Front ◁ pentVar₁ ≪≫ u⁻¹` is the generic one (coherence)
  have hθ : α_ (blockBraidFront R S' S R') (assocInv R S' S ⊗ₘ 𝟙 R') (assoc (R ⊗ S') S R') ≪≫
        whiskerLeftIso (blockBraidFront R S' S R') (pentVar₁ R S' S R') ≪≫ (blockBraidFrontUnit R R' S S').symm =
      α_ (blockBraidFront R S' S R') (assocInv R S' S ⊗ₘ 𝟙 R') (assoc (R ⊗ S') S R') ≪≫
        whiskerLeftIso (blockBraidFront R S' S R')
          (varSrcLast (assocUnit R S' (S ⊗ R'))
            (α_ (assocInv R S' S ⊗ₘ 𝟙 R') (assoc (R ⊗ S') S R') (assoc R S' (S ⊗ R')) ≪≫
              varTgtFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R').symm)) ≪≫
        compCounit₂ (compCounit₂ (assocCounit R (S' ⊗ S) R') (whiskerLeftEquivCounit R (assocCounit S' S R')))
          (assocUnit R S' (S ⊗ R')).symm := by
    ext
    simp only [pentVar₁, blockBraidFrontUnit, compCounit₂, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left'_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      Category.assoc]
    bicategory
  calc cyclicShiftFrontFrame R R' S S'
      = varSrcLast (whiskerRightEquivCounit (assocCounit R S' S) R').symm
          (varSrcLast (assocUnit (R ⊗ S') S R')
            (α_ (blockBraidFront R S' S R') (assocInv R S' S ⊗ₘ 𝟙 R') (assoc (R ⊗ S') S R') ≪≫
              whiskerLeftIso (blockBraidFront R S' S R')
                (varSrcLast (assocUnit R S' (S ⊗ R'))
                  (α_ (assocInv R S' S ⊗ₘ 𝟙 R') (assoc (R ⊗ S') S R') (assoc R S' (S ⊗ R')) ≪≫
                    varTgtFirst (whiskerRightEquivCounit (assocCounit R S' S) R') (pentagonator R S' S R').symm)) ≪≫
              compCounit₂ (compCounit₂ (assocCounit R (S' ⊗ S) R') (whiskerLeftEquivCounit R (assocCounit S' S R')))
                (assocUnit R S' (S ⊗ R')).symm) ≪≫
            λ_ _) := by
        rw [← hθ]; rfl
    _ = _ := key
    -- the stated form, `pentVar₂` unfolded one level (coherence)
    _ = _ := by
        ext
        simp only [pentVar₂, varTgtLast, compUnit₂, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.right_iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
          Category.assoc]
        bicategory

end BraidedMonoidalBicategory
end Cattrace
