import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.K.P4

/-!
# xrs_frame_transport: the bridged κ-square of the cast step `g1eRACarry46Step15` (G3's LEFT_HOLDER for G4, ARB: G3ASM_F1_BRIDGES_C1q.md)
The step moves the box `N` forward across `beta1` (a cast, `g1eRACarry46U14` read backwards); κ(w) = `kL14` is the Ed brick alone, κ(w′) = `kL15` is the
same Ed brick followed by `Σ(N, C5)` (`kL15Step2`), so the two κ-ends differ by that genuine interchanger and the cast: the bridge
`Bridge_g1eRACarry46Step15 : kL14Word1 ≅ kL15Word2` is the cast re-whiskered past the Ed brick followed by `kL15Step2`, and the square
`hex_g1eRACarry46Step15` is the far commutation of the cast step with the Ed brick (disjoint letters, `sigma_far_comm`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

namespace XrsFrameTransport

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

noncomputable section

/-- The cast of step 15 (`g1eRACarry46U14`, the box `N` across `beta1`, read backwards) re-whiskered to the κ-ends after the common Ed brick:
`kL14Word1 ≅ kL15Word1`. Same text as `g1eRACarry46U14`, elaborated at the κ-end words. -/
noncomputable def xrsb_cast15 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL14Word1 d M N P ≅ kL15Word1 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso ((g1eRACarry46U14Aux1 d M N P).symm) _ ≪≫ α_ _ _ _)))))) :
    kL15Word1 d M N P ≅ kL14Word1 d M N P).symm

/-- **The bridge of step 15** (G3ASM_F1_BRIDGES_C1q.md): the re-whiskered cast followed by κ(w′)'s `Σ(N, C5)` step. -/
noncomputable def Bridge_g1eRACarry46Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL14Word1 d M N P ≅ kL15Word2 d M N P :=
  xrsb_cast15 d M N P ≪≫ kL15Step2 d M N P

/-- The far commutation: the cast step (two letters) and the Ed brick (letters further right) act on disjoint positions of the word. -/
theorem xrsb_far15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step15 d M N P).hom ≫ (kL15Step1 d M N P).hom = (kL14Step1 d M N P).hom ≫ (xrsb_cast15 d M N P).hom := by
  have lift : ∀ {a b c : B} (w : a ⟶ b) {p q r s : b ⟶ c} {x : q ≅ p} {y : q ≅ r} {y' : p ≅ s} {x' : r ≅ s},
      x.symm.hom ≫ y.hom = y'.hom ≫ x'.symm.hom →
      (whiskerLeftIso w x).symm.hom ≫ (whiskerLeftIso w y).hom = (whiskerLeftIso w y').hom ≫ (whiskerLeftIso w x').symm.hom := by
    intro a b c w p q r s x y y' x' h
    simp only [Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, ← whiskerLeft_comp] at h ⊢
    rw [h]
  have far : ∀ {a b c e e' : B} {f₁ : a ⟶ e} {f₂ : e ⟶ b} {g₁ : a ⟶ e'} {g₂ : e' ⟶ b} {S S' : b ⟶ c}
      (σ : g₁ ≫ g₂ ≅ f₁ ≫ f₂) (τ : S ≅ S'),
      ((α_ g₁ g₂ S).symm ≪≫ whiskerRightIso σ S ≪≫ α_ f₁ f₂ S).symm.hom ≫ (whiskerLeftIso g₁ (whiskerLeftIso g₂ τ)).hom =
        (whiskerLeftIso f₁ (whiskerLeftIso f₂ τ)).hom ≫ ((α_ g₁ g₂ S').symm ≪≫ whiskerRightIso σ S' ≪≫ α_ f₁ f₂ S').symm.hom := by
    intro a b c e e' f₁ f₂ g₁ g₂ S S' σ τ
    have h := sigma_far_comm σ.symm τ.hom
    simp only [Iso.symm_hom, Category.assoc] at h
    simpa only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc] using h
  unfold g1eRACarry46Step15 g1eRACarry46U14 kL14Step1 kL15Step1 xrsb_cast15
  exact lift _ (lift _ (lift _ (lift _ (lift _ (far _ _)))))

/-- **The bridged κ-square of step 15**: the step followed by κ(w′) equals κ(w) followed by the bridge. -/
@[reassoc] theorem hex_g1eRACarry46Step15 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step15 d M N P).hom ≫ (kL15C d M N P).hom = (kL14C d M N P).hom ≫ (Bridge_g1eRACarry46Step15 d M N P).hom := by
  unfold kL15C kL14C Bridge_g1eRACarry46Step15
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, xrsb_far15]

end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
