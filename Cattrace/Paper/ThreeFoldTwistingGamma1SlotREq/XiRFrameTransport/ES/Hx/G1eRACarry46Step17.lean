import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiRFrameTransport.ES.K.P5

/-!
# xrs_frame_transport: the bridged κ-square of the cast step `g1eRACarry46Step17` (G3's LEFT_HOLDER for G4, ARB: G3ASM_F1_BRIDGES_C1q.md)
The step moves the box `M` forward across `beta1` (a cast, `g1eRACarry46U16` read backwards); κ(w) = `kL16` is the Ed brick alone, κ(w′) = `kL17` is the
same Ed brick followed by `Σ(M, C5)` (`kL17Step2`), so the two κ-ends differ by that genuine interchanger and the cast: the bridge
`Bridge_g1eRACarry46Step17 : kL16Word1 ≅ kL17Word2` is the cast re-whiskered past the Ed brick followed by `kL17Step2`, and the square
`hex_g1eRACarry46Step17` is the far commutation of the cast step with the Ed brick (disjoint letters, `sigma_far_comm`).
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

/-- The cast of step 17 (`g1eRACarry46U16`, the box `M` across `beta1`, read backwards) re-whiskered to the κ-ends after the common Ed brick:
`kL16Word1 ≅ kL17Word1`. Same text as `g1eRACarry46U16`, elaborated at the κ-end words. -/
noncomputable def xrsb_cast17 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL16Word1 d M N P ≅ kL17Word1 d M N P :=
  (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (((α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerLeftIso (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) (tlWhisk A (tlWhisk d.dual (tlWhisk A (tlWhisk d.dual ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))) ≪≫ (g1eRACarry46U16Aux1 d M N P).symm ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl M) (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (A, (d.dual ⊗ (d.dual ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (d.dual, (d.dual ⊗ A))).symm ≪≫ tlWhisk d.dual (((tensorFun B).mapId (d.dual, A)).symm)))))))).symm (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) ≫ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))))) _ ≪≫ α_ _ _ _))))) :
    kL17Word1 d M N P ≅ kL16Word1 d M N P).symm

/-- **The bridge of step 17** (G3ASM_F1_BRIDGES_C1q.md): the re-whiskered cast followed by κ(w′)'s `Σ(M, C5)` step. -/
noncomputable def Bridge_g1eRACarry46Step17 (d : TwoDualizableData A) (M N P : A ⟶ A) : kL16Word1 d M N P ≅ kL17Word2 d M N P :=
  xrsb_cast17 d M N P ≪≫ kL17Step2 d M N P

/-- The far commutation: the cast step (two letters) and the Ed brick (letters further right) act on disjoint positions of the word. -/
theorem xrsb_far17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step17 d M N P).hom ≫ (kL17Step1 d M N P).hom = (kL16Step1 d M N P).hom ≫ (xrsb_cast17 d M N P).hom := by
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
  unfold g1eRACarry46Step17 g1eRACarry46U16 kL16Step1 kL17Step1 xrsb_cast17
  exact lift _ (lift _ (lift _ (lift _ (far _ _))))

/-- **The bridged κ-square of step 17**: the step followed by κ(w′) equals κ(w) followed by the bridge. -/
@[reassoc] theorem hex_g1eRACarry46Step17 (d : TwoDualizableData A) (M N P : A ⟶ A) :
    (g1eRACarry46Step17 d M N P).hom ≫ (kL17C d M N P).hom = (kL16C d M N P).hom ≫ (Bridge_g1eRACarry46Step17 d M N P).hom := by
  unfold kL17C kL16C Bridge_g1eRACarry46Step17
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, xrsb_far17]

end

end XrsFrameTransport

end TwoDualizableData

end Cattrace
