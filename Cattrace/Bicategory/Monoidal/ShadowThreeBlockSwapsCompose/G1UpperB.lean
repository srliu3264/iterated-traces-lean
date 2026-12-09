import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1UpperBCore
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1LowerB

/-!
# Transport (B), the upper identity (G1, lem_shadow_three_block_swaps_compose_lower)

The two phases of the C- and box-level half of `σ^{top}_1 ; ω^{bot}_3 = ω^{top}_1 ; T^{top}_1` (`stbs_upperB_core`
assembles them): (B1) the swap's (s1), (s2) and `ω^{bot}`'s `compTensorRightId` equal `ω^{top}`'s `unitBlockMerge⁻¹` followed
by the pseudonaturality cell of the braiding at the compound letter `c_R ⊙ (G ⊗ 1)` and `c_P`; (B3) the compound cell at the
opened word followed by `ω^{bot}`'s `compTensorRightId⁻¹` and interchanger equals `ω^{top}`'s interchanger and `unitBlockMerge`
followed by the intrinsic swap's C- and box-level cells.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- **Phase (B1), generic.** The C-level atom `Z` and the box-level atom `Y` in the two orders, then the slid atom `X`. -/
theorem stbs_upB1_core {a b c c₂ d₂ z b₃ c₃ : C}
    {u : a ⟶ b} {s₀ s₀' : b ⟶ c} (Z : s₀ ⟶ s₀') (y : c ⟶ c₂) {g₁ g₂ : c₂ ⟶ d₂} (Y : g₁ ⟶ g₂) (q : d₂ ⟶ z)
    {L₁ L₂ : a ⟶ c₂} (hL₁ : L₁ = u ≫ (s₀' ≫ y)) (hL₂ : L₂ = u ≫ (s₀ ≫ y))
    {s₁ s₁' : c ⟶ z} (hs₁ : s₁ = y ≫ (g₁ ≫ q)) (hs₁' : s₁' = y ≫ (g₂ ≫ q))
    {w w' : a ⟶ b₃} (hw : w = w') {x x' : b₃ ⟶ c₃} (X : x ⟶ x') (t : c₃ ⟶ z)
    {W Φ : a ⟶ z} {e₀ : W = u ≫ (s₀ ≫ s₁)} {k₁ : u ≫ (s₀' ≫ s₁) = L₁ ≫ (g₁ ≫ q)} {k₂ : L₁ ≫ (g₂ ≫ q) = w ≫ (x ≫ t)}
    {e₁ : w ≫ (x' ≫ t) = Φ} {f₀ : W = L₂ ≫ (g₁ ≫ q)} {j₁ : L₂ ≫ (g₂ ≫ q) = u ≫ (s₀ ≫ s₁')}
    {j₂ : u ≫ (s₀' ≫ s₁') = w' ≫ (x ≫ t)} {f₁ : w' ≫ (x' ≫ t) = Φ} :
    eqToHom e₀ ≫ u ◁ (Z ▷ s₁) ≫ eqToHom k₁ ≫ L₁ ◁ (Y ▷ q) ≫ eqToHom k₂ ≫ w ◁ (X ▷ t) ≫ eqToHom e₁ =
      eqToHom f₀ ≫ L₂ ◁ (Y ▷ q) ≫ eqToHom j₁ ≫ u ◁ (Z ▷ s₁') ≫ eqToHom j₂ ≫ w' ◁ (X ▷ t) ≫ eqToHom f₁ := by
  subst hL₁ hL₂ hs₁ hs₁' hw
  rw [stbs_exch u Y Z y rfl rfl rfl rfl]
  · simp only [Category.assoc, eqToHom_trans_assoc]
  all_goals simp only [Category.assoc]

/-- **Phase (B3), generic.** After the cancellations and the slide: the C-level atom `Zc` and the box atom `Yb` on the left;
on the right `Yb`, the box iso `X`, `Zc` and `X⁻¹`: two far commutations past `Zc`, then `X` cancels. -/
theorem stbs_upB3_core {a b c₀ c d₃ z c₄ e₄ : C}
    {u u' : a ⟶ b} (hu : u = u') {s₀ s₀' : b ⟶ c₀} (Zc : s₀ ⟶ s₀')
    (y₃ : c₀ ⟶ c) {g₁ g₂ : c ⟶ d₃} (Yb : g₁ ⟶ g₂) (q : d₃ ⟶ z)
    {w w₀ : a ⟶ c} (hw : w = u' ≫ (s₀' ≫ y₃)) (hw₀ : w₀ = u' ≫ (s₀ ≫ y₃))
    (y₄ : c₀ ⟶ c₄) {x x' : c₄ ⟶ e₄} (X : x ≅ x') (r : e₄ ⟶ z)
    {v₀ v' : a ⟶ c₄} (hv₀ : v₀ = u' ≫ (s₀ ≫ y₄)) (hv' : v' = u' ≫ (s₀' ≫ y₄))
    {s : c₀ ⟶ z} (hs : s = y₃ ≫ (g₁ ≫ q)) {s' : c₀ ⟶ z} (hs' : s' = y₄ ≫ (x' ≫ r)) {r' : e₄ ⟶ z} (hr : r' = r)
    (hyq : y₃ ≫ (g₂ ≫ q) = y₄ ≫ (x ≫ r))
    {W Φ : a ⟶ z} {e₀ : W = u ≫ (s₀ ≫ s)} {k₁ : u ≫ (s₀' ≫ s) = w ≫ (g₁ ≫ q)} {k₂ : w ≫ (g₂ ≫ q) = Φ}
    {f₀ : W = w₀ ≫ (g₁ ≫ q)} {j₁ : w₀ ≫ (g₂ ≫ q) = v₀ ≫ (x ≫ r)} {j₂ : v₀ ≫ (x' ≫ r) = u' ≫ (s₀ ≫ s')}
    {j₃ : u' ≫ (s₀' ≫ s') = v' ≫ (x' ≫ r')} {j₄ : v' ≫ (x ≫ r') = Φ} :
    eqToHom e₀ ≫ u ◁ (Zc ▷ s) ≫ eqToHom k₁ ≫ w ◁ (Yb ▷ q) ≫ eqToHom k₂ =
      eqToHom f₀ ≫ w₀ ◁ (Yb ▷ q) ≫ eqToHom j₁ ≫ v₀ ◁ (X.hom ▷ r) ≫ eqToHom j₂ ≫ u' ◁ (Zc ▷ s') ≫ eqToHom j₃ ≫
        v' ◁ (X.inv ▷ r') ≫ eqToHom j₄ := by
  subst hu hw hw₀ hv₀ hv' hs hs' hr
  rw [stbs_exch u X.hom Zc y₄ rfl rfl rfl rfl]
  rotate_left; all_goals try simp only [Category.assoc]
  simp only [eqToHom_trans_assoc]
  rw [stbs_exch u Yb Zc y₃ rfl rfl rfl hyq.symm]
  rotate_left; all_goals try simp only [Category.assoc, hyq]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, stbs_cancel]

end Generic

namespace BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

section Slide
variable {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (k : Y' ⊗ X' ⟶ Z)

/-- (F') inverted, with a suffix: `Σ_{f,g}⁻¹ ▷ (b ≫ k) = cast ≫ b ◁ (Σ_{g,f} ▷ k) ≫ cast`. -/
theorem stbs_slide_inv :
    (blockInterchange f g).inv ▷ (braid X' Y' ≫ k) =
      eqToHom (stbs_slide_tgt f g k).symm ≫ braid X Y ◁ ((blockInterchange g f).hom ▷ k) ≫
        eqToHom (stbs_slide_src f g k).symm := by
  have h : whiskerRightIso (blockInterchange f g) (braid X' Y' ≫ k) =
      eqToIso (stbs_slide_src f g k) ≪≫ whiskerLeftIso (braid X Y) (whiskerRightIso (blockInterchange g f) k).symm ≪≫
        eqToIso (stbs_slide_tgt f g k) :=
    Iso.ext (by simpa using stbs_slide f g k)
  have h' := congrArg Iso.inv h
  simpa using h'

/-- The inverted slide under a context, in the erased normal form. -/
theorem stbs_slide_inv_ctx {A : B} (p : A ⟶ X ⊗ Y) :
    p ◁ ((blockInterchange f g).inv ▷ (braid X' Y' ≫ k)) =
      eqToHom (by rw [← stbs_slide_tgt f g k]; simp only [Category.assoc]) ≫
        (p ≫ braid X Y) ◁ ((blockInterchange g f).hom ▷ k) ≫
        eqToHom (by rw [stbs_slide_src f g k]; simp only [Category.assoc]) := by
  rw [stbs_slide_inv f g k]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, stbs_nest, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
end Slide

end BraidedMonoidalBicategory

namespace ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)
  (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The suffix of `ω^{bot}`'s `compTensorRightId` in (B1), with the braid pulled to the front (Θ, QS.2). -/
theorem stbs_upB_sufX :
    (𝟙 (P ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ cyclicShift P dP.dual R dR.dual ≫
        (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B) =
      braid (P ⊗ dR.dual) (P ⊗ dP.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫
        (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) := by
  have hΘ := (isCast_cyclicShiftBraid R dR.dual P dP.dual).choose
  have h₁ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := P ⊗ dR.dual) (Q ⊗ₘ 𝟙 dP.dual)
  generalize cyclicShift P dP.dual R dR.dual = PP at hΘ ⊢
  generalize cyclicShift R dR.dual P dP.dual = PR at hΘ ⊢
  simp only [Category.assoc]
  rw [← reassoc_of% hΘ, reassoc_of% h₁]

/-- `stbs_upB_sufX` behind the letters `a• ⊙ f'_S` (the second letter of the compound cell). -/
theorem stbs_upB_sufX' :
    ((assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual)) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫
        (𝟙 (P ⊗ dR.dual) ⊗ₘ (Q ⊗ₘ 𝟙 dP.dual)) ≫ cyclicShift P dP.dual R dR.dual ≫
          (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B) =
      ((assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual)) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫
        braid (P ⊗ dR.dual) (P ⊗ dP.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫
          (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) := by
  rw [stbs_upB_sufX]

/-- **Phase (B1).** The swap's (s1), (s2) and `ω^{bot}`'s `compTensorRightId` equal `ω^{top}`'s `unitBlockMerge⁻¹` followed
by the compound cell `b_{(c_R ⊙ (G ⊗ 1), c_P)}⁻¹`, between the junction casts: (s2) is `unitBlockMerge⁻¹`'s interchanger after
a far commutation past (s1) (`stbs_upB1_core`), GM2 on the right splits the compound cell into the interchangers of `c_P`
with `c_R` ((s1)) and with `G ⊗ 1`, and `compTensorRightId`'s interchanger slides through the braid (F') into the latter. -/
theorem stbs_upB_phase1 :
    ∀
        (c₁ :
          lunitInv (unitObj B) ≫
              ((dR.coev ⊗ₘ dP.coev) ≫ braid (R ⊗ dR.dual) (P ⊗ dP.dual)) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev)) ≫
              (braid (R ⊗ dR.dual) (P ⊗ dP.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
        (c₂ :
          (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev)) ≫
              (((M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫ braid (P ⊗ dR.dual) (R ⊗ dP.dual)) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            lunitInv (unitObj B) ≫
              ((dR.coev ⊗ₘ dP.coev) ≫ ((M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (ShadowSide.lower.pair P dP.dual))) ≫
                (𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                  cyclicShift P dP.dual R dR.dual ≫
                    (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B))
        (e₀ :
          lunitInv (unitObj B) ≫
              (braid (unitObj B) (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
        (c₃ :
          (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ≫
              ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            lunitInv (unitObj B) ≫
              (braid (unitObj B) (unitObj B) ≫ (tensorFun B).map (dP.coev, dR.coev ≫ (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual))) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
        (e₁ :
          lunitInv (unitObj B) ≫
              ((dR.coev ≫ (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ⊗ₘ dP.coev) ≫ braid (P ⊗ dR.dual) (ShadowSide.lower.pair P dP.dual)) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            lunitInv (unitObj B) ≫
              (dR.coev ≫ (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ⊗ₘ dP.coev) ≫
                (𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                  cyclicShift P dP.dual R dR.dual ≫
                    (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B)),
        lunitInv (unitObj B) ◁
              (braidNat dR.coev dP.coev).inv ▷
                (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
            eqToHom c₁ ≫
              (lunitInv (unitObj B) ≫ (dR.coev ⊗ₘ dP.coev)) ◁
                  (braidNat (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv ▷
                    (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                eqToHom c₂ ≫
                  lunitInv (unitObj B) ◁
                    (compTensorRightId dP.coev dR.coev (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).hom ▷
                      ((𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                        cyclicShift P dP.dual R dR.dual ≫
                          (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B)) =
          eqToHom e₀ ≫
            (lunitInv (unitObj B) ≫ (dP.coev ⊗ₘ dR.coev)) ◁
                (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)).inv ▷
                  (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
              eqToHom c₃ ≫
                lunitInv (unitObj B) ◁
                    (braidNat (dR.coev ≫ (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)) dP.coev).inv ▷
                      (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                        cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                  eqToHom e₁ := by
  intro c₁ c₂ e₀ c₃ e₁
  rw [stbs_braidNat_inv_eq dR.coev dP.coev, stbs_braidNat_inv_eq (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual), compTensorRightId_hom_eq,
    unitBlockMerge_inv_eq_sigma, stbs_braidNat_inv_eq (dR.coev ≫ _) dP.coev, stbs_blockInterchange_comp_right_inv]
  simp only [(isCast_tensorLeftComp _ _ _).eq_eqToHom, (isCast_tensorLeftComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
  simp only [stbs_wr_congr (blockInterchange (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) dP.coev).hom (stbs_upB_sufX dR dP Q),
    whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  simp only [stbs_slide_ctx (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) dP.coev, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  refine stbs_upB1_core _ (𝟙 _) _ _ ?hL₁ ?hL₂ ?hs₁ ?hs₁' ?hw _ _
  case hL₁ => simp only [Category.assoc, Category.comp_id, tensorHom_comp_braid_split dR.coev dP.coev]
  case hL₂ => simp only [Category.comp_id, braid_unit_unit, tensorHom_eq_comp dP.coev dR.coev]
  case hs₁ =>
    rw [tensorHom_eq_comp (Q ⊗ₘ 𝟙 dP.dual) (M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual)]
    simp only [cyclicShift, Category.assoc, Category.id_comp]
  case hs₁' => simp only [cyclicShift, Category.assoc, Category.id_comp]
  case hw => simp only [Category.assoc, BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := unitObj B) dR.coev]

/-- **Phase (B3).** The compound cell at the opened word (`b_{(W, c_P)}⁻¹`, `W` the five letters of `innerOpen`) followed by
`ω^{bot}`'s `compTensorRightId⁻¹` and `Σ_{f'_S ⊗ 1, Q ⊗ 1}⁻¹` equals `ω^{top}`'s `Σ_{Q ⊗ 1, f'_S ⊗ 1}` and `unitBlockMerge`
followed by the intrinsic swap's C- and box-level cells: GM2 splits the compound cell into the interchangers of the letters
with `c_P` (two of them casts), three of which cancel against `compTensorRightId⁻¹`'s letters after their suffixes are aligned
(Θ, QS.2); the box interchanger slides through the braid (F' inverted); then `stbs_upB3_core`: two far commutations past the
C-level cell and the cancellation of `unitBlockMerge`'s interchanger against the box-level cell's. -/
theorem stbs_upB_phase3 :
    ∀
        (e₀ :
          lunitInv (unitObj B) ≫
              ((lunitInv (unitObj B) ≫
                      (dS.coev ⊗ₘ dR.coev) ≫
                        ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                          assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ
                    dP.coev) ≫
                  braid (P ⊗ dR.dual) (ShadowSide.lower.pair P dP.dual)) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
              ((dS.coev ⊗ₘ dR.coev) ≫
                    ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ
                  dP.coev) ≫
                (𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                  cyclicShift P dP.dual R dR.dual ≫
                    (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B))
        (c₅ :
          (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ≫
              (((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
                  (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ
                    𝟙 (ShadowSide.lower.pair P dP.dual))) ≫
                (𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                  cyclicShift P dP.dual R dR.dual ≫
                    (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫
                (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                  ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
                    (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫
                      (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (P ⊗ dP.dual))) ≫
              (((dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫ (𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual)) ≫
                cyclicShift P dP.dual R dR.dual ≫
                  (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B))
        (f₀ :
          lunitInv (unitObj B) ≫
              (braid (unitObj B) (unitObj B) ≫
                  (tensorFun B).map
                    (dP.coev,
                      lunitInv (unitObj B) ≫
                        (dS.coev ⊗ₘ dR.coev) ≫
                          ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                            assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual))) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫
                (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
                  (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
                    (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) ≫
              ((𝟙 (P ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫ ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual))) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
        (g₃ :
          (lunitInv (unitObj B) ≫
                (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
                  (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
                    (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                      (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) ≫
              (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (((P ⊗ dS.dual) ⊗ S) ⊗ dR.dual)) ≫
                  (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual)) ≫
                cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev)) ≫
              ((𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 ((P ⊗ dS.dual) ⊗ S ⊗ dR.dual))) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
        (g₄ :
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev)) ≫
              ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                  (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                    cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ≫
              ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫
                    (braid (unitObj B ⊗ unitObj B) (unitObj B) ≫ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev)) ≫
                      assocInv (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual)
                        (ShadowSide.lower.pair R dR.dual)) ≫
                  assoc (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual)
                    (ShadowSide.lower.pair R dR.dual)) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                      cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
                    ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                      lunit (unitObj B))
        (g₅ :
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ≫
              ((assocInv (unitObj B) (unitObj B) (unitObj B) ≫
                    (((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
                        braid (ShadowSide.lower.pair S dS.dual ⊗ ShadowSide.lower.pair R dR.dual)
                          (ShadowSide.lower.pair P dP.dual)) ≫
                      assocInv (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual)
                        (ShadowSide.lower.pair R dR.dual)) ≫
                  assoc (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual)
                    (ShadowSide.lower.pair R dR.dual)) ≫
                ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                  ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                      cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
                    ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                      lunit (unitObj B) =
            (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev ⊗ₘ dP.coev)) ≫
              ((assocInv (S ⊗ dS.dual) (R ⊗ dR.dual) (P ⊗ dP.dual) ≫
                    (braid ((S ⊗ dS.dual) ⊗ R ⊗ dR.dual) (P ⊗ dP.dual) ≫
                        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)) ≫
                      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
                  assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
                ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                    cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
                  ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                    lunit (unitObj B))
        (jj :
          (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev ⊗ₘ dP.coev)) ≫
              ((assocInv (S ⊗ dS.dual) (R ⊗ dR.dual) (P ⊗ dP.dual) ≫
                    ((((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                        braid ((P ⊗ dS.dual) ⊗ S ⊗ dR.dual) (R ⊗ dP.dual)) ≫
                      assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
                  assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ≫
                ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                    cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
                  ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                    lunit (unitObj B) =
            (lunitInv (unitObj B) ≫
                (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                  ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
                    (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫
                      (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (P ⊗ dP.dual))) ≫
              ((𝟙 (((P ⊗ dS.dual) ⊗ S) ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                  ((dS.blockClose P ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (R ⊗ dP.dual))) ≫
                cyclicShift P dP.dual R dR.dual ≫
                  (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B)),
        lunitInv (unitObj B) ◁
              (braidNat
                    (lunitInv (unitObj B) ≫
                      (dS.coev ⊗ₘ dR.coev) ≫
                        ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                          assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual))
                    dP.coev).inv ▷
                (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ 𝟙 (P ⊗ dR.dual)) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
            eqToHom e₀ ≫
              (lunitInv (unitObj B) ≫ (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ◁
                  (compTensorRightId dP.coev (dS.coev ⊗ₘ dR.coev)
                        (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                          assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual))).inv ▷
                    ((𝟙 (P ⊗ dR.dual) ⊗ₘ Q ⊗ₘ 𝟙 dP.dual) ≫
                      cyclicShift P dP.dual R dR.dual ≫
                        (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B)) ≫
                eqToHom c₅ ≫
                  (lunitInv (unitObj B) ≫
                      (lunitInv (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫
                        ((dS.coev ⊗ₘ dR.coev) ⊗ₘ dP.coev) ≫
                          (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ⊗ₘ 𝟙 (P ⊗ dP.dual)) ≫
                            (assocInv (P ⊗ dS.dual) S dR.dual ⊗ₘ 𝟙 (P ⊗ dP.dual))) ◁
                    (blockInterchange (dS.blockClose P ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv ▷
                      (cyclicShift P dP.dual R dR.dual ≫
                        (braid (dP.dual ⊗ P) (dR.dual ⊗ R) ≫ (dR.ev ⊗ₘ dP.ev)) ≫ lunit (unitObj B)) =
          eqToHom f₀ ≫
            (lunitInv (unitObj B) ≫
                  (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫
                    (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ≫
                      (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                        (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) ◁
                (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (dS.blockClose P ⊗ₘ 𝟙 dR.dual)).hom ▷
                  (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
              eqToHom g₃ ≫
                (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev)) ◁
                    (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)).hom ▷
                      ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                        (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                          cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)) ≫
                  eqToHom g₄ ≫
                    (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B))) ◁
                        (assocInv (unitObj B) (unitObj B) (unitObj B) ◁
                              (braidNat (dS.coev ⊗ₘ dR.coev) dP.coev).inv ▷
                                assocInv (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual)
                                  (ShadowSide.lower.pair R dR.dual)) ▷
                            assoc (ShadowSide.lower.pair P dP.dual) (ShadowSide.lower.pair S dS.dual)
                              (ShadowSide.lower.pair R dR.dual) ▷
                          (((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ≫
                            ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                                cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
                              ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                                lunit (unitObj B)) ≫
                      eqToHom g₅ ≫
                        (lunitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ≫ (dS.coev ⊗ₘ dR.coev ⊗ₘ dP.coev)) ◁
                            (assocInv (S ⊗ dS.dual) (R ⊗ dR.dual) (P ⊗ dP.dual) ◁
                                  (braidNat ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv ▷
                                    assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)) ▷
                                assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ▷
                              (((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                                  cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual) ≫
                                ((𝟙 (ShadowSide.lower.pair dR.dual R) ⊗ₘ 𝟙 dP.dual ⊗ₘ dS.blockClose P) ≫ (dR.ev ⊗ₘ dP.ev)) ≫
                                  lunit (unitObj B)) ≫
                          eqToHom jj := by
  intro e₀ c₅ f₀ g₃ g₄ g₅ jj
  rw [stbs_braidNat_inv_eq' _ dP.coev, compTensorRightId_inv_eq_sigma, unitBlockMerge_hom_eq,
    stbs_braidNat_inv_eq' (dS.coev ⊗ₘ dR.coev) dP.coev, stbs_braidNat_inv_eq ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) (Q ⊗ₘ 𝟙 dP.dual)]
  simp only [blockInterchange_comp_left_hom, stbs_blockInterchange_comp_left_inv,
    (isCast_tensorRightComp _ _ _).eq_eqToHom, (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
    (isCast_blockInterchange_lunitInv_fst _ _).eq_eqToHom, (isCast_blockInterchange_assocInv_fst _ _ _ _).eq_eqToHom,
    (isCast_blockInterchange_assocInv_fst _ _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, stbs_wr_assoc, stbs_wl_ctx_assoc, stbs_wr_ctx_assoc, ShadowSide.pair]
  simp only [stbs_wr_congr (blockInterchange (dS.blockClose P ⊗ₘ 𝟙 dR.dual) dP.coev).inv (stbs_upB_sufX dR dP Q),
    stbs_wr_congr (blockInterchange ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) dP.coev).inv (stbs_upB_sufX' dR dS dP Q),
    stbs_wr_congr (blockInterchange (dS.blockClose P ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual)).inv (stbs_upA_theta dR dP).symm,
    whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    stbs_cancel]
  simp only [stbs_slide_inv_ctx (dS.blockClose P ⊗ₘ 𝟙 dR.dual) (Q ⊗ₘ 𝟙 dP.dual), Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  refine stbs_upB3_core ?hu _
    (braid ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) (P ⊗ dP.dual) ≫ (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
      (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual)) _ _ ?hw ?hw₀
    (braid ((S ⊗ dS.dual) ⊗ (R ⊗ dR.dual)) (P ⊗ dP.dual)) _ _ ?hv₀ ?hv' ?hs ?hs' ?hr ?hyq
  case hu => simp only [stbs_lowB_hu]
  case hw =>
    have h₁ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := P ⊗ dP.dual) (assocInv (P ⊗ dS.dual) S dR.dual)
    have h₂ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := P ⊗ dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))
    simp only [Category.assoc, stbs_lowB_hu, ← tensorHom_eq_comp (dS.coev ⊗ₘ dR.coev) dP.coev, h₁, reassoc_of% h₂]
  case hw₀ =>
    have hsp := split_comp_braid_eq_braid_comp_tensorHom (dS.coev ⊗ₘ dR.coev) dP.coev
    simp only [Category.assoc, reassoc_of% hsp, assocInv_eqToHom (unitObj B) (unitObj B) (unitObj B), braid_tensorObj_unit_fst,
      braid_unit_unit, Category.id_comp, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
  case hv₀ =>
    have hsp := split_comp_braid_eq_braid_comp_tensorHom (dS.coev ⊗ₘ dR.coev) dP.coev
    simp only [Category.assoc, hsp, assocInv_eqToHom (unitObj B) (unitObj B) (unitObj B), braid_tensorObj_unit_fst,
      braid_unit_unit, Category.id_comp, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
  case hv' =>
    simp only [Category.assoc, reassoc_of% (tensorHom_assoc_comp_assocInv dS.coev dR.coev dP.coev),
      ← tensorHom_eq_comp (dS.coev ⊗ₘ dR.coev) dP.coev]
  case hs =>
    have h₃ := BraidedMonoidalBicategoryHexStruct.braid_natural_id_snd (Y := P ⊗ dP.dual)
      (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫ (dS.blockClose P ⊗ₘ 𝟙 dR.dual))
    simp only [Category.assoc, cyclicShift, reassoc_of% h₃, id_tensorHom_comp]
  case hs' =>
    have hss : (𝟙 (R ⊗ dP.dual) ⊗ₘ (dS.blockClose P ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual =
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ dS.blockClose P)) :=
      (isCast_strandShiftSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (dS.blockClose P)).choose
    generalize cyclicShift R dR.dual P dP.dual = PR at hss ⊢
    generalize cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual = PX at hss ⊢
    simp only [Category.assoc, reassoc_of% (assocInv_comp_assoc (P ⊗ dP.dual) (S ⊗ dS.dual) (R ⊗ dR.dual)),
      tensorHom_eq_comp (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)), ← reassoc_of% hss]
  case hr =>
    have hss : (𝟙 (R ⊗ dP.dual) ⊗ₘ (dS.blockClose P ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual =
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ≫ (𝟙 (dR.dual ⊗ R) ⊗ₘ (𝟙 dP.dual ⊗ₘ dS.blockClose P)) :=
      (isCast_strandShiftSecond R dR.dual P dP.dual ((P ⊗ dS.dual) ⊗ S) (dS.blockClose P)).choose
    generalize cyclicShift R dR.dual P dP.dual = PR at hss ⊢
    generalize cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual = PX at hss ⊢
    simp only [Category.assoc, reassoc_of% (assocInv_comp_assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual)), ← reassoc_of% hss]
  case hyq =>
    have hc := (isCast_blockInterchange_assocInv_snd (Q ⊗ₘ 𝟙 dP.dual) (P ⊗ dS.dual) S dR.dual).choose
    simp only [cyclicShift, Category.assoc, reassoc_of% hc]

end ShadowDatum

end Cattrace
