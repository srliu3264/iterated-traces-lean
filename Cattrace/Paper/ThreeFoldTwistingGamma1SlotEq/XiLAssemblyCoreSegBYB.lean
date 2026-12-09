import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBTools
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic

/-! # `XiLAssemblyCoreSegBYB`: the braid relations of the SEG-B reordering (`xlc_segB`)

G2 hand (hand-off from the G3 left holder), 2026-10-31; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiLAssemblyCoreSegBYB`
(prefix `xlc_`; fully proved). The seven Yang–Baxter moves of the SEG-B reordering exchange three pairwise passes of a chain,
`[(x,y),(x,z),(y,z)] → [(y,z),(x,z),(x,y)]`; each is one hexagon of the library (`srcBottomPast_swap`, `sinkBottomPast_swap`, or
the interchanger's swap `xlc_bi_swap` lifted through `U_A ⊗ (U_{A*} ⊗ −)` by `tlComp₂₂_squarePaste_comm`), read in the chain:

* `xlc_pass3_010`, `xlc_pass3_101`: three consecutive passes at depths 0,1,0 or 1,0,1 pulled out of the rest `R` (`bicategory`);
* `xlc_yb_direct`, `xlc_yb_rot`: the hexagon `g ▷ k₀ ≫ squarePaste σ₁' σ₂' = squarePaste σ₁ σ₂ ≫ k ◁ gh` read from its first
  vertex (`g` first on the left) or from its middle vertex `E₁ ≫ k' ≫ F₂` (the inverse passes `σ₂⁻¹`, `σ₁'⁻¹` appear);
* `xlc_wl_yb`: a braid relation under a left whisker;
* `xlc_bi_swap`: the hexagon of a block `f ⊗ₘ 𝟙` crossing a rewriting `θ : u ≫ v ≅ u' ≫ v'` of the other block
  (`blockInterchange_comp_right_hom` and `blockInterchange_natural_right`); `xlc_hex_tl`: a hexagon lifted through `U_W ⊗ −`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory

/-- A hexagon `A ≫ Q₁' ≫ Q₂' = Q₁ ≫ Q₂ ≫ G` read from the vertex after `Q₁`. -/
theorem xlc_hex_rot_hom {D : Type*} [Category D] {V0 V1 V2 V3 V4 V5 : D} (A : V0 ⟶ V1) (Q₁' : V1 ⟶ V2)
    (Q₂' : V2 ≅ V3) (Q₁ : V0 ≅ V4) (Q₂ : V4 ⟶ V5) (G : V5 ⟶ V3)
    (h : A ≫ Q₁' ≫ Q₂'.hom = Q₁.hom ≫ Q₂ ≫ G) :
    Q₂ ≫ G ≫ Q₂'.inv = Q₁.inv ≫ A ≫ Q₁' := by
  rw [Iso.eq_inv_comp]
  simp only [← Category.assoc]
  rw [Iso.comp_inv_eq]
  simp only [Category.assoc]
  exact h.symm

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- Three consecutive passes of a chain at depths 0, 1, 0 (on the factors `a b c` before the rest `R`), pulled out of `R`:
the structural re-association, the R-free pasting `σ ▷ c ≫ a' ◁ τ ≫ ρ ▷ b''` on `(a ≫ b) ≫ c`, and back. -/
theorem xlc_pass3_010 {o₀ o₁ o₂ o₃ o₄ p₁ p₂ q : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {c : o₂ ⟶ o₃} {R : o₃ ⟶ o₄}
    {a' : o₀ ⟶ p₁} {b' : p₁ ⟶ o₂} {c' : p₁ ⟶ p₂} {b'' : p₂ ⟶ o₃} {c'' : o₀ ⟶ q} {a'' : q ⟶ p₂}
    (σ : a ≫ b ≅ a' ≫ b') (τ : b' ≫ c ≅ c' ≫ b'') (ρ : a' ≫ c' ≅ c'' ≫ a'') :
    xlc_pass σ (c ≫ R) ≪≫ whiskerLeftIso a' (xlc_pass τ R) ≪≫ xlc_pass ρ (b'' ≫ R) =
      (α_ a b (c ≫ R)).symm ≪≫ (α_ (a ≫ b) c R).symm ≪≫
        whiskerRightIso (whiskerRightIso σ c ≪≫ α_ a' b' c ≪≫ whiskerLeftIso a' τ ≪≫ (α_ a' c' b'').symm ≪≫
          whiskerRightIso ρ b'') R ≪≫
        α_ (c'' ≫ a'') b'' R ≪≫ α_ c'' a'' (b'' ≫ R) := by
  ext
  simp only [xlc_pass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- Three consecutive passes at depths 1, 0, 1 (on `a b c` before `R`), pulled out of `R`. -/
theorem xlc_pass3_101 {o₀ o₁ o₂ o₃ o₄ p₁ p₂ q : C} {a : o₀ ⟶ o₁} {b : o₁ ⟶ o₂} {c : o₂ ⟶ o₃} {R : o₃ ⟶ o₄}
    {c' : o₁ ⟶ p₁} {b' : p₁ ⟶ o₃} {c'' : o₀ ⟶ q} {a' : q ⟶ p₁} {b'' : q ⟶ p₂} {a'' : p₂ ⟶ o₃}
    (σ : b ≫ c ≅ c' ≫ b') (τ : a ≫ c' ≅ c'' ≫ a') (ρ : a' ≫ b' ≅ b'' ≫ a'') :
    whiskerLeftIso a (xlc_pass σ R) ≪≫ xlc_pass τ (b' ≫ R) ≪≫ whiskerLeftIso c'' (xlc_pass ρ R) =
      (α_ a b (c ≫ R)).symm ≪≫ (α_ (a ≫ b) c R).symm ≪≫
        whiskerRightIso (α_ a b c ≪≫ whiskerLeftIso a σ ≪≫ (α_ a c' b').symm ≪≫ whiskerRightIso τ b' ≪≫ α_ c'' a' b' ≪≫
          whiskerLeftIso c'' ρ ≪≫ (α_ c'' b'' a'').symm) R ≪≫
        α_ (c'' ≫ b'') a'' R ≪≫ α_ c'' b'' (a'' ≫ R) := by
  ext
  simp only [xlc_pass, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  bicategory

/-- A braid relation of three cells under a left whisker. -/
theorem xlc_wl_yb {a b c : C} (u : a ⟶ b) {f g h k f' g' : b ⟶ c} {X : f ≅ g} {Y : g ≅ h} {Z : h ≅ k}
    {X' : f ≅ f'} {Y' : f' ≅ g'} {Z' : g' ≅ k} (e : X ≪≫ Y ≪≫ Z = X' ≪≫ Y' ≪≫ Z') :
    whiskerLeftIso u X ≪≫ whiskerLeftIso u Y ≪≫ whiskerLeftIso u Z =
      whiskerLeftIso u X' ≪≫ whiskerLeftIso u Y' ≪≫ whiskerLeftIso u Z' := by
  ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, ← Bicategory.whiskerLeft_comp]
  rw [← Iso.trans_hom, ← Iso.trans_hom, e, Iso.trans_hom, Iso.trans_hom]

section Hex
variable {o₀ o₁ o₂ o₃ o₄ p₁ p₂ q₁ q₂ : C}
    {E₁ : o₀ ⟶ o₁} {E₂ : o₁ ⟶ o₂} {k₀ : o₂ ⟶ o₃} {k' : o₁ ⟶ p₂} {k : o₀ ⟶ p₁} {F₁ : p₁ ⟶ p₂} {F₂ : p₂ ⟶ o₃}
    {E₁' : o₀ ⟶ q₁} {E₂' : q₁ ⟶ o₂} {k₁ : q₁ ⟶ q₂} {F₁' : p₁ ⟶ q₂} {F₂' : q₂ ⟶ o₃}
    {σ₁ : E₁ ≫ k' ≅ k ≫ F₁} {σ₂ : E₂ ≫ k₀ ≅ k' ≫ F₂} {σ₁' : E₁' ≫ k₁ ≅ k ≫ F₁'} {σ₂' : E₂' ≫ k₀ ≅ k₁ ≫ F₂'}
    {g : E₁ ≫ E₂ ≅ E₁' ≫ E₂'} {gh : F₁ ≫ F₂ ≅ F₁' ≫ F₂'}

/-- The hexagon `hex` (`squarePaste` form, as in `sinkBottomPast_swap`/`srcBottomPast_swap`) read directly as a braid relation
of three passes of a chain: `g` first on the left, `gh` last on the right. -/
theorem xlc_yb_direct (hex : g.hom ▷ k₀ ≫ (squarePaste σ₁' σ₂').hom = (squarePaste σ₁ σ₂).hom ≫ k ◁ gh.hom)
    (R : o₃ ⟶ o₄) :
    xlc_pass g (k₀ ≫ R) ≪≫ whiskerLeftIso E₁' (xlc_pass σ₂' R) ≪≫ xlc_pass σ₁' (F₂' ≫ R) =
      whiskerLeftIso E₁ (xlc_pass σ₂ R) ≪≫ xlc_pass σ₁ (F₂ ≫ R) ≪≫ whiskerLeftIso k (xlc_pass gh R) := by
  have key : (whiskerRightIso g k₀ ≪≫ α_ E₁' E₂' k₀ ≪≫ whiskerLeftIso E₁' σ₂' ≪≫ (α_ E₁' k₁ F₂').symm ≪≫
      whiskerRightIso σ₁' F₂') =
      (α_ E₁ E₂ k₀ ≪≫ whiskerLeftIso E₁ σ₂ ≪≫ (α_ E₁ k' F₂).symm ≪≫ whiskerRightIso σ₁ F₂ ≪≫ α_ k F₁ F₂ ≪≫
        whiskerLeftIso k gh ≪≫ (α_ k F₁' F₂').symm) := by
    ext
    have h := hex
    simp only [squarePaste_hom, Category.assoc] at h
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    rw [← cancel_mono (α_ k F₁' F₂').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h
  rw [xlc_pass3_010, xlc_pass3_101, key]

/-- The hexagon `hex` read from its middle vertex `E₁ ≫ k' ≫ F₂`: the passes `σ₁`, `gh`, `σ₁'⁻¹` against `σ₂⁻¹`, `g`, `σ₂'`. -/
theorem xlc_yb_rot (hex : g.hom ▷ k₀ ≫ (squarePaste σ₁' σ₂').hom = (squarePaste σ₁ σ₂).hom ≫ k ◁ gh.hom)
    (R : o₃ ⟶ o₄) :
    xlc_pass σ₁ (F₂ ≫ R) ≪≫ whiskerLeftIso k (xlc_pass gh R) ≪≫ xlc_pass σ₁'.symm (F₂' ≫ R) =
      whiskerLeftIso E₁ (xlc_pass σ₂.symm R) ≪≫ xlc_pass g (k₀ ≫ R) ≪≫ whiskerLeftIso E₁' (xlc_pass σ₂' R) := by
  have key : (whiskerRightIso σ₁ F₂ ≪≫ α_ k F₁ F₂ ≪≫ whiskerLeftIso k gh ≪≫ (α_ k F₁' F₂').symm ≪≫
      whiskerRightIso σ₁'.symm F₂') =
      (α_ E₁ k' F₂ ≪≫ whiskerLeftIso E₁ σ₂.symm ≪≫ (α_ E₁ E₂ k₀).symm ≪≫ whiskerRightIso g k₀ ≪≫ α_ E₁' E₂' k₀ ≪≫
        whiskerLeftIso E₁' σ₂' ≪≫ (α_ E₁' k₁ F₂').symm) := by
    ext
    have h := xlc_hex_rot_hom (g.hom ▷ k₀) ((α_ E₁' E₂' k₀).hom ≫ E₁' ◁ σ₂'.hom ≫ (α_ E₁' k₁ F₂').inv)
      (whiskerRightIso σ₁' F₂' ≪≫ α_ k F₁' F₂') (α_ E₁ E₂ k₀ ≪≫ whiskerLeftIso E₁ σ₂ ≪≫ (α_ E₁ k' F₂).symm)
      (σ₁.hom ▷ F₂ ≫ (α_ k F₁ F₂).hom) (k ◁ gh.hom) (by
        have h := hex
        simp only [squarePaste_hom, Category.assoc] at h
        simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using h)
    simpa only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc] using h
  rw [xlc_pass3_010, xlc_pass3_101, key]

end Hex

end Generic

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The hexagon of a block `f ⊗ₘ 𝟙` crossing a rewriting `θ : u ≫ v ≅ u' ≫ v'` of the other block: the interchangers
with `u` and `v` pasted, then `θ` on the far side, equal `θ` first and the interchangers with `u'`, `v'`
(`blockInterchange_comp_right_hom` written as a pasting, and `blockInterchange_natural_right`). -/
theorem xlc_bi_swap {X X' Y Y₁ Y₁' Y₂ : B} (f : X ⟶ X') {u : Y ⟶ Y₁} {v : Y₁ ⟶ Y₂} {u' : Y ⟶ Y₁'} {v' : Y₁' ⟶ Y₂}
    (θ : u ≫ v ≅ u' ≫ v') :
    (tlComp₂₂ X θ).hom ▷ (f ⊗ₘ 𝟙 Y₂) ≫ (squarePaste (blockInterchange f u') (blockInterchange f v')).hom =
      (squarePaste (blockInterchange f u) (blockInterchange f v)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₂₂ X' θ).hom := by
  have sp : ∀ {Y₁ : B} (u : Y ⟶ Y₁) (v : Y₁ ⟶ Y₂),
      (squarePaste (blockInterchange f u) (blockInterchange f v)).hom =
        (tensorLeftComp X u v).hom ▷ (f ⊗ₘ 𝟙 Y₂) ≫ (blockInterchange f (u ≫ v)).hom ≫
          (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' u v).inv := by
    intro Y₁ u v
    rw [blockInterchange_comp_right_hom, squarePaste_hom]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [sp, sp]
  have n := blockInterchange_natural_right f θ.hom
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% n]

/-- A hexagon lifted through `U_W ⊗ −` (`tlComp₂₂_squarePaste_comm`, in the hom form of `xlc_yb_direct`). -/
theorem xlc_hex_tl (W : B) {o₀ o₁ o₂ o₃ p₁ p₂ q₁ q₂ : B}
    {E₁ : o₀ ⟶ o₁} {E₂ : o₁ ⟶ o₂} {k₀ : o₂ ⟶ o₃} {k' : o₁ ⟶ p₂} {k : o₀ ⟶ p₁} {F₁ : p₁ ⟶ p₂} {F₂ : p₂ ⟶ o₃}
    {E₁' : o₀ ⟶ q₁} {E₂' : q₁ ⟶ o₂} {k₁ : q₁ ⟶ q₂} {F₁' : p₁ ⟶ q₂} {F₂' : q₂ ⟶ o₃}
    {σ₁ : E₁ ≫ k' ≅ k ≫ F₁} {σ₂ : E₂ ≫ k₀ ≅ k' ≫ F₂} {σ₁' : E₁' ≫ k₁ ≅ k ≫ F₁'} {σ₂' : E₂' ≫ k₀ ≅ k₁ ≫ F₂'}
    {g : E₁ ≫ E₂ ≅ E₁' ≫ E₂'} {gh : F₁ ≫ F₂ ≅ F₁' ≫ F₂'}
    (hex : g.hom ▷ k₀ ≫ (squarePaste σ₁' σ₂').hom = (squarePaste σ₁ σ₂).hom ≫ k ◁ gh.hom) :
    (tlComp₂₂ W g).hom ▷ (𝟙 W ⊗ₘ k₀) ≫ (squarePaste (tlComp₂₂ W σ₁') (tlComp₂₂ W σ₂')).hom =
      (squarePaste (tlComp₂₂ W σ₁) (tlComp₂₂ W σ₂)).hom ≫ (𝟙 W ⊗ₘ k) ◁ (tlComp₂₂ W gh).hom := by
  have h : whiskerRightIso g.symm.symm k₀ ≪≫ squarePaste σ₁' σ₂' =
      squarePaste σ₁ σ₂ ≪≫ whiskerLeftIso k gh.symm.symm := by
    ext; simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_symm_eq] using hex
  have e := tlComp₂₂_squarePaste_comm W h
  rw [whiskerNatLeft_id_eq, whiskerNatLeft_id_eq, tlComp₂₂_symm, tlComp₂₂_symm, Iso.symm_symm_eq, Iso.symm_symm_eq] at e
  have e' := congrArg Iso.hom e
  simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] using e'

end Monoidal

end TwoDualizableData

end Cattrace
