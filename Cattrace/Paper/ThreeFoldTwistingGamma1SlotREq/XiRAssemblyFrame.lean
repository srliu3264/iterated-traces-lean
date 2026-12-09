import Cattrace.Paper.ThreeFoldTwistingGamma1SlotREq.XiSigma

/-! # XiRAssemblyFrame — the explicit-typed ten-strand frame of the right Ξ assembly

G3 worker a0426, 2026-10-27 (prefix `xra_`; split out of XiRAssembly v1 so that the re-typing helpers XiRAssemblyGamma1–4 can build on it).
`xiRWordA d M N P w` (XiSigma) composes `w.eval : (tenObjSource …).eval ⟶ (tenObjTarget …).eval` with factors typed on the explicit tensors
`A ⊗ (d.dual ⊗ …)`; the two agree only by unfolding `Obj.eval` (semireducible), so the two `≫` at the braid slot are ill-typed at reducible
transparency and every `simp`/`rw` whose congruence passes through that slot silently fails (probe lean/.sandbox/G3/m22/probe/XraProbe4.lean; the
a8adc lesson of XiCoreR4). This module is the remedy: the frame `xra_frameOf d M N P f` with all objects explicit, the braid factor as the DEF
`xra_ev d w : xra_tenSrc d ⟶ xra_tenTgt d` (its declared type never unfolds), isos re-typed once by the structure copy `xra_retype`, the algebra
on `xra_frameIso'` (explicit types) and its transfer to the `xiRWordA`-typed `xra_frameIso` by `show`/`rw` (`xra_frameOf_ev : xra_frameOf (xra_ev w) =
xiRWordA w` is `rfl`). Station isos of the assembly are built ONLY through `xra_frameIso`; identities about the insides of landed terms
(`gamma1Xi`, `xiRSigmaA/B`) go through a `rfl` re-typing first (XiRAssemblyGamma2–4). Also the whisker algebra `xra_wL/wR_trans(_assoc)`, `xra_wL/wR_symm`. -/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section WhiskerAlgebra

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- Left whiskering of isos is multiplicative. -/
theorem xra_wL_trans {a b c : C} (f : a ⟶ b) {g h k : b ⟶ c} (η : g ≅ h) (θ : h ≅ k) :
    whiskerLeftIso f η ≪≫ whiskerLeftIso f θ = whiskerLeftIso f (η ≪≫ θ) := by
  ext; simp [whiskerLeftIso_hom, Bicategory.whiskerLeft_comp]

/-- Right whiskering of isos is multiplicative. -/
theorem xra_wR_trans {a b c : C} {f g h : a ⟶ b} (η : f ≅ g) (θ : g ≅ h) (k : b ⟶ c) :
    whiskerRightIso η k ≪≫ whiskerRightIso θ k = whiskerRightIso (η ≪≫ θ) k := by
  ext; simp [whiskerRightIso_hom, Bicategory.comp_whiskerRight]

/-- `xra_wR_trans` in the associated form `simp` meets. -/
theorem xra_wR_trans_assoc {a b c : C} {f g h : a ⟶ b} (η : f ≅ g) (θ : g ≅ h) (k : b ⟶ c) {l : a ⟶ c} (ρ : h ≫ k ≅ l) :
    whiskerRightIso η k ≪≫ (whiskerRightIso θ k ≪≫ ρ) = whiskerRightIso (η ≪≫ θ) k ≪≫ ρ := by
  rw [← Iso.trans_assoc, xra_wR_trans]

/-- Left whiskering commutes with `symm`. -/
theorem xra_wL_symm {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} (η : g ≅ h) :
    (whiskerLeftIso f η).symm = whiskerLeftIso f η.symm := by
  ext; simp [whiskerLeftIso_hom, whiskerLeftIso_inv]

/-- Right whiskering commutes with `symm`. -/
theorem xra_wR_symm {a b c : C} {f g : a ⟶ b} (η : f ≅ g) (k : b ⟶ c) :
    (whiskerRightIso η k).symm = whiskerRightIso η.symm k := by
  ext; simp [whiskerRightIso_hom, whiskerRightIso_inv]

end WhiskerAlgebra

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ## The explicit-typed frame -/

/-- The ten-strand braid words of the right Ξ: strands `1 c5A, 2 c5A*, 3 mA, 4 c1A*, 5 ccA, 6 e8A*, 7 pA, 8 ccA*, 9 ebA*, 10 ebA`
(`A A* A A* A A* A A* A* A`), source order `1 … 10`, target stacking `5 6 7 8 1 9 10 2 3 4`. -/
abbrev xra_TenWord (d : TwoDualizableData A) :=
  Word (tenObjSource A d.dual A d.dual A d.dual A d.dual d.dual A) (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A)

/-- `(tenObjSource A d.dual … A).eval`, written out: the source object of the braid factor. -/
abbrev xra_tenSrc (d : TwoDualizableData A) : B :=
  A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))

/-- `(tenObjTarget A d.dual … A).eval`, written out: the target object of the braid factor (stacking `5 6 7 8 1 9 10 2 3 4`). -/
abbrev xra_tenTgt (d : TwoDualizableData A) : B :=
  A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))))

theorem xra_tenSrc_eq (d : TwoDualizableData A) : xra_tenSrc d = (tenObjSource A d.dual A d.dual A d.dual A d.dual d.dual A).eval := rfl

theorem xra_tenTgt_eq (d : TwoDualizableData A) : xra_tenTgt d = (tenObjTarget A d.dual A d.dual A d.dual A d.dual d.dual A).eval := rfl

/-- The braid factor of a ten-strand word with its endpoints typed explicitly (a `def`: its declared type never unfolds). -/
def xra_ev (d : TwoDualizableData A) (w : xra_TenWord d) : xra_tenSrc d ⟶ xra_tenTgt d := w.eval

/-- The engine's frame with an explicit-typed braid factor `f`: the five sources and the three boxes of `gamma1JWord41` (= those of
`gamma1S4Word55`) on the left, its five sinks on the right — `xiRWordA d M N P w` with `w.eval` replaced by `f`. -/
abbrev xra_frameOf (d : TwoDualizableData A) (M N P : A ⟶ A) (f : xra_tenSrc d ⟶ xra_tenTgt d) : unitObj B ⟶ unitObj B :=
  d.coev ≫ (𝟙 A ⊗ₘ (lunitInv d.dual ≫ (d.evDual ⊗ₘ 𝟙 d.dual) ≫ assoc d.dual A d.dual)) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ≫ (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (runitInv d.dual ≫ (𝟙 d.dual ⊗ₘ d.evDual))))))) ≫
    (lunitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))) ≫
      (d.coev ⊗ₘ 𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
      assoc A d.dual (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (M ⊗ₘ 𝟙 (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (d.dual ⊗ A))))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 d.dual ⊗ₘ N))))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (P ⊗ₘ 𝟙 (d.dual ⊗ (d.dual ⊗ A))))))))) ≫
    f ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)))))) ≫
    (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (assocInv d.dual A d.dual ≫ (d.ev ⊗ₘ 𝟙 d.dual) ≫ lunit d.dual)))) ≫
    (assocInv A d.dual (A ⊗ d.dual) ≫ (d.coevDual ⊗ₘ 𝟙 (A ⊗ d.dual)) ≫ lunit (A ⊗ d.dual)) ≫
    d.coevDual

/-- The explicit frame at the braid factor of `w` is a3502's `xiRWordA d M N P w` (`rfl`: only `Obj.eval` unfolds). -/
theorem xra_frameOf_ev (d : TwoDualizableData A) (M N P : A ⟶ A) (w : xra_TenWord d) :
    xra_frameOf d M N P (xra_ev d w) = xiRWordA d M N P w := rfl

/-- A braid-level iso between ten-strand words, re-typed onto the explicit endpoints (the structure copied field by field). -/
def xra_retype (d : TwoDualizableData A) {w₁ w₂ : xra_TenWord d} (η : w₁.eval ≅ w₂.eval) : xra_ev d w₁ ≅ xra_ev d w₂ :=
  ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩

theorem xra_retype_trans (d : TwoDualizableData A) {w₁ w₂ w₃ : xra_TenWord d} (η : w₁.eval ≅ w₂.eval) (θ : w₂.eval ≅ w₃.eval) :
    xra_retype d η ≪≫ xra_retype d θ = xra_retype d (η ≪≫ θ) := rfl

theorem xra_retype_symm (d : TwoDualizableData A) {w₁ w₂ : xra_TenWord d} (η : w₁.eval ≅ w₂.eval) :
    (xra_retype d η).symm = xra_retype d η.symm := rfl

/-- An iso of braid factors whiskered into the explicit frame (eight left whiskerings, one right whiskering by the sinks). -/
def xra_frameIso' (d : TwoDualizableData A) (M N P : A ⟶ A) {f g : xra_tenSrc d ⟶ xra_tenTgt d} (η : f ≅ g) :
    xra_frameOf d M N P f ≅ xra_frameOf d M N P g :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerRightIso η _))))))))

theorem xra_frameIso'_trans (d : TwoDualizableData A) (M N P : A ⟶ A) {f g h : xra_tenSrc d ⟶ xra_tenTgt d} (η : f ≅ g) (θ : g ≅ h) :
    xra_frameIso' d M N P η ≪≫ xra_frameIso' d M N P θ = xra_frameIso' d M N P (η ≪≫ θ) := by
  simp only [xra_frameIso', xra_wL_trans, xra_wR_trans]

theorem xra_frameIso'_symm (d : TwoDualizableData A) (M N P : A ⟶ A) {f g : xra_tenSrc d ⟶ xra_tenTgt d} (η : f ≅ g) :
    (xra_frameIso' d M N P η).symm = xra_frameIso' d M N P η.symm := by
  simp only [xra_frameIso', xra_wL_symm, xra_wR_symm]

/-- A braid-level iso `η : w₁.eval ≅ w₂.eval` between ten-strand words as an iso of the frame `xiRWordA`: the station isos of the
assembly are of this form (`xra_frameIso'` of the re-typed `η`; the type is `xiRWordA`'s by `xra_frameOf_ev`). -/
def xra_frameIso (d : TwoDualizableData A) (M N P : A ⟶ A) {w₁ w₂ : xra_TenWord d} (η : w₁.eval ≅ w₂.eval) :
    xiRWordA d M N P w₁ ≅ xiRWordA d M N P w₂ :=
  xra_frameIso' d M N P (xra_retype d η)

theorem xra_frameIso_trans (d : TwoDualizableData A) (M N P : A ⟶ A) {w₁ w₂ w₃ : xra_TenWord d}
    (η : w₁.eval ≅ w₂.eval) (θ : w₂.eval ≅ w₃.eval) :
    xra_frameIso d M N P η ≪≫ xra_frameIso d M N P θ = xra_frameIso d M N P (η ≪≫ θ) := by
  show xra_frameIso' d M N P (xra_retype d η) ≪≫ xra_frameIso' d M N P (xra_retype d θ) =
    xra_frameIso' d M N P (xra_retype d (η ≪≫ θ))
  rw [xra_frameIso'_trans, xra_retype_trans]

theorem xra_frameIso_symm (d : TwoDualizableData A) (M N P : A ⟶ A) {w₁ w₂ : xra_TenWord d} (η : w₁.eval ≅ w₂.eval) :
    (xra_frameIso d M N P η).symm = xra_frameIso d M N P η.symm := by
  show (xra_frameIso' d M N P (xra_retype d η)).symm = xra_frameIso' d M N P (xra_retype d η.symm)
  rw [xra_frameIso'_symm, xra_retype_symm]

end

end TwoDualizableData

end Cattrace
