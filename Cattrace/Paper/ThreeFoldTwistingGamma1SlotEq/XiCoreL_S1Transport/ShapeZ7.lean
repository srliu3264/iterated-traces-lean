import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.ShapeZ6
import Cattrace.Bicategory.Monoidal.SlotUnitForms.StageAcrossTools

/-! # `XiCoreL_S1Transport.ShapeZ7`: the Z shape (piece A), part 7 — the first end `sinkAcrossZ1F` as two three-row columns

`sinkAcrossZ1F F Z W T E = x ◁ ρ⁻¹ ≪≫ compNat COL₁ COL₂ ≪≫ τ_top ▷ V₁`: column 1 is the hole-free square at `E` (ShapeZ5), column 2 is
`sinkRegroup F Z (W ⊗ T)` with the bottom `𝟙` (the erased letter `a•(u,Z,W⊗T)`), re-read through ShapeW1's `xcLS1_tw_sinkRegroup_eq` /
`xcLS1_tw_core_eq` as the pentagon (bookkeeping) over `𝕋`'s and `𝔼`'s second squares (ShapeZ6) between the sink forms. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

set_option linter.unusedSimpArgs false

noncomputable section

section Generic
variable {P Q R S T U : B}

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tz_fr_refl {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y) :
    xcLS1_tz_fr (Iso.refl x) n (Iso.refl y) = n := by
  ext; simp [xcLS1_tz_fr]

omit [SymmetricMonoidalBicategory B] in
/-- A square followed by a conversion of its right vertical into a letter and a vertical is the horizontal pasting with that conversion
read as a square with the bottom `𝟙`. -/
theorem xcLS1_tz_compNat_id_bottom {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} {t₂ : S ⟶ U} {z : U ⟶ R}
    (n : x ≫ s ≅ t ≫ y) (m : y ≅ t₂ ≫ z) :
    n ≪≫ whiskerLeftIso t m ≪≫ (α_ t t₂ z).symm = whiskerLeftIso x (ρ_ s).symm ≪≫ compNat n (ρ_ y ≪≫ m) := by
  ext
  simp only [compNat_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

omit [SymmetricMonoidalBicategory B] in
/-- A conversion on the right vertical after a top-edge conversion: they commute (whisker exchange). -/
theorem xcLS1_tz_top_right_swap {x : P ⟶ Q} {s : Q ⟶ R} {t t' : P ⟶ S} {y y' : S ⟶ R} (n : x ≫ s ≅ t ≫ y) (τ : t ≅ t') (e : y ≅ y') :
    n ≪≫ whiskerRightIso τ y ≪≫ whiskerLeftIso t' e = n ≪≫ whiskerLeftIso t e ≪≫ whiskerRightIso τ y' := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange]

omit [SymmetricMonoidalBicategory B] in
/-- A top-edge conversion and a right-vertical conversion commute (whisker exchange). -/
theorem xcLS1_tz_wr_wl_swap {t t' : P ⟶ S} {y y' : S ⟶ R} (τ : t ≅ t') (e : y ≅ y') :
    whiskerRightIso τ y ≪≫ whiskerLeftIso t' e = whiskerLeftIso t e ≪≫ whiskerRightIso τ y' := by
  ext; simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]; rw [whisker_exchange]

omit [SymmetricMonoidalBicategory B] in
/-- A right-vertical conversion under an associator. -/
theorem xcLS1_tz_assoc_wl {t : P ⟶ S} {t₂ : S ⟶ U} {y y' : U ⟶ R} (e : y ≅ y') :
    (α_ t t₂ y).symm ≪≫ whiskerLeftIso (t ≫ t₂) e = whiskerLeftIso t (whiskerLeftIso t₂ e) ≪≫ (α_ t t₂ y').symm := by
  ext; simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]; rw [associator_inv_naturality_right]

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tz_assoc_wl' {t : P ⟶ S} {t₂ : S ⟶ U} {y y' : U ⟶ R} (e : y ≅ y') {Ω : P ⟶ R} (m : (t ≫ t₂) ≫ y' ≅ Ω) :
    (α_ t t₂ y).symm ≪≫ whiskerLeftIso (t ≫ t₂) e ≪≫ m = whiskerLeftIso t (whiskerLeftIso t₂ e) ≪≫ (α_ t t₂ y').symm ≪≫ m := by
  rw [← Iso.trans_assoc, xcLS1_tz_assoc_wl, Iso.trans_assoc]

omit [SymmetricMonoidalBicategory B] in
theorem xcLS1_tz_compNat_id_bottom' {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} {t₂ : S ⟶ U} {z : U ⟶ R}
    (n : x ≫ s ≅ t ≫ y) (m : y ≅ t₂ ≫ z) {Ω : P ⟶ R} (k : (t ≫ t₂) ≫ z ≅ Ω) :
    n ≪≫ whiskerLeftIso t m ≪≫ (α_ t t₂ z).symm ≪≫ k = whiskerLeftIso x (ρ_ s).symm ≪≫ compNat n (ρ_ y ≪≫ m) ≪≫ k := by
  rw [← Iso.trans_assoc (whiskerLeftIso t m), ← Iso.trans_assoc n, xcLS1_tz_compNat_id_bottom, Iso.trans_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- Two frames nest: `fr f (fr f' n g') g = fr (f ≪≫ f') n (g ≪≫ g')`. -/
theorem xcLS1_tz_fr_fr {x x' x'' : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y y' y'' : S ⟶ R}
    (f : x ≅ x') (f' : x' ≅ x'') (n : x'' ≫ s ≅ t ≫ y'') (g' : y' ≅ y'') (g : y ≅ y') :
    xcLS1_tz_fr f (xcLS1_tz_fr f' n g') g = xcLS1_tz_fr (f ≪≫ f') n (g ≪≫ g') := by
  simp only [xcLS1_tz_fr, whiskerRightIso_trans', whiskerLeftIso_trans', Iso.trans_symm, Iso.trans_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- The horizontal pasting of two framed squares: the frames float to the outside (`squarePaste_whisker*` of `Hex`). -/
theorem xcLS1_tz_sP_fr {a₀ a : P ⟶ Q} {b₀ b : Q ⟶ R} {w : P ⟶ S} {w' : Q ⟶ T} {w'' : R ⟶ U} {a₀' a' : S ⟶ T} {b₀' b' : T ⟶ U}
    (f : a₀ ≅ a) (σ : a ≫ w' ≅ w ≫ a') (g : a₀' ≅ a') (h : b₀ ≅ b) (τ : b ≫ w'' ≅ w' ≫ b') (k : b₀' ≅ b') :
    squarePaste (xcLS1_tz_fr f σ g) (xcLS1_tz_fr h τ k) =
      xcLS1_tz_fr (whiskerRightIso f b₀ ≪≫ whiskerLeftIso a h) (squarePaste σ τ)
        (whiskerLeftIso a₀' k ≪≫ whiskerRightIso g b') := by
  simp only [xcLS1_tz_fr]
  rw [squarePaste_whiskerRight_first, squarePaste_whiskerRight_second, squarePaste_whiskerLeft_second,
    squarePaste_whiskerLeft_first]
  simp only [Iso.trans_symm, whiskerRightIso_trans', whiskerLeftIso_trans', whiskerRightIso_symm_eq, whiskerLeftIso_symm_eq,
    Iso.trans_assoc]

omit [SymmetricMonoidalBicategory B] in
/-- The bottom frame of column 2 collapses: the four unit frames `ef, tf, κ'', κ'` and the split `C'` are the conversion
`εq ≪≫ Rc⁻¹ ≪≫ c ◁ θ⁻¹` (two whisker exchanges). -/
theorem xcLS1_tz_bottom_collapse {X₃ X₄ X₂ : B} {c c₁ c₂ : X₃ ⟶ X₄} {d d₁ d₂ d' : X₄ ⟶ X₂} {q q' : X₃ ⟶ X₂}
    (θ : d ≅ d') (Rc : c ≫ d' ≅ q) (εc : c₁ ≅ c) (εd : d₁ ≅ d') (εq : q' ≅ q) (C' : q' ≅ c₁ ≫ d₁)
    (ef : d₁ ≅ d₂) (tf : c₁ ≅ c₂) (κ'' : d₂ ≅ d) (κ' : c₂ ≅ c)
    (hκ' : tf ≪≫ κ' = εc) (hκ'' : ef ≪≫ κ'' = εd ≪≫ θ.symm)
    (hC' : C' ≪≫ whiskerLeftIso c₁ εd ≪≫ whiskerRightIso εc d' = εq ≪≫ Rc.symm) :
    C' ≪≫ whiskerLeftIso c₁ ef ≪≫ whiskerRightIso tf d₂ ≪≫ whiskerLeftIso c₂ κ'' ≪≫ whiskerRightIso κ' d =
      εq ≪≫ Rc.symm ≪≫ whiskerLeftIso c θ.symm := by
  have h1 : tf.hom ≫ κ'.hom = εc.hom := by simpa using congrArg Iso.hom hκ'
  have h2 : ef.hom ≫ κ''.hom = εd.hom ≫ θ.inv := by simpa using congrArg Iso.hom hκ''
  have h3 : C'.hom ≫ c₁ ◁ εd.hom ≫ εc.hom ▷ d' = εq.hom ≫ Rc.inv := by simpa using congrArg Iso.hom hC'
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  slice_lhs 3 4 => rw [← whisker_exchange]
  slice_lhs 2 3 => rw [← whiskerLeft_comp, h2]
  slice_lhs 3 4 => rw [← comp_whiskerRight, h1]
  simp only [whiskerLeft_comp, Category.assoc]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 1 3 => rw [h3]
  simp only [Category.assoc]

omit [SymmetricMonoidalBicategory B] in
/-- The right-unitor prefix of `sinkRegroup`'s first end against the `squarePaste` form. -/
theorem xcLS1_tz_ρ_prefix {x : P ⟶ Q} {b b₀ : Q ⟶ R} (σ₀ : b₀ ≅ b) :
    (ρ_ (x ≫ b)).hom ≫ x ◁ σ₀.inv ≫ x ◁ (ρ_ b₀).inv = (α_ x b (𝟙 R)).hom ≫ x ◁ (σ₀.inv ▷ 𝟙 R) := by
  rw [rightUnitor_comp, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
  congr 2
  rw [← Category.assoc, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

omit [SymmetricMonoidalBicategory B] in
/-- **Column 2, generically**: G4's `sinkRegroup` form (its core `M` under `a•₁`, the pentagon `pr`, the tensorators `Rc`, `R₂` and the
unit constraint `εs`) is the framed column `fr refl (squarePaste r₂ (fr σ₀⁻¹ M B)) C` once the frames are known against the unit
constraints (`hC`, `hC'`, `hκ'`, `hκ''`). -/
theorem xcLS1_tz_col₂_generic {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : B}
    {a₁ : X₀ ⟶ X₁} {b b₀ : X₁ ⟶ X₂} {a₂ : X₁ ⟶ X₃} {c c₁ c₂ : X₃ ⟶ X₄} {d d₁ d₂ d' : X₄ ⟶ X₂} {q q' : X₃ ⟶ X₂}
    {u : X₀ ⟶ X₅} {v : X₅ ⟶ X₆} {p p' : X₆ ⟶ X₃} {s s' : X₆ ⟶ X₂}
    (σ₀ : b₀ ≅ b) (M : b₀ ≫ 𝟙 X₂ ≅ a₂ ≫ (c ≫ d)) (θ : d ≅ d') (pr : a₁ ≫ a₂ ≅ u ≫ (v ≫ p))
    (Rc : c ≫ d' ≅ q) (R₂ : p ≫ q ≅ s) (εs : s' ≅ s) (εp : p' ≅ p) (εc : c₁ ≅ c) (εd : d₁ ≅ d') (εq : q' ≅ q)
    (C : s' ≅ p' ≫ q') (C' : q' ≅ c₁ ≫ d₁) (ef : d₁ ≅ d₂) (tf : c₁ ≅ c₂) (κ'' : d₂ ≅ d) (κ' : c₂ ≅ c)
    (hκ' : tf ≪≫ κ' = εc) (hκ'' : ef ≪≫ κ'' = εd ≪≫ θ.symm)
    (hC' : C' ≪≫ whiskerLeftIso c₁ εd ≪≫ whiskerRightIso εc d' = εq ≪≫ Rc.symm)
    (hC : C ≪≫ whiskerLeftIso p' εq ≪≫ whiskerRightIso εp q = εs ≪≫ R₂.symm) :
    ρ_ (a₁ ≫ b) ≪≫ whiskerLeftIso a₁ (σ₀.symm ≪≫ (ρ_ b₀).symm ≪≫ M ≪≫ whiskerLeftIso a₂ (whiskerLeftIso c θ)) ≪≫
        (α_ a₁ a₂ (c ≫ d')).symm ≪≫ whiskerRightIso pr (c ≫ d') ≪≫ α_ u (v ≫ p) (c ≫ d') ≪≫
        whiskerLeftIso u (α_ v p (c ≫ d')) ≪≫ (α_ u v (p ≫ (c ≫ d'))).symm ≪≫
        whiskerLeftIso (u ≫ v) (whiskerLeftIso p Rc ≪≫ R₂) ≪≫ whiskerLeftIso (u ≫ v) εs.symm =
      xcLS1_tz_fr (Iso.refl (a₁ ≫ b))
        (squarePaste (pr ≪≫ (α_ u v p).symm ≪≫ whiskerLeftIso (u ≫ v) εp.symm)
          (xcLS1_tz_fr σ₀.symm M
            (C' ≪≫ whiskerLeftIso c₁ ef ≪≫ whiskerRightIso tf d₂ ≪≫ whiskerLeftIso c₂ κ'' ≪≫ whiskerRightIso κ' d)))
        C := by
  have hC2 : C = (εs ≪≫ R₂.symm) ≪≫ (whiskerRightIso εp q).symm ≪≫ (whiskerLeftIso p' εq).symm := by
    rw [← hC]; simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [xcLS1_tz_bottom_collapse θ Rc εc εd εq C' ef tf κ'' κ' hκ' hκ'' hC', hC2]
  ext
  simp only [xcLS1_tz_fr, squarePaste_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, id_whiskerRight, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Category.id_comp, Category.comp_id]
  rw [reassoc_of% xcLS1_tz_ρ_prefix (x := a₁) σ₀]
  slice_rhs 6 7 => rw [associator_inv_naturality_right]
  slice_rhs 5 6 => rw [associator_inv_naturality_right]
  slice_rhs 7 8 => rw [whisker_exchange]
  slice_rhs 6 7 => rw [whisker_exchange]
  slice_rhs 8 9 => rw [whisker_exchange]
  slice_rhs 7 8 => rw [whisker_exchange]
  slice_rhs 9 10 => rw [whisker_exchange]
  slice_rhs 8 9 => rw [whisker_exchange]
  slice_rhs 10 11 => rw [associator_naturality_right]
  slice_rhs 9 10 => rw [associator_naturality_right]
  slice_rhs 10 12 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, whiskerLeft_inv_hom, Category.comp_id]
  slice_rhs 8 9 => rw [associator_naturality_middle]
  slice_rhs 9 11 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange, inv_hom_whiskerRight_assoc]
  bicategory

end Generic

section End₁
variable (W : B) {Z T Zn : Obj B} (E : Zn.eval ⟶ Z.eval ⊗ (W ⊗ T.eval))
variable {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {eZ : Z.eval ⟶ Z.eval} {eT : T.eval ⟶ T.eval} {en : Zn.eval ⟶ Zn.eval}
  (ιZ : eZ ≅ 𝟙 Z.eval) (ιT : eT ≅ 𝟙 T.eval) (ιn : en ≅ 𝟙 Zn.eval)

/-- The idle cell on the bundle with the rest, `eZ ⊗ (U_W ⊗ eT)`, and its unit constraint. -/
abbrev xcLS1_tz_e' (eZ : Z.eval ⟶ Z.eval) (eT : T.eval ⟶ T.eval) : Z.eval ⊗ (W ⊗ T.eval) ⟶ Z.eval ⊗ (W ⊗ T.eval) :=
  eZ ⊗ₘ (𝟙 W ⊗ₘ eT)
abbrev xcLS1_tz_ι' : xcLS1_tz_e' W eZ eT ≅ 𝟙 (Z.eval ⊗ (W ⊗ T.eval)) := xcLS1_tιTens ιZ (xcLS1_tιCons W ιT)

/-- `Obj.homMapIso` of the conversion `κ_Z` on the template `hole ⊗ (W ⊗ T)`: `⊗` of `κ_Z` with the idle strands. -/
theorem xcLS1_tz_hMκ₁_eq :
    xcLS1_tz_hMκ₁ W F ιZ = (tensorFun B).map₂Iso (Iso.prod (xcLS1_tz_κZ F ιZ) (Iso.refl (𝟙 W ⊗ₘ 𝟙 T.eval))) := by
  ext
  rw [show (xcLS1_tz_hMκ₁ W F ιZ).hom = Obj.homMap (xcLS1_tz_κZ F ιZ).hom (xcLS1_tz_o₁ W (T := T)) from rfl, homMap_hole_pair]
  rfl

theorem xcLS1_tz_hMℓ₁_eq :
    xcLS1_tz_hMℓ₁ W ιZ (T := T) = (tensorFun B).map₂Iso (Iso.prod (xcLS1_tz_ℓIso Z ιZ) (Iso.refl (𝟙 W ⊗ₘ 𝟙 T.eval))) := by
  ext
  rw [show (xcLS1_tz_hMℓ₁ W ιZ (T := T)).hom = Obj.homMap (xcLS1_tz_ℓIso Z ιZ).hom (xcLS1_tz_o₁ W (T := T)) from rfl, homMap_hole_pair]
  rfl

/-- The `𝕋`-frame at the first junction against the unit constraint of `κ₂'`: `tf₁ ≪≫ κ₂' = tensorIdRight (F ⊗ U_Z) W T`. -/
theorem xcLS1_tz_tf₁_κ₂' :
    xcLS1_tz_tf₁ W F ιZ ιT ≪≫ xcLS1_tz_κ₂' W F ιZ (xcLS1_tιCons W ιT) = tensorIdRight (F ⊗ₘ 𝟙 Z.eval) W T.eval := by
  simp only [xcLS1_tz_tf₁]
  rw [xcLS1_tz_hMκ₁_eq]
  ext
  simp only [xcLS1_tz_κ₂', xcLS1_tz_ρL, xcLS1_tιCons, xcLS1_tιTens, tensorIdRight, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_
  · show ((tensorFun B).map₂ (𝟙 F ×ₘ ιZ.inv) ≫ 𝟙 (F ⊗ₘ eZ)) ≫ (tensorFun B).map₂ (𝟙 F ×ₘ ιZ.hom) = 𝟙 (F ⊗ₘ 𝟙 Z.eval)
    rw [Category.comp_id, ← PrelaxFunctor.map₂_comp,
      show (𝟙 F ×ₘ ιZ.inv) ≫ (𝟙 F ×ₘ ιZ.hom) = 𝟙 (F ×ₘ 𝟙 Z.eval) from Prod.ext (by simp) (by simp), PrelaxFunctor.map₂_id]
  · show (𝟙 (𝟙 W ⊗ₘ 𝟙 T.eval) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ιT.inv)) ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ιT.hom) ≫ ((tensorFun B).mapId (W, T.eval)).hom) = ((tensorFun B).mapId (W, T.eval)).hom
    rw [Category.id_comp, ← Category.assoc, ← PrelaxFunctor.map₂_comp,
      show (𝟙 (𝟙 W) ×ₘ ιT.inv) ≫ (𝟙 (𝟙 W) ×ₘ ιT.hom) = 𝟙 (𝟙 W ×ₘ 𝟙 T.eval) from Prod.ext (by simp) (by simp),
      PrelaxFunctor.map₂_id, Category.id_comp]

/-- The `𝔼`-frame at the first junction against `κ₂''`: `ef₁ ≪≫ κ₂'' = tensorIdRight L_Z W T ≪≫ (ℓ₀ ≅ L_Z)⁻¹ ⊗ U_{W⊗T}`. -/
theorem xcLS1_tz_ef₁_κ₂'' :
    xcLS1_tz_ef₁ W ιZ ιT ≪≫ xcLS1_tz_κ₂'' W ιZ (xcLS1_tιCons W ιT) =
      tensorIdRight (lunit Z.eval) W T.eval ≪≫ (trIso (xcLS1_tw_ℓIso Z.eval) (W ⊗ T.eval)).symm := by
  simp only [xcLS1_tz_ef₁]
  rw [xcLS1_tz_hMℓ₁_eq]
  ext
  simp only [xcLS1_tz_κ₂'', xcLS1_tz_ρL, xcLS1_tιCons, xcLS1_tιTens, tensorIdRight, trIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, whiskerRightIso_hom]
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  congr 1
  refine Prod.ext ?_ ?_
  · show ((xcLS1_tz_ℓIso Z ιZ).inv ≫ 𝟙 (xcLS1_tz_ℓ Z eZ)) ≫ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom) ▷ lunit Z.eval =
        𝟙 (lunit Z.eval) ≫ (xcLS1_tw_ℓIso Z.eval).inv
    rw [Category.comp_id, Category.id_comp]
    simp only [xcLS1_tz_ℓIso, xcLS1_tw_ℓIso, Iso.trans_inv, whiskerRightIso_inv, Category.assoc, comp_whiskerRight]
    rw [show (tensorFun B).map₂ ((𝟙 (𝟙 (unitObj B)) ×ₘ ιZ.hom :
        (𝟙 (unitObj B) ×ₘ eZ : (unitObj B, Z.eval) ⟶ (unitObj B, Z.eval)) ⟶ 𝟙 (unitObj B) ×ₘ 𝟙 Z.eval)) =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ιZ)).hom from rfl, inv_hom_whiskerRight, Category.comp_id]
  · show (𝟙 (𝟙 W ⊗ₘ 𝟙 T.eval) ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ιT.inv)) ≫
        ((tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ιT.hom) ≫ ((tensorFun B).mapId (W, T.eval)).hom) =
      ((tensorFun B).mapId (W, T.eval)).hom ≫ 𝟙 (𝟙 (W ⊗ T.eval))
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, ← PrelaxFunctor.map₂_comp,
      show (𝟙 (𝟙 W) ×ₘ ιT.inv) ≫ (𝟙 (𝟙 W) ×ₘ ιT.hom) = 𝟙 (𝟙 W ×ₘ 𝟙 T.eval) from Prod.ext (by simp) (by simp),
      PrelaxFunctor.map₂_id, Category.id_comp]

/-- The junction frame `hC'₁` (the split of `(F ⊗ U_Z) ⊙ L_Z` on the strands) against the unit constraints `tensorIdRight`:
`homCompPair_tensorIdRight`. -/
theorem xcLS1_tz_hC'₁_tIR :
    xcLS1_tz_hC'₁ W F ≪≫ whiskerLeftIso _ (tensorIdRight (lunit Z.eval) W T.eval) ≪≫
        whiskerRightIso (tensorIdRight (F ⊗ₘ 𝟙 Z.eval) W T.eval) _ =
      tensorIdRight ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) W T.eval ≪≫
        (tensorRightComp (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) (W ⊗ T.eval)).symm := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  exact homCompPair_tensorIdRight (F ⊗ₘ 𝟙 Z.eval) (lunit Z.eval) W T.eval

/-- The junction frame `hC₁` (the split of the sink `a• ⊙ ((F ⊗ U_Z) ⊙ L_Z)` on the strands) against `tensorIdRight`. -/
theorem xcLS1_tz_hC₁_tIR :
    xcLS1_tz_hC₁ W F ≪≫ whiskerLeftIso _ (tensorIdRight ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) W T.eval) ≪≫
        whiskerRightIso (tensorIdRight (assocInv y₁ y₂ Z.eval) W T.eval) _ =
      tensorIdRight (sinkAtF F Z.eval) W T.eval ≪≫
        (tensorRightComp (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) (W ⊗ T.eval)).symm := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  exact homCompPair_tensorIdRight (assocInv y₁ y₂ Z.eval) ((F ⊗ₘ 𝟙 Z.eval) ≫ lunit Z.eval) W T.eval

/-- Column 1 (the hole-free letter `E`): the pair-grouping `κ⁻` over the framed `𝕋₁`, `𝔼₁`. -/
abbrev xcLS1_tz_COL₁ :=
  xcLS1_tz_fr (Iso.refl (sinkAtF F Zn.eval))
    (squarePaste (slotKappaInv y₁ y₂ E).symm
      (xcLS1_tz_fr (xcLS1_tSinkBr F en ιn).symm
        (squarePaste (xcLS1_tz_fr (Iso.refl _) (whiskerNatLeft F (unitSwapIso ιn (xcLS1_tz_ι' W ιZ ιT) E)) (Iso.refl _))
          (xcLS1_tz_fr (Iso.refl _) (xcLS1_tz_eraseSq E ιn (xcLS1_tz_ι' W ιZ ιT)) (Iso.refl _)))
        (xcLS1_tSinkBr F (xcLS1_tz_e' W eZ eT) (xcLS1_tz_ι' W ιZ ιT)).symm))
    (Iso.refl (sinkAtF F (Z.eval ⊗ (W ⊗ T.eval))))

/-- The pentagon square of column 2: `a•_{y₁,y₂,Z(WT)} ⊙ a•_{(y₁y₂),Z,WT} ≅ (y₁ ◁ a• ⊙ a•) ⊙ (a•_{y₁y₂Z} ⊗ (U_W ⊗ U_T))`. -/
abbrev xcLS1_tz_r₂ (y₁ y₂ : B) :
    assocInv y₁ y₂ (Z.eval ⊗ (W ⊗ T.eval)) ≫ assocInv (y₁ ⊗ y₂) Z.eval (W ⊗ T.eval) ≅
      ((𝟙 y₁ ⊗ₘ assocInv y₂ Z.eval (W ⊗ T.eval)) ≫ assocInv y₁ (y₂ ⊗ Z.eval) (W ⊗ T.eval)) ≫
        (assocInv y₁ y₂ Z.eval ⊗ₘ (𝟙 W ⊗ₘ 𝟙 T.eval)) :=
  (pentRev y₁ y₂ Z.eval (W ⊗ T.eval)).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (tensorIdRight (assocInv y₁ y₂ Z.eval) W T.eval).symm

/-- Column 2 (the erased letter `a•(u,Z,W⊗T)`, bottom `𝟙`): the pentagon over the framed `𝕋₂`, `𝔼₂`. -/
abbrev xcLS1_tz_COL₂ :=
  xcLS1_tz_fr (Iso.refl (sinkAtF F (Z.eval ⊗ (W ⊗ T.eval))))
    (squarePaste (xcLS1_tz_r₂ W (T := T) y₁ y₂)
      (xcLS1_tz_fr (xcLS1_tSinkBr F (xcLS1_tz_e' W eZ eT) (xcLS1_tz_ι' W ιZ ιT)).symm
        (squarePaste (xcLS1_tz_fr (Iso.refl _) (assocInvNat F eZ (𝟙 W ⊗ₘ eT)) (xcLS1_tz_tf₁ W F ιZ ιT))
          (xcLS1_tz_fr (Iso.refl _) (xcLS1_tz_e₂ W eZ eT) (xcLS1_tz_ef₁ W ιZ ιT)))
        (xcLS1_tz_hC'₁ W F)))
    (xcLS1_tz_hC₁ W F)

/-- **Column 2 of the brick**: `sinkRegroup F Z (W ⊗ T)` with the bottom `𝟙` and the unit constraint `U_W ⊗ U_T ≅ U_{W⊗T}` is `COL₂`. -/
theorem xcLS1_tz_col₂ :
    ρ_ _ ≪≫ sinkRegroup F Z.eval (W ⊗ T.eval) ≪≫ whiskerLeftIso _ (tensorIdRight (sinkAtF F Z.eval) W T.eval).symm =
      xcLS1_tz_COL₂ W F ιZ ιT := by
  rw [xcLS1_tw_sinkRegroup_eq, ← xcLS1_tw_core_eq]
  simp only [xcLS1_tz_COL₂, xcLS1_tz_fr_refl]
  rw [xcLS1_tz_t₂conj W F ιZ (xcLS1_tιCons W ιT), xcLS1_tz_e₂conj W ιZ (xcLS1_tιCons W ιT),
    show xcLS1_tz_ι' W ιZ ιT = xcLS1_tz_κ₂ W ιZ (xcLS1_tιCons W ιT) ≪≫ (tensorFun B).mapId (Z.eval, W ⊗ T.eval) from rfl,
    xcLS1_tz_SinkBr_conj]
  rw [xcLS1_tz_sP_fr (Iso.refl _) _ (xcLS1_tz_tf₁ W F ιZ ιT), xcLS1_tz_sP_fr _ (assocInvNat F (𝟙 Z.eval) (𝟙 (W ⊗ T.eval))),
    xcLS1_tz_fr_fr, xcLS1_tz_fr_fr]
  simp only [xcLS1_tz_wr_refl, xcLS1_tz_wl_refl, Iso.refl_trans, Iso.trans_refl, Iso.trans_symm, Iso.trans_assoc,
    Iso.symm_self_id_assoc, Iso.symm_self_id]
  rw [tensorRightComp₃, xcLS1_tw_sf0]
  exact xcLS1_tz_col₂_generic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (xcLS1_tz_tf₁_κ₂' W F ιZ ιT) (xcLS1_tz_ef₁_κ₂'' W ιZ ιT)
    (xcLS1_tz_hC'₁_tIR W F) (xcLS1_tz_hC₁_tIR W F)

/-- The top conversion of the first end: the loose letters `y₁ ◁ y₂ ◁ E`, `y₁ ◁ a•`, `a•` into G4's bracketing. -/
abbrev xcLS1_tz_top₁ :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ E)) ≫ ((𝟙 y₁ ⊗ₘ assocInv y₂ Z.eval (W ⊗ T.eval)) ≫ assocInv y₁ (y₂ ⊗ Z.eval) (W ⊗ T.eval)) ≅
      (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ E) ≫ assocInv y₂ Z.eval (W ⊗ T.eval))) ≫ assocInv y₁ (y₂ ⊗ Z.eval) (W ⊗ T.eval) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (tensorLeftComp y₁ (𝟙 y₂ ⊗ₘ E) (assocInv y₂ Z.eval (W ⊗ T.eval))) _

/-- **The first end as two columns.** -/
theorem xcLS1_tz_end₁ :
    sinkAcrossZ1F F Z.eval W T.eval E =
      whiskerLeftIso _ (ρ_ E).symm ≪≫ compNat (xcLS1_tz_COL₁ W E F ιZ ιT ιn) (xcLS1_tz_COL₂ W F ιZ ιT) ≪≫
        whiskerRightIso (xcLS1_tz_top₁ W E) _ := by
  unfold sinkAcrossZ1F
  rw [xcLS1_tz_wr_wl_swap, xcLS1_tz_assoc_wl', whiskerLeftIso_trans_assoc, xcLS1_tz_compNat_id_bottom', xcLS1_tz_col₂ W F ιZ ιT,
    xcLS1_tz_holeFree_sP F E ιn (xcLS1_tz_ι' W ιZ ιT)]
  simp only [xcLS1_tz_COL₁, xcLS1_tz_fr_refl]

end End₁

end

end TwoDualizableData

end Cattrace
