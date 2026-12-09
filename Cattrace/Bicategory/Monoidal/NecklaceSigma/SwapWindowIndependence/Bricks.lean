import Cattrace.Bicategory.Monoidal.NecklaceSigma.LayoutIndependence
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Erase
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Formal
import Cattrace.Bicategory.Monoidal.NecklaceSigma.StarPartner
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Core1
import Cattrace.Bicategory.Monoidal.NecklaceSigma.HEqTransport

/-! Scratch (cb, 2026-11-17): carrier-independent bricks for B4 (`sigma_swap_layout_independent`), stated against the library;
the assembly over s2core's repaired `SwapWindow` comes later. Σ(f,k) := (blockInterchange f k).inv ("f first → k first"). -/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

open Cattrace.BraidedMonoidalBicategory

/-- **S1 (fused letters with cast ends).** If `Σ_{f,u}` and `Σ_{f,v}` are casts (u, v braid words, identities, casts), then `Σ_{f, u ≫ k ≫ v}`
is `(𝟙 X ⊗ u) ◁ Σ_{f,k} ▷ (𝟙 X' ⊗ v)` up to casts (`blockInterchange_comp_right_castConj` twice, the cast pieces absorbed). -/
theorem blockInterchange_inv_castEnds_castConj {X X' Y₀ Y Y' Y₁ : B} (f : X ⟶ X') (u : Y₀ ⟶ Y) (k : Y ⟶ Y') (v : Y' ⟶ Y₁)
    (hu : IsCastIso (blockInterchange f u)) (hv : IsCastIso (blockInterchange f v)) :
    CastConj ((𝟙 X ⊗ₘ u) ◁ ((blockInterchange f k).inv ▷ (𝟙 X' ⊗ₘ v))) (blockInterchange f (u ≫ k ≫ v)).inv := by
  -- the `hom` form first: `Σ⁻¹_{f, u ≫ (k ≫ v)}` is `(𝟙 X ⊗ u) ◁ Σ⁻¹_{f, k ≫ v}` up to the cast `Σ⁻¹_{f,u}` (cocycle), and
  -- `Σ⁻¹_{f, k ≫ v}` is `Σ⁻¹_{f,k} ▷ (𝟙 X' ⊗ v)` up to the cast `Σ⁻¹_{f,v}` (cocycle again)
  have h1 : CastConj ((𝟙 X ⊗ₘ u) ◁ (blockInterchange f (k ≫ v)).hom) (blockInterchange f (u ≫ k ≫ v)).hom :=
    CastConj.trans (CastConj.blockInterchange_comp_right_castConj f u (k ≫ v))
      (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.whiskerRight hu _)))
  have h2 : CastConj ((blockInterchange f k).hom ▷ (𝟙 X' ⊗ₘ v)) (blockInterchange f (k ≫ v)).hom :=
    CastConj.trans (CastConj.blockInterchange_comp_right_castConj f k v)
      (CastConj.comp_left (IsCast.whiskerLeft _ hv) (CastConj.comp_left (IsCastIso.associator _ _ _).inv (CastConj.refl _)))
  have h3 : CastConj ((𝟙 X ⊗ₘ u) ◁ ((blockInterchange f k).hom ▷ (𝟙 X' ⊗ₘ v))) (blockInterchange f (u ≫ k ≫ v)).hom :=
    CastConj.trans h1 (CastConj.whiskerLeft _ h2)
  exact CastConj.inv (W := whiskerLeftIso (𝟙 X ⊗ₘ u) (whiskerRightIso (blockInterchange f k) (𝟙 X' ⊗ₘ v)))
    (e := blockInterchange f (u ≫ k ≫ v)) h3

/-- **S2a.** A cast partner stays a cast under `𝟙 Z ⊗ −` (D-iii read backwards). -/
theorem isCast_blockInterchange_id_tensorHom_snd_of (Z : B) {X X' Y Y' : B} {f : X ⟶ X'} {k : Y ⟶ Y'}
    (h : IsCastIso (blockInterchange (f ⊗ₘ 𝟙 Z) k)) : IsCastIso (blockInterchange f (𝟙 Z ⊗ₘ k)) := by
  rw [blockInterchange_eq_interchanger_symm] at h ⊢
  exact IsCastIso.symm ((isCast_interchanger_tensorHom_id_middle_iff f Z k).mp h.symm)

/-- **S2b.** A cast partner stays a cast under `− ⊗ 𝟙 Z` (D-i, `blockInterchange` form). -/
theorem isCast_blockInterchange_tensorHom_id_snd_of {X X' Y Y' : B} {f : X ⟶ X'} {k : Y ⟶ Y'} (Z : B)
    (h : IsCastIso (blockInterchange f k)) : IsCastIso (blockInterchange f (k ⊗ₘ 𝟙 Z)) := by
  rw [blockInterchange_eq_interchanger_symm] at h ⊢
  exact IsCastIso.symm (isCast_interchanger_tensorHom_id_right_of Z h.symm)

/-- **L0′ (bookkeeping, strict).** Nested `eqToHom` 1-cell whiskers fuse: `eqToHom h₁ ◁ ((eqToHom h₂ ◁ (θ ▷ eqToHom k₂)) ▷ eqToHom k₁)` is
`(eqToHom (h₁.trans h₂) ◁ θ) ▷ eqToHom (k₂.trans k₁)` up to casts. -/
theorem castConj_eqToHom_whisker_nest {P P' P'' Q Q' Q'' : B} (h₁ : P = P') (h₂ : P' = P'') (k₂ : Q'' = Q') (k₁ : Q' = Q)
    {s t : P'' ⟶ Q''} (θ : s ⟶ t) :
    CastConj ((eqToHom (h₁.trans h₂) ◁ θ) ▷ eqToHom (k₂.trans k₁)) (eqToHom h₁ ◁ ((eqToHom h₂ ◁ (θ ▷ eqToHom k₂)) ▷ eqToHom k₁)) := by
  subst h₁ h₂ k₂ k₁
  refine ⟨by simp, by simp, ?_⟩
  simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_trans_assoc,
    eqToHom_trans]
  exact CastConj.ext (W := θ) ⟨_, _, rfl⟩
    (CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_left (IsCast.eqToHom _)
      (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCast.eqToHom _) (IsCast.eqToHom _)))))

/-- **L0 (bookkeeping, strict).** A 2-cell `θ` at the flat objects, whiskered by two `eqToHom`-conjugated 1-cells `U`, `V`, is `U ◁ θ ▷ V` at the
flat objects whiskered by the outer `eqToHom`s, up to casts. -/
theorem castConj_eqToHom_whisker_slide {A FA A' FA' Bo FB Bo' FB' : B} (hA : A = FA) (hA' : A' = FA') (hB : Bo = FB) (hB' : Bo' = FB')
    (U : FA ⟶ FA') (V : FB' ⟶ FB) {s t : FA' ⟶ FB'} (θ : s ⟶ t) :
    CastConj ((eqToHom hA ◁ (U ◁ (θ ▷ V))) ▷ eqToHom hB.symm)
      ((eqToHom hA ≫ U ≫ eqToHom hA'.symm) ◁ (((eqToHom hA' ◁ θ) ▷ eqToHom hB'.symm) ▷ (eqToHom hB' ≫ V ≫ eqToHom hB.symm))) := by
  subst hA hA' hB hB'
  refine ⟨by simp, by simp, ?_⟩
  simp [Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso,
    Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans_assoc,
    eqToHom_trans]
  exact CastConj.ext (W := (U ◁ (θ ▷ V))) ⟨_, _, rfl⟩
    (CastConj.comp_left (IsCast.eqToHom _) (CastConj.comp_left (IsCast.eqToHom _)
      (CastConj.comp_right (CastConj.refl _) (IsCast.comp (IsCast.eqToHom _) (IsCast.eqToHom _)))))

/-! ### Structural `CastConj` facts (strict setting): whiskers along equal 1-cells, associativity of whiskering -/

omit [SymmetricMonoidalBicategory B] in
/-- Whiskering on the left by equal 1-cells: the same cell up to casts. -/
theorem castConj_whiskerLeft_congr {Z X Y : B} {u u' : Z ⟶ X} (hu : u = u') {f g : X ⟶ Y} (θ : f ⟶ g) :
    CastConj (u ◁ θ) (u' ◁ θ) := by
  subst hu; exact CastConj.refl _

omit [SymmetricMonoidalBicategory B] in
/-- Whiskering on the right by equal 1-cells: the same cell up to casts. -/
theorem castConj_whiskerRight_congr {X Y Z : B} {f g : X ⟶ Y} (θ : f ⟶ g) {v v' : Y ⟶ Z} (hv : v = v') :
    CastConj (θ ▷ v) (θ ▷ v') := by
  subst hv; exact CastConj.refl _

/-- `(u ≫ v) ◁ θ` is `u ◁ (v ◁ θ)` up to the associator casts. -/
theorem castConj_comp_whiskerLeft {W X Y Z : B} (u : W ⟶ X) (v : X ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) :
    CastConj (u ◁ (v ◁ θ)) ((u ≫ v) ◁ θ) :=
  CastConj.of_eq (CastConj.comp_left (IsCastIso.associator u v f)
    (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator u v g).inv)) (Bicategory.comp_whiskerLeft u v θ)

/-- `θ ▷ (u ≫ v)` is `(θ ▷ u) ▷ v` up to the associator casts. -/
theorem castConj_whiskerRight_comp {W X Y Z : B} {f g : W ⟶ X} (θ : f ⟶ g) (u : X ⟶ Y) (v : Y ⟶ Z) :
    CastConj ((θ ▷ u) ▷ v) (θ ▷ (u ≫ v)) :=
  CastConj.of_eq (CastConj.comp_left (IsCastIso.associator f u v).inv
    (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator g u v))) (Bicategory.whiskerRight_comp θ u v)

/-- `(u ◁ θ) ▷ v` is `u ◁ (θ ▷ v)` up to the associator casts. -/
theorem castConj_whisker_assoc {W X Y Z : B} (u : W ⟶ X) {f g : X ⟶ Y} (θ : f ⟶ g) (v : Y ⟶ Z) :
    CastConj (u ◁ (θ ▷ v)) ((u ◁ θ) ▷ v) :=
  CastConj.of_eq (CastConj.comp_left (IsCastIso.associator u f v)
    (CastConj.comp_right (CastConj.refl _) (IsCastIso.associator u g v).inv)) (Bicategory.whisker_assoc u θ v)

/-- **S3 (the cancellation core, from (Σ-b)).** `Σ_{f,g} ▷ b' ≫ cast ≫ b ◁ Σ_{g,f} = cast`: the near-side swap, carried through the
crossing, cancels the far-side swap. -/
theorem blockInterchange_inv_braid_cancel {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (blockInterchange f g).inv ▷ braid X' Y' ≫ eqToHom (braid_comp_interchanger_target f g).symm ≫
        braid X Y ◁ (blockInterchange g f).inv =
      eqToHom (interchanger_source_comp_braid f g) := by
  rw [blockInterchange_inv_whiskerRight_braid f g]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

namespace NecklaceSigma

open Cattrace.Combinatorics Cattrace.NecklaceSigma
open scoped Cattrace.MonoidalBicategory

variable {n m : ℕ} {r : Routing n m}

/-- **S4.** The standard swap IS `Σ_{cell e₁, placed e₂ ρ}` between the window's `tensorStrands_append` casts (the definition, read as a
`CastConj` of the whiskered interchanger). -/
theorem standardSwap_castConj (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    CastConj (eqToHom (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)) ◁
        ((blockInterchange (I.cell e₁) (placed I e₂ ρ)).inv ▷ eqToHom (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)).symm))
      (standardSwap I e₁ e₂ ρ) :=
  ⟨_, _, rfl⟩

/-- **S4'.** `Σ_{cell e₁, placed e₂ ρ}` is `Σ_{cell e₁, cell e₂ ⊗ 𝟙 (rest)}` whiskered by the `placed` casts (S1 with cast ends). -/
theorem blockInterchange_placed_castConj (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    CastConj ((𝟙 (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ eqToHom (tensorStrands_append I.obj (r.inputs e₂) ρ)) ◁
        ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv ▷
          (𝟙 (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ eqToHom (tensorStrands_append I.obj (r.outputs e₂) ρ).symm)))
      (blockInterchange (I.cell e₁) (placed I e₂ ρ)).inv := by
  unfold placed
  exact blockInterchange_inv_castEnds_castConj (I.cell e₁) _ _ _ (isCast_blockInterchange_eqToHom_snd _ _)
    (isCast_blockInterchange_eqToHom_snd _ _)

/-- **S4″ (the flat normal form).** The standard swap is `Σ_{cell e₁, cell e₂ ⊗ 𝟙 (rest)}` at the flat objects `X₁ ⊗ (X₂ ⊗ R)`, whiskered by the
`tensorStrands_append` casts, up to casts (S4, S4′ and the nesting L0′). -/
theorem standardSwap_flat_castConj (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    CastConj
      ((eqToHom ((tensorStrands_append I.obj _ _).trans
          (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.inputs e₂) ρ))) ◁
        (blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv) ▷
        eqToHom ((tensorStrands_append I.obj _ _).trans
          (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.outputs e₂) ρ))).symm)
      (standardSwap I e₁ e₂ ρ) := by
  have h4 := standardSwap_castConj I e₁ e₂ ρ
  have h4' := blockInterchange_placed_castConj I e₁ e₂ ρ
  rw [id_tensorHom_eqToHom, id_tensorHom_eqToHom] at h4'
  have h5 := CastConj.whiskerLeft (eqToHom (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ)))
    (CastConj.whiskerRight h4' (eqToHom (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)).symm))
  exact CastConj.trans (CastConj.trans h4 h5)
    (castConj_eqToHom_whisker_nest (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ))
      (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.inputs e₂) ρ))
      (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.outputs e₂) ρ)).symm
      (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ)).symm _)

/-- A 1-cell on the rest, read on the window's arrangements `windowIn e₁ e₂ ρ → windowIn e₁ e₂ ρ'` (through the `tensorStrands_append` casts). -/
def restIn (I : Interp r B) (e₁ e₂ : Ev n) {ρ ρ' : List (Strand m)} (d : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ') :
    tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj (windowIn (r := r) e₁ e₂ ρ') :=
  eqToHom ((tensorStrands_append I.obj _ _).trans (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj _ _))) ≫
    (𝟙 (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ d)) ≫
    eqToHom ((tensorStrands_append I.obj _ _).trans (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj _ _))).symm

/-- The same on the window's output arrangements. -/
def restOut (I : Interp r B) (e₁ e₂ : Ev n) {ρ ρ' : List (Strand m)} (d : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ') :
    tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ) ⟶ tensorStrands I.obj (windowOut (r := r) e₁ e₂ ρ') :=
  eqToHom ((tensorStrands_append I.obj _ _).trans (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj _ _))) ≫
    (𝟙 (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ d)) ≫
    eqToHom ((tensorStrands_append I.obj _ _).trans (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj _ _))).symm

/-- `restIn` in the nested-cast form of `SwapWindow.prefix_eq` (the casts of `tensorStrands_append` fused). -/
theorem restIn_eq_nested (I : Interp r B) (e₁ e₂ : Ev n) {ρ ρ' : List (Strand m)} (d : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ') :
    restIn I e₁ e₂ d =
      eqToHom (tensorStrands_append I.obj _ _) ≫
        (𝟙 (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ
          (eqToHom (tensorStrands_append I.obj _ _) ≫ (𝟙 (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ d) ≫
            eqToHom (tensorStrands_append I.obj (r.inputs e₂) ρ').symm)) ≫
        eqToHom (tensorStrands_append I.obj (r.inputs e₁) (r.inputs e₂ ++ ρ')).symm := by
  simp only [restIn, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- `restOut` in the nested-cast form of `SwapWindow.suffix_eq`. -/
theorem restOut_eq_nested (I : Interp r B) (e₁ e₂ : Ev n) {ρ ρ' : List (Strand m)} (d : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ') :
    restOut I e₁ e₂ d =
      eqToHom (tensorStrands_append I.obj _ _) ≫
        (𝟙 (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ
          (eqToHom (tensorStrands_append I.obj _ _) ≫ (𝟙 (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ d) ≫
            eqToHom (tensorStrands_append I.obj (r.outputs e₂) ρ').symm)) ≫
        eqToHom (tensorStrands_append I.obj (r.outputs e₁) (r.outputs e₂ ++ ρ')).symm := by
  simp only [restOut, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Rest words compose on the output arrangements. -/
theorem restOut_comp (I : Interp r B) (e₁ e₂ : Ev n) {ρ ρ' ρ'' : List (Strand m)} (d : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ')
    (d' : tensorStrands I.obj ρ' ⟶ tensorStrands I.obj ρ'') :
    restOut I e₁ e₂ d ≫ restOut I e₁ e₂ d' = restOut I e₁ e₂ (d ≫ d') := by
  simp only [restOut, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, id_tensorHom_comp]

/-- The identity rest word is the identity. -/
theorem restOut_id (I : Interp r B) (e₁ e₂ : Ev n) (ρ : List (Strand m)) :
    restOut I e₁ e₂ (𝟙 (tensorStrands I.obj ρ)) = 𝟙 _ := by
  simp only [restOut, id_tensorHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- **S5 (a rest word passes the window).** For `d : rest ρ ⟶ rest ρ'` with inverse `d'` whose interchangers with both events are casts
(every braid word on the rest, by S2), the standard swap at `ρ'` conjugated by the rest word is the standard swap at `ρ`, up to casts. -/
theorem standardSwap_restWord_castConj (I : Interp r B) (e₁ e₂ : Ev n) {ρ ρ' : List (Strand m)}
    (d : tensorStrands I.obj ρ ⟶ tensorStrands I.obj ρ') (d' : tensorStrands I.obj ρ' ⟶ tensorStrands I.obj ρ) (hdd : d ≫ d' = 𝟙 _)
    (h₁ : IsCastIso (blockInterchange (I.cell e₁) (𝟙 (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ d)))
    (h₂ : IsCastIso (blockInterchange (I.cell e₁) (𝟙 (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ d')))
    (h₃ : IsCastIso (blockInterchange (I.cell e₂) d)) :
    CastConj (restIn I e₁ e₂ d ◁ (standardSwap I e₁ e₂ ρ' ▷ restOut I e₁ e₂ d')) (standardSwap I e₁ e₂ ρ) := by
  -- the second partner read with the rest word and its inverse is the second partner at `ρ` (1-cells)
  obtain ⟨h₃eq, -⟩ := h₃
  have hk : (𝟙 (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ d) ≫ (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ')) ≫
      (𝟙 (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ d') = I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ) := by
    rw [← Bicategory.Strict.assoc, h₃eq, Bicategory.Strict.assoc, ← id_tensorHom_comp, hdd, id_tensorHom_id,
      Bicategory.Strict.comp_id]
  -- the flat core: `U ◁ Σ_{ρ'} ▷ V` is `Σ_ρ` up to casts (S1 with the cast partners, then the congruence)
  have hcore : CastConj
      ((𝟙 (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ d)) ◁
        ((blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ'))).inv ▷
          (𝟙 (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ d'))))
      (blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ))).inv :=
    CastConj.trans (CastConj.blockInterchange_inv_congr rfl hk)
      (blockInterchange_inv_castEnds_castConj (I.cell e₁) _ _ _ h₁ h₂)
  -- the flat normal forms of the two standard swaps
  have hα := standardSwap_flat_castConj I e₁ e₂ ρ
  have hβ := standardSwap_flat_castConj I e₁ e₂ ρ'
  obtain ⟨p, q, e⟩ := hβ
  -- the left side is the flat normal form of `ρ'` whiskered by the rest words, up to casts
  have hγ : CastConj
      (restIn I e₁ e₂ d ◁ ((((eqToHom ((tensorStrands_append I.obj _ _).trans
          (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.inputs e₂) ρ'))) ◁
          (blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ'))).inv) ▷
          eqToHom ((tensorStrands_append I.obj _ _).trans
            (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.outputs e₂) ρ'))).symm)) ▷
          restOut I e₁ e₂ d'))
      (restIn I e₁ e₂ d ◁ (standardSwap I e₁ e₂ ρ' ▷ restOut I e₁ e₂ d')) := by
    rw [e, Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
    exact CastConj.comp_left (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _))
      (CastConj.comp_right (CastConj.refl _) (IsCast.whiskerLeft _ (IsCast.whiskerRight (IsCast.eqToHom _) _)))
  have hL0 := castConj_eqToHom_whisker_slide
    ((tensorStrands_append I.obj _ _).trans
      (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.inputs e₂) ρ)))
    ((tensorStrands_append I.obj _ _).trans
      (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.inputs e₂) ρ')))
    ((tensorStrands_append I.obj _ _).trans
      (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.outputs e₂) ρ)))
    ((tensorStrands_append I.obj _ _).trans
      (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.outputs e₂) ρ')))
    (𝟙 (tensorStrands I.obj (r.inputs e₁)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.inputs e₂)) ⊗ₘ d))
    (𝟙 (tensorStrands I.obj (r.outputs e₁)) ⊗ₘ (𝟙 (tensorStrands I.obj (r.outputs e₂)) ⊗ₘ d'))
    (blockInterchange (I.cell e₁) (I.cell e₂ ⊗ₘ 𝟙 (tensorStrands I.obj ρ'))).inv
  have hNF := (CastConj.whiskerLeft (eqToHom ((tensorStrands_append I.obj _ _).trans
      (congrArg (fun Z => tensorStrands I.obj (r.inputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.inputs e₂) ρ)))) hcore).whiskerRight
    (eqToHom ((tensorStrands_append I.obj _ _).trans
      (congrArg (fun Z => tensorStrands I.obj (r.outputs e₁) ⊗ Z) (tensorStrands_append I.obj (r.outputs e₂) ρ))).symm)
  exact CastConj.trans (CastConj.trans hα hNF) (CastConj.symm (CastConj.trans hγ hL0))

end NecklaceSigma

end Cattrace.MonoidalBicategory
