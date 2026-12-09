import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.EquivalenceCancelSection

/-! # Vertical mates of squares (`Cattrace.Bicategory.VerticalMate`)

Generic over a bicategory `C` (G3 worker a450e, 2026-10-26; moved verbatim from `SlotUnitForms.SinkUnitCarry` v1 so that
`SlotUnitForms.UnitLoop` can use it). For a square `n : e ≫ s ≅ t ≫ y` (a naturality square of a pseudonatural
transformation at the 1-cell `e`, say) and adjoint equivalences `e ⊣ e'` (counit `ε : e' ≫ e ≅ 𝟙`), `y ⊣ y'` (unit
`η : 𝟙 ≅ y ≫ y'`), the **vertical mate** `vmate ε η n : e' ≫ t ≅ s ≫ y'` is the square along the adjoint inverses. The
naturality square of a pseudonatural transformation at an adjoint inverse 1-cell is the vertical mate of its square at the
1-cell (`SinkUnitCarry.runitNat_assocInv_eq`), and the horizontal mate of `n` (along `s ⊣ s'`, `t ⊣ t'`) is the vertical mate
of `n.symm`.

* `vmate`, `vmate_hom`; `IsModif.vmate`: a modification between squares along `e`, `y` is one between their vertical mates
  along `e'`, `y'` (two interchanges, no triangle identity); `vmate_compNat`: the vertical mate of a pasting is the pasting
  of the vertical mates (the left triangle of the middle equivalence);
* `whiskerLeft_injective_of_counit`: whiskering by an equivalence 1-cell is injective on 2-cells (`leftCancel_whiskerLeft`);
  the uniqueness criteria `eq_vmate_of_whiskerRight` (from `m ▷ y` closed by the counit of `y`; right triangle) and
  `eq_vmate_of_whiskerLeft` (from `e ◁ m` opened by the units; left triangle);
* `IsModif.fullMate_vmate_counit`: for `Γ : s₁ ≫ s₂ ≅ g₁ ≫ g₂` between composites of adjoint equivalences, the full reversal
  `fullMate (compCounit₂ ε₁ ε₂) (compUnit₂ η₁ η₂) Γ` (read backwards) pasted with the vertical mate `vmate ε₁ η₂ Γ` carries
  the counit of `g₁` to the counit of `s₂` — the counit hypothesis of `IsModif.varTgtFirst` for mating the consequences of
  `Γ` along `g₁` and `s₂` (used for the reversed pentagonator `pentRev`).
* **v2 (for `SlotUnitForms.UnitLoop` v3, the (L-id) letter).** Vertical mates past isos of the four sides:
  `vmate_whiskerLeftIso_trans` (an iso on the `s`-side), `vmate_trans_whiskerRightIso` (on the `t`-side),
  `vmate_trans_whiskerLeftIso` (an iso `ψ : y₀ ≅ y` of the mated 1-cell `y`: its full reversal appears; left triangle of `y₀`),
  `vmate_whiskerRightIso_trans` (an iso `φ : e ≅ e₀` of the mated 1-cell `e`; with `fullMate_inv_whiskerRight_counit`, the
  compatibility of the full reversal with the counits); `vmate_inv`; `fullMate_compCounit₂_leftUnitor` (the full reversal of
  `λ_ e` is `ρ_ e'`); `fullMate_eq_vmate` (the full reversal as a vertical mate), `varTgtFirst_symm`; the converters
  `left_triangle_comp_of_explicit`, `right_triangle_comp_of_explicit` from the explicit triangle identities
  (`AdjunctionTriangle`, `Syllepsis`) to the `⊗≫` form the lemmas here take.
* **Eckmann–Hilton and the commutation of mates.** `whiskerLeft_eq_whiskerRight_of_iso_id`: for an invertible 2-cell
  `Z : Q ≅ 𝟙`, `Q ◁ Z = Z ▷ Q` up to the unitors (the interchange of `Z` with itself). With it: `vmate_vmate_vmate_symm`, the
  triple mate of a square `N : e ≫ 𝟙 ≅ t ≫ y` along `t`, then `y`, `e`, then `t'` is the inverse of its vertical mate along
  `e`, `y`; and `vmate_compCounit₂_eq_varTgtLast`, `fullMate_compCounit₂_eq_varTgtLast`: the full reversal of `Γ : s₁ ≫ s₂ ≅ g`
  along a composite counit `compCounit₂ ε₁ ε₂` is the iterated single reversal `varTgtLast η₁ (varSrcFirst εg (varTgtLast η₂
  Γ⁻¹))`, the shape of the `Swallowtail` letters. These identify the library letters `lunitInvTensor'`, `runitInvTensor` (built
  with the whiskered units and the counits of `L_{r⊗I}`, `R_{I⊗r}`) with the mates (built with the whiskered counits and the
  units), where the two `a`-matings meet in a curl of the inverse pair `ε_a⁻¹ … ε_a`, not a snake.

Namespace `Cattrace.MonoidalBicategory` (as the rest of the square calculus `compNat`, `IsModif`). -/

universe w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

section VerticalMate

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]


variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- **The vertical mate of a square.** For `n : e ≫ s ≅ t ≫ y` with `e ⊣ e'` (counit `ε : e' ≫ e ≅ 𝟙`) and `y ⊣ y'` (unit
`η : 𝟙 ≅ y ≫ y'`), the square `e' ≫ t ≅ s ≫ y'` along the adjoint inverses: `r°⁻¹ ; ((e' ⊙ t) ◁ η) ; a°⁻¹ ;
((a° ; (e' ◁ n⁻¹) ; a°⁻¹ ; (ε ▷ s) ; l°) ▷ y')`. The naturality square of a pseudonatural transformation at an adjoint
inverse 1-cell is the vertical mate of its square at the 1-cell (`runitNat_assocInv_eq`). -/
def vmate {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S}
    (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y) : e' ≫ t ≅ s ≫ y' :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (e' ≫ t) η ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso e' n.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ε s ≪≫ λ_ s) y'

theorem vmate_hom {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S}
    (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y) :
    (vmate ε η n).hom = (ρ_ _).inv ≫ (e' ≫ t) ◁ η.hom ≫ (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ≫ e' ◁ n.inv ≫ (α_ _ _ _).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom) ▷ y' := by
  simp [vmate]

/-- **The vertical mate preserves the modification axiom**: a modification between the squares `n`, `n'` along `e`, `y` is
one between their vertical mates along `e'`, `y'` (with the two components exchanged). Proof: two interchanges and the
naturality of the unitors; no triangle identity. -/
theorem IsModif.vmate {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S}
    (η : 𝟙 S ≅ y ≫ y') {s s' : P' ⟶ R} {t t' : P ⟶ S} {n : e ≫ s ≅ t ≫ y} {n' : e ≫ s' ≅ t' ≫ y}
    {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') :
    IsModif (MonoidalBicategory.vmate ε η n) (MonoidalBicategory.vmate ε η n') θ' θ := by
  have h' : θ' ▷ y ≫ n'.inv = n.inv ≫ e ◁ θ := by
    rw [← cancel_epi n.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  unfold IsModif
  calc e' ◁ θ' ≫ (MonoidalBicategory.vmate ε η n').hom
      = 𝟙 _ ⊗≫ ((e' ◁ θ') ▷ 𝟙 S ≫ (e' ≫ t') ◁ η.hom) ⊗≫ (e' ◁ n'.inv) ▷ y' ⊗≫ (ε.hom ▷ s') ▷ y' ⊗≫ 𝟙 _ := by
        rw [vmate_hom]; bicategory
    _ = 𝟙 _ ⊗≫ ((e' ≫ t) ◁ η.hom ≫ (e' ◁ θ') ▷ (y ≫ y')) ⊗≫ (e' ◁ n'.inv) ▷ y' ⊗≫ (ε.hom ▷ s') ▷ y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫ (e' ◁ (θ' ▷ y ≫ n'.inv)) ▷ y' ⊗≫ (ε.hom ▷ s') ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫ (e' ◁ n.inv) ▷ y' ⊗≫ ((e' ≫ e) ◁ θ ≫ ε.hom ▷ s') ▷ y' ⊗≫ 𝟙 _ := by
        rw [h']; bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫ (e' ◁ n.inv) ▷ y' ⊗≫ (ε.hom ▷ s ≫ 𝟙 P' ◁ θ) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = (MonoidalBicategory.vmate ε η n).hom ≫ θ ▷ y' := by
        rw [vmate_hom]; bicategory


/-- **Composition of vertical mates**: the vertical mate of a pasting is the pasting of the vertical mates, through the left
triangle identity `hT` of the middle equivalence `y₁ ⊣ y₁'`. -/
theorem vmate_compNat {P P' Q R S T : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : T ⟶ R} {y' : R ⟶ T}
    (η : 𝟙 T ≅ y ≫ y') {y₁ : S ⟶ Q} {y₁' : Q ⟶ S} (η₁ : 𝟙 S ≅ y₁ ≫ y₁') (ε₁ : y₁' ≫ y₁ ≅ 𝟙 Q)
    (hT : η₁.hom ▷ y₁ ⊗≫ y₁ ◁ ε₁.hom = (λ_ y₁).hom ≫ (ρ_ y₁).inv)
    {s₁ : P' ⟶ Q} {s₂ : Q ⟶ R} {t₁ : P ⟶ S} {t₂ : S ⟶ T} (n₁ : e ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    vmate ε η (compNat n₁ n₂) = compNat (vmate ε η₁ n₁) (vmate ε₁ η n₂) := by
  ext
  symm
  calc (compNat (vmate ε η₁ n₁) (vmate ε₁ η n₂)).hom
      = 𝟙 _ ⊗≫ ((vmate ε η₁ n₁).hom ▷ t₂ ▷ 𝟙 T ≫ ((s₁ ≫ y₁') ≫ t₂) ◁ η.hom) ⊗≫
          (s₁ ◁ (y₁' ◁ n₂.inv)) ▷ y' ⊗≫ (s₁ ◁ (ε₁.hom ▷ s₂)) ▷ y' ⊗≫ 𝟙 _ := by
        rw [compNat_hom, vmate_hom ε₁ η n₂]; bicategory
    _ = 𝟙 _ ⊗≫ (((e' ≫ t₁) ≫ t₂) ◁ η.hom ≫ (vmate ε η₁ n₁).hom ▷ t₂ ▷ (y ≫ y')) ⊗≫
          (s₁ ◁ (y₁' ◁ n₂.inv)) ▷ y' ⊗≫ (s₁ ◁ (ε₁.hom ▷ s₂)) ▷ y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((e' ≫ t₁) ≫ t₂) ◁ η.hom ⊗≫
          ((vmate ε η₁ n₁).hom ▷ (t₂ ≫ y) ≫ (s₁ ≫ y₁') ◁ n₂.inv) ▷ y' ⊗≫ (s₁ ◁ (ε₁.hom ▷ s₂)) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((e' ≫ t₁) ≫ t₂) ◁ η.hom ⊗≫
          ((e' ≫ t₁) ◁ n₂.inv ≫ (vmate ε η₁ n₁).hom ▷ (y₁ ≫ s₂)) ▷ y' ⊗≫ (s₁ ◁ (ε₁.hom ▷ s₂)) ▷ y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((e' ≫ t₁) ≫ t₂) ◁ η.hom ⊗≫ (e' ◁ (t₁ ◁ n₂.inv)) ▷ y' ⊗≫
          ((e' ≫ t₁) ◁ (η₁.hom ▷ y₁)) ▷ s₂ ▷ y' ⊗≫
          (((α_ e' t₁ y₁).hom ≫ e' ◁ n₁.inv ≫ (α_ e' e s₁).inv ≫ ε.hom ▷ s₁ ≫ (λ_ s₁).hom) ▷ (y₁' ≫ y₁) ≫
            s₁ ◁ ε₁.hom) ▷ s₂ ▷ y' ⊗≫ 𝟙 _ := by
        rw [vmate_hom ε η₁ n₁]; bicategory
    _ = 𝟙 _ ⊗≫ ((e' ≫ t₁) ≫ t₂) ◁ η.hom ⊗≫ (e' ◁ (t₁ ◁ n₂.inv)) ▷ y' ⊗≫
          ((e' ≫ t₁) ◁ (η₁.hom ▷ y₁)) ▷ s₂ ▷ y' ⊗≫
          (((e' ≫ t₁) ≫ y₁) ◁ ε₁.hom ≫
            ((α_ e' t₁ y₁).hom ≫ e' ◁ n₁.inv ≫ (α_ e' e s₁).inv ≫ ε.hom ▷ s₁ ≫ (λ_ s₁).hom) ▷ 𝟙 Q) ▷ s₂ ▷ y' ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((e' ≫ t₁) ≫ t₂) ◁ η.hom ⊗≫ (e' ◁ (t₁ ◁ n₂.inv)) ▷ y' ⊗≫
          ((e' ≫ t₁) ◁ (η₁.hom ▷ y₁ ⊗≫ y₁ ◁ ε₁.hom)) ▷ s₂ ▷ y' ⊗≫
          (e' ◁ n₁.inv) ▷ s₂ ▷ y' ⊗≫ (ε.hom ▷ s₁) ▷ s₂ ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((e' ≫ t₁) ≫ t₂) ◁ η.hom ⊗≫ (e' ◁ (t₁ ◁ n₂.inv)) ▷ y' ⊗≫
          (e' ◁ n₁.inv) ▷ s₂ ▷ y' ⊗≫ (ε.hom ▷ s₁) ▷ s₂ ▷ y' ⊗≫ 𝟙 _ := by
        rw [hT]; bicategory
    _ = (vmate ε η (compNat n₁ n₂)).hom := by
        rw [vmate_hom]
        simp only [compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
        bicategory

/-- A square `m : e' ≫ t ≅ s ≫ y'` is the vertical mate of `n : e ≫ s ≅ t ≫ y` as soon as `m ▷ y`, closed by the counit of
`y ⊣ y'`, is `n⁻¹` closed by the counit of `e ⊣ e'` (uniqueness of the mate; the right triangle `hT` of `y ⊣ y'`). -/
theorem eq_vmate_of_whiskerRight {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R}
    {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 R)
    (hT : y' ◁ η.hom ⊗≫ εy.hom ▷ y' = (ρ_ y').hom ≫ (λ_ y').inv)
    {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y) (m : e' ≫ t ≅ s ≫ y')
    (h : m.hom ▷ y ≫ (α_ _ _ _).hom ≫ s ◁ εy.hom =
      (α_ _ _ _).hom ≫ e' ◁ n.inv ≫ (α_ _ _ _).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom ≫ (ρ_ s).inv) :
    m = vmate ε η n := by
  ext
  rw [vmate_hom]
  have h' : (α_ _ _ _).hom ≫ e' ◁ n.inv ≫ (α_ _ _ _).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom =
      m.hom ▷ y ≫ (α_ _ _ _).hom ≫ s ◁ εy.hom ≫ (ρ_ s).hom := by
    rw [reassoc_of% h]; simp
  rw [h']
  calc m.hom = 𝟙 _ ⊗≫ m.hom ▷ 𝟙 S ⊗≫ s ◁ (y' ◁ η.hom ⊗≫ εy.hom ▷ y') ⊗≫ 𝟙 _ := by
        rw [hT]; bicategory
    _ = 𝟙 _ ⊗≫ (m.hom ▷ 𝟙 S ≫ (s ≫ y') ◁ η.hom) ⊗≫ s ◁ (εy.hom ▷ y') ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((e' ≫ t) ◁ η.hom ≫ m.hom ▷ (y ≫ y')) ⊗≫ s ◁ (εy.hom ▷ y') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- Whiskering by an equivalence 1-cell is injective on 2-cells (`leftCancel_whiskerLeft`). -/
theorem whiskerLeft_injective_of_counit {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {g h : Y ⟶ W}
    {θ₁ θ₂ : g ⟶ h} (H : e ◁ θ₁ = e ◁ θ₂) : θ₁ = θ₂ := by
  have := congrArg (Bicategory.leftCancel ε) H
  simpa only [Bicategory.leftCancel_whiskerLeft] using this

/-- A square `m : e' ≫ t ≅ s ≫ y'` is the vertical mate of `n : e ≫ s ≅ t ≫ y` as soon as `e ◁ m` is `n⁻¹` opened by the
units of `e ⊣ e'` and `y ⊣ y'` (uniqueness of the mate; the left triangle `hT` of `e ⊣ e'`). -/
theorem eq_vmate_of_whiskerLeft {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e')
    (hT : ηe.hom ▷ e ⊗≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y')
    {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y) (m : e' ≫ t ≅ s ≫ y')
    (h : e ◁ m.hom = (α_ _ _ _).inv ≫ ηe.inv ▷ t ≫ (λ_ t).hom ≫ (ρ_ t).inv ≫ t ◁ η.hom ≫ (α_ _ _ _).inv ≫
      n.inv ▷ y' ≫ (α_ _ _ _).hom) :
    m = vmate ε η n := by
  have hT' : e ◁ ε.hom = (α_ _ _ _).inv ≫ ηe.inv ▷ e ≫ (λ_ e).hom ≫ (ρ_ e).inv := by
    rw [← cancel_epi (ηe.hom ▷ e ≫ (α_ _ _ _).hom)]
    calc (ηe.hom ▷ e ≫ (α_ _ _ _).hom) ≫ e ◁ ε.hom = ηe.hom ▷ e ⊗≫ e ◁ ε.hom := by bicategory
      _ = (λ_ e).hom ≫ (ρ_ e).inv := hT
      _ = _ := by simp
  ext
  apply whiskerLeft_injective_of_counit ε
  rw [h, vmate_hom]
  symm
  calc _ = 𝟙 _ ⊗≫ (e ≫ e' ≫ t) ◁ η.hom ⊗≫ ((e ≫ e') ◁ n.inv) ▷ y' ⊗≫ ((e ◁ ε.hom) ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e ≫ e' ≫ t) ◁ η.hom ⊗≫ ((e ≫ e') ◁ n.inv ≫ ηe.inv ▷ (e ≫ s)) ▷ y' ⊗≫ 𝟙 _ := by
        rw [hT']; bicategory
    _ = 𝟙 _ ⊗≫ (e ≫ e' ≫ t) ◁ η.hom ⊗≫ (ηe.inv ▷ (t ≫ y) ≫ 𝟙 P ◁ n.inv) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((e ≫ e') ◁ (t ◁ η.hom) ≫ ηe.inv ▷ (t ≫ y ≫ y')) ⊗≫ (𝟙 P ◁ n.inv) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (ηe.inv ▷ (t ≫ 𝟙 S) ≫ 𝟙 P ◁ (t ◁ η.hom)) ⊗≫ (𝟙 P ◁ n.inv) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- **The full reversal and the vertical mate of `Γ` are compatible with the counits**: for `Γ : s₁ ≫ s₂ ≅ g₁ ≫ g₂` between
composites of adjoint equivalences, the pasting of `(fullMate εF ηG Γ)⁻¹ : g₂' ≫ g₁' ≅ t₂ ≫ t₁` with the vertical mate
`vmate ε₁ η₂ Γ : t₁ ≫ g₁ ≅ s₂ ≫ g₂'` carries the counit `ε₁'` of `g₁` to the counit `ε₂` of `s₂` (the hypothesis `hε` of
`IsModif.varTgtFirst` along `g₁` and `s₂`); `hT` is the left triangle of `g₁ ⊣ g₁'`. -/
theorem IsModif.fullMate_vmate_counit {X Y Z W : C} {s₁ : X ⟶ Y} {t₁ : Y ⟶ X} {s₂ : Y ⟶ Z} {t₂ : Z ⟶ Y}
    (ε₁ : t₁ ≫ s₁ ≅ 𝟙 Y) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 Z) {g₁ : X ⟶ W} {g₁' : W ⟶ X} {g₂ : W ⟶ Z} {g₂' : Z ⟶ W}
    (η₁ : 𝟙 X ≅ g₁ ≫ g₁') (η₂ : 𝟙 W ≅ g₂ ≫ g₂') (ε₁' : g₁' ≫ g₁ ≅ 𝟙 W)
    (hT : η₁.hom ▷ g₁ ⊗≫ g₁ ◁ ε₁'.hom = (λ_ g₁).hom ≫ (ρ_ g₁).inv) (Γ : s₁ ≫ s₂ ≅ g₁ ≫ g₂) :
    IsModif (compNat (fullMate (compCounit₂ ε₁ ε₂) (compUnit₂ η₁ η₂) Γ).symm (MonoidalBicategory.vmate ε₁ η₂ Γ))
      (idNat g₂') ε₁'.hom ε₂.hom := by
  have hT' : η₁.inv ▷ g₁ = (α_ _ _ _).hom ≫ g₁ ◁ ε₁'.hom ≫ (ρ_ g₁).hom ≫ (λ_ g₁).inv := by
    rw [← cancel_epi (η₁.hom ▷ g₁), hom_inv_whiskerRight]
    calc 𝟙 _ = ((λ_ g₁).hom ≫ (ρ_ g₁).inv) ≫ (ρ_ g₁).hom ≫ (λ_ g₁).inv := by simp
      _ = (η₁.hom ▷ g₁ ⊗≫ g₁ ◁ ε₁'.hom) ≫ (ρ_ g₁).hom ≫ (λ_ g₁).inv := by rw [hT]
      _ = _ := by bicategory
  unfold IsModif
  simp only [compNat_hom, idNat_hom, Iso.symm_hom, fullMate, compCounit₂, compUnit₂, vmate_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  symm
  calc _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫ t₂ ◁ (ε₁.inv ▷ (s₂ ≫ g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁) ◁ (Γ.hom ▷ (g₂' ≫ g₁' ≫ g₁)) ⊗≫ (t₂ ≫ t₁ ≫ g₁) ◁ (η₂.inv ▷ (g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁) ◁ (η₁.inv ▷ g₁) ⊗≫ (t₂ ≫ t₁ ≫ g₁) ◁ η₂.hom ⊗≫ (t₂ ≫ t₁) ◁ (Γ.inv ▷ g₂') ⊗≫
          t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫ t₂ ◁ (ε₁.inv ▷ (s₂ ≫ g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁) ◁ (Γ.hom ▷ (g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁ ≫ g₁) ◁ (η₂.inv ▷ (g₁' ≫ g₁) ≫ 𝟙 W ◁ ε₁'.hom) ⊗≫
          (t₂ ≫ t₁ ≫ g₁) ◁ η₂.hom ⊗≫ (t₂ ≫ t₁) ◁ (Γ.inv ▷ g₂') ⊗≫
          t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        rw [hT']; bicategory
    _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫ t₂ ◁ (ε₁.inv ▷ (s₂ ≫ g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁) ◁ (Γ.hom ▷ (g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁ ≫ g₁) ◁ ((g₂ ≫ g₂') ◁ ε₁'.hom ≫ η₂.inv ▷ 𝟙 W) ⊗≫
          (t₂ ≫ t₁ ≫ g₁) ◁ η₂.hom ⊗≫ (t₂ ≫ t₁) ◁ (Γ.inv ▷ g₂') ⊗≫
          t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫ t₂ ◁ (ε₁.inv ▷ (s₂ ≫ g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁) ◁ (Γ.hom ▷ (g₂' ≫ g₁' ≫ g₁) ≫ (g₁ ≫ g₂) ◁ (g₂' ◁ ε₁'.hom)) ⊗≫
          (t₂ ≫ t₁ ≫ g₁) ◁ (η₂.inv ≫ η₂.hom) ⊗≫ (t₂ ≫ t₁) ◁ (Γ.inv ▷ g₂') ⊗≫
          t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫ t₂ ◁ (ε₁.inv ▷ (s₂ ≫ g₂' ≫ g₁' ≫ g₁)) ⊗≫
          (t₂ ≫ t₁) ◁ ((s₁ ≫ s₂) ◁ (g₂' ◁ ε₁'.hom) ≫ Γ.hom ▷ (g₂' ≫ 𝟙 W)) ⊗≫
          (t₂ ≫ t₁) ◁ (Γ.inv ▷ g₂') ⊗≫ t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        rw [η₂.inv_hom_id, whiskerLeft_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫
          t₂ ◁ (ε₁.inv ▷ (s₂ ≫ g₂' ≫ g₁' ≫ g₁) ≫ (t₁ ≫ s₁) ◁ (s₂ ◁ (g₂' ◁ ε₁'.hom))) ⊗≫
          (t₂ ≫ t₁) ◁ ((Γ.hom ≫ Γ.inv) ▷ g₂') ⊗≫ t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ⊗≫
          t₂ ◁ (𝟙 Y ◁ (s₂ ◁ (g₂' ◁ ε₁'.hom)) ≫ ε₁.inv ▷ (s₂ ≫ g₂' ≫ 𝟙 W)) ⊗≫
          t₂ ◁ (ε₁.hom ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        rw [Γ.hom_inv_id, id_whiskerRight, whiskerLeft_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (ε₂.inv ▷ (g₂' ≫ g₁' ≫ g₁) ≫ (t₂ ≫ s₂) ◁ (g₂' ◁ ε₁'.hom)) ⊗≫
          t₂ ◁ ((ε₁.inv ≫ ε₁.hom) ▷ (s₂ ≫ g₂')) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 Z ◁ (g₂' ◁ ε₁'.hom) ≫ ε₂.inv ▷ (g₂' ≫ 𝟙 W)) ⊗≫ ε₂.hom ▷ g₂' ⊗≫ 𝟙 _ := by
        rw [ε₁.inv_hom_id, id_whiskerRight, whiskerLeft_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 Z ◁ (g₂' ◁ ε₁'.hom) ⊗≫ (ε₂.inv ≫ ε₂.hom) ▷ g₂' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [ε₂.inv_hom_id, id_whiskerRight]; bicategory


/-- (G1) A vertical mate past an iso on the `s`-side: `vmate ε η (e ◁ φ ≪≫ n₀) = vmate ε η n₀ ≪≫ φ⁻¹ ▷ y'`. -/
theorem vmate_whiskerLeftIso_trans {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R}
    {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s s₀ : P' ⟶ R} {t : P ⟶ S} (φ : s ≅ s₀) (n₀ : e ≫ s₀ ≅ t ≫ y) :
    vmate ε η (whiskerLeftIso e φ ≪≫ n₀) = vmate ε η n₀ ≪≫ whiskerRightIso φ.symm y' := by
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_hom, Iso.symm_hom]
  calc _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫ (e' ◁ n₀.inv) ▷ y' ⊗≫ ((e' ≫ e) ◁ φ.inv ≫ ε.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫ (e' ◁ n₀.inv) ▷ y' ⊗≫ (ε.hom ▷ s₀ ≫ 𝟙 P' ◁ φ.inv) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- (G2) A vertical mate past an iso on the `t`-side: `vmate ε η (n₀ ≪≫ ψ ▷ y) = e' ◁ ψ⁻¹ ≪≫ vmate ε η n₀`. -/
theorem vmate_trans_whiskerRightIso {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R}
    {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t₀ t : P ⟶ S} (n₀ : e ≫ s ≅ t₀ ≫ y) (ψ : t₀ ≅ t) :
    vmate ε η (n₀ ≪≫ whiskerRightIso ψ y) = whiskerLeftIso e' ψ.symm ≪≫ vmate ε η n₀ := by
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_hom, Iso.symm_hom]
  calc _ = 𝟙 _ ⊗≫ ((e' ≫ t) ◁ η.hom ≫ (e' ◁ ψ.inv) ▷ (y ≫ y')) ⊗≫ (e' ◁ n₀.inv) ▷ y' ⊗≫ (ε.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((e' ◁ ψ.inv) ▷ 𝟙 S ≫ (e' ≫ t₀) ◁ η.hom) ⊗≫ (e' ◁ n₀.inv) ▷ y' ⊗≫ (ε.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

/-- (G5) A vertical mate past an iso `ψ : y₀ ≅ y` of the mated 1-cell `y`: the mate of `ψ` (`fullMate`) appears on the
`s`-side; `hT` is the left triangle of `y₀ ⊣ y₀'`. -/
theorem vmate_trans_whiskerLeftIso {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y y₀ : S ⟶ R}
    {y' y₀' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') (η₀ : 𝟙 S ≅ y₀ ≫ y₀') (ε₀ : y₀' ≫ y₀ ≅ 𝟙 R)
    (hT : η₀.hom ▷ y₀ ⊗≫ y₀ ◁ ε₀.hom = (λ_ y₀).hom ≫ (ρ_ y₀).inv) (ψ : y₀ ≅ y) {s : P' ⟶ R} {t : P ⟶ S}
    (n₀ : e ≫ s ≅ t ≫ y₀) :
    vmate ε η (n₀ ≪≫ whiskerLeftIso t ψ) = vmate ε η₀ n₀ ≪≫ whiskerLeftIso s (fullMate ε₀ η ψ) := by
  ext
  simp only [vmate_hom, fullMate, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  symm
  calc _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η₀.hom ⊗≫
          (((α_ e' t y₀).hom ≫ e' ◁ n₀.inv ≫ (α_ e' e s).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom) ▷ y₀' ≫
            s ◁ ((ρ_ y₀').inv ≫ y₀' ◁ η.hom ≫ (α_ y₀' y y').inv ≫ (y₀' ◁ ψ.inv) ▷ y' ≫ ε₀.hom ▷ y' ≫ (λ_ y').hom)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η₀.hom ⊗≫
          (((e' ≫ t) ≫ y₀) ◁ ((ρ_ y₀').inv ≫ y₀' ◁ η.hom ≫ (α_ y₀' y y').inv ≫ (y₀' ◁ ψ.inv) ▷ y' ≫ ε₀.hom ▷ y' ≫
              (λ_ y').hom) ≫
            ((α_ e' t y₀).hom ≫ e' ◁ n₀.inv ≫ (α_ e' e s).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom) ▷ y') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ (η₀.hom ▷ 𝟙 S ≫ (y₀ ≫ y₀') ◁ (η.hom ≫ ψ.inv ▷ y')) ⊗≫
          (e' ≫ t) ◁ (y₀ ◁ (ε₀.hom ▷ y')) ⊗≫
          ((α_ e' t y₀).hom ≫ e' ◁ n₀.inv ≫ (α_ e' e s).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ (𝟙 S ◁ (η.hom ≫ ψ.inv ▷ y') ≫ η₀.hom ▷ (y₀ ≫ y')) ⊗≫
          (e' ≫ t) ◁ (y₀ ◁ (ε₀.hom ▷ y')) ⊗≫
          ((α_ e' t y₀).hom ≫ e' ◁ n₀.inv ≫ (α_ e' e s).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom) ▷ y' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ (η.hom ≫ ψ.inv ▷ y') ⊗≫ (e' ≫ t) ◁ ((η₀.hom ▷ y₀ ⊗≫ y₀ ◁ ε₀.hom) ▷ y') ⊗≫
          ((α_ e' t y₀).hom ≫ e' ◁ n₀.inv ≫ (α_ e' e s).inv ≫ ε.hom ▷ s ≫ (λ_ s).hom) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [hT]; bicategory

/-- The full reversal of an iso `φ : e ≅ e₀` of adjoint-equivalence 1-cells is compatible with the counits:
`(fullMate ε₀ ηe φ⁻¹)⁻¹ ▷ e₀ ≫ ε₀ = e' ◁ φ⁻¹ ≫ ε` (the left triangle `hT` of `e ⊣ e'`). -/
theorem fullMate_inv_whiskerRight_counit {P P' : C} {e e₀ : P ⟶ P'} {e' e₀' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P')
    (ε₀ : e₀' ≫ e₀ ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e') (hT : ηe.hom ▷ e ⊗≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv) (φ : e ≅ e₀) :
    (fullMate ε₀ ηe φ.symm).inv ▷ e₀ ≫ ε₀.hom = e' ◁ φ.inv ≫ ε.hom := by
  have h1 : ηe.inv ▷ e = (α_ _ _ _).hom ≫ e ◁ ε.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv := by
    rw [← cancel_epi (ηe.hom ▷ e), hom_inv_whiskerRight]
    calc 𝟙 _ = ((λ_ e).hom ≫ (ρ_ e).inv) ≫ (ρ_ e).hom ≫ (λ_ e).inv := by simp
      _ = (ηe.hom ▷ e ⊗≫ e ◁ ε.hom) ≫ (ρ_ e).hom ≫ (λ_ e).inv := by rw [hT]
      _ = _ := by bicategory
  have h2 : ηe.inv ▷ e₀ = (e ≫ e') ◁ φ.inv ≫ ηe.inv ▷ e ≫ 𝟙 P ◁ φ.hom := by
    rw [← Category.assoc, whisker_exchange]; simp
  simp only [fullMate, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (e' ≫ e₀) ⊗≫ e₀' ◁ (φ.inv ▷ (e' ≫ e₀)) ⊗≫ e₀' ◁ (ηe.inv ▷ e₀) ⊗≫ ε₀.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (e' ≫ e₀) ⊗≫ e₀' ◁ (φ.inv ▷ (e' ≫ e₀) ≫ e ◁ (e' ◁ φ.inv)) ⊗≫ e₀' ◁ (e ◁ ε.hom) ⊗≫
          e₀' ◁ (𝟙 P ◁ φ.hom) ⊗≫ ε₀.hom ⊗≫ 𝟙 _ := by
        rw [h2, h1]; bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (e' ≫ e₀) ⊗≫ e₀' ◁ (e₀ ◁ (e' ◁ φ.inv) ≫ φ.inv ▷ (e' ≫ e)) ⊗≫ e₀' ◁ (e ◁ ε.hom) ⊗≫
          e₀' ◁ (𝟙 P ◁ φ.hom) ⊗≫ ε₀.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (e' ≫ e₀) ⊗≫ e₀' ◁ (e₀ ◁ (e' ◁ φ.inv)) ⊗≫ e₀' ◁ (φ.inv ▷ (e' ≫ e) ≫ e ◁ ε.hom) ⊗≫
          e₀' ◁ (𝟙 P ◁ φ.hom) ⊗≫ ε₀.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ε₀.inv ▷ (e' ≫ e₀) ⊗≫ e₀' ◁ (e₀ ◁ (e' ◁ φ.inv)) ⊗≫ e₀' ◁ (e₀ ◁ ε.hom ≫ φ.inv ▷ 𝟙 P') ⊗≫
          e₀' ◁ (𝟙 P ◁ φ.hom) ⊗≫ ε₀.hom ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (ε₀.inv ▷ (e' ≫ e₀) ≫ (e₀' ≫ e₀) ◁ (e' ◁ φ.inv ≫ ε.hom)) ⊗≫ e₀' ◁ (φ.inv ≫ φ.hom) ⊗≫ ε₀.hom ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 P' ◁ (e' ◁ φ.inv ≫ ε.hom) ⊗≫ (ε₀.inv ≫ ε₀.hom) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, φ.inv_hom_id, whiskerLeft_id]; bicategory
    _ = _ := by
        rw [ε₀.inv_hom_id]; bicategory

/-- (G6) A vertical mate past an iso `φ : e ≅ e₀` of the mated 1-cell `e`: the mate of `φ` appears on the `t`-side; `hT`
is the left triangle of `e ⊣ e'`. -/
theorem vmate_whiskerRightIso_trans {P P' R S : C} {e e₀ : P ⟶ P'} {e' e₀' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P')
    (ε₀ : e₀' ≫ e₀ ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e') (hT : ηe.hom ▷ e ⊗≫ e ◁ ε.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') (φ : e ≅ e₀) {s : P' ⟶ R} {t : P ⟶ S} (n₀ : e₀ ≫ s ≅ t ≫ y) :
    vmate ε η (whiskerRightIso φ s ≪≫ n₀) = whiskerRightIso (fullMate ε₀ ηe φ.symm).symm t ≪≫ vmate ε₀ η n₀ := by
  have K := fullMate_inv_whiskerRight_counit ε ε₀ ηe hT φ
  ext
  simp only [vmate_hom, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  symm
  calc _ = 𝟙 _ ⊗≫ ((fullMate ε₀ ηe φ.symm).inv ▷ t ▷ 𝟙 S ≫ (e₀' ≫ t) ◁ η.hom) ⊗≫ (e₀' ◁ n₀.inv) ▷ y' ⊗≫
          (ε₀.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ ((e' ≫ t) ◁ η.hom ≫ (fullMate ε₀ ηe φ.symm).inv ▷ t ▷ (y ≫ y')) ⊗≫ (e₀' ◁ n₀.inv) ▷ y' ⊗≫
          (ε₀.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫
          ((fullMate ε₀ ηe φ.symm).inv ▷ (t ≫ y) ≫ e₀' ◁ n₀.inv) ▷ y' ⊗≫ (ε₀.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫
          (e' ◁ n₀.inv ≫ (fullMate ε₀ ηe φ.symm).inv ▷ (e₀ ≫ s)) ▷ y' ⊗≫ (ε₀.hom ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (e' ≫ t) ◁ η.hom ⊗≫ (e' ◁ n₀.inv) ▷ y' ⊗≫
          (((fullMate ε₀ ηe φ.symm).inv ▷ e₀ ≫ ε₀.hom) ▷ s) ▷ y' ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [K]; bicategory


/-- The explicit left triangle `η ▷ s ≫ α ≫ s ◁ ε = λ ≫ ρ⁻¹` in the `⊗≫` form used by the vertical-mate lemmas. -/
theorem left_triangle_comp_of_explicit {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    η.hom ▷ s ⊗≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv := by
  rw [← tri]; bicategory

/-- The explicit right triangle `t ◁ η ≫ α⁻¹ ≫ ε ▷ t = ρ ≫ λ⁻¹` in the `⊗≫` form used by the vertical-mate lemmas. -/
theorem right_triangle_comp_of_explicit {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : t ◁ η.hom ≫ (α_ t s t).inv ≫ ε.hom ▷ t = (ρ_ t).hom ≫ (λ_ t).inv) :
    t ◁ η.hom ⊗≫ ε.hom ▷ t = (ρ_ t).hom ≫ (λ_ t).inv := by
  rw [← tri]; bicategory

/-- (P0) The full reversal of the left unitor `λ_ e : 𝟙 ≫ e ≅ e` along the composite counit `compCounit₂ (λ_ 𝟙) ε` is the
right unitor of `e'` (the right triangle `hT` of `e ⊣ e'`). -/
theorem fullMate_compCounit₂_leftUnitor {P P' : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e')
    (hT : e' ◁ ηe.hom ⊗≫ ε.hom ▷ e' = (ρ_ e').hom ≫ (λ_ e').inv) :
    fullMate (compCounit₂ (λ_ (𝟙 P)) ε) ηe (λ_ e) = ρ_ e' := by
  ext
  simp only [fullMate, compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ (e' ◁ ηe.hom ⊗≫ ε.hom ▷ e') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [hT]; bicategory

theorem vmate_inv {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S}
    (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} (n : e ≫ s ≅ t ≫ y) :
    (vmate ε η n).inv = ((λ_ s).inv ≫ ε.inv ▷ s ≫ (α_ _ _ _).hom ≫ e' ◁ n.hom ≫ (α_ _ _ _).inv) ▷ y' ≫
      (α_ _ _ _).hom ≫ (e' ≫ t) ◁ η.inv ≫ (ρ_ _).hom := by
  simp [vmate]

/-- **Eckmann–Hilton for an invertible 2-cell to the identity 1-cell**: for `Z : Q ≅ 𝟙 X`, whiskering `Z` by `Q` on the left or
on the right gives the same 2-cell `Q ⊙ Q ⟶ Q` (the interchange of `Z` with itself, the naturality of the unitors and
`unitors_equal`). -/
theorem whiskerLeft_eq_whiskerRight_of_iso_id {X : C} {Q : X ⟶ X} (Z : Q ≅ 𝟙 X) :
    Q ◁ Z.hom ≫ (ρ_ Q).hom = Z.hom ▷ Q ≫ (λ_ Q).hom := by
  have h := whisker_exchange Z.hom Z.hom
  have hu : (λ_ (𝟙 X)) = (ρ_ (𝟙 X)) := Iso.ext unitors_equal
  rw [← cancel_mono (Z.hom ≫ (ρ_ (𝟙 X)).inv)]
  calc (Q ◁ Z.hom ≫ (ρ_ Q).hom) ≫ Z.hom ≫ (ρ_ (𝟙 X)).inv = Q ◁ Z.hom ≫ Z.hom ▷ 𝟙 X := by simp
    _ = Z.hom ▷ Q ≫ 𝟙 X ◁ Z.hom := h
    _ = _ := by rw [id_whiskerLeft, hu]; simp

/-- (G8) **Mates commute** (the case `s = 𝟙`): for `N : e ≫ 𝟙 ≅ t ≫ y`, the triple mate — the horizontal mate along `t`
(counit `εt`), then the vertical mate along `y`, `e` (counit `εy`, unit `ηe`), then the horizontal mate along `t'` (unit
`εt⁻¹`) — is the inverse of the vertical mate along `e`, `y` (counit `εe`, unit `ηy`). The triangles of `e` and `y`, and
Eckmann–Hilton (`whiskerLeft_eq_whiskerRight_of_iso_id`) for the 2-cell `e' ◁ N⁻¹ ≫ εe : e' ⊙ t ⊙ y ≅ 𝟙`; `t` enters only
through the inverse pair `εt⁻¹ … εt`. -/
theorem vmate_vmate_vmate_symm {P P' S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (εe : e' ≫ e ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e')
    (hTe : ηe.hom ▷ e ⊗≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv)
    {y : S ⟶ P'} {y' : P' ⟶ S} (ηy : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 P')
    (hTy : y' ◁ ηy.hom ⊗≫ εy.hom ▷ y' = (ρ_ y').hom ≫ (λ_ y').inv)
    {t : P ⟶ S} {t' : S ⟶ P} (εt : t' ≫ t ≅ 𝟙 S) (N : e ≫ 𝟙 P' ≅ t ≫ y) :
    vmate (λ_ (𝟙 P')) εt.symm (vmate εy ηe (vmate εt (λ_ (𝟙 P')).symm N.symm).symm).symm =
      (vmate εe ηy N).symm := by
  -- the 2-cell `Z : e' ⊙ (t ⊙ y) ≅ 𝟙` and `N⁻¹` through it (the left triangle of `e`)
  obtain ⟨Z, hZ⟩ : ∃ Z : e' ≫ t ≫ y ≅ 𝟙 P', Z.hom = e' ◁ (N.inv ≫ (ρ_ e).hom) ≫ εe.hom :=
    ⟨whiskerLeftIso e' (N.symm ≪≫ ρ_ e) ≪≫ εe, rfl⟩
  have hN : N.inv = (λ_ (t ≫ y)).inv ≫ ηe.hom ▷ (t ≫ y) ≫ (α_ e e' (t ≫ y)).hom ≫ e ◁ Z.hom := by
    rw [hZ]
    calc N.inv = N.inv ≫ 𝟙 _ ⊗≫ ((λ_ e).hom ≫ (ρ_ e).inv) ▷ 𝟙 P' ⊗≫ 𝟙 _ := by bicategory
      _ = N.inv ≫ 𝟙 _ ⊗≫ (ηe.hom ▷ e ⊗≫ e ◁ εe.hom) ▷ 𝟙 P' ⊗≫ 𝟙 _ := by rw [hTe]
      _ = 𝟙 _ ⊗≫ (𝟙 P ◁ (N.inv ≫ (ρ_ e).hom) ≫ ηe.hom ▷ e) ⊗≫ e ◁ εe.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (ηe.hom ▷ (t ≫ y) ≫ (e ≫ e') ◁ (N.inv ≫ (ρ_ e).hom)) ⊗≫ e ◁ εe.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  have hEH := whiskerLeft_eq_whiskerRight_of_iso_id Z
  rw [← Iso.symm_eq_iff, Iso.symm_symm_eq]
  apply eq_vmate_of_whiskerRight εe ηy εy hTy
  simp only [Iso.symm_hom, vmate_inv, Iso.symm_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ y' ◁ (εt.inv ▷ (y ≫ e' ≫ t ≫ y)) ⊗≫
          (y' ≫ t') ◁ (N.inv ▷ (e' ≫ t ≫ y)) ⊗≫ (y' ≫ t') ◁ (ηe.inv ▷ (t ≫ y)) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ y' ◁ (εt.inv ▷ (y ≫ e' ≫ t ≫ y)) ⊗≫
          (y' ≫ t') ◁ (ηe.hom ▷ (t ≫ y ≫ e' ≫ t ≫ y)) ⊗≫ (y' ≫ t' ≫ e) ◁ (Z.hom ▷ (e' ≫ t ≫ y) ≫ (λ_ _).hom) ⊗≫
          (y' ≫ t') ◁ (ηe.inv ▷ (t ≫ y)) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [hN]; bicategory
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ y' ◁ (εt.inv ▷ (y ≫ e' ≫ t ≫ y)) ⊗≫
          (y' ≫ t') ◁ (ηe.hom ▷ (t ≫ y ≫ e' ≫ t ≫ y)) ⊗≫ (y' ≫ t' ≫ e) ◁ ((e' ≫ t ≫ y) ◁ Z.hom ≫ (ρ_ _).hom) ⊗≫
          (y' ≫ t') ◁ (ηe.inv ▷ (t ≫ y)) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [← hEH]
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ y' ◁ (εt.inv ▷ (y ≫ e' ≫ t ≫ y)) ⊗≫
          (y' ≫ t') ◁ (ηe.hom ▷ ((t ≫ y) ≫ (e' ≫ t ≫ y)) ≫ (e ≫ e') ◁ ((t ≫ y) ◁ Z.hom)) ⊗≫
          (y' ≫ t') ◁ (ηe.inv ▷ (t ≫ y)) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ y' ◁ (εt.inv ▷ (y ≫ e' ≫ t ≫ y)) ⊗≫
          (y' ≫ t') ◁ (𝟙 P ◁ ((t ≫ y) ◁ Z.hom) ≫ ηe.hom ▷ ((t ≫ y) ≫ 𝟙 P')) ⊗≫
          (y' ≫ t') ◁ (ηe.inv ▷ (t ≫ y)) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ y' ◁ (εt.inv ▷ (y ≫ e' ≫ t ≫ y)) ⊗≫
          (y' ≫ t' ≫ 𝟙 P) ◁ ((t ≫ y) ◁ Z.hom) ⊗≫ (y' ≫ t') ◁ ((ηe.hom ≫ ηe.inv) ▷ (t ≫ y)) ⊗≫
          y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫
          y' ◁ (εt.inv ▷ (y ≫ (e' ≫ t ≫ y)) ≫ (t' ≫ t) ◁ (y ◁ Z.hom)) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [ηe.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫
          y' ◁ (𝟙 S ◁ (y ◁ Z.hom) ≫ εt.inv ▷ (y ≫ 𝟙 P')) ⊗≫ y' ◁ (εt.hom ▷ y) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ εy.inv ▷ (e' ≫ t ≫ y) ⊗≫ (y' ≫ 𝟙 S) ◁ (y ◁ Z.hom) ⊗≫ y' ◁ ((εt.inv ≫ εt.hom) ▷ y) ⊗≫
          εy.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (εy.inv ▷ (e' ≫ t ≫ y) ≫ (y' ≫ y) ◁ Z.hom) ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [εt.inv_hom_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 P' ◁ Z.hom ≫ εy.inv ▷ 𝟙 P') ⊗≫ εy.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Z.hom ⊗≫ (εy.inv ≫ εy.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [εy.inv_hom_id, hZ]; bicategory

/-- `fullMate` is the vertical mate of the square `ρ_ F ≪≫ Γ ≪≫ (λ_ G)⁻¹` (coherence). -/
theorem fullMate_eq_vmate {X Y : C} {F G : X ⟶ Y} {F' G' : Y ⟶ X} (εF : F' ≫ F ≅ 𝟙 Y) (ηG : 𝟙 X ≅ G ≫ G') (Γ : F ≅ G) :
    fullMate εF ηG Γ = (ρ_ F').symm ≪≫ vmate εF ηG (ρ_ F ≪≫ Γ ≪≫ (λ_ G).symm) ≪≫ λ_ G' := by
  ext
  simp only [fullMate, vmate_hom, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- The inverse of (V2) is (V1) of the inverse. -/
theorem varTgtFirst_symm {X Y W : C} {e : X ⟶ Y} {e' : Y ⟶ X} (ε : e' ≫ e ≅ 𝟙 Y) {F : X ⟶ W} {G' : Y ⟶ W}
    (θ : F ≅ e ≫ G') : (varTgtFirst ε θ).symm = varSrcFirst ε θ.symm := by
  ext; simp [varTgtFirst, varSrcFirst]

/-- (G9, vertical-mate form) **The full reversal along a composite counit is the iterated single reversal**: for
`Γ : s₁ ≫ s₂ ≅ g`, the vertical mate of `ρ ≪≫ Γ ≪≫ λ⁻¹` along `compCounit₂ ε₁ ε₂`, `ηg` is `varTgtLast η₁ (varSrcFirst εg
(varTgtLast η₂ Γ⁻¹))` (the letters' shape in `Swallowtail`). The composite left triangle `hT₁₂`, the right triangle of `g`, and
Eckmann–Hilton for `(t₂ ≫ t₁) ◁ Γ⁻¹ ≫ compCounit₂ ε₁ ε₂ : (t₂ ≫ t₁) ≫ g ≅ 𝟙`. -/
theorem vmate_compCounit₂_eq_varTgtLast {X Y W : C} {s₁ : X ⟶ Y} {t₁ : Y ⟶ X} {s₂ : Y ⟶ W} {t₂ : W ⟶ Y}
    (η₁ : 𝟙 X ≅ s₁ ≫ t₁) (ε₁ : t₁ ≫ s₁ ≅ 𝟙 Y) (η₂ : 𝟙 Y ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 W)
    (hT₁₂ : (compUnit₂ η₁ η₂).hom ▷ (s₁ ≫ s₂) ≫ (α_ _ _ _).hom ≫ (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).hom =
      (λ_ (s₁ ≫ s₂)).hom ≫ (ρ_ (s₁ ≫ s₂)).inv)
    {g : X ⟶ W} {g' : W ⟶ X} (ηg : 𝟙 X ≅ g ≫ g') (εg : g' ≫ g ≅ 𝟙 W)
    (hTg : g' ◁ ηg.hom ⊗≫ εg.hom ▷ g' = (ρ_ g').hom ≫ (λ_ g').inv) (Γ : s₁ ≫ s₂ ≅ g) :
    vmate (compCounit₂ ε₁ ε₂) ηg (ρ_ (s₁ ≫ s₂) ≪≫ Γ ≪≫ (λ_ g).symm) =
      ρ_ (t₂ ≫ t₁) ≪≫ varTgtLast η₁ (varSrcFirst εg (varTgtLast η₂ Γ.symm)) ≪≫ (λ_ g').symm := by
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (t₂ ≫ t₁) ≫ g ≅ 𝟙 W, Θ.hom = (t₂ ≫ t₁) ◁ Γ.inv ≫ (compCounit₂ ε₁ ε₂).hom :=
    ⟨whiskerLeftIso (t₂ ≫ t₁) Γ.symm ≪≫ compCounit₂ ε₁ ε₂, rfl⟩
  have hΓ : Γ.inv = (λ_ g).inv ≫ (compUnit₂ η₁ η₂).hom ▷ g ≫ (α_ _ _ _).hom ≫ (s₁ ≫ s₂) ◁ Θ.hom ≫
      (ρ_ (s₁ ≫ s₂)).hom := by
    rw [hΘ]
    calc Γ.inv = Γ.inv ≫ 𝟙 _ ⊗≫ ((λ_ (s₁ ≫ s₂)).hom ≫ (ρ_ (s₁ ≫ s₂)).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = Γ.inv ≫ 𝟙 _ ⊗≫ ((compUnit₂ η₁ η₂).hom ▷ (s₁ ≫ s₂) ≫ (α_ _ _ _).hom ≫
            (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).hom) ⊗≫ 𝟙 _ := by
          rw [hT₁₂]
      _ = 𝟙 _ ⊗≫ (𝟙 X ◁ Γ.inv ≫ (compUnit₂ η₁ η₂).hom ▷ (s₁ ≫ s₂)) ⊗≫ (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).hom ⊗≫
          𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ ((compUnit₂ η₁ η₂).hom ▷ g ≫ ((s₁ ≫ s₂) ≫ (t₂ ≫ t₁)) ◁ Γ.inv) ⊗≫
          (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicategory
  have hEH := whiskerLeft_eq_whiskerRight_of_iso_id Θ
  have hcu : (compUnit₂ η₁ η₂).hom =
      η₁.hom ≫ s₁ ◁ ((λ_ t₁).inv ≫ η₂.hom ▷ t₁ ≫ (α_ s₂ t₂ t₁).hom) ≫ (α_ s₁ s₂ (t₂ ≫ t₁)).inv := by
    simp [compUnit₂]
  symm
  apply eq_vmate_of_whiskerRight _ _ εg hTg
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, varTgtLast, varSrcFirst, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫ g' ◁ (Γ.inv ▷ (t₂ ≫ t₁ ≫ g)) ⊗≫
          g' ◁ (s₁ ◁ (η₂.inv ▷ (t₁ ≫ g))) ⊗≫ g' ◁ (η₁.inv ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫ g' ◁ ((compUnit₂ η₁ η₂).hom ▷ (g ≫ t₂ ≫ t₁ ≫ g)) ⊗≫
          g' ◁ ((s₁ ≫ s₂) ◁ (Θ.hom ▷ ((t₂ ≫ t₁) ≫ g) ≫ (λ_ ((t₂ ≫ t₁) ≫ g)).hom)) ⊗≫
          g' ◁ (s₁ ◁ (η₂.inv ▷ (t₁ ≫ g))) ⊗≫ g' ◁ (η₁.inv ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [hΓ]; bicategory
    _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫ g' ◁ ((compUnit₂ η₁ η₂).hom ▷ (g ≫ t₂ ≫ t₁ ≫ g)) ⊗≫
          g' ◁ ((s₁ ≫ s₂) ◁ (((t₂ ≫ t₁) ≫ g) ◁ Θ.hom ≫ (ρ_ ((t₂ ≫ t₁) ≫ g)).hom)) ⊗≫
          g' ◁ (s₁ ◁ (η₂.inv ▷ (t₁ ≫ g))) ⊗≫ g' ◁ (η₁.inv ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [← hEH]
    _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫
          g' ◁ ((compUnit₂ η₁ η₂).hom ▷ (g ≫ ((t₂ ≫ t₁) ≫ g)) ≫ ((s₁ ≫ s₂) ≫ (t₂ ≫ t₁)) ◁ (g ◁ Θ.hom)) ⊗≫
          g' ◁ (s₁ ◁ (η₂.inv ▷ (t₁ ≫ g))) ⊗≫ g' ◁ (η₁.inv ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫
          g' ◁ (𝟙 X ◁ (g ◁ Θ.hom) ≫ (compUnit₂ η₁ η₂).hom ▷ (g ≫ 𝟙 W)) ⊗≫
          g' ◁ (s₁ ◁ (η₂.inv ▷ (t₁ ≫ g))) ⊗≫ g' ◁ (η₁.inv ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫ (g' ≫ g) ◁ Θ.hom ⊗≫ g' ◁ (η₁.hom ▷ g) ⊗≫
          g' ◁ (s₁ ◁ ((η₂.hom ≫ η₂.inv) ▷ (t₁ ≫ g))) ⊗≫ g' ◁ (η₁.inv ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [hcu]; bicategory
    _ = 𝟙 _ ⊗≫ εg.inv ▷ (t₂ ≫ t₁ ≫ g) ⊗≫ (g' ≫ g) ◁ Θ.hom ⊗≫ g' ◁ ((η₁.hom ≫ η₁.inv) ▷ g) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [η₂.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ (εg.inv ▷ ((t₂ ≫ t₁) ≫ g) ≫ (g' ≫ g) ◁ Θ.hom) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [η₁.hom_inv_id, id_whiskerRight, whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 W ◁ Θ.hom ≫ εg.inv ▷ 𝟙 W) ⊗≫ εg.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Θ.hom ⊗≫ (εg.inv ≫ εg.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [εg.inv_hom_id, hΘ]; bicategory

/-- (G9) The full reversal along a composite counit is the iterated single reversal (`vmate_compCounit₂_eq_varTgtLast`). -/
theorem fullMate_compCounit₂_eq_varTgtLast {X Y W : C} {s₁ : X ⟶ Y} {t₁ : Y ⟶ X} {s₂ : Y ⟶ W} {t₂ : W ⟶ Y}
    (η₁ : 𝟙 X ≅ s₁ ≫ t₁) (ε₁ : t₁ ≫ s₁ ≅ 𝟙 Y) (η₂ : 𝟙 Y ≅ s₂ ≫ t₂) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 W)
    (hT₁₂ : (compUnit₂ η₁ η₂).hom ▷ (s₁ ≫ s₂) ≫ (α_ _ _ _).hom ≫ (s₁ ≫ s₂) ◁ (compCounit₂ ε₁ ε₂).hom =
      (λ_ (s₁ ≫ s₂)).hom ≫ (ρ_ (s₁ ≫ s₂)).inv)
    {g : X ⟶ W} {g' : W ⟶ X} (ηg : 𝟙 X ≅ g ≫ g') (εg : g' ≫ g ≅ 𝟙 W)
    (hTg : g' ◁ ηg.hom ⊗≫ εg.hom ▷ g' = (ρ_ g').hom ≫ (λ_ g').inv) (Γ : s₁ ≫ s₂ ≅ g) :
    fullMate (compCounit₂ ε₁ ε₂) ηg Γ = varTgtLast η₁ (varSrcFirst εg (varTgtLast η₂ Γ.symm)) := by
  rw [fullMate_eq_vmate, vmate_compCounit₂_eq_varTgtLast η₁ ε₁ η₂ ε₂ hT₁₂ ηg εg hTg Γ]
  ext
  simp

end VerticalMate

end MonoidalBicategory

end Cattrace
