import Cattrace.Bicategory.Monoidal.Weak.SyllepsisAdjointEquivalence
import Cattrace.Bicategory.VerticalMate

/-!
# ν-compatibility of a conjugation pair is a mate identity

DAG node `lem_syllepsis_compat_iff_vmate_weak` (regions 1–2 of the direct route for `lem_cyclic_shift_braiding_syllepsis_compat` and
its mirror; G1 hand CS, 2026-11-17). Over a symmetric monoidal bicategory in the FULLY WEAK sense (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`def_symmetric_monoidal_bicategory_weak`; Stay, `literature/stay-compact-closed-bicategories/src/ccb.tex`: braiding 1119-1121, syllepsis
1942-1954, symmetry axiom 2088-2126), for 0-cells `X, Y, X', Y'`, 1-cells `A : Y ⊗ X → Y' ⊗ X'`, `A' : X ⊗ Y → X' ⊗ Y'` and invertible
2-cells `Γ : b_{X,Y} ⊙ A ≅ A' ⊙ b_{X',Y'}`, `Γ' : b_{Y,X} ⊙ A' ≅ A ⊙ b_{Y',X'}` ("`A` and `A'` are conjugate under the two braidings of the pair
`b ⊙ b^{sw}`"), the following are equivalent:

(i) ν-COMPATIBILITY: `(b_{Y,X} ◁ Γ) ; a°⁻¹ ; (Γ' ▷ b_{X',Y'}) ; a° = a°⁻¹ ; (ν_{Y,X} ▷ A) ; l° ; r°⁻¹ ; (A ◁ ν_{Y',X'}⁻¹)`
    as 2-cells `b_{Y,X} ⊙ (b_{X,Y} ⊙ A) ⇒ A ⊙ (b_{Y',X'} ⊙ b_{X',Y'})` — the shape of the CLAIM of `lem_cyclic_shift_braiding_syllepsis_compat`
    (`cyclicShiftBraid_syllepsis_compat`: `(X, Y, X', Y') = (S ⊗ R', R ⊗ S', S' ⊗ S, R' ⊗ R)`, `A = P_{R,S}`, `A' = P_{S,R}`, `Γ = Θ_{R,S}`,
    `Γ' = Θ_{S,R}`), of its mirror (`(S' ⊗ R, R' ⊗ S, R ⊗ R', S ⊗ S')`, the `cyclicShiftMirror` data) and of the three-block residues;
(ii) MATE: `Γ' = vmate ν_{Y,X} ν_{X',Y'}⁻¹ Γ`, the vertical mate of `Γ` (`Cattrace.MonoidalBicategory.vmate`, `Cattrace.Bicategory.VerticalMate`:
    for `n : e ⊙ s ≅ t ⊙ y` with `ε : e' ⊙ e ≅ U`, `η : U ≅ y ⊙ y'`, the square `e' ⊙ t ≅ s ⊙ y'`) along the adjoint equivalences
    `b_{X,Y} ⊣ b_{Y,X}` (counit `ν_{Y,X}`) and `b_{X',Y'} ⊣ b_{Y',X'}` (unit `ν_{X',Y'}⁻¹`) of `lem_syllepsis_adjoint_equivalence_weak`
    (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisAdjointEquivalence`).

* `vmate_of_syllepsis_compat` ((i) ⟹ (ii)): the library's uniqueness criterion `eq_vmate_of_whiskerRight` with the right triangle
  `syllepsis_right_triangle X' Y'`; its hypothesis is (i) rearranged.
* `syllepsis_compat_of_vmate` ((ii) ⟹ (i)): unfold `vmate_hom`; by the interchange law `Γ` meets `Γ⁻¹` and cancels; the left triangle
  `syllepsis_left_triangle X' Y'` (Stay's symmetry axiom at `(X', Y')`) turns `ν_{X',Y'}⁻¹ ▷ b_{X',Y'}` into `b_{X',Y'} ◁ ν_{Y',X'}⁻¹`.
* `syllepsis_compat_iff_vmate`: the two together.
* `MonoidalBicategory.vmate_trans_symm` (generic, any bicategory): the vertical mate of a vertical composite `n₁ ≪≫ n₂.symm` through a
  middle 1-cell `M` (`n₁ : e ⊙ s ≅ M`, `n₂ : t ⊙ y ≅ M`) is the pasting of the two HALF-MATES
  `(e' ◁ (varTgtLast η n₂.symm).symm) ; a°⁻¹ ; ((varSrcFirst ε n₁).symm ▷ y')` — the shape `Θ = Θ_L ≪≫ Θ_R.symm` through `Mid` has
  (region 2 of the node: `vmate(Θ) = (f' ◁ Λ_R) ; a°⁻¹ ; (Λ_L ▷ g')`).

Conventions as in `Cattrace.Bicategory.Monoidal.Weak.Sylleptic` and `Cattrace.Bicategory.VerticalMate`: composition diagrammatic,
`syllepsis X Y : braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y)`; the coherence cells of `B` for `⊙` written `α_`, `λ_`, `ρ_` (only `Bicategory` is open).
Edge checks: `A = A' = 𝟙` with `Γ, Γ'` the unitors: (i) is the symmetry axiom, (ii) the triangle; `X = Y`: nothing degenerates over weak `B`;
quasistrict `B`: both sides casts.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The vertical mate of a vertical composite through a middle 1-cell is the pasting of two half-mates: for `n₁ : e ⊙ s ≅ M` and
`n₂ : t ⊙ y ≅ M`, `vmate ε η (n₁ ≪≫ n₂.symm) = (e' ◁ (varTgtLast η n₂.symm).symm) ; a°⁻¹ ; ((varSrcFirst ε n₁).symm ▷ y')` — the
first factor inserts `η` and applies `n₂` (`t ≅ M ⊙ y'`), the second applies `n₁⁻¹` and `ε` (`e' ⊙ M ≅ s`). By `vmate_hom` and the
coherence of `B` (`bicategory`): both sides are `r°⁻¹ ; ((e' ⊙ t) ◁ η) ; a°⁻¹ ; ((a° ; (e' ◁ n₂) ; (e' ◁ n₁⁻¹) ; a°⁻¹ ; (ε ▷ s) ; l°) ▷ y')` up to
associators. DAG node `lem_syllepsis_compat_iff_vmate_weak` (the region-2 one-liner). -/
theorem vmate_trans_symm {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') {y : S ⟶ R} {y' : R ⟶ S}
    (η : 𝟙 S ≅ y ≫ y') {s : P' ⟶ R} {t : P ⟶ S} {M : P ⟶ R} (n₁ : e ≫ s ≅ M) (n₂ : t ≫ y ≅ M) :
    vmate ε η (n₁ ≪≫ n₂.symm) =
      whiskerLeftIso e' (varTgtLast η n₂.symm).symm ≪≫ (α_ e' M y').symm ≪≫
        whiskerRightIso (varSrcFirst ε n₁).symm y' := by
  ext
  simp only [vmate_hom, varTgtLast, varSrcFirst, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

end MonoidalBicategory

namespace SyllepticMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
variable {X Y X' Y' : B} {A : Y ⊗ X ⟶ Y' ⊗ X'} {A' : X ⊗ Y ⟶ X' ⊗ Y'}

/-- The left triangle `syllepsis_left_triangle X Y` solved for the unit side:
`(ν_{X,Y}⁻¹ ▷ b_{X,Y}) ; a° = l° ; r°⁻¹ ; (b_{X,Y} ◁ ν_{Y,X}⁻¹)` — inserting `b_{X,Y} ⊙ b_{Y,X}` before `b_{X,Y}` by `ν_{X,Y}⁻¹` is inserting
`b_{Y,X} ⊙ b_{X,Y}` after it by `ν_{Y,X}⁻¹` (the form in which `syllepsis_compat_of_vmate` moves the vertical mate's unit past the
trailing braiding). Postcompose with `b_{X,Y} ◁ ν_{Y,X}` and use the triangle. DAG node `lem_syllepsis_compat_iff_vmate_weak`, step 2. -/
theorem syllepsis_left_triangle' (X Y : B) :
    (syllepsis X Y).inv ▷ braid X Y ≫ (α_ (braid X Y) (braid Y X) (braid X Y)).hom =
      (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv ≫ braid X Y ◁ (syllepsis Y X).inv := by
  have hT := syllepsis_left_triangle X Y
  dsimp only [leftZigzag] at hT
  rw [← cancel_mono (braid X Y ◁ (syllepsis Y X).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  rw [← hT]; simp [bicategoricalComp]

/-- (i) ⟹ (ii): if `(Γ, Γ')` is ν-compatible then `Γ'` is the vertical mate of `Γ` along the syllepsis equivalences. Proof: the
uniqueness criterion `eq_vmate_of_whiskerRight ε η εy hT n m h` (`Cattrace.Bicategory.VerticalMate`) with `ε = ν_{Y,X}`, `η = ν_{X',Y'}⁻¹`,
`εy = ν_{Y',X'}`, `hT = syllepsis_right_triangle X' Y'` (the right triangle of `b_{X',Y'} ⊣ b_{Y',X'}`, `lem_syllepsis_adjoint_equivalence_weak`),
`n = Γ`, `m = Γ'`; its hypothesis `Γ' ▷ b_{X',Y'} ; a° ; (A ◁ ν_{Y',X'}) = a° ; (b_{Y,X} ◁ Γ⁻¹) ; a°⁻¹ ; (ν_{Y,X} ▷ A) ; l° ; r°⁻¹` is (i)
with `b_{Y,X} ◁ Γ` moved to the right side and `A ◁ ν_{Y',X'}⁻¹` to the left. DAG node `lem_syllepsis_compat_iff_vmate_weak`, step 1. -/
theorem vmate_of_syllepsis_compat (Γ : braid X Y ≫ A ≅ A' ≫ braid X' Y') (Γ' : braid Y X ≫ A' ≅ A ≫ braid Y' X')
    (h : braid Y X ◁ Γ.hom ≫ (α_ (braid Y X) A' (braid X' Y')).inv ≫ Γ'.hom ▷ braid X' Y' ≫
        (α_ A (braid Y' X') (braid X' Y')).hom =
      (α_ (braid Y X) (braid X Y) A).inv ≫ (syllepsis Y X).hom ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv ≫
        A ◁ (syllepsis Y' X').inv) :
    Γ' = vmate (syllepsis Y X) (syllepsis X' Y').symm Γ := by
  apply eq_vmate_of_whiskerRight (syllepsis Y X) (syllepsis X' Y').symm (syllepsis Y' X')
    (syllepsis_right_triangle X' Y')
  rw [← cancel_epi (braid Y X ◁ Γ.hom ≫ (α_ (braid Y X) A' (braid X' Y')).inv)]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp

/-- (ii) ⟹ (i): if `Γ' = vmate ν_{Y,X} ν_{X',Y'}⁻¹ Γ` then `(Γ, Γ')` is ν-compatible. Proof: unfold `vmate_hom`. The mate inserts
`b_{X',Y'} ⊙ b_{Y',X'}` (by `ν_{X',Y'}⁻¹`) between `A'` and the trailing `b_{X',Y'}` that `Γ` produced, and its `Γ⁻¹` consumes the INSERTED
copy, so `Γ` and `Γ⁻¹` do not meet directly: first the solved left triangle `syllepsis_left_triangle' X' Y'` (Stay's symmetry axiom at
`(X', Y')`) turns the insertion into `(b_{Y,X} ⊙ A' ⊙ b_{X',Y'}) ◁ ν_{Y',X'}⁻¹`, then the interchange law moves that insertion before
`b_{Y,X} ◁ Γ`, `Γ ; Γ⁻¹` cancels, and a second interchange moves `ν_{Y,X} ▷ A` before the insertion, giving the right side. DAG node `lem_syllepsis_compat_iff_vmate_weak`, step 2. -/
theorem syllepsis_compat_of_vmate (Γ : braid X Y ≫ A ≅ A' ≫ braid X' Y') (Γ' : braid Y X ≫ A' ≅ A ≫ braid Y' X')
    (h : Γ' = vmate (syllepsis Y X) (syllepsis X' Y').symm Γ) :
    braid Y X ◁ Γ.hom ≫ (α_ (braid Y X) A' (braid X' Y')).inv ≫ Γ'.hom ▷ braid X' Y' ≫
        (α_ A (braid Y' X') (braid X' Y')).hom =
      (α_ (braid Y X) (braid X Y) A).inv ≫ (syllepsis Y X).hom ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv ≫
        A ◁ (syllepsis Y' X').inv := by
  subst h
  rw [vmate_hom]
  have e1 : (braid Y X ◁ Γ.hom) ▷ 𝟙 (Y' ⊗ X') ≫ (braid Y X ≫ A' ≫ braid X' Y') ◁ (syllepsis Y' X').inv =
      (braid Y X ≫ braid X Y ≫ A) ◁ (syllepsis Y' X').inv ≫
        (braid Y X ◁ Γ.hom) ▷ (braid Y' X' ≫ braid X' Y') :=
    (whisker_exchange _ _).symm
  have e2 : ((braid Y X ≫ braid X Y) ≫ A) ◁ (syllepsis Y' X').inv ≫
        ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y') =
      ((syllepsis Y X).hom ▷ A) ▷ 𝟙 (Y' ⊗ X') ≫ (𝟙 (Y ⊗ X) ≫ A) ◁ (syllepsis Y' X').inv :=
    whisker_exchange _ _
  calc braid Y X ◁ Γ.hom ≫ (α_ (braid Y X) A' (braid X' Y')).inv ≫
        ((ρ_ _).inv ≫ (braid Y X ≫ A') ◁ (syllepsis X' Y').symm.hom ≫ (α_ _ _ _).inv ≫
          ((α_ _ _ _).hom ≫ braid Y X ◁ Γ.inv ≫ (α_ _ _ _).inv ≫ (syllepsis Y X).hom ▷ A ≫ (λ_ A).hom) ▷
            braid Y' X') ▷ braid X' Y' ≫ (α_ A (braid Y' X') (braid X' Y')).hom
      = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫ braid Y X ◁ Γ.hom ⊗≫
          (braid Y X ≫ A') ◁ ((syllepsis X' Y').inv ▷ braid X' Y' ≫
            (α_ (braid X' Y') (braid Y' X') (braid X' Y')).hom) ⊗≫
          (braid Y X ◁ Γ.inv) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫
          ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫ 𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        simp only [Iso.symm_hom]; bicategory
    _ = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫ braid Y X ◁ Γ.hom ⊗≫
          (braid Y X ≫ A') ◁ ((λ_ (braid X' Y')).hom ≫ (ρ_ (braid X' Y')).inv ≫
            braid X' Y' ◁ (syllepsis Y' X').inv) ⊗≫
          (braid Y X ◁ Γ.inv) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫
          ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫ 𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        rw [syllepsis_left_triangle' X' Y']
    _ = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫
          ((braid Y X ◁ Γ.hom) ▷ 𝟙 (Y' ⊗ X') ≫ (braid Y X ≫ A' ≫ braid X' Y') ◁ (syllepsis Y' X').inv) ⊗≫
          (braid Y X ◁ Γ.inv) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫
          ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫ 𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        bicategory
    _ = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫
          ((braid Y X ≫ braid X Y ≫ A) ◁ (syllepsis Y' X').inv ≫
            (braid Y X ◁ Γ.hom) ▷ (braid Y' X' ≫ braid X' Y')) ⊗≫
          (braid Y X ◁ Γ.inv) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫
          ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫ 𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        rw [e1]
    _ = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫ (braid Y X ≫ braid X Y ≫ A) ◁ (syllepsis Y' X').inv ⊗≫
          (braid Y X ◁ (Γ.hom ≫ Γ.inv)) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫
          ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y') ⊗≫ 𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        bicategory
    _ = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫
          (((braid Y X ≫ braid X Y) ≫ A) ◁ (syllepsis Y' X').inv ≫
            ((syllepsis Y X).hom ▷ A) ▷ (braid Y' X' ≫ braid X' Y')) ⊗≫ 𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (braid Y X ≫ braid X Y ≫ A) ⊗≫
          (((syllepsis Y X).hom ▷ A) ▷ 𝟙 (Y' ⊗ X') ≫ (𝟙 (Y ⊗ X) ≫ A) ◁ (syllepsis Y' X').inv) ⊗≫
          𝟙 (A ≫ braid Y' X' ≫ braid X' Y') := by
        rw [e2]
    _ = _ := by
        bicategory


/-- The two together: `(Γ, Γ')` is ν-compatible iff `Γ'` is the vertical mate of `Γ` along the syllepsis equivalences
(`vmate_of_syllepsis_compat`, `syllepsis_compat_of_vmate`). DAG node `lem_syllepsis_compat_iff_vmate_weak`. -/
theorem syllepsis_compat_iff_vmate (Γ : braid X Y ≫ A ≅ A' ≫ braid X' Y') (Γ' : braid Y X ≫ A' ≅ A ≫ braid Y' X') :
    (braid Y X ◁ Γ.hom ≫ (α_ (braid Y X) A' (braid X' Y')).inv ≫ Γ'.hom ▷ braid X' Y' ≫
        (α_ A (braid Y' X') (braid X' Y')).hom =
      (α_ (braid Y X) (braid X Y) A).inv ≫ (syllepsis Y X).hom ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv ≫
        A ◁ (syllepsis Y' X').inv) ↔
    Γ' = vmate (syllepsis Y X) (syllepsis X' Y').symm Γ :=
  ⟨vmate_of_syllepsis_compat Γ Γ', syllepsis_compat_of_vmate Γ Γ'⟩

end SyllepticMonoidalBicategory

end Cattrace
