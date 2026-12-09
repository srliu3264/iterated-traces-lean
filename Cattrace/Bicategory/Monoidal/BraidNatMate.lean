import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.VerticalMate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates

/-!
# The braiding's pseudonaturality at an adjoint inverse is a vertical mate

DAG node `lem_braidnat_mate`. Let `B` be a braided monoidal bicategory (`BraidedMonoidalBicategoryHexStruct`; no axiom is
used) and `e ⊣ e'` an adjoint equivalence of 1-cells `e : Y ⟶ Y'`, `e' : Y' ⟶ Y` with unit `ηe`, counit `εe` and the left
triangle identity. The pseudonaturality 2-cell of the braiding `b_{Z,−}` at `e'`,
`braidNat (𝟙 Z) e' : (U_Z ⊗ e') ⊙ b_{Z,Y'} ≅ b_{Z,Y} ⊙ (e' ⊗ U_Z)`, is the **vertical mate** (`Cattrace.VerticalMate.vmate`)
of the 2-cell at `e`, `braidNat (𝟙 Z) e : (U_Z ⊗ e) ⊙ b_{Z,Y} ≅ b_{Z,Y'} ⊙ (e ⊗ U_Z)`, along the whiskered adjoint
equivalences `U_Z ⊗ e ⊣ U_Z ⊗ e'` (counit `whiskerLeftEquivCounit Z εe`) and `e ⊗ U_Z ⊣ e' ⊗ U_Z` (unit
`whiskerRightEquivUnit ηe Z`): `braidNat_inv_eq_vmate`. The proof is the pseudonaturality of `b` at the counit `εe`
(`braidNat_natural`), split by `braidNat_split'` into the pasting of the two squares, and read as the counit pasting identity
`braidNat_counit_paste`; `eq_vmate_of_whiskerRight` then identifies the mate.

With it the two statements about the braiding at the left unitor are mates of each other: `braidNat_lunitInv_eq_vmate`
(`b_{(U_Z, L•_T)}` is the mate of `b_{(U_Z, L_T)}`) and `braidNat_lunit_eq_vmate` (the other direction). The vertical mate
is injective (`vmate_injective`, from `whiskerLeft_injective_of_counit` and `whiskerRight_injective_of_counit`), so either
of `lem_braiding_naturality_lunit` and `lem_braiding_naturality_lunit_inv` follows from the other once the written-out
cells `braidNatLunitSplit` and `braidNatLunitInvSplit` are shown to be mates; that de-mating, letter by letter, is done in
`Cattrace.Bicategory.Monoidal.BraidingNatLunit`. `braidNat_comp'` and `braidNat_split'` are `braidNat_comp` and
`braidNat_split` re-proved under the hexagon structure alone (their landed versions assume the full
`BraidedMonoidalBicategory`).

The generic de-mating tools used there are stated here over any bicategory: `zigzag_inv_of_left_triangle` (the inverse
zigzag), `demate_counit_form` (a de-mating in the `Φ` shape of `middleTwoUnitorRev'_demate` read in counit form),
`counit_form_inv`, and the two **pasting reductions** `paste_reduce_letter`, `paste_reduce_square`: a Split letter
`S : p₀ ⟶ N ≫ p₁` (resp. a square `S : p₀ ≫ W ⟶ N ≫ p₁`) and its mate `I : p₀' ≫ N ⟶ p₁'` (resp. `⟶ W ≫ p₁'`), de-mated
in counit form, peel off a pasting identity of the shape "square pasted with its mate and closed by the counits".
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- The inverse zigzag of an adjoint equivalence from its left triangle. -/
theorem zigzag_inv_of_left_triangle {a b : C} {s : a ⟶ b} {t : b ⟶ a} (η : 𝟙 a ≅ s ≫ t) (ε : t ≫ s ≅ 𝟙 b)
    (tri : η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom = (λ_ s).hom ≫ (ρ_ s).inv) :
    s ◁ ε.inv ≫ (α_ s t s).inv ≫ η.inv ▷ s = (ρ_ s).hom ≫ (λ_ s).inv := by
  rw [← cancel_epi (η.hom ▷ s ≫ (α_ s t s).hom ≫ s ◁ ε.hom)]
  conv_rhs => rw [tri]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

/-- **Φ-shape ⟹ counit form.** If `D : r ≫ q ⟶ p` is the de-mating of `θ : p' ≫ r ⟶ q'` through the unit of `p` and the
counit of `q` (the shape of `middleTwoUnitorRev'_demate`), then `p' ◁ D` closed by the counit of `p` is `θ ▷ q` closed by
the counit of `q`. -/
theorem demate_counit_form {X Y W : C} {p : X ⟶ Y} {p' : Y ⟶ X} (ηp : 𝟙 X ≅ p ≫ p') (εp : p' ≫ p ≅ 𝟙 Y)
    (triR : p' ◁ ηp.hom ≫ (α_ p' p p').inv ≫ εp.hom ▷ p' = (ρ_ p').hom ≫ (λ_ p').inv)
    {r : X ⟶ W} {q : W ⟶ Y} {q' : Y ⟶ W} (εq : q' ≫ q ≅ 𝟙 Y) (θ : p' ≫ r ⟶ q') (D : r ≫ q ⟶ p)
    (h : (λ_ (r ≫ q)).inv ≫ ηp.hom ▷ (r ≫ q) ≫ (α_ p p' (r ≫ q)).hom ≫
      p ◁ ((α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom) ≫ (ρ_ p).hom = D) :
    p' ◁ D ≫ εp.hom = (α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom := by
  rw [← h]
  calc _ = 𝟙 _ ⊗≫ (p' ◁ ηp.hom) ▷ (r ≫ q) ⊗≫
          ((p' ≫ p) ◁ ((α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom) ≫ εp.hom ▷ 𝟙 Y) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (p' ◁ ηp.hom) ▷ (r ≫ q) ⊗≫
          (εp.hom ▷ (p' ≫ r ≫ q) ≫ 𝟙 Y ◁ ((α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (p' ◁ ηp.hom ≫ (α_ p' p p').inv ≫ εp.hom ▷ p') ▷ (r ≫ q) ⊗≫
          ((α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom) := by
        bicategory
    _ = _ := by rw [triR]; bicategory

/-- The counit form, read with the inverse letter `S = D⁻¹` on the `p`-side. -/
theorem counit_form_inv {X Y W : C} {p : X ⟶ Y} {p' : Y ⟶ X} (εp : p' ≫ p ≅ 𝟙 Y)
    {r : X ⟶ W} {q : W ⟶ Y} {q' : Y ⟶ W} (εq : q' ≫ q ≅ 𝟙 Y) (θ : p' ≫ r ⟶ q') {D : r ≫ q ⟶ p} {S : p ⟶ r ≫ q}
    (hSD : S ≫ D = 𝟙 p) (h : p' ◁ D ≫ εp.hom = (α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom) :
    p' ◁ S ≫ (α_ p' r q).inv ≫ θ ▷ q ≫ εq.hom = εp.hom := by
  rw [← h, ← whiskerLeft_comp_assoc, hSD, whiskerLeft_id, Category.id_comp]

/-- **The pasting reduction, letter shape.** A Split letter `S : p₀ ⟶ N ≫ p₁` and its mate `I : p₀' ≫ N ⟶ p₁'`, de-mated in
counit form (`hF`), peel off the pasting: the pasting identity for the tail (`hP`, with the counit of `p₁`) gives the pasting
identity for the whole (with the counit of `p₀`). -/
theorem paste_reduce_letter {A A' Bo D E : C} {p₀ : A ⟶ Bo} {p₀' : Bo ⟶ A} {ε₀ : p₀' ≫ p₀ ⟶ 𝟙 Bo}
    {N : A ⟶ A'} {p₁ : A' ⟶ Bo} {p₁' : Bo ⟶ A'} {ε₁ : p₁' ≫ p₁ ⟶ 𝟙 Bo} {S : p₀ ⟶ N ≫ p₁} {I : p₀' ≫ N ⟶ p₁'}
    (hF : p₀' ◁ S ≫ (α_ p₀' N p₁).inv ≫ I ▷ p₁ ≫ ε₁ = ε₀)
    {W : Bo ⟶ D} {K' : A' ⟶ E} {y : E ⟶ D} {y' : D ⟶ E} {εy : y' ≫ y ⟶ 𝟙 D}
    {σ' : p₁ ≫ W ⟶ K' ≫ y} {ι' : p₁' ≫ K' ⟶ W ≫ y'}
    (hP : (α_ p₁' p₁ W).hom ≫ p₁' ◁ σ' ≫ (α_ p₁' K' y).inv ≫ ι' ▷ y ≫ (α_ W y' y).hom ≫ W ◁ εy ≫ (ρ_ W).hom =
      ε₁ ▷ W ≫ (λ_ W).hom) :
    (α_ p₀' p₀ W).hom ≫ p₀' ◁ (S ▷ W ≫ (α_ N p₁ W).hom ≫ N ◁ σ' ≫ (α_ N K' y).inv) ≫
        (α_ p₀' (N ≫ K') y).inv ≫ ((α_ p₀' N K').inv ≫ I ▷ K' ≫ ι') ▷ y ≫ (α_ W y' y).hom ≫ W ◁ εy ≫ (ρ_ W).hom =
      ε₀ ▷ W ≫ (λ_ W).hom := by
  calc _ = 𝟙 _ ⊗≫ (p₀' ◁ S) ▷ W ⊗≫ ((p₀' ≫ N) ◁ σ' ≫ I ▷ (K' ≫ y)) ⊗≫ ι' ▷ y ⊗≫ W ◁ εy ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (p₀' ◁ S) ▷ W ⊗≫ (I ▷ (p₁ ≫ W) ≫ p₁' ◁ σ') ⊗≫ ι' ▷ y ⊗≫ W ◁ εy ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (p₀' ◁ S ≫ (α_ p₀' N p₁).inv ≫ I ▷ p₁) ▷ W ⊗≫
          ((α_ p₁' p₁ W).hom ≫ p₁' ◁ σ' ≫ (α_ p₁' K' y).inv ≫ ι' ▷ y ≫ (α_ W y' y).hom ≫ W ◁ εy ≫ (ρ_ W).hom) := by
        bicategory
    _ = 𝟙 _ ⊗≫ (p₀' ◁ S ≫ (α_ p₀' N p₁).inv ≫ I ▷ p₁ ≫ ε₁) ▷ W ⊗≫ 𝟙 _ := by
        rw [hP]; bicategory
    _ = _ := by rw [hF]; bicategory

/-- **The pasting reduction, square shape.** A Split square `S : p₀ ≫ W ⟶ N ≫ p₁` and its mate `I : p₀' ≫ N ⟶ W ≫ p₁'`
(`hF`, the counit moving from the left of `W` to its right) peel off the pasting; the tail is in letter shape (`hP`). -/
theorem paste_reduce_square {A A' Bo D E : C} {p₀ : A ⟶ Bo} {p₀' : Bo ⟶ A} {ε₀ : p₀' ≫ p₀ ⟶ 𝟙 Bo} {W : Bo ⟶ D}
    {N : A ⟶ A'} {p₁ : A' ⟶ D} {p₁' : D ⟶ A'} {ε₁ : p₁' ≫ p₁ ⟶ 𝟙 D} {S : p₀ ≫ W ⟶ N ≫ p₁} {I : p₀' ≫ N ⟶ W ≫ p₁'}
    (hF : p₀' ◁ S ≫ (α_ p₀' N p₁).inv ≫ I ▷ p₁ ≫ (α_ W p₁' p₁).hom ≫ W ◁ ε₁ ≫ (ρ_ W).hom =
      (α_ p₀' p₀ W).inv ≫ ε₀ ▷ W ≫ (λ_ W).hom)
    {K' : A' ⟶ E} {y : E ⟶ D} {y' : D ⟶ E} {εy : y' ≫ y ⟶ 𝟙 D} {σ' : p₁ ⟶ K' ≫ y} {ι' : p₁' ≫ K' ⟶ y'}
    (hP : p₁' ◁ σ' ≫ (α_ p₁' K' y).inv ≫ ι' ▷ y ≫ εy = ε₁) :
    (α_ p₀' p₀ W).hom ≫ p₀' ◁ (S ≫ N ◁ σ' ≫ (α_ N K' y).inv) ≫ (α_ p₀' (N ≫ K') y).inv ≫
        ((α_ p₀' N K').inv ≫ I ▷ K' ≫ (α_ W p₁' K').hom ≫ W ◁ ι') ▷ y ≫ (α_ W y' y).hom ≫ W ◁ εy ≫ (ρ_ W).hom =
      ε₀ ▷ W ≫ (λ_ W).hom := by
  calc _ = 𝟙 _ ⊗≫ p₀' ◁ S ⊗≫ ((p₀' ≫ N) ◁ σ' ≫ I ▷ (K' ≫ y)) ⊗≫ W ◁ (ι' ▷ y) ⊗≫ W ◁ εy ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ p₀' ◁ S ⊗≫ (I ▷ p₁ ≫ (W ≫ p₁') ◁ σ') ⊗≫ W ◁ (ι' ▷ y) ⊗≫ W ◁ εy ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (p₀' ◁ S ≫ (α_ p₀' N p₁).inv ≫ I ▷ p₁ ≫ (α_ W p₁' p₁).hom) ⊗≫
          W ◁ (p₁' ◁ σ' ≫ (α_ p₁' K' y).inv ≫ ι' ▷ y ≫ εy) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (p₀' ◁ S ≫ (α_ p₀' N p₁).inv ≫ I ▷ p₁ ≫ (α_ W p₁' p₁).hom ≫ W ◁ ε₁ ≫ (ρ_ W).hom) ⊗≫ 𝟙 _ := by
        rw [hP]; bicategory
    _ = _ := by rw [hF]; bicategory


open MonoidalBicategory

/-- Whiskering on the right by an adjoint equivalence 1-cell is injective on 2-cells (from its counit). -/
theorem whiskerRight_injective_of_counit {X Y W : C} {y : X ⟶ Y} {y' : Y ⟶ X} (ε : y' ≫ y ≅ 𝟙 Y) {g h : W ⟶ Y}
    {θ₁ θ₂ : g ⟶ h} (H : θ₁ ▷ y' = θ₂ ▷ y') : θ₁ = θ₂ := by
  have H2 : θ₁ ▷ (y' ≫ y) = θ₂ ▷ (y' ≫ y) := by
    rw [whiskerRight_comp, whiskerRight_comp, H]
  have H3 : θ₁ ▷ 𝟙 Y = θ₂ ▷ 𝟙 Y := by
    rw [← cancel_epi (g ◁ ε.hom), whisker_exchange, whisker_exchange, H2]
  rw [← cancel_epi (ρ_ g).hom, ← rightUnitor_naturality, ← rightUnitor_naturality, H3]

/-- The vertical mate is injective. -/
theorem vmate_injective {P P' R S : C} {e : P ⟶ P'} {e' : P' ⟶ P} (ε : e' ≫ e ≅ 𝟙 P') (ηe : 𝟙 P ≅ e ≫ e')
    {y : S ⟶ R} {y' : R ⟶ S} (η : 𝟙 S ≅ y ≫ y') (εy : y' ≫ y ≅ 𝟙 R) {s : P' ⟶ R} {t : P ⟶ S}
    {n₁ n₂ : e ≫ s ≅ t ≫ y} (H : vmate ε η n₁ = vmate ε η n₂) : n₁ = n₂ := by
  have H' := congrArg Iso.hom H
  rw [vmate_hom, vmate_hom] at H'
  simp only [comp_whiskerRight] at H'
  have H2 : (e' ◁ n₁.inv) ▷ y' = (e' ◁ n₂.inv) ▷ y' := by
    have := H'
    rw [← cancel_epi ((ρ_ _).inv ≫ (e' ≫ t) ◁ η.hom ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ y'),
      ← cancel_mono ((α_ _ _ _).inv ▷ y' ≫ ε.hom ▷ s ▷ y' ≫ (λ_ s).hom ▷ y')]
    simpa only [Category.assoc] using this
  have H3 : e' ◁ n₁.inv = e' ◁ n₂.inv := whiskerRight_injective_of_counit εy H2
  have H4 : n₁.inv = n₂.inv := whiskerLeft_injective_of_counit ηe.symm H3
  exact Iso.ext (by rw [← cancel_mono n₁.inv, Iso.hom_inv_id, H4, Iso.hom_inv_id])

end Generic

namespace BraidedMonoidalBicategory

open MonoidalBicategory

/-- `braidNat_comp` under the hexagon structure only (its proof uses only the pseudonatural transformation `b`); the landed
`SlotRemovalSteps.braidNat_comp` assumes the full `BraidedMonoidalBicategory`. -/
theorem braidNat_comp' {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]
    {X X' X'' Y Y' Y'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (h : Y ⟶ Y') (k : Y' ⟶ Y'') :
    braidNat (f ≫ g) (h ≫ k) =
      whiskerRightIso ((tensorFun B).mapComp (f ×ₘ h) (g ×ₘ k)) (braid X'' Y'') ≪≫
        squarePaste (braidNat f h) (braidNat g k) ≪≫
        whiskerLeftIso (braid X Y) ((tensorFun B).mapComp (h ×ₘ f) (k ×ₘ g)).symm := by
  have hc := (braidEquiv B).hom.naturality_comp (f ×ₘ h) (g ×ₘ k)
  simp only [Pseudofunctor.comp_mapComp] at hc
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.swap B B).toPseudofunctor.mapComp (f ×ₘ h) (g ×ₘ k)) =
      Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at hc
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp] at hc
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom]
  rw [← cancel_mono (braid X Y ◁ ((tensorFun B).mapComp (h ×ₘ f) (k ×ₘ g)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hc

/-- `braidNat_split` under the hexagon structure only; the landed `HandStage.braidNat_split` assumes the full
`BraidedMonoidalBicategory`. -/
theorem braidNat_split' {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]
    {X X' X'' Y Y' Y'' : B} {P : X ⟶ X''} {p₁ : X ⟶ X'} {p₂ : X' ⟶ X''} {T : Y ⟶ Y''}
    {t₁ : Y ⟶ Y'} {t₂ : Y' ⟶ Y''} (cs : P ≅ p₁ ≫ p₂) (ct : T ≅ t₁ ≫ t₂) :
    braidNat P T =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod cs ct) ≪≫ (tensorFun B).mapComp (p₁ ×ₘ t₁) (p₂ ×ₘ t₂))
          (braid X'' Y'') ≪≫
        squarePaste (braidNat p₁ t₁) (braidNat p₂ t₂) ≪≫
        whiskerLeftIso (braid X Y)
          ((tensorFun B).map₂Iso (Iso.prod ct cs) ≪≫ (tensorFun B).mapComp (t₁ ×ₘ p₁) (t₂ ×ₘ p₂)).symm := by
  have hn := braidNat_natural cs.hom ct.hom
  rw [braidNat_comp'] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (braid _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod ct cs)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hn.symm

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

/-- **The counit compatibility of the braiding's squares at an adjoint pair**: `b_{(U_Z, e')}` pasted with `b_{(U_Z, e)}`
and closed by the whiskered counit `(e' ⊗ U_Z) ⊙ (e ⊗ U_Z) ≅ U` is the whiskered counit `(U_Z ⊗ e') ⊙ (U_Z ⊗ e) ≅ U`
(the naturality of `b` at `ε`, `braidNat_split'` and `braidNat_id_id_hom`). -/
theorem braidNat_counit_paste (Z : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (εe : e' ≫ e ≅ 𝟙 Y') :
    (squarePaste (braidNat (𝟙 Z) e') (braidNat (𝟙 Z) e)).hom ≫ braid Z Y' ◁ (whiskerRightEquivCounit εe Z).hom =
      (whiskerLeftEquivCounit Z εe).hom ▷ braid Z Y' ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h1 := braidNat_split' (λ_ (𝟙 Z)).symm (Iso.refl (e' ≫ e))
  have h2 := braidNat_natural (𝟙 (𝟙 Z)) εe.hom
  have h4 := braidNat_id_id_hom Z Y'
  rw [h1] at h2
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp] at h2
  simp only [whiskerLeftEquivCounit, whiskerRightEquivCounit, tensorLeftComp, tensorRightComp, Iso.trans_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  have hl1 : (tensorFun B).map₂ (a := (Z, Y')) (b := (Z, Y')) ((λ_ (𝟙 Z)).inv ×ₘ 𝟙 (e' ≫ e)) =
      ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)) (Iso.refl (e' ≫ e)))).inv := rfl
  have hl2 : (tensorFun B).map₂ (a := (Z, Y')) (b := (Z, Y')) ((λ_ (𝟙 Z)).hom ×ₘ 𝟙 (e' ≫ e)) =
      ((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)) (Iso.refl (e' ≫ e)))).hom := rfl
  rw [hl1] at h2
  rw [hl2, ← cancel_epi (((tensorFun B).map₂Iso (Iso.prod (λ_ (𝟙 Z)) (Iso.refl (e' ≫ e)))).inv ▷ braid Z Y' ≫
    ((tensorFun B).mapComp (𝟙 Z ×ₘ e') (𝟙 Z ×ₘ e)).hom ▷ braid Z Y')]
  simp only [Category.assoc]
  rw [reassoc_of% h2.symm, h4]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom,
    Category.comp_id]

/-- The generic mate lemma: `b_{(U_Z, e')}` for the adjoint inverse `e'` of `e` is the vertical mate of `b_{(U_Z, e)}` along
the whiskered equivalences (`eq_vmate_of_whiskerRight` with `braidNat_counit_paste`). -/
theorem braidNat_inv_eq_vmate (Z : B) {Y Y' : B} {e : Y ⟶ Y'} {e' : Y' ⟶ Y} (ηe : 𝟙 Y ≅ e ≫ e')
    (εe : e' ≫ e ≅ 𝟙 Y') (tri : ηe.hom ▷ e ≫ (α_ e e' e).hom ≫ e ◁ εe.hom = (λ_ e).hom ≫ (ρ_ e).inv) :
    braidNat (𝟙 Z) e' =
      vmate (whiskerLeftEquivCounit Z εe) (whiskerRightEquivUnit ηe Z) (braidNat (𝟙 Z) e) := by
  apply eq_vmate_of_whiskerRight (whiskerLeftEquivCounit Z εe) (whiskerRightEquivUnit ηe Z)
    (whiskerRightEquivCounit εe Z)
  · exact (adjOfTriangle (whiskerRightEquivUnit ηe Z) (whiskerRightEquivCounit εe Z)
      (whiskerRightEquiv_left_triangle ηe εe tri Z)).right_triangle
  · have H := braidNat_counit_paste Z εe
    rw [squarePaste_hom] at H
    simp only [Category.assoc] at H
    rw [← cancel_epi ((α_ _ _ _).hom ≫ (𝟙 Z ⊗ₘ e') ◁ (braidNat (𝟙 Z) e).hom ≫ (α_ _ _ _).inv)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
    exact H

/-- `b_{(U_Z, L•_T)}` is the vertical mate of `b_{(U_Z, L_T)}` along `U_Z ⊗ L_T ⊣ U_Z ⊗ L•_T` and `L_T ⊗ U_Z ⊣ L•_T ⊗ U_Z`. -/
theorem braidNat_lunitInv_eq_vmate (Z T : B) :
    braidNat (𝟙 Z) (lunitInv T) =
      vmate (whiskerLeftEquivCounit Z (lunitCounit T)) (whiskerRightEquivUnit (lunitUnit T) Z)
        (braidNat (𝟙 Z) (lunit T)) :=
  braidNat_inv_eq_vmate Z (lunitUnit T) (lunitCounit T) (lunit_left_triangle T)

/-- `b_{(U_Z, L_T)}` is the vertical mate of `b_{(U_Z, L•_T)}` along `U_Z ⊗ L•_T ⊣ U_Z ⊗ L_T` (counit `(η^L)⁻¹`) and
`L•_T ⊗ U_Z ⊣ L_T ⊗ U_Z` (unit `(ε^L)⁻¹`): the other direction of `braidNat_lunitInv_eq_vmate`. -/
theorem braidNat_lunit_eq_vmate (Z T : B) :
    braidNat (𝟙 Z) (lunit T) =
      vmate (whiskerLeftEquivCounit Z (lunitUnit T).symm) (whiskerRightEquivUnit (lunitCounit T).symm Z)
        (braidNat (𝟙 Z) (lunitInv T)) := by
  apply braidNat_inv_eq_vmate Z (lunitCounit T).symm (lunitUnit T).symm
  have h : lunitInv T ◁ (lunitUnit T).hom ≫ (α_ _ _ _).inv ≫ (lunitCounit T).hom ▷ lunitInv T =
      (ρ_ (lunitInv T)).hom ≫ (λ_ (lunitInv T)).inv := ((lunitEquiv B).app T).adj.right_triangle_explicit
  simp only [Iso.symm_hom]
  rw [← cancel_epi (lunitInv T ◁ (lunitUnit T).hom ≫ (α_ _ _ _).inv ≫ (lunitCounit T).hom ▷ lunitInv T)]
  conv_rhs => rw [h]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv, Iso.hom_inv_id]

end BraidedMonoidalBicategory

end Cattrace
