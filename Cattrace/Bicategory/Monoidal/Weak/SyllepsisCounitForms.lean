import Cattrace.Bicategory.Monoidal.Weak.SyllepsisMateInverse
import Cattrace.Bicategory.Monoidal.Weak.SyllepsisAdjointEquivalence
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.FullMateDemate
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis

/-!
# Stay's sylleptic and symmetry axioms in counit form (the ν-forms): the syllepsis mate kit, part 2

DAG nodes `lem_syllepsis_hex_counit_form` (D4) and `lem_syllepsis_symmetry_counit_form` (D5) of G4 hand SW's (Σ) plan
(`lean/.sandbox/G4/sw_sigma_plan/PLAN.md` §1), the shared bricks of the ν-extraction and ν-match regions of
`lem_three_block_cyclic_shift_compat_weak`, of G1's `lem_syllepsis_unit_left_weak` (SU2's plan) and of G1 hand CS's regions.

Stay states the two sylleptic axioms (`SyllepticMonoidalBicategoryWeak.syllepsis_hexR`, `syllepsis_hexS`,
`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`) with his mate `v = syllepsisMate` and the full reversals `S^•`, `R^•` of the
hexagons; the regions consume the syllepsis in its component form `ν = syllepsis : b_{A,B} ⊙ b_{B,A} ≅ 𝟙`. This module de-mates
the axioms (the (B3)-type un-mating: `fullMate_whiskerRight_demate` and the triangle identities of the composites of adjoint
equivalences the hexagons are built from), over the FULLY WEAK sylleptic class:

* `syllepsis_hexS_counit_form X Y Z`: `ν_{X⊗Y,Z}` in the hexagon frame `hexSSrc X Y Z ⊙ hexRSrc Z X Y ≅ 𝟙`
  (`syllepsisHexSBundle`) equals the hexagon `S_{X,Y,Z}` splitting `b_{X⊗Y,Z}`, the hexagon `R_{Z,X,Y}` splitting `b_{Z,X⊗Y}`, and
  the syllepses of the single strands `ν_{X,Z} ⊗ U_Y`, `U_X ⊗ ν_{Y,Z}` (`syllepsisHexSStrands`) — Stay's axiom (3) in ν-form. Its
  quasistrict ancestor is `syllepsis_tensor_left` (`Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis`, over the quasistrict
  `SyllepticMonoidalBicategory`); the proof is that text over the weak class.
* `syllepsis_hexR_counit_form X Y Z`: the mirror, `ν_{X,Y⊗Z}` in the frame `hexRSrc X Y Z ⊙ hexSSrc Y Z X ≅ 𝟙` (`syllepsisHexRBundle`)
  equals `R_{X,Y,Z}`, `S_{Y,Z,X}` and `U_Y ⊗ ν_{X,Z}`, `ν_{X,Y} ⊗ U_Z` (`syllepsisHexRStrands`) — Stay's axiom (2) in ν-form.
* `syllepsis_symmetry_counit_form W X Y`, `syllepsis_symmetry_counit_form_right X Y W`: Stay's symmetry axiom under `U_W ⊗ −` and
  under `− ⊗ U_W`, in the `whiskerLeftEquivCounit` / `whiskerRightEquivCounit` slot shape; `braid_whiskerLeft_syllepsis_eq`: the
  axiom solved for `b ◁ ν_{Y,X}`; and the mate corollary `syllepsis_symmetry_iff_syllepsisMateInv_eq`: the symmetry equation at
  `(X, Y)` holds iff the mate `v̄_{X,Y}` of the syllepsis is `v_{Y,X}⁻¹` (`Cattrace.Bicategory.Monoidal.Weak.SyllepsisMateInverse`).

Conventions: composition diagrammatic (`f ≫ g` is the paper's `f ⊙ g`), `α_`, `λ_`, `ρ_` the structure cells of `B` for `⊙`,
`◁`, `▷` the whiskerings; `b = braid`, `b• = braidInv`, `η^b = braidUnit`, `ε^b = braidCounit`, `a = assoc`, `a• = assocInv`,
`η^a = assocUnit`, `ε^a = assocCounit`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section AssocTriangles

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The right triangle identity of the associator's adjoint equivalence at `(X, Y, Z)`, explicit:
`(a• ◁ η^a) ; a°⁻¹ ; (ε^a ▷ a•) = r° ; l°⁻¹`. -/
theorem assocEquiv_right_triangle (X Y Z : B) :
    assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv := by
  have h : rightZigzag (assocUnit X Y Z).hom (assocCounit X Y Z).hom =
      (ρ_ (assocInv X Y Z)).hom ≫ (λ_ (assocInv X Y Z)).inv :=
    (Pseudofunctor.AdjEquiv.app (assocEquiv B) (X, Y, Z)).right_triangle_hom
  rw [← h]; simp only [rightZigzag]; bicategory

/-- The inverse of the right triangle of `a`, i.e. the left triangle identity of the inverse adjoint equivalence `a•` with unit
`(ε^a)⁻¹` and counit `(η^a)⁻¹`: `((ε^a)⁻¹ ▷ a•) ; a° ; (a• ◁ (η^a)⁻¹) = l° ; r°⁻¹`. -/
theorem assocEquiv_right_triangle_inv (X Y Z : B) :
    (assocCounit X Y Z).inv ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).inv =
      (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv := by
  rw [← cancel_epi (assocInv X Y Z ◁ (assocUnit X Y Z).hom ≫ (α_ _ _ _).inv ≫ (assocCounit X Y Z).hom ▷ assocInv X Y Z)]
  conv_rhs => rw [assocEquiv_right_triangle]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id]

end AssocTriangles

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section HexagonTargets

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The unit of the target composite `hexRTgt X Y Z = (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z})` of the hexagon `R`, as
`hexRRev X Y Z` uses it: `compUnit₂` of the whiskered and the associator units. -/
abbrev hexRTgtEquivUnit (X Y Z : B) :=
  compUnit₂ (whiskerRightEquivUnit (braidUnit X Y) Z)
    (compUnit₂ (assocUnit Y X Z) (whiskerLeftEquivUnit Y (braidUnit X Z)))

/-- The matching counit of `hexRTgt X Y Z`: `compCounit₂` of the whiskered and the associator counits. -/
abbrev hexRTgtEquivCounit (X Y Z : B) :=
  compCounit₂ (whiskerRightEquivCounit (braidCounit X Y) Z)
    (compCounit₂ (assocCounit Y X Z) (whiskerLeftEquivCounit Y (braidCounit X Z)))

/-- `hexRTgt X Y Z` with `hexRTgtEquivUnit`, `hexRTgtEquivCounit` satisfies the left triangle identity (Mathlib's
`Adjunction.comp` through `compUnit₂_left_triangle`, the whiskered triangles and the triangles of `a` and `b`). -/
theorem hexRTgt_unit_counit_left_triangle (X Y Z : B) :
    (hexRTgtEquivUnit X Y Z).hom ▷ hexRTgt X Y Z ≫ (α_ _ _ _).hom ≫ hexRTgt X Y Z ◁ (hexRTgtEquivCounit X Y Z).hom =
      (λ_ (hexRTgt X Y Z)).hom ≫ (ρ_ (hexRTgt X Y Z)).inv :=
  compUnit₂_left_triangle _ _ _ _
    (whiskerRightEquiv_left_triangle (braidUnit X Y) (braidCounit X Y) (braidEquiv_left_triangle X Y) Z)
    (compUnit₂_left_triangle _ _ _ _ (assoc_left_triangle Y X Z)
      (whiskerLeftEquiv_left_triangle Y (braidUnit X Z) (braidCounit X Z) (braidEquiv_left_triangle X Z)))

/-- The unit of the target composite `hexSTgt X Y Z = (X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y)` of the hexagon `S`, as
`hexSRev X Y Z` uses it: `compUnit₂` of the whiskered units and the inverse counit of `a` (the unit of `a•`). -/
abbrev hexSTgtEquivUnit (X Y Z : B) :=
  compUnit₂ (whiskerLeftEquivUnit X (braidUnit Y Z))
    (compUnit₂ (assocCounit X Z Y).symm (whiskerRightEquivUnit (braidUnit X Z) Y))

/-- The matching counit of `hexSTgt X Y Z`: `compCounit₂` of the whiskered counits and the inverse unit of `a`. -/
abbrev hexSTgtEquivCounit (X Y Z : B) :=
  compCounit₂ (whiskerLeftEquivCounit X (braidCounit Y Z))
    (compCounit₂ (assocUnit X Z Y).symm (whiskerRightEquivCounit (braidCounit X Z) Y))

/-- `hexSTgt X Y Z` with `hexSTgtEquivUnit`, `hexSTgtEquivCounit` satisfies the left triangle identity. -/
theorem hexSTgt_unit_counit_left_triangle (X Y Z : B) :
    (hexSTgtEquivUnit X Y Z).hom ▷ hexSTgt X Y Z ≫ (α_ _ _ _).hom ≫ hexSTgt X Y Z ◁ (hexSTgtEquivCounit X Y Z).hom =
      (λ_ (hexSTgt X Y Z)).hom ≫ (ρ_ (hexSTgt X Y Z)).inv :=
  compUnit₂_left_triangle _ _ _ _
    (whiskerLeftEquiv_left_triangle X (braidUnit Y Z) (braidCounit Y Z) (braidEquiv_left_triangle Y Z))
    (compUnit₂_left_triangle _ _ _ _ (assocEquiv_right_triangle_inv X Z Y)
      (whiskerRightEquiv_left_triangle (braidUnit X Z) (braidCounit X Z) (braidEquiv_left_triangle X Z) Y))

end HexagonTargets

section WhiskeredSyllepsis

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- Stay's `v_{t,Z}` under `U_u ⊗ −` composed with the whiskered counit of `b_{Z,t}` is the whiskered syllepsis
(`syllepsisMate_whiskerRight_braid_trans_counit` inside `⊗`; the weak twin of `whiskerLeftEquivCounit_syllepsisMate`). -/
theorem whiskerLeftEquivCounit_syllepsisMate_weak (u t Z : B) :
    (tensorLeftIso₁₁ u (syllepsisMate t Z)).hom ▷ (𝟙 u ⊗ₘ braid Z t) ≫
        (whiskerLeftEquivCounit u (braidCounit Z t)).hom = (whiskerLeftEquivCounit u (syllepsis t Z)).hom := by
  have hA : (syllepsisMate t Z).hom ▷ braid Z t ≫ (braidCounit Z t).hom = (syllepsis t Z).hom := by
    simpa using congrArg Iso.hom (syllepsisMate_whiskerRight_braid_trans_counit t Z)
  have nat : (tensorFun B).map₂ (𝟙 (𝟙 u) ×ₘ (syllepsisMate t Z).hom) ▷ (𝟙 u ⊗ₘ braid Z t) ≫
      ((tensorFun B).mapComp (𝟙 u ×ₘ braidInv Z t) (𝟙 u ×ₘ braid Z t)).inv =
      ((tensorFun B).mapComp (𝟙 u ×ₘ braid t Z) (𝟙 u ×ₘ braid Z t)).inv ≫
        (tensorFun B).map₂ ((𝟙 (𝟙 u) ×ₘ (syllepsisMate t Z).hom) ▷ (𝟙 u ×ₘ braid Z t)) := by
    rw [(tensorFun B).map₂_whisker_right, Iso.inv_hom_id_assoc]
  simp only [whiskerLeftEquivCounit, tensorLeftComp, tensorLeftIso₁₁, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% nat, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simpa using hA)

/-- Stay's `v_{u,Z}` under `− ⊗ U_t` composed with the whiskered counit of `b_{Z,u}` is the whiskered syllepsis (the weak twin of
`whiskerRightEquivCounit_syllepsisMate`). -/
theorem whiskerRightEquivCounit_syllepsisMate_weak (u t Z : B) :
    (tensorRightIso₁₁ (syllepsisMate u Z) t).hom ▷ (braid Z u ⊗ₘ 𝟙 t) ≫
        (whiskerRightEquivCounit (braidCounit Z u) t).hom = (whiskerRightEquivCounit (syllepsis u Z) t).hom := by
  have hA : (syllepsisMate u Z).hom ▷ braid Z u ≫ (braidCounit Z u).hom = (syllepsis u Z).hom := by
    simpa using congrArg Iso.hom (syllepsisMate_whiskerRight_braid_trans_counit u Z)
  have nat : (tensorFun B).map₂ ((syllepsisMate u Z).hom ×ₘ 𝟙 (𝟙 t)) ▷ (braid Z u ⊗ₘ 𝟙 t) ≫
      ((tensorFun B).mapComp (braidInv Z u ×ₘ 𝟙 t) (braid Z u ×ₘ 𝟙 t)).inv =
      ((tensorFun B).mapComp (braid u Z ×ₘ 𝟙 t) (braid Z u ×ₘ 𝟙 t)).inv ≫
        (tensorFun B).map₂ (((syllepsisMate u Z).hom ×ₘ 𝟙 (𝟙 t)) ▷ (braid Z u ×ₘ 𝟙 t)) := by
    rw [(tensorFun B).map₂_whisker_right, Iso.inv_hom_id_assoc]
  simp only [whiskerRightEquivCounit, tensorRightComp, tensorRightIso₁₁, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [reassoc_of% nat, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simpa using hA) (by simp)

/-- `whiskerLeftEquivCounit_syllepsisMate_weak` as isomorphisms. -/
theorem whiskerLeftEquivCounit_syllepsis_eq_weak (u t Z : B) :
    whiskerLeftEquivCounit u (syllepsis t Z) =
      whiskerRightIso (tensorLeftIso₁₁ u (syllepsisMate t Z)) (𝟙 u ⊗ₘ braid Z t) ≪≫
        whiskerLeftEquivCounit u (braidCounit Z t) :=
  Iso.ext (by simpa using (whiskerLeftEquivCounit_syllepsisMate_weak u t Z).symm)

/-- `whiskerRightEquivCounit_syllepsisMate_weak` as isomorphisms. -/
theorem whiskerRightEquivCounit_syllepsis_eq_weak (u t Z : B) :
    whiskerRightEquivCounit (syllepsis u Z) t =
      whiskerRightIso (tensorRightIso₁₁ (syllepsisMate u Z) t) (braid Z u ⊗ₘ 𝟙 t) ≪≫
        whiskerRightEquivCounit (braidCounit Z u) t :=
  Iso.ext (by simpa using (whiskerRightEquivCounit_syllepsisMate_weak u t Z).symm)

/-- `ν_{X⊗Y,Z}` in the hexagon frame: `hexSSrc X Y Z ⊙ hexRSrc Z X Y = a•_{X,Y,Z} ⊙ b_{X⊗Y,Z} ⊙ a•_{Z,X,Y} ⊙ a_{Z,X,Y} ⊙ b_{Z,X⊗Y} ⊙ a_{X,Y,Z} ≅ 𝟙`,
the counits of the two associators and `ν_{X⊗Y,Z}` in the middle (node `lem_syllepsis_hex_counit_form`, the bundle side of the S-form). -/
def syllepsisHexSBundle (X Y Z : B) : hexSSrc X Y Z ≫ hexRSrc Z X Y ≅ 𝟙 (X ⊗ (Y ⊗ Z)) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (assocCounit Z X Y) (compCounit₂ (syllepsis (X ⊗ Y) Z) (assocCounit X Y Z))

/-- The syllepses of the single strands `X`, `Y` against `Z` in the hexagon frame:
`hexSTgt X Y Z ⊙ hexRTgt Z X Y = (X ⊗ b_{Y,Z}) ⊙ a•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ (b_{Z,X} ⊗ Y) ⊙ a_{X,Z,Y} ⊙ (X ⊗ b_{Z,Y}) ≅ 𝟙`:
`ν_{X,Z} ⊗ U_Y`, the counit of `a_{X,Z,Y}` and `U_X ⊗ ν_{Y,Z}` (the strands side of the S-form). -/
def syllepsisHexSStrands (X Y Z : B) : hexSTgt X Y Z ≫ hexRTgt Z X Y ≅ 𝟙 (X ⊗ (Y ⊗ Z)) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerRightEquivCounit (syllepsis X Z) Y)
      (compCounit₂ (assocCounit X Z Y) (whiskerLeftEquivCounit X (syllepsis Y Z)))

/-- `ν_{X,Y⊗Z}` in the hexagon frame: `hexRSrc X Y Z ⊙ hexSSrc Y Z X = a_{X,Y,Z} ⊙ b_{X,Y⊗Z} ⊙ a_{Y,Z,X} ⊙ a•_{Y,Z,X} ⊙ b_{Y⊗Z,X} ⊙ a•_{X,Y,Z} ≅ 𝟙`,
the inverse units of the two associators and `ν_{X,Y⊗Z}` in the middle (the bundle side of the R-form). -/
def syllepsisHexRBundle (X Y Z : B) : hexRSrc X Y Z ≫ hexSSrc Y Z X ≅ 𝟙 ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (syllepsis X (Y ⊗ Z)) (assocUnit X Y Z).symm)

/-- The syllepses of the single strands `Y`, `Z` against `X` in the hexagon frame:
`hexRTgt X Y Z ⊙ hexSTgt Y Z X = (b_{X,Y} ⊗ Z) ⊙ a_{Y,X,Z} ⊙ (Y ⊗ b_{X,Z}) ⊙ (Y ⊗ b_{Z,X}) ⊙ a•_{Y,X,Z} ⊙ (b_{Y,X} ⊗ Z) ≅ 𝟙`:
`U_Y ⊗ ν_{X,Z}`, the inverse unit of `a_{Y,X,Z}` and `ν_{X,Y} ⊗ U_Z` (the strands side of the R-form). -/
def syllepsisHexRStrands (X Y Z : B) : hexRTgt X Y Z ≫ hexSTgt Y Z X ≅ 𝟙 ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (α_ _ _ _).symm _ ≪≫
    compCounit₂ (whiskerLeftEquivCounit Y (syllepsis X Z))
      (compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (syllepsis X Y) Z))

end WhiskeredSyllepsis

section CounitForms

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- **Stay's axiom (3), "the syllepsis against `S`", in counit form** (node `lem_syllepsis_hex_counit_form`, the S-half; D4 of SW's
(Σ) plan): `ν_{X⊗Y,Z}` in the hexagon frame equals the hexagon `S_{X,Y,Z}` (splitting `b_{X⊗Y,Z}`), the hexagon `R_{Z,X,Y}` (splitting
`b_{Z,X⊗Y}`) and the syllepses `ν_{X,Z}`, `ν_{Y,Z}` of the single strands:
`(S ▷ hexRSrc) ; (hexSTgt ◁ R) ; strands = bundle` as 2-cells `hexSSrc X Y Z ⊙ hexRSrc Z X Y ⇒ 𝟙`.

**Proof** (the quasistrict `syllepsis_tensor_left` over the weak class). The field `syllepsis_hexS X Y Z` writes `S = A ; R^•_{Z,X,Y} ; V₁ ; V₂`
with `A = a• ◁ (v_{X⊗Y,Z} ▷ a•)`, `R^• = fullMate` of `R_{Z,X,Y}` along its six edges, `V₁ = (X ⊗ v_{Y,Z}⁻¹) ▷ …`, `V₂ = … ◁ (v_{X,Z}⁻¹ ⊗ Y)`.
(i) `V₁ V₂` pass `hexSTgt ◁ R` by the interchange law; (ii) the strands' syllepses are the counits of `hexRTgt Z X Y` after the conversions
`V₁ V₂` (`whiskerLeftEquivCounit_syllepsis_eq_weak`, `whiskerRightEquivCounit_syllepsis_eq_weak`, `compCounit₂_conj`), the conversions
and their inverses cancelling; (iii) the bundle's `ν_{X⊗Y,Z}` is the counit `ε^b_{Z,X⊗Y}` after the conversion `A`
(`syllepsisMate_whiskerRight_braid_trans_counit`); (iv) `R^• ▷ hexRSrc ; (… ◁ R) ; counit = counit of the source` is the de-mating
`fullMate_whiskerRight_demate` with the triangle identity `hexRTgt_unit_counit_left_triangle`. ∎ -/
theorem syllepsis_hexS_counit_form (X Y Z : B) :
    (hexS X Y Z).hom ▷ hexRSrc Z X Y ≫ hexSTgt X Y Z ◁ (hexR Z X Y).hom ≫ (syllepsisHexSStrands X Y Z).hom =
      (syllepsisHexSBundle X Y Z).hom := by
  have hA0 : (syllepsisMate (X ⊗ Y) Z).hom ▷ braid Z (X ⊗ Y) ≫ (braidCounit Z (X ⊗ Y)).hom =
      (syllepsis (X ⊗ Y) Z).hom := by
    simpa using congrArg Iso.hom (syllepsisMate_whiskerRight_braid_trans_counit (X ⊗ Y) Z)
  -- the pieces of the axiom
  set A := assocInv X Y Z ◁ ((syllepsisMate (X ⊗ Y) Z).hom ▷ assocInv Z X Y) with hA_def
  set V₁ := (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm).hom ▷ (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) with hV₁
  set V₂ := (𝟙 X ⊗ₘ braid Y Z) ◁ assocInv X Z Y ◁ (tensorRightIso₁₁ (syllepsisMate X Z).symm Y).hom with hV₂
  set M := fullMate (compCounit₂ (assocCounit Z X Y) (compCounit₂ (braidCounit Z (X ⊗ Y)) (assocCounit X Y Z)))
    (hexRTgtEquivUnit Z X Y) (hexR Z X Y) with hM
  have ax : (hexS X Y Z).hom = A ≫ ((α_ _ _ _).inv ≫ M.hom ≫ (α_ _ _ _).hom) ≫ V₁ ≫ V₂ :=
    SyllepticMonoidalBicategoryWeak.syllepsis_hexS X Y Z
  -- (i) the conversions `V₁ V₂` of the single crossings pass `hexR` by the interchange law
  have hx : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRSrc Z X Y ≫ hexSTgt X Y Z ◁ (hexR Z X Y).hom =
      (((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ◁ (hexR Z X Y).hom ≫
        ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRTgt Z X Y := (whisker_exchange _ _).symm
  -- (ii) the single syllepses in the frame are the counits of `hexRTgt` after the conversions
  have hV : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRTgt Z X Y ≫ (syllepsisHexSStrands X Y Z).hom =
      (hexRTgtEquivCounit Z X Y).hom := by
    have inner : compCounit₂ (assocCounit X Z Y) (whiskerLeftEquivCounit X (syllepsis Y Z)) =
        whiskerRightIso (whiskerRightIso (tensorLeftIso₁₁ X (syllepsisMate Y Z)) (assocInv X Z Y)) _ ≪≫
          compCounit₂ (assocCounit X Z Y) (whiskerLeftEquivCounit X (braidCounit Z Y)) := by
      ext
      rw [whiskerLeftEquivCounit_syllepsis_eq_weak, compCounit₂_conj_right]
      simp
    simp only [syllepsisHexSStrands, inner, whiskerRightEquivCounit_syllepsis_eq_weak, Iso.trans_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    rw [compCounit₂_conj]
    simp only [hV₁, hV₂, hexRTgtEquivCounit, whiskerRightIso_hom, Category.assoc, Bicategory.comp_whiskerRight]
    -- the conversions `V₁ V₂` (to `b`) and their inverses in the frame (back to `b^•`) cancel
    have e₁ : (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm).hom = (tensorLeftIso₁₁ X (syllepsisMate Y Z)).inv := by
      simp [tensorLeftIso₁₁]
    have e₂ : (tensorRightIso₁₁ (syllepsisMate X Z).symm Y).hom = (tensorRightIso₁₁ (syllepsisMate X Z) Y).inv := by
      simp [tensorRightIso₁₁]
    have cancel : (α_ (𝟙 X ⊗ₘ braidInv Z Y) (assocInv X Z Y) (braidInv Z X ⊗ₘ 𝟙 Y)).hom ≫
        (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm).hom ▷ (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≫
        ((𝟙 X ⊗ₘ braid Y Z) ◁ assocInv X Z Y ◁ (tensorRightIso₁₁ (syllepsisMate X Z).symm Y).hom) ≫
        (α_ (𝟙 X ⊗ₘ braid Y Z) (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y)).inv ≫
        (tensorLeftIso₁₁ X (syllepsisMate Y Z)).hom ▷ assocInv X Z Y ▷ (braid X Z ⊗ₘ 𝟙 Y) ≫
        (((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ◁ (tensorRightIso₁₁ (syllepsisMate X Z) Y).hom) = 𝟙 _ := by
      rw [e₁, e₂]
      calc _ = (α_ _ _ _).hom ≫
            (tensorLeftIso₁₁ X (syllepsisMate Y Z)).inv ▷ (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≫ (α_ _ _ _).inv ≫
            (((𝟙 X ⊗ₘ braid Y Z) ≫ assocInv X Z Y) ◁ (tensorRightIso₁₁ (syllepsisMate X Z) Y).inv ≫
              (tensorLeftIso₁₁ X (syllepsisMate Y Z)).hom ▷ assocInv X Z Y ▷ (braid X Z ⊗ₘ 𝟙 Y)) ≫
            (((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ◁ (tensorRightIso₁₁ (syllepsisMate X Z) Y).hom) := by
            bicategory
        _ = (α_ _ _ _).hom ≫
            (tensorLeftIso₁₁ X (syllepsisMate Y Z)).inv ▷ (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≫ (α_ _ _ _).inv ≫
            (tensorLeftIso₁₁ X (syllepsisMate Y Z)).hom ▷ assocInv X Z Y ▷ (braidInv Z X ⊗ₘ 𝟙 Y) ≫
            (((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ◁ (tensorRightIso₁₁ (syllepsisMate X Z) Y).inv ≫
              ((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ◁ (tensorRightIso₁₁ (syllepsisMate X Z) Y).hom) := by
            rw [whisker_exchange]; simp only [Category.assoc]
        _ = 𝟙 _ := by
            rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id,
              Bicategory.whiskerRight_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Bicategory.id_whiskerRight]
    calc _ = ((α_ (𝟙 X ⊗ₘ braidInv Z Y) (assocInv X Z Y) (braidInv Z X ⊗ₘ 𝟙 Y)).hom ≫
            (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm).hom ▷ (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≫
            ((𝟙 X ⊗ₘ braid Y Z) ◁ assocInv X Z Y ◁ (tensorRightIso₁₁ (syllepsisMate X Z).symm Y).hom) ≫
            (α_ (𝟙 X ⊗ₘ braid Y Z) (assocInv X Z Y) (braid X Z ⊗ₘ 𝟙 Y)).inv ≫
            (tensorLeftIso₁₁ X (syllepsisMate Y Z)).hom ▷ assocInv X Z Y ▷ (braid X Z ⊗ₘ 𝟙 Y) ≫
            (((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ◁ (tensorRightIso₁₁ (syllepsisMate X Z) Y).hom)) ▷
              hexRTgt Z X Y ≫
          (compCounit₂ (whiskerRightEquivCounit (braidCounit Z X) Y)
            (compCounit₂ (assocCounit X Z Y) (whiskerLeftEquivCounit X (braidCounit Z Y)))).hom := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]
      _ = _ := by rw [cancel, Bicategory.id_whiskerRight, Category.id_comp]
  -- (iii) the bundle syllepsis in the frame is the counit of `hexRSrc` after the conversion `A`
  have hA : A ▷ hexRSrc Z X Y ≫ (α_ _ _ _).inv ▷ hexRSrc Z X Y ≫
      (compCounit₂ (assocCounit Z X Y) (compCounit₂ (braidCounit Z (X ⊗ Y)) (assocCounit X Y Z))).hom =
      (syllepsisHexSBundle X Y Z).hom := by
    simp only [syllepsisHexSBundle, compCounit₂, hA_def, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [← hA0]
    calc _ = (α_ _ _ _).inv ▷ hexRSrc Z X Y ≫ (α_ _ _ _).hom ≫
          ((assocInv X Y Z ◁ (syllepsisMate (X ⊗ Y) Z).hom) ▷ (assocInv Z X Y ≫ hexRSrc Z X Y) ≫
            (assocInv X Y Z ≫ braidInv Z (X ⊗ Y)) ◁ ((α_ _ _ _).inv ≫ (assocCounit Z X Y).hom ▷ _ ≫ (λ_ _).hom)) ≫
          (α_ _ _ _).hom ≫ assocInv X Y Z ◁ ((α_ _ _ _).inv ≫ (braidCounit Z (X ⊗ Y)).hom ▷ assoc X Y Z ≫ (λ_ _).hom) ≫
          (assocCounit X Y Z).hom := by
          bicategory
      _ = _ := by
          rw [← whisker_exchange]
          bicategory
  -- assembly
  have hP2 := fullMate_whiskerRight_demate
    (compCounit₂ (assocCounit Z X Y) (compCounit₂ (braidCounit Z (X ⊗ Y)) (assocCounit X Y Z)))
    (hexRTgtEquivUnit Z X Y) (hexRTgtEquivCounit Z X Y) (hexRTgt_unit_counit_left_triangle Z X Y) (hexR Z X Y)
  rw [ax]
  calc _ = A ▷ hexRSrc Z X Y ≫ (α_ _ _ _).inv ▷ hexRSrc Z X Y ≫ M.hom ▷ hexRSrc Z X Y ≫
        (((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexRSrc Z X Y ≫ hexSTgt X Y Z ◁ (hexR Z X Y).hom) ≫
          (syllepsisHexSStrands X Y Z).hom := by
        simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = A ▷ hexRSrc Z X Y ≫ (α_ _ _ _).inv ▷ hexRSrc Z X Y ≫ M.hom ▷ hexRSrc Z X Y ≫
        (((𝟙 X ⊗ₘ braidInv Z Y) ≫ assocInv X Z Y) ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ◁ (hexR Z X Y).hom ≫
          (hexRTgtEquivCounit Z X Y).hom := by
        rw [hx, Category.assoc, hV]
    _ = _ := by rw [hP2, hA]

/-- **Stay's axiom (2), "the syllepsis against `R`", in counit form** (node `lem_syllepsis_hex_counit_form`, the R-half): `ν_{X,Y⊗Z}`
in the hexagon frame equals the hexagon `R_{X,Y,Z}` (splitting `b_{X,Y⊗Z}`), the hexagon `S_{Y,Z,X}` (splitting `b_{Y⊗Z,X}`) and the
syllepses `ν_{X,Y}`, `ν_{X,Z}` of the single strands: `(R ▷ hexSSrc) ; (hexRTgt ◁ S) ; strands = bundle` as 2-cells
`hexRSrc X Y Z ⊙ hexSSrc Y Z X ⇒ 𝟙`. The mirror of `syllepsis_hexS_counit_form`, proved by the mirror text from the field
`syllepsis_hexR X Y Z` (`S^•_{Y,Z,X} = fullMate` of `S_{Y,Z,X}`, de-mated by `fullMate_whiskerRight_demate` with
`hexSTgt_unit_counit_left_triangle`). -/
theorem syllepsis_hexR_counit_form (X Y Z : B) :
    (hexR X Y Z).hom ▷ hexSSrc Y Z X ≫ hexRTgt X Y Z ◁ (hexS Y Z X).hom ≫ (syllepsisHexRStrands X Y Z).hom =
      (syllepsisHexRBundle X Y Z).hom := by
  have hA0 : (syllepsisMate X (Y ⊗ Z)).hom ▷ braid (Y ⊗ Z) X ≫ (braidCounit (Y ⊗ Z) X).hom =
      (syllepsis X (Y ⊗ Z)).hom := by
    simpa using congrArg Iso.hom (syllepsisMate_whiskerRight_braid_trans_counit X (Y ⊗ Z))
  -- the pieces of the axiom
  set A := assoc X Y Z ◁ ((syllepsisMate X (Y ⊗ Z)).hom ▷ assoc Y Z X) with hA_def
  set V₁ := (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) with hV₁
  set V₂ := (braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom with hV₂
  set M := fullMate (compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (braidCounit (Y ⊗ Z) X) (assocUnit X Y Z).symm))
    (hexSTgtEquivUnit Y Z X) (hexS Y Z X) with hM
  have ax : (hexR X Y Z).hom = A ≫ ((α_ _ _ _).inv ≫ M.hom ≫ (α_ _ _ _).hom) ≫ V₁ ≫ V₂ :=
    SyllepticMonoidalBicategoryWeak.syllepsis_hexR X Y Z
  -- (i) the conversions `V₁ V₂` of the single crossings pass `hexS` by the interchange law
  have hx : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSSrc Y Z X ≫ hexRTgt X Y Z ◁ (hexS Y Z X).hom =
      (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ◁ (hexS Y Z X).hom ≫
        ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSTgt Y Z X := (whisker_exchange _ _).symm
  -- (ii) the single syllepses in the frame are the counits of `hexSTgt` after the conversions
  have hV : ((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSTgt Y Z X ≫ (syllepsisHexRStrands X Y Z).hom =
      (hexSTgtEquivCounit Y Z X).hom := by
    have inner : compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (syllepsis X Y) Z) =
        whiskerRightIso (whiskerRightIso (tensorRightIso₁₁ (syllepsisMate X Y) Z) (assoc Y X Z)) _ ≪≫
          compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (braidCounit Y X) Z) := by
      ext
      rw [whiskerRightEquivCounit_syllepsis_eq_weak, compCounit₂_conj_right]
      simp
    simp only [syllepsisHexRStrands, inner, whiskerLeftEquivCounit_syllepsis_eq_weak, Iso.trans_hom,
      whiskerRightIso_hom, Iso.symm_hom]
    rw [compCounit₂_conj]
    simp only [hV₁, hV₂, hexSTgtEquivCounit, whiskerRightIso_hom, Category.assoc, Bicategory.comp_whiskerRight]
    have e₁ : (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom = (tensorRightIso₁₁ (syllepsisMate X Y) Z).inv := by
      simp [tensorRightIso₁₁]
    have e₂ : (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom = (tensorLeftIso₁₁ Y (syllepsisMate X Z)).inv := by
      simp [tensorLeftIso₁₁]
    have cancel : (α_ (braidInv Y X ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braidInv Z X)).hom ≫
        (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫
        ((braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom) ≫
        (α_ (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z)).inv ≫
        (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braid X Z) ≫
        (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom) = 𝟙 _ := by
      rw [e₁, e₂]
      calc _ = (α_ _ _ _).hom ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).inv ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫ (α_ _ _ _).inv ≫
            (((braid X Y ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).inv ≫
              (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braid X Z)) ≫
            (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom) := by
            bicategory
        _ = (α_ _ _ _).hom ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).inv ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫ (α_ _ _ _).inv ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braidInv Z X) ≫
            (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).inv ≫
              ((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom) := by
            rw [whisker_exchange]; simp only [Category.assoc]
        _ = 𝟙 _ := by
            rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id,
              Bicategory.whiskerRight_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
              Bicategory.id_whiskerRight, Bicategory.id_whiskerRight]
    calc _ = ((α_ (braidInv Y X ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braidInv Z X)).hom ≫
            (tensorRightIso₁₁ (syllepsisMate X Y).symm Z).hom ▷ (assoc Y X Z ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ≫
            ((braid X Y ⊗ₘ 𝟙 Z) ◁ assoc Y X Z ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z).symm).hom) ≫
            (α_ (braid X Y ⊗ₘ 𝟙 Z) (assoc Y X Z) (𝟙 Y ⊗ₘ braid X Z)).inv ≫
            (tensorRightIso₁₁ (syllepsisMate X Y) Z).hom ▷ assoc Y X Z ▷ (𝟙 Y ⊗ₘ braid X Z) ≫
            (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ◁ (tensorLeftIso₁₁ Y (syllepsisMate X Z)).hom)) ▷
              hexSTgt Y Z X ≫
          (compCounit₂ (whiskerLeftEquivCounit Y (braidCounit Z X))
            (compCounit₂ (assocUnit Y X Z).symm (whiskerRightEquivCounit (braidCounit Y X) Z))).hom := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]
      _ = _ := by rw [cancel, Bicategory.id_whiskerRight, Category.id_comp]
  -- (iii) the bundle syllepsis in the frame is the counit of `hexSSrc` after the conversion `A`
  have hA : A ▷ hexSSrc Y Z X ≫ (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫
      (compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (braidCounit (Y ⊗ Z) X) (assocUnit X Y Z).symm)).hom =
      (syllepsisHexRBundle X Y Z).hom := by
    simp only [syllepsisHexRBundle, compCounit₂, hA_def, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [← hA0]
    calc _ = (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫ (α_ _ _ _).hom ≫
          ((assoc X Y Z ◁ (syllepsisMate X (Y ⊗ Z)).hom) ▷ (assoc Y Z X ≫ hexSSrc Y Z X) ≫
            (assoc X Y Z ≫ braidInv (Y ⊗ Z) X) ◁ ((α_ _ _ _).inv ≫ (assocUnit Y Z X).inv ▷ _ ≫ (λ_ _).hom)) ≫
          (α_ _ _ _).hom ≫ assoc X Y Z ◁ ((α_ _ _ _).inv ≫ (braidCounit (Y ⊗ Z) X).hom ▷ assocInv X Y Z ≫ (λ_ _).hom) ≫
          (assocUnit X Y Z).inv := by
          bicategory
      _ = _ := by
          rw [← whisker_exchange]
          bicategory
  -- assembly
  have hP2 := fullMate_whiskerRight_demate
    (compCounit₂ (assocUnit Y Z X).symm (compCounit₂ (braidCounit (Y ⊗ Z) X) (assocUnit X Y Z).symm))
    (hexSTgtEquivUnit Y Z X) (hexSTgtEquivCounit Y Z X) (hexSTgt_unit_counit_left_triangle Y Z X) (hexS Y Z X)
  rw [ax]
  calc _ = A ▷ hexSSrc Y Z X ≫ (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫ M.hom ▷ hexSSrc Y Z X ≫
        (((α_ _ _ _).hom ≫ V₁ ≫ V₂) ▷ hexSSrc Y Z X ≫ hexRTgt X Y Z ◁ (hexS Y Z X).hom) ≫
          (syllepsisHexRStrands X Y Z).hom := by
        simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = A ▷ hexSSrc Y Z X ≫ (α_ _ _ _).inv ▷ hexSSrc Y Z X ≫ M.hom ▷ hexSSrc Y Z X ≫
        (((braidInv Y X ⊗ₘ 𝟙 Z) ≫ assoc Y X Z) ≫ (𝟙 Y ⊗ₘ braidInv Z X)) ◁ (hexS Y Z X).hom ≫
          (hexSTgtEquivCounit Y Z X).hom := by
        rw [hx, Category.assoc, hV]
    _ = _ := by rw [hP2, hA]

end CounitForms

section SymmetryCounitForm

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- G1's `syllepsis_left_triangle` (the symmetry axiom as the left triangle identity of `b_{X,Y} ⊣ b_{Y,X}` with unit `ν_{X,Y}⁻¹` and
counit `ν_{Y,X}`, `Cattrace.Bicategory.Monoidal.Weak.SyllepsisAdjointEquivalence`) with the associator written out. -/
theorem syllepsis_left_triangle_explicit (X Y : B) :
    (syllepsis X Y).inv ▷ braid X Y ≫ (α_ _ _ _).hom ≫ braid X Y ◁ (syllepsis Y X).hom =
      (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
  rw [← syllepsis_left_triangle X Y]; simp only [leftZigzag]; bicategory

/-- **Stay's symmetry axiom in counit form, whiskered on the left by `W`** (node `lem_syllepsis_symmetry_counit_form`, D5 of SW's (Σ)
plan): the field `syllepsis_symmetry X Y` under `U_W ⊗ −`, in the `whiskerLeftEquivCounit` slot shape of the ν-regions:
`((U_W ⊗ ν_{X,Y}) ▷ (U_W ⊗ b_{X,Y})) ; l° = a° ; ((U_W ⊗ b_{X,Y}) ◁ (U_W ⊗ ν_{Y,X})) ; r°`, so that an elementary twist `(X, Y)` in a
slot may be read as `(Y, X)`. It is the left triangle identity of the whiskered adjoint equivalence `U_W ⊗ b_{X,Y} ⊣ U_W ⊗ b_{Y,X}`
(`whiskerLeftEquiv_left_triangle` applied to G1's `syllepsis_left_triangle`), rearranged by `whiskerLeftEquivCounit_symm_eq`. -/
theorem syllepsis_symmetry_counit_form (W X Y : B) :
    (whiskerLeftEquivCounit W (syllepsis X Y)).hom ▷ (𝟙 W ⊗ₘ braid X Y) ≫ (λ_ (𝟙 W ⊗ₘ braid X Y)).hom =
      (α_ (𝟙 W ⊗ₘ braid X Y) (𝟙 W ⊗ₘ braid Y X) (𝟙 W ⊗ₘ braid X Y)).hom ≫
        (𝟙 W ⊗ₘ braid X Y) ◁ (whiskerLeftEquivCounit W (syllepsis Y X)).hom ≫ (ρ_ (𝟙 W ⊗ₘ braid X Y)).hom := by
  have tri := whiskerLeftEquiv_left_triangle W (syllepsis X Y).symm (syllepsis Y X) (syllepsis_left_triangle_explicit X Y)
  have hu : whiskerLeftEquivUnit W (syllepsis X Y).symm = (whiskerLeftEquivCounit W (syllepsis X Y)).symm := by
    rw [← Iso.symm_symm_eq (whiskerLeftEquivUnit W (syllepsis X Y).symm), ← whiskerLeftEquivCounit_symm_eq,
      Iso.symm_symm_eq]
  rw [hu, Iso.symm_hom] at tri
  rw [← cancel_epi ((whiskerLeftEquivCounit W (syllepsis X Y)).inv ▷ (𝟙 W ⊗ₘ braid X Y)), reassoc_of% tri]
  simp

/-- **Stay's symmetry axiom in counit form, whiskered on the right by `W`**: the field `syllepsis_symmetry X Y` under `− ⊗ U_W`, in the
`whiskerRightEquivCounit` slot shape (`whiskerRightEquiv_left_triangle` applied to G1's `syllepsis_left_triangle`). -/
theorem syllepsis_symmetry_counit_form_right (X Y W : B) :
    (whiskerRightEquivCounit (syllepsis X Y) W).hom ▷ (braid X Y ⊗ₘ 𝟙 W) ≫ (λ_ (braid X Y ⊗ₘ 𝟙 W)).hom =
      (α_ (braid X Y ⊗ₘ 𝟙 W) (braid Y X ⊗ₘ 𝟙 W) (braid X Y ⊗ₘ 𝟙 W)).hom ≫
        (braid X Y ⊗ₘ 𝟙 W) ◁ (whiskerRightEquivCounit (syllepsis Y X) W).hom ≫ (ρ_ (braid X Y ⊗ₘ 𝟙 W)).hom := by
  have tri := whiskerRightEquiv_left_triangle (syllepsis X Y).symm (syllepsis Y X) (syllepsis_left_triangle_explicit X Y) W
  have hu : whiskerRightEquivUnit (syllepsis X Y).symm W = (whiskerRightEquivCounit (syllepsis X Y) W).symm := by
    rw [← Iso.symm_symm_eq (whiskerRightEquivUnit (syllepsis X Y).symm W), ← whiskerRightEquivCounit_symm_eq,
      Iso.symm_symm_eq]
  rw [hu, Iso.symm_hom] at tri
  rw [← cancel_epi ((whiskerRightEquivCounit (syllepsis X Y) W).inv ▷ (braid X Y ⊗ₘ 𝟙 W)), reassoc_of% tri]
  simp

/-- The symmetry axiom solved for `b_{X,Y} ◁ ν_{Y,X}`: `b ◁ ν_{Y,X} = a°⁻¹ ; (ν_{X,Y} ▷ b) ; l° ; r°⁻¹` (SY's `hsym`, as a public brick). -/
theorem braid_whiskerLeft_syllepsis_eq (X Y : B) :
    braid X Y ◁ (syllepsis Y X).hom =
      (α_ (braid X Y) (braid Y X) (braid X Y)).inv ≫ (syllepsis X Y).hom ▷ braid X Y ≫
        (λ_ (braid X Y)).hom ≫ (ρ_ (braid X Y)).inv := by
  have h := SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X Y
  calc braid X Y ◁ (syllepsis Y X).hom
      = (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫ (ρ_ (braid X Y)).hom) ≫
          (ρ_ (braid X Y)).inv := by simp
    _ = (α_ _ _ _).inv ≫ ((syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom) ≫
          (ρ_ (braid X Y)).inv := by rw [← h]
    _ = _ := by simp only [Category.assoc]

end SymmetryCounitForm

section MateCorollary

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **"The mate of `v` is `v` ⟺ symmetry"** (the corollary of nodes `lem_syllepsis_mate_inverse` and
`lem_syllepsis_symmetry_counit_form`, SU2's remark): over a sylleptic monoidal bicategory in the fully weak sense (no axiom assumed), Stay's
symmetry equation at `(X, Y)` (the text of the field `syllepsis_symmetry X Y`) holds iff the mate `v̄_{X,Y} = syllepsisMateInv X Y` of the
syllepsis is `v_{Y,X}⁻¹`.

**Proof.** (⟹) is `syllepsisMateInv_eq_syllepsisMate_symm_of_symmetry`. (⟸) By `braid_whiskerLeft_syllepsisMateInv_comp_unit_inv` and the
hypothesis, `(b ◁ v_{Y,X}) ; (η^b)⁻¹ = ν_{X,Y}`; unfolding `v_{Y,X}` this reads `P ; ((b ◁ ν_{Y,X}) ▷ b•) ; Q = ν_{X,Y}` for fixed invertible
`P`, `Q` built from `η^b` and the structure cells. The same composite with `a°⁻¹ ; (ν_{X,Y} ▷ b) ; l° ; r°⁻¹` in place of `b ◁ ν_{Y,X}` is
`ν_{X,Y}` too (the interchange law and `η^b ; (η^b)⁻¹ = 𝟙`). Cancelling `P`, `Q` and the right whiskering by the equivalence 1-cell `b•`
(`rightCancel_whiskerRight`) gives `b ◁ ν_{Y,X} = a°⁻¹ ; (ν_{X,Y} ▷ b) ; l° ; r°⁻¹`, which is the symmetry equation rearranged. ∎ -/
theorem syllepsis_symmetry_iff_syllepsisMateInv_eq (X Y : B) :
    ((syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom =
        (α_ (braid X Y) (braid Y X) (braid X Y)).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫ (ρ_ (braid X Y)).hom) ↔
      syllepsisMateInv X Y = (syllepsisMate Y X).symm := by
  constructor
  · exact syllepsisMateInv_eq_syllepsisMate_symm_of_symmetry X Y
  · intro h
    have hinv : (syllepsisMateInv X Y).inv = (syllepsisMate Y X).hom := by rw [h, Iso.symm_inv]
    have hA' : braid X Y ◁ (syllepsisMate Y X).hom ≫ (braidUnit X Y).inv = (syllepsis X Y).hom := by
      rw [← hinv]; exact braid_whiskerLeft_syllepsisMateInv_comp_unit_inv X Y
    -- (A') with `v_{Y,X}` unfolded, in explicit form
    have h1 : (ρ_ (braid X Y ≫ braid Y X)).inv ≫ (braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ≫
        (α_ (braid X Y ≫ braid Y X) (braid X Y) (braidInv X Y)).inv ≫
        (α_ (braid X Y) (braid Y X) (braid X Y)).hom ▷ braidInv X Y ≫
        (braid X Y ◁ (syllepsis Y X).hom) ▷ braidInv X Y ≫ (ρ_ (braid X Y)).hom ▷ braidInv X Y ≫ (braidUnit X Y).inv =
        (syllepsis X Y).hom := by
      rw [← hA']
      simp only [syllepsisMate, varSrcLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    -- the same composite with the rearranged `ν_{X,Y} ▷ b` in the slot
    have h0 : (ρ_ (braid X Y ≫ braid Y X)).inv ≫ (braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ≫
        (α_ (braid X Y ≫ braid Y X) (braid X Y) (braidInv X Y)).inv ≫
        (α_ (braid X Y) (braid Y X) (braid X Y)).hom ▷ braidInv X Y ≫
        ((α_ (braid X Y) (braid Y X) (braid X Y)).inv ≫ (syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫
          (ρ_ (braid X Y)).inv) ▷ braidInv X Y ≫ (ρ_ (braid X Y)).hom ▷ braidInv X Y ≫ (braidUnit X Y).inv =
        (syllepsis X Y).hom := by
      calc _ = 𝟙 _ ⊗≫ ((braid X Y ≫ braid Y X) ◁ (braidUnit X Y).hom ≫
              (syllepsis X Y).hom ▷ (braid X Y ≫ braidInv X Y)) ⊗≫ (braidUnit X Y).inv ⊗≫ 𝟙 _ := by
            bicategory
        _ = 𝟙 _ ⊗≫ (syllepsis X Y).hom ▷ 𝟙 (X ⊗ Y) ⊗≫ ((braidUnit X Y).hom ≫ (braidUnit X Y).inv) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; bicategory
        _ = (syllepsis X Y).hom := by
            rw [Iso.hom_inv_id]; bicategory
    have hw : (braid X Y ◁ (syllepsis Y X).hom) ▷ braidInv X Y =
        ((α_ (braid X Y) (braid Y X) (braid X Y)).inv ≫ (syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫
          (ρ_ (braid X Y)).inv) ▷ braidInv X Y := by
      have := h1.trans h0.symm
      simpa only [cancel_epi, cancel_mono] using this
    have hsym : braid X Y ◁ (syllepsis Y X).hom =
        (α_ (braid X Y) (braid Y X) (braid X Y)).inv ≫ (syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom ≫
          (ρ_ (braid X Y)).inv := by
      have := congrArg (rightCancel (braidCounit X Y).symm) hw
      simpa only [rightCancel_whiskerRight] using this
    rw [hsym]
    simp

end MateCorollary

end BraidedMonoidalBicategory

end Cattrace
