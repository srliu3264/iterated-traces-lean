import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevGenMirror
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitMates
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPent
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevUnitTensorPentMirrorAxiom

/-!
# MIRROR — Stay's `λ` for `L•` against the pentagon, weak form (G1, step (E), input (W2))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevUnitTensorPent` (a0b8e547), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (W2) the unit tensor against the pentagon).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). One identity with fixed boundary cells, needed by the two-factor
front (`SortBotLevelsCoevPeel.pextF₂_assocInv`, B2): Stay's unit axiom (U1) for the adjoint inverse `L•` of the left unitor. Reading
`(L•_u ⊗ U_t) ⊗ U_T` through `runitInvTensor u t ⊗ U_T` and `runitInvTensor (u ⊗ t) T` gives `L•_{(u⊗t)⊗T} ⊙ a_{I,u⊗t,T} ⊙ (a_{I,u,t} ⊗ U_T)`;
reading it through `a_{u,t,T}` (the naturality of `a` at `(L•_u, U_t, U_T)`, `tensorIdLeft`), `runitInvTensor u (t ⊗ T)`, the naturality of
`L•` at `a_{u,t,T}` and the pentagon gives the same. It is the weak twin of `SlotUnitForms/LunitTensor.lean`'s `runitInvTensor_tensor`
(stated there over the quasistrict class), i.e. the mate of `MonoidalBicategoryWeak.unit_IYZW` through `runitEquiv` and `assocEquiv`.
Source: Campbell–Ponto, proof of Proposition 6.11; Stay, *Compact closed bicategories*, axiom (U1).
Proof: G1's hand EF (2026-11-15, text protocol; statement, `lunitPentCell` and docstrings by lv), by de-mating `unit_IYZW` along
`(L_u ⊗ U_t) ⊗ U_T` through `runitEquiv`/`assocEquiv` (`lhs_demate`, `rhs_demate`, `phi_injective`; helpers private).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- Mirror of `lunitPentCell` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The pentagon for `a` at `(I, u, t, T)` in the form `(U_I ⊗ a_{u,t,T}) ⊙ a_{I,u,t⊗T} ⊙ a_{I⊗u,t,T} ≅ a_{I,u⊗t,T} ⊙ (a_{I,u,t} ⊗ U_T)`:
`pentagonCellMirror I u t T` inverted, then `a_{I⊗u,t,T} ⊙ a_{I⊗u,t,T}` removed by the unit of `a` (`assocCounit`). -/
def lunitPentCellMirror (u t T : B) :
    (assocInv T t u ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B) ≅
      assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B)) :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (pentagonCellMirror T t u (unitObj B)).symm (assoc T t (u ⊗ unitObj B)) ≪⊗≫
    whiskerLeftIso (assoc T (t ⊗ u) (unitObj B)) (whiskerLeftIso (𝟙 T ⊗ₘ assoc t u (unitObj B)) (assocCounit T t (u ⊗ unitObj B))) ≪⊗≫
    Iso.refl _


/-! ### The proof of (W2): private helpers (G1 hand EF).

The de-mating route of `SlotUnitForms/UnitMates.lean` and `SlotUnitForms/LunitTensor.lean` (quasistrict), redone for the shapes of the
statement above over `MonoidalBicategoryWeak`: every letter of both sides is the mate of a letter of Stay's axiom `unit_IYZW u t T`
through `lunitEquiv` and `assocEquiv`, the injective reduction `Φ` (de-mating along `(L_u ⊗ U_t) ⊗ U_T` and
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}`) sends both sides to the same normal form, and `Φ` is injective. -/

section EFProof

open scoped CategoryTheory.Pseudofunctor.StrongTrans

-- the unused-simp-argument and unused-section-variable linters are off for the private helpers of this section (their proofs
-- are long `calc`s whose `simp only` sets are shared between steps; the warnings are noise, the compile time is unchanged)
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- `bicategory` after `(x.symm).hom ↦ x.inv`, `(x.symm).inv ↦ x.hom`: Mathlib's coherence tactic does not read `Iso.symm`, and
the mirror's units and counits of `a• ⊣ a` are `(assocCounit …).symm`, `(assocUnit …).symm` (G1 hand EE). -/
local macro "bicat" : tactic => `(tactic| ((try simp only [Iso.symm_hom, Iso.symm_inv]); first | done | bicategory))

/-- Mirror of `εL` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The counit `ε^L_X : L•_X ⊙ L_X ≅ 𝟙 X` of the left unitor, typed on the component 1-cells. -/
private abbrev εR (X : B) :
    runitInv X ≫ runit X ≅
      𝟙 X :=
  Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X

/-- Mirror of `ηL` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The unit `η^L_X : 𝟙 ≅ L_X ⊙ L•_X` of the left unitor, typed on the component 1-cells. -/
private abbrev ηR (X : B) :
    𝟙 (X ⊗ unitObj B) ≅
      runit X ≫ runitInv X :=
  Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X

/-- Mirror of `lunit_tri` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The left triangle identity of `L_X`. -/
private theorem lunit_tri_mirror (X : B) :
    (ηR X).hom ▷ runit X ≫ (α_ _ _ _).hom ≫ runit X ◁ (εR X).hom =
      (λ_ (runit X)).hom ≫ (ρ_ (runit X)).inv :=
  ((runitEquiv B).app X).adj.left_triangle_explicit

/-- The left triangle identity of the adjoint equivalence `a•_{X,Y,Z} ⊣ a_{X,Y,Z}` (unit `assocCounit⁻¹`, counit `assocUnit⁻¹`):
Mathlib's `right_triangle_inv` of `assocEquiv`. The mirror of the lower's `left_triangle_explicit` of `a`: the lower mates along
`a` with `assocUnit`/`assocCounit`; the mirror mates along `a•`, whose unit and counit are the inverted ones (G1 hand EE). -/
private theorem assocInv_tri (X Y Z : B) :
    (assocCounit X Y Z).symm.hom ▷ assocInv X Y Z ≫ (α_ _ _ _).hom ≫ assocInv X Y Z ◁ (assocUnit X Y Z).symm.hom =
      (λ_ (assocInv X Y Z)).hom ≫ (ρ_ (assocInv X Y Z)).inv :=
  ((assocEquiv B).app (X, Y, Z)).right_triangle_inv

/-- `rightTwoUnitor` on `hom` as a sandwich of `rightTwoUnitorAssocInv` (its mate `varTgtFirst (assocCounit) (rightTwoUnitor)`)
between the unit of `a_{Y,X,I}` and the associator: the left triangle identity of `a` (G1 hand EE; the mirror's `Swallowtail.runitAssoc`
is built from `rightTwoUnitor`, the lower's `lunitAssocInv` from `leftTwoUnitor`, whose mirror is `rightTwoUnitorAssocInv⁻¹`). -/
private theorem rightTwoUnitor_hom_sandwich (X Y : B) :
    (λ_ (runit (Y ⊗ X))).inv ≫ (assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X) ≫ (α_ _ _ _).hom ≫
        assoc Y X (unitObj B) ◁ (rightTwoUnitorAssocInv Y X).hom = (rightTwoUnitor Y X).hom := by
  have tri : (assocUnit Y X (unitObj B)).hom ▷ assoc Y X (unitObj B) ≫ (α_ _ _ _).hom ≫
      assoc Y X (unitObj B) ◁ (assocCounit Y X (unitObj B)).hom =
      (λ_ (assoc Y X (unitObj B))).hom ≫ (ρ_ (assoc Y X (unitObj B))).inv :=
    ((assocEquiv B).app (Y, X, unitObj B)).adj.left_triangle_explicit
  simp only [rightTwoUnitorAssocInv, varTgtFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ ((assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X) ≫
          (assoc Y X (unitObj B) ≫ assocInv Y X (unitObj B)) ◁ (rightTwoUnitor Y X).hom) ⊗≫
          assoc Y X (unitObj B) ◁ ((assocCounit Y X (unitObj B)).hom ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫ 𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ (rightTwoUnitor Y X).hom ≫
          (assocUnit Y X (unitObj B)).hom ▷ (assoc Y X (unitObj B) ≫ (𝟙 Y ⊗ₘ runit X))) ⊗≫
          assoc Y X (unitObj B) ◁ ((assocCounit Y X (unitObj B)).hom ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (rightTwoUnitor Y X).hom ⊗≫
          (((assocUnit Y X (unitObj B)).hom ▷ assoc Y X (unitObj B) ≫ (α_ _ _ _).hom ≫
            assoc Y X (unitObj B) ◁ (assocCounit Y X (unitObj B)).hom) ▷ (𝟙 Y ⊗ₘ runit X)) ⊗≫ 𝟙 _ := by
        bicat
    _ = _ := by rw [tri]; bicat

/-- Mirror of `lunitAssocInv_hom_comp'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Swallowtail.runitAssoc` on `hom`, its cells typed on the component 1-cells (`rfl`). -/
private theorem lunitAssocInvMirror_hom_comp' (X Y : B) :
    (Swallowtail.runitAssoc Y X).hom =
      (λ_ (runit (Y ⊗ X))).inv ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ ((assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X)) ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ (α_ (assoc Y X (unitObj B)) (assocInv Y X (unitObj B)) (runit (Y ⊗ X))).hom ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ (assoc Y X (unitObj B) ◁ (rightTwoUnitorAssocInv Y X).hom) ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ (α_ (assoc Y X (unitObj B)) (𝟙 Y ⊗ₘ runit X) (𝟙 Y ⊗ₘ runitInv X)).hom ≫ assoc Y X (unitObj B) ◁ (tensorLeftComp Y (runit X) (runitInv X)).hom ≫ assoc Y X (unitObj B) ◁ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ηR X).inv) ≫ assoc Y X (unitObj B) ◁ ((tensorFun B).mapId (Y, X ⊗ unitObj B)).hom ≫ (ρ_ (assoc Y X (unitObj B))).hom := by
  simp only [Swallowtail.runitAssoc, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc]
  rw [← rightTwoUnitor_hom_sandwich]
  simp only [comp_whiskerRight, Category.assoc]
  rfl

/-- Mirror of `lunitInvTensor_hom_comp'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `runitInvTensor` on `hom`, its cells typed on the component 1-cells (`rfl`). -/
private theorem lunitInvTensorMirror_hom_comp' (X Y : B) :
    (runitInvTensor Y X).hom =
      (λ_ (𝟙 Y ⊗ₘ runitInv X)).inv ≫ (εR (Y ⊗ X)).inv ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ (α_ (runitInv (Y ⊗ X)) (runit (Y ⊗ X)) (𝟙 Y ⊗ₘ runitInv X)).hom ≫ runitInv (Y ⊗ X) ◁ (Swallowtail.runitAssoc Y X).hom :=
  rfl

/-- Mirror of `lunitInvTensor_demate'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **D1: `runitInvTensor` de-mated** (UnitMates `runitInvTensor_demate`, over the weak class). `λ•_{X,Y}` whiskered by
`a_{I,X,Y} ⊙ L_{X⊗Y}` and closed by the counits of `a` and `L` is `(L•_X ⊗ U_Y) ◁ λ_{X,Y}⁻¹` closed by the whiskered counit of `L_X`. -/
private theorem lunitInvTensorMirror_demate' (X Y : B) :
    (runitInvTensor Y X).hom ▷ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ≫ (compCounit₂ (assocUnit Y X (unitObj B)).symm (εR (Y ⊗ X))).hom =
      (𝟙 Y ⊗ₘ runitInv X) ◁ (rightTwoUnitorAssocInv Y X).hom ≫ (whiskerLeftEquivCounit Y (εR X)).hom := by
  have tri := whiskerLeftEquiv_left_triangle Y (ηR X) (εR X) (lunit_tri_mirror X)
  have tr : ((rightTwoUnitorAssocInv Y X).hom ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ (whiskerLeftEquivUnit Y (ηR X)).inv) ▷ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ≫ (λ_ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X))).hom = ((assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ≫ (𝟙 Y ⊗ₘ runitInv X)) ◁ (rightTwoUnitorAssocInv Y X).hom ≫ (α_ _ _ _).hom ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ◁ (whiskerLeftEquivCounit Y (εR X)).hom ≫ (ρ_ _).hom :=
      whiskerRight_unit_inv_transfer _ _ tri (rightTwoUnitorAssocInv Y X)
  have hW : (tensorLeftComp Y (runit X) (runitInv X)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ηR X).inv) ≫ ((tensorFun B).mapId (Y, X ⊗ unitObj B)).hom = (whiskerLeftEquivUnit Y (ηR X)).inv := by
    simp only [whiskerLeftEquivUnit, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  have hι : ((εR (Y ⊗ X)).inv ≫ runitInv (Y ⊗ X) ◁ ((λ_ _).inv ≫ (assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X))) ≫ (runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X) ≫ (λ_ _).hom) ≫ (εR (Y ⊗ X)).hom) = 𝟙 _ := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, hom_inv_whiskerRight_assoc]
  calc (runitInvTensor Y X).hom ▷ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ≫ (compCounit₂ (assocUnit Y X (unitObj B)).symm (εR (Y ⊗ X))).hom = 𝟙 _ ⊗≫
        (εR (Y ⊗ X)).inv ▷ ((𝟙 Y ⊗ₘ runitInv X) ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X))) ⊗≫
        runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).hom ▷ (runit (Y ⊗ X) ≫ (𝟙 Y ⊗ₘ runitInv X) ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)))) ⊗≫
        (runitInv (Y ⊗ X) ≫ assoc Y X (unitObj B)) ◁ (((rightTwoUnitorAssocInv Y X).hom ▷ (𝟙 Y ⊗ₘ runitInv X) ≫ ((tensorLeftComp Y (runit X) (runitInv X)).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ (ηR X).inv) ≫ ((tensorFun B).mapId (Y, X ⊗ unitObj B)).hom)) ▷ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ≫ (λ_ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X))).hom) ⊗≫
        runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X)) ⊗≫
        (εR (Y ⊗ X)).hom := by
        rw [lunitInvTensorMirror_hom_comp', lunitAssocInvMirror_hom_comp']
        simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc]
        bicat
    _ = 𝟙 _ ⊗≫
          (εR (Y ⊗ X)).inv ▷ ((𝟙 Y ⊗ₘ runitInv X) ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X))) ⊗≫
          runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).hom ▷ (runit (Y ⊗ X) ≫ (𝟙 Y ⊗ₘ runitInv X) ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)))) ⊗≫
          (runitInv (Y ⊗ X) ≫ assoc Y X (unitObj B)) ◁ (((assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ≫ (𝟙 Y ⊗ₘ runitInv X)) ◁ (rightTwoUnitorAssocInv Y X).hom ≫ (α_ _ _ _).hom ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X)) ◁ (whiskerLeftEquivCounit Y (εR X)).hom ≫ (ρ_ _).hom) ⊗≫
          runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X)) ⊗≫
          (εR (Y ⊗ X)).hom := by
        rw [hW, tr]
    _ = 𝟙 _ ⊗≫
          (((εR (Y ⊗ X)).inv ≫ runitInv (Y ⊗ X) ◁ ((λ_ _).inv ≫ (assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X))) ▷ ((𝟙 Y ⊗ₘ runitInv X) ≫ (assocInv Y X (unitObj B) ≫ runit (Y ⊗ X))) ≫ (runitInv (Y ⊗ X) ≫ ((assoc Y X (unitObj B) ≫ assocInv Y X (unitObj B)) ≫ runit (Y ⊗ X))) ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (rightTwoUnitorAssocInv Y X).hom ≫ (whiskerLeftEquivCounit Y (εR X)).hom)) ⊗≫
          (runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X) ≫ (λ_ _).hom) ≫ (εR (Y ⊗ X)).hom) := by
        bicat
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ◁ ((𝟙 Y ⊗ₘ runitInv X) ◁ (rightTwoUnitorAssocInv Y X).hom ≫ (whiskerLeftEquivCounit Y (εR X)).hom) ≫ ((εR (Y ⊗ X)).inv ≫ runitInv (Y ⊗ X) ◁ ((λ_ _).inv ≫ (assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X))) ▷ 𝟙 _) ⊗≫
          (runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X) ≫ (λ_ _).hom) ≫ (εR (Y ⊗ X)).hom) := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((𝟙 Y ⊗ₘ runitInv X) ◁ (rightTwoUnitorAssocInv Y X).hom ≫ (whiskerLeftEquivCounit Y (εR X)).hom) ⊗≫
          (((εR (Y ⊗ X)).inv ≫ runitInv (Y ⊗ X) ◁ ((λ_ _).inv ≫ (assocUnit Y X (unitObj B)).hom ▷ runit (Y ⊗ X))) ≫ (runitInv (Y ⊗ X) ◁ ((assocUnit Y X (unitObj B)).inv ▷ runit (Y ⊗ X) ≫ (λ_ _).hom) ≫ (εR (Y ⊗ X)).hom)) ⊗≫
          𝟙 _ := by
        bicat
    _ = _ := by rw [hι]; bicat

/-- Mirror of `lunit_whiskerLeft_counit_inv'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `L_X ◁ ε⁻¹` through the left triangle identity of `L_X`. -/
private theorem lunit_whiskerLeft_counit_inv_mirror' (X : B) :
    runit X ◁ (εR X).inv =
      (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ (ηR X).hom ▷ runit X ≫ (α_ _ _ _).hom := by
  rw [← cancel_mono (runit X ◁ (εR X).hom)]; rw [whiskerLeft_inv_hom]
  have h := lunit_tri_mirror X
  calc 𝟙 (runit X ≫ 𝟙 X) = (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ ((λ_ (runit X)).hom ≫ (ρ_ (runit X)).inv) := by
        simp
    _ = (ρ_ (runit X)).hom ≫ (λ_ (runit X)).inv ≫ ((ηR X).hom ▷ runit X ≫ (α_ _ _ _).hom ≫ runit X ◁ (εR X).hom) := by rw [h]
    _ = _ := by simp

/-- Mirror of `lunitInvNaturalityWeak_hom_eq` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **D6: the naturality of `L•` is the mate of the naturality of `L`** (UnitMates `lunitInvNaturality_hom_eq`, for
`runitInvNaturalityWeak`): `(L•)_E` is "insert `L•_R ⊙ L_R` by the counit at `R`, apply `L_E⁻¹`, remove `L_{R'} ⊙ L•_{R'}` by the unit
at `R'`" (`runitUnit_isModif`, the left triangle identity of `L_R`). -/
private theorem lunitInvNaturalityWeakMirror_hom_eq {R R' : B} (E : R ⟶ R') :
    (runitInvNaturalityWeak E).hom =
      (λ_ _).inv ≫ (εR R).inv ▷ (E ≫ runitInv R') ≫ (α_ _ _ _).hom ≫ runitInv R ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom) := by
  have M : (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').hom ≫ ((α_ _ _ _).inv ≫ (runitNat E).hom ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ runit R ◁ (runitInvNaturalityWeak E).hom ≫ (α_ _ _ _).inv) = ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (ηR R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B)) := (runitUnit_isModif E).eq
  simp only [Category.assoc] at M
  have hX : runit R ◁ (runitInvNaturalityWeak E).hom = (α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ (ηR R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').hom ≫ (α_ _ _ _).inv ≫ (runitNat E).hom ▷ runitInv R' ≫ (α_ _ _ _).hom), ← cancel_mono (α_ _ _ _).inv]
    simp only [Category.assoc]
    rw [M]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  have hR : runit R ◁ ((λ_ _).inv ≫ (εR R).inv ▷ (E ≫ runitInv R') ≫ (α_ _ _ _).hom ≫ runitInv R ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom)) = (α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ (ηR R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B)) ≫ (α_ _ _ _).hom := by
    calc _ = 𝟙 _ ⊗≫
          (runit R ◁ (εR R).inv) ▷ (E ≫ runitInv R') ⊗≫
          (runit R ≫ runitInv R) ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom) ⊗≫
          𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            ((ρ_ (runit R)).hom ≫ (λ_ (runit R)).inv ≫ (ηR R).hom ▷ runit R ≫ (α_ _ _ _).hom) ▷ (E ≫ runitInv R') ⊗≫
            (runit R ≫ runitInv R) ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom) ⊗≫
            𝟙 _ := by
          rw [lunit_whiskerLeft_counit_inv_mirror']
      _ = 𝟙 _ ⊗≫
            ((ηR R).hom ▷ (runit R ≫ E ≫ runitInv R') ≫ (runit R ≫ runitInv R) ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom)) ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (𝟙 _ ◁ ((α_ _ _ _).inv ≫ (runitNat E).inv ▷ runitInv R' ≫ (α_ _ _ _).hom ≫ (E ⊗ₘ 𝟙 (unitObj B)) ◁ (ηR R').inv ≫ (ρ_ _).hom) ≫ (ηR R).hom ▷ (E ⊗ₘ 𝟙 (unitObj B))) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by bicat
  calc (runitInvNaturalityWeak E).hom = leftCancel (εR R) (runit R ◁ (runitInvNaturalityWeak E).hom) :=
      (leftCancel_whiskerLeft _ _).symm
    _ = leftCancel (εR R) (runit R ◁ _) := by rw [hX, ← hR]
    _ = _ :=
        leftCancel_whiskerLeft _ _


/-- Mirror of `lunitInvTensor_unit_eq'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **D1'': `λ•_{u,R}` behind the unit of `L_u ⊗ U_R` is the unit of `a_{I,u,R} ⊙ L_{u⊗R}` followed by `λ_{u,R}⁻¹`** (UnitMates
`runitInvTensor_unit_eq`, over the weak class): `η_{L_u⊗U_R} ; ((L_u⊗U_R) ◁ λ•_{u,R}) = compUnit₂ η_a η_L ; (λ_{u,R}⁻¹ ▷ _)`. -/
private theorem lunitInvTensorMirror_unit_eq' (u R : B) :
    (whiskerLeftEquivUnit R (ηR u)).hom ≫ (𝟙 R ⊗ₘ runit u) ◁ (runitInvTensor R u).hom =
      (compUnit₂ (assocCounit R u (unitObj B)).symm (ηR (R ⊗ u))).hom ≫ (rightTwoUnitorAssocInv R u).hom ▷ (runitInv (R ⊗ u) ≫ assoc R u (unitObj B)) := by
  have tri_e := whiskerLeftEquiv_left_triangle R (ηR u) (εR u) (lunit_tri_mirror u)
  have tri_a : (assocCounit R u (unitObj B)).symm.hom ▷ assocInv R u (unitObj B) ≫ (α_ _ _ _).hom ≫
      assocInv R u (unitObj B) ◁ (assocUnit R u (unitObj B)).symm.hom = (λ_ _).hom ≫ (ρ_ _).inv :=
    ((assocEquiv B).app (R, u, unitObj B)).right_triangle_inv
  have tri_E :=
      compUnit₂_left_triangle (assocCounit R u (unitObj B)).symm (assocUnit R u (unitObj B)).symm (ηR (R ⊗ u)) (εR (R ⊗ u)) tri_a (lunit_tri_mirror (R ⊗ u))
  have D1 := lunitInvTensorMirror_demate' u R
  have hA : ((whiskerLeftEquivUnit R (ηR u)).hom ≫ (𝟙 R ⊗ₘ runit u) ◁ (runitInvTensor R u).hom) ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) = (λ_ _).hom ≫ (rightTwoUnitorAssocInv R u).hom ≫ (ρ_ _).inv ≫ (𝟙 R ⊗ₘ runit u) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ≫ (α_ _ _ _).inv := by
    have D1' : (runitInvTensor R u).hom ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) = ((𝟙 R ⊗ₘ runitInv u) ◁ (rightTwoUnitorAssocInv R u).hom ≫ (whiskerLeftEquivCounit R (εR u)).hom) ≫ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv := by
      rw [← D1]; simp
    calc _ = 𝟙 _ ⊗≫
          ((whiskerLeftEquivUnit R (ηR u)).hom ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) ≫ ((𝟙 R ⊗ₘ runit u) ≫ (𝟙 R ⊗ₘ runitInv u)) ◁ (rightTwoUnitorAssocInv R u).hom) ⊗≫
          (𝟙 R ⊗ₘ runit u) ◁ (whiskerLeftEquivCounit R (εR u)).hom ⊗≫
          (𝟙 R ⊗ₘ runit u) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ⊗≫
          𝟙 _ := by
          rw [comp_whiskerRight, whisker_assoc, D1']
          bicat
      _ = 𝟙 _ ⊗≫
            (𝟙 _ ◁ (rightTwoUnitorAssocInv R u).hom ≫ (whiskerLeftEquivUnit R (ηR u)).hom ▷ (𝟙 R ⊗ₘ runit u)) ⊗≫
            (𝟙 R ⊗ₘ runit u) ◁ (whiskerLeftEquivCounit R (εR u)).hom ⊗≫
            (𝟙 R ⊗ₘ runit u) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫
            (rightTwoUnitorAssocInv R u).hom ⊗≫
            ((whiskerLeftEquivUnit R (ηR u)).hom ▷ (𝟙 R ⊗ₘ runit u) ≫ (α_ _ _ _).hom ≫ (𝟙 R ⊗ₘ runit u) ◁ (whiskerLeftEquivCounit R (εR u)).hom) ⊗≫
            (𝟙 R ⊗ₘ runit u) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ⊗≫
            𝟙 _ := by
          bicat
      _ = _ := by rw [tri_e]; bicat
  have hB : ((compUnit₂ (assocCounit R u (unitObj B)).symm (ηR (R ⊗ u))).hom ≫ (rightTwoUnitorAssocInv R u).hom ▷ (runitInv (R ⊗ u) ≫ assoc R u (unitObj B))) ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) = (λ_ _).hom ≫ (rightTwoUnitorAssocInv R u).hom ≫ (ρ_ _).inv ≫ (𝟙 R ⊗ₘ runit u) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ≫ (α_ _ _ _).inv := by
    have tri_E' : (compUnit₂ (assocCounit R u (unitObj B)).symm (ηR (R ⊗ u))).hom ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) = (λ_ _).hom ≫ (ρ_ _).inv ≫ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ≫ (α_ _ _ _).inv := by
      rw [← cancel_mono ((α_ _ _ _).hom ≫ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).hom), tri_E]
      simp
    calc _ = 𝟙 _ ⊗≫
          ((assocInv R u (unitObj B) ≫ runit (R ⊗ u)) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv ≫ (rightTwoUnitorAssocInv R u).hom ▷ ((runitInv (R ⊗ u) ≫ assoc R u (unitObj B)) ≫ (assocInv R u (unitObj B) ≫ runit (R ⊗ u)))) ⊗≫
          𝟙 _ := by
          rw [comp_whiskerRight, tri_E']; bicat
      _ = 𝟙 _ ⊗≫
            ((rightTwoUnitorAssocInv R u).hom ▷ 𝟙 _ ≫ (𝟙 R ⊗ₘ runit u) ◁ (compCounit₂ (assocUnit R u (unitObj B)).symm (εR (R ⊗ u))).inv) ⊗≫
            𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by bicat
  calc _ = rightCancel (compUnit₂ (assocCounit R u (unitObj B)).symm (ηR (R ⊗ u))) (_ ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u))) :=
      (rightCancel_whiskerRight _ _).symm
    _ = rightCancel (compUnit₂ (assocCounit R u (unitObj B)).symm (ηR (R ⊗ u))) (_ ▷ (assocInv R u (unitObj B) ≫ runit (R ⊗ u))) := by
        rw [hA, ← hB]
    _ = _ :=
        rightCancel_whiskerRight _ _

section Head

variable (u t T : B)

set_option hygiene false in
local notation "fM" => (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u))
set_option hygiene false in
local notation "fP" => (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runit u))
set_option hygiene false in
local notation "a₃" => (assocInv T t u)
set_option hygiene false in
local notation "a₃i" => (assoc T t u)
set_option hygiene false in
local notation "a₄" => (assocInv T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "a₄i" => (assoc T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "sI" => (𝟙 (T ⊗ t) ⊗ₘ runitInv u)
set_option hygiene false in
local notation "pI" => (𝟙 (T ⊗ t) ⊗ₘ runit u)
set_option hygiene false in
local notation "sII" => ((𝟙 T ⊗ₘ 𝟙 t) ⊗ₘ runitInv u)
set_option hygiene false in
local notation "pII" => ((𝟙 T ⊗ₘ 𝟙 t) ⊗ₘ runit u)
set_option hygiene false in
local notation "aN" => (assocInvNat (𝟙 T) (𝟙 t) (runit u))
set_option hygiene false in
local notation "aN'" => (assocInvNat (𝟙 T) (𝟙 t) (runitInv u))
set_option hygiene false in
local notation "tIR" => (tensorIdLeft T t (runit u))
set_option hygiene false in
local notation "tIR'" => (tensorIdLeft T t (runitInv u))
set_option hygiene false in
local notation "wRU" => (whiskerLeftEquivUnit (T ⊗ t) (ηR u))
set_option hygiene false in
local notation "ηF" => (whiskerLeftEquivUnit T (whiskerLeftEquivUnit t (ηR u)))
set_option hygiene false in
local notation "mI₁" => ((tensorFun B).mapId (T, t ⊗ (u ⊗ unitObj B)))
set_option hygiene false in
local notation "mI₂" => ((tensorFun B).mapId (T ⊗ t, u ⊗ unitObj B))
set_option hygiene false in
local notation "tIL" => (tensorIdRight (𝟙 T) t (u ⊗ unitObj B))
set_option hygiene false in
local notation "tlW" => ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapId (T, t)) (Iso.refl (𝟙 (u ⊗ unitObj B)))))
set_option hygiene false in
local notation "J₀" => ((tensorFun B).map₂ ((𝟙 (𝟙 T ≫ 𝟙 T) ×ₘ (tensorFun B).map₂ (𝟙 ((𝟙 t ≫ 𝟙 t) ×ₘ (runit u ≫ runitInv u))) : ((𝟙 T ≫ 𝟙 T) ×ₘ ((𝟙 t ≫ 𝟙 t) ⊗ₘ (runit u ≫ runitInv u))) ⟶ ((𝟙 T ≫ 𝟙 T) ×ₘ ((𝟙 t ≫ 𝟙 t) ⊗ₘ (runit u ≫ runitInv u))))))
set_option hygiene false in
local notation "J₀'" => ((tensorFun B).map₂ ((𝟙 (𝟙 T) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 t ×ₘ 𝟙 (u ⊗ unitObj B))) : (𝟙 T ×ₘ (𝟙 t ⊗ₘ 𝟙 (u ⊗ unitObj B))) ⟶ (𝟙 T ×ₘ (𝟙 t ⊗ₘ 𝟙 (u ⊗ unitObj B))))))
set_option hygiene false in
local notation "J₁" => ((tensorFun B).map₂ ((λ_ (𝟙 T)).inv ×ₘ (tensorFun B).map₂ ((λ_ (𝟙 t)).inv ×ₘ (ηR u).hom)))
set_option hygiene false in
local notation "J₂" => ((tensorFun B).map₂ (𝟙 (𝟙 T ≫ 𝟙 T) ×ₘ ((tensorFun B).mapComp (𝟙 t ×ₘ runit u) (𝟙 t ×ₘ runitInv u)).hom))
set_option hygiene false in
local notation "J₃" => ((tensorFun B).mapComp (𝟙 T ×ₘ (𝟙 t ⊗ₘ runit u)) (𝟙 T ×ₘ (𝟙 t ⊗ₘ runitInv u))).hom
set_option hygiene false in
local notation "K₀" => ((tensorFun B).mapComp ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runit u) ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runitInv u)).inv
set_option hygiene false in
local notation "K₀'" => ((tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 t) (𝟙 T ×ₘ 𝟙 t)).inv ×ₘ 𝟙 (runit u ≫ runitInv u)))
set_option hygiene false in
local notation "K₁" => ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 t)).hom) ×ₘ (ηR u).inv))
set_option hygiene false in
local notation "KjunkInv" => ((tensorFun B).map₂ ((tensorFun B).map₂ ((λ_ (𝟙 T)).inv ×ₘ (λ_ (𝟙 t)).inv) ×ₘ (ηR u).hom) ≫ (tensorFun B).map₂ (((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 t) (𝟙 T ×ₘ 𝟙 t)).hom ×ₘ 𝟙 (runit u ≫ runitInv u)) ≫ ((tensorFun B).mapComp ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runit u) ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runitInv u)).hom)
set_option hygiene false in
local notation "mI₀" => ((tensorFun B).mapId (t, u ⊗ unitObj B))
set_option hygiene false in
local notation "mIt" => ((tensorFun B).mapId (T, t))
set_option hygiene false in
local notation "K₀''" => ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 ((𝟙 T ≫ 𝟙 T) ×ₘ (𝟙 t ≫ 𝟙 t))) ×ₘ 𝟙 (runit u ≫ runitInv u) : (((𝟙 T ≫ 𝟙 T) ⊗ₘ (𝟙 t ≫ 𝟙 t)) ×ₘ (runit u ≫ runitInv u)) ⟶ (((𝟙 T ≫ 𝟙 T) ⊗ₘ (𝟙 t ≫ 𝟙 t)) ×ₘ (runit u ≫ runitInv u)))))
set_option hygiene false in
local notation "J₀''" => ((tensorFun B).map₂ (((tensorFun B).map₂ (𝟙 (𝟙 T ×ₘ 𝟙 t)) ×ₘ 𝟙 (𝟙 (u ⊗ unitObj B)) : ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ 𝟙 (u ⊗ unitObj B)) ⟶ ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ 𝟙 (u ⊗ unitObj B)))))

/-- Mirror of `head_raw` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The naturality of `a` at the composite `(L_u, U_t, U_T) ⊙ (L•_u, U_t, U_T) ≅ (U, U, U)` (its unit `η^L_u`), raw: Mathlib's
`naturality_comp`, `naturality_naturality` and `naturality_id` for `(assocEquiv B).hom`, the constraints of the source and target
pseudofunctors of `a` written out as they come from `Pseudofunctor.comp` (by `rfl`), the identity constraints of `prodAssocInv` removed. -/
private theorem head_raw_mirror :
    J₁ ▷ a₄ ≫ J₂ ▷ a₄ ≫ J₃ ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (aN').hom ≫ (α_ fP a₃ sII).inv ≫ (aN).hom ▷ sII ≫ (α_ a₄ pII sII).hom ≫ a₄ ◁ K₀ ≫ a₄ ◁ K₀' ≫ a₄ ◁ K₁ =
      (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).hom) ▷ a₄ ≫ (mI₁).hom ▷ a₄ ≫ (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ (mI₂).inv ≫ a₄ ◁ (tensorFun B).map₂ ((mIt).inv ×ₘ 𝟙 (𝟙 (u ⊗ unitObj B))) := by
  have h1 : (assocInvNat (𝟙 T ≫ 𝟙 T) (𝟙 t ≫ 𝟙 t) (runit u ≫ runitInv u)).hom = (J₂ ≫ J₃) ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (aN').hom ≫ (α_ fP a₃ sII).inv ≫ (aN).hom ▷ sII ≫ (α_ a₄ pII sII).hom ≫ a₄ ◁ ((K₀ ≫ K₀') ≫ K₀'') :=
      (assocEquiv B).inv.naturality_comp_hom (𝟙 T ×ₘ (𝟙 t ×ₘ runit u)) (𝟙 T ×ₘ (𝟙 t ×ₘ runitInv u))
  have h2 : (assocInvNat (𝟙 T) (𝟙 t) (𝟙 (u ⊗ unitObj B))).hom = ((tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).hom) ≫ (mI₁).hom) ▷ a₄ ≫ (λ_ a₄).hom ≫ (ρ_ a₄).inv ≫ a₄ ◁ (((mI₂).inv ≫ (tensorFun B).map₂ ((mIt).inv ×ₘ 𝟙 (𝟙 (u ⊗ unitObj B)))) ≫ J₀'') :=
      (assocEquiv B).inv.naturality_id_hom (T, t, u ⊗ unitObj B)
  have h3 : (assocInvNat (𝟙 T) (𝟙 t) (𝟙 (u ⊗ unitObj B))).hom = J₁ ▷ a₄ ≫ (assocInvNat (𝟙 T ≫ 𝟙 T) (𝟙 t ≫ 𝟙 t) (runit u ≫ runitInv u)).hom ≫ a₄ ◁ K₁ :=
      (assocEquiv B).inv.naturality_naturality_hom (Iso.prod (λ_ (𝟙 T)) (Iso.prod (λ_ (𝟙 t)) (ηR u).symm) : (𝟙 T ×ₘ (𝟙 t ×ₘ runit u)) ≫ (𝟙 T ×ₘ (𝟙 t ×ₘ runitInv u)) ≅ 𝟙 (T, t, u ⊗ unitObj B))
  have hK₀'' : K₀'' = 𝟙 (((𝟙 T ≫ 𝟙 T) ⊗ₘ (𝟙 t ≫ 𝟙 t)) ⊗ₘ (runit u ≫ runitInv u)) := by
    rw [PrelaxFunctor.map₂_id]; exact (tensorFun B).map₂_id _
  have hJ₀'' : J₀'' = 𝟙 ((𝟙 T ⊗ₘ 𝟙 t) ⊗ₘ 𝟙 (u ⊗ unitObj B)) := by
    rw [PrelaxFunctor.map₂_id]; exact (tensorFun B).map₂_id _
  rw [h1, h2, hK₀'', hJ₀''] at h3
  erw [Category.comp_id, Category.comp_id] at h3
  simpa only [Category.assoc, comp_whiskerRight, whiskerLeft_comp] using h3.symm

/-- Mirror of `B1raw` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (B1) The doubly whiskered unit of `L_u`, against the source constraint of `a` at the composite (UnitMates
`whiskerRightEquivUnit_twice_eq`, in the raw form). -/
private theorem B1rawMirror :
    (ηF).hom =
      (mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv) ≫ J₁ ≫ J₂ ≫ J₃ := by
  simp only [whiskerLeftEquivUnit, tensorLeftComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  have e1 : (𝟙 (𝟙 t) ×ₘ (ηR u).hom) ≫ ((λ_ (𝟙 t)).inv ×ₘ 𝟙 (runit u ≫ runitInv u)) = (λ_ (𝟙 t)).inv ×ₘ (ηR u).hom := Prod.ext (by simp) (Category.comp_id _)
  rw [e1]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- Mirror of `B2raw` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). (B2) The whiskered unit of `L_u` by `t ⊗ T`, against the target constraint of `a` at the composite and the unit constraints
`tensorIdLeft` (UnitMates `whiskerRightEquivUnit_tensorIdRight_eq`, in the raw form). -/
private theorem B2rawMirror :
    ((mI₂).inv ≫ (tensorFun B).map₂ ((mIt).inv ×ₘ 𝟙 (𝟙 (u ⊗ unitObj B)))) ≫ KjunkInv =
      (wRU).hom ≫ (tIR).inv ▷ sI ≫ pII ◁ (tIR').inv := by
  simp only [whiskerLeftEquivUnit, tensorLeftComp, tensorIdLeft, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]
  have n1 : ((tensorFun B).mapComp (𝟙 (T ⊗ t) ×ₘ runit u) (𝟙 (T ⊗ t) ×ₘ runitInv u)).hom ≫ (tensorFun B).map₂ ((mIt).inv ×ₘ 𝟙 (runit u)) ▷ (𝟙 (T ⊗ t) ⊗ₘ runitInv u) = (tensorFun B).map₂ (((mIt).inv ×ₘ 𝟙 (runit u)) ▷ (𝟙 (T ⊗ t) ×ₘ runitInv u)) ≫ ((tensorFun B).mapComp ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runit u) (𝟙 (T ⊗ t) ×ₘ runitInv u)).hom := by
    rw [(tensorFun B).map₂_whisker_right]; simp
  have n2 : ((tensorFun B).mapComp ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runit u) (𝟙 (T ⊗ t) ×ₘ runitInv u)).hom ≫ ((𝟙 T ⊗ₘ 𝟙 t) ⊗ₘ runit u) ◁ (tensorFun B).map₂ ((mIt).inv ×ₘ 𝟙 (runitInv u)) = (tensorFun B).map₂ (((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runit u) ◁ ((mIt).inv ×ₘ 𝟙 (runitInv u))) ≫ ((tensorFun B).mapComp ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runit u) ((𝟙 T ⊗ₘ 𝟙 t) ×ₘ runitInv u)).hom := by
    rw [(tensorFun B).map₂_whisker_left]; simp
  rw [reassoc_of% n1, n2]
  simp only [← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  refine Prod.ext ?_ ?_
  · simp
    have ax := (tensorFun B).map₂_right_unitor (𝟙 T ×ₘ 𝟙 t)
    have key : (tensorFun B).map₂ (ρ_ (𝟙 T ×ₘ 𝟙 t)).inv ≫ ((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 t) (𝟙 (T, t))).hom = (ρ_ ((tensorFun B).map (𝟙 T ×ₘ 𝟙 t))).inv ≫ (tensorFun B).map (𝟙 T ×ₘ 𝟙 t) ◁ (mIt).inv := by
      rw [← cancel_epi ((tensorFun B).map₂ (ρ_ (𝟙 T ×ₘ 𝟙 t)).hom), ← PrelaxFunctor.map₂_comp_assoc, Iso.hom_inv_id, PrelaxFunctor.map₂_id, Category.id_comp, ax]
      simp
    exact key
  ·  simp

/-- Mirror of `kjunk_cancel` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The two halves of the target constraint of `a` at the composite cancel. -/
private theorem kjunk_cancel :
    (K₀ ≫ K₀' ≫ K₁) ≫ KjunkInv =
      𝟙 _ := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have hmid : (((((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 t) (𝟙 T ×ₘ 𝟙 t)).inv ×ₘ 𝟙 (runit u ≫ runitInv u)) ≫ ((tensorFun B).map₂ ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 t)).hom) ×ₘ (ηR u).inv)) ≫ ((tensorFun B).map₂ ((λ_ (𝟙 T)).inv ×ₘ (λ_ (𝟙 t)).inv) ×ₘ (ηR u).hom)) ≫ (((tensorFun B).mapComp (𝟙 T ×ₘ 𝟙 t) (𝟙 T ×ₘ 𝟙 t)).hom ×ₘ 𝟙 (runit u ≫ runitInv u)) = 𝟙 _ := by
    refine Prod.ext ?_ ?_
    · simp only [CategoryTheory.prod_comp_fst, Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
      have h2 : ((λ_ (𝟙 T)).hom ×ₘ (λ_ (𝟙 t)).hom) ≫ ((λ_ (𝟙 T)).inv ×ₘ (λ_ (𝟙 t)).inv) = 𝟙 _ :=
            Prod.ext (by simp) (by simp)
      rw [h2]
      erw [(tensorFun B).map₂_id, Category.id_comp, Iso.inv_hom_id]
      rfl
    · simp only [CategoryTheory.prod_comp_snd, Category.id_comp, Category.comp_id, Iso.inv_hom_id, Iso.hom_inv_id]
      rfl
  rw [hmid]
  erw [(tensorFun B).map₂_id, Category.id_comp, Iso.inv_hom_id]

/-- Mirror of `assocNat_lunitInv_demate'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **D7': the naturality square of `a` at `L•_u` is the mate of the square at `L_u`** (UnitMates `assocNat_lunitInv_demate`, over
the weak class). With the doubly whiskered unit of `L_u` in front, `(L_u ⊗ U_t) ⊗ U_T` whiskered on `a_{(L•_u,U_t,U_T)}` followed by
the unit constraint `tensorIdLeft` equals the unit of `L_u ⊗ U_{t⊗T}`, the inverse unit constraint, and `a_{(L_u,U_t,U_T)}⁻¹`. -/
private theorem assocNatMirror_lunitInv_demate' :
    (λ_ a₄).inv ≫ (ηF).hom ▷ a₄ ≫ (α_ _ _ _).hom ≫ fP ◁ (aN').hom ≫ fP ◁ (assocInv T t u ◁ (tIR').hom) =
      (ρ_ a₄).inv ≫ a₄ ◁ (wRU).hom ≫ a₄ ◁ ((tIR).inv ▷ sI) ≫ (α_ _ _ _).inv ≫ (aN).inv ▷ sI ≫ (α_ _ _ _).hom := by
  have S4 := head_raw_mirror u t T
  have hK := kjunk_cancel u t T
  have B2 := B2rawMirror u t T
  rw [B1rawMirror, ← cancel_mono ((α_ _ _ _).inv ≫ (aN).hom ▷ sI ≫ (α_ _ _ _).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id, hom_inv_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫
        ((mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv)) ▷ a₄ ⊗≫
        (J₁ ≫ J₂ ≫ J₃) ▷ a₄ ⊗≫
        fP ◁ (aN').hom ⊗≫
        ((fP ≫ a₃) ◁ (tIR').hom ≫ (aN).hom ▷ sI) ⊗≫
        𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫
          ((mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv)) ▷ a₄ ⊗≫
          (J₁ ≫ J₂ ≫ J₃) ▷ a₄ ⊗≫
          fP ◁ (aN').hom ⊗≫
          ((aN).hom ▷ sII ≫ (a₄ ≫ pII) ◁ (tIR').hom) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫
          ((mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv)) ▷ a₄ ⊗≫
          (J₁ ≫ J₂ ≫ J₃) ▷ a₄ ⊗≫
          fP ◁ (aN').hom ⊗≫
          (aN).hom ▷ sII ⊗≫
          a₄ ◁ (((K₀ ≫ K₀' ≫ K₁) ≫ KjunkInv) ≫ pII ◁ (tIR').hom) ⊗≫
          𝟙 _ := by
        rw [hK, Category.id_comp]; bicat
    _ = 𝟙 _ ⊗≫
          ((mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv)) ▷ a₄ ⊗≫
          (J₁ ▷ a₄ ≫ J₂ ▷ a₄ ≫ J₃ ▷ a₄ ≫ (α_ fP fM a₄).hom ≫ fP ◁ (aN').hom ≫ (α_ fP a₃ sII).inv ≫ (aN).hom ▷ sII ≫ (α_ a₄ pII sII).hom ≫ a₄ ◁ K₀ ≫ a₄ ◁ K₀' ≫ a₄ ◁ K₁) ⊗≫
          a₄ ◁ (KjunkInv ≫ pII ◁ (tIR').hom) ⊗≫
          𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫
          (((mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv)) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).hom) ≫ (mI₁).hom)) ▷ a₄ ⊗≫
          a₄ ◁ ((((mI₂).inv ≫ (tensorFun B).map₂ ((mIt).inv ×ₘ 𝟙 (𝟙 (u ⊗ unitObj B)))) ≫ KjunkInv) ≫ pII ◁ (tIR').hom) ⊗≫
          𝟙 _ := by
        rw [S4]; bicat
    _ = 𝟙 _ ⊗≫
          a₄ ◁ (((wRU).hom ≫ (tIR).inv ▷ sI ≫ pII ◁ (tIR').inv) ≫ pII ◁ (tIR').hom) ⊗≫
          𝟙 _ := by
        rw [B2]
        have hι : ((mI₁).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).inv)) ≫ ((tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (mI₀).hom) ≫ (mI₁).hom) = 𝟙 _ := by
          simp only [Category.assoc, ← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
          have : (𝟙 (𝟙 T) ×ₘ (mI₀).inv) ≫ (𝟙 (𝟙 T) ×ₘ (mI₀).hom) = 𝟙 _ := Prod.ext (by simp) (by simp)
          rw [this]
          erw [(tensorFun B).map₂_id, Category.id_comp, Iso.inv_hom_id]
        rw [hι]; bicat
    _ = _ := by
        simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id, Iso.hom_inv_id]
        bicat

/-- Mirror of `head_eq` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(M′) The head of the right side of `runitInvTensorMirror_tensor_weak` is the head of the quasistrict `runitInvTensor_tensor`:**
inserting `a_{u,t,T} ⊙ a_{u,t,T}` on the left and the naturality of `a` at `(L•_u, U_t, U_T)` equals inserting
`a_{I⊗u,t,T} ⊙ a_{I⊗u,t,T}` on the right and the naturality of `a` at `(L•_u, U_t, U_T)` (the modification axiom of the unit of `a`,
`assocCounit_isModif`). -/
private theorem head_eq_mirror :
    (assocCounit T t u).inv ▷ fM ≫ (α_ _ _ _).hom ≫ a₃ ◁ (assocNat (𝟙 T) (𝟙 t) (runitInv u)).inv =
      (λ_ fM).hom ≫ (ρ_ fM).inv ≫ fM ◁ (assocCounit T t (u ⊗ unitObj B)).inv ≫ (α_ _ _ _).inv ≫ (aN').hom ▷ a₄i ≫ (α_ _ _ _).hom := by
  have M := (assocCounit_isModif (𝟙 T) (𝟙 t) (runitInv u)).symm.eq
  simp only [compNat_hom, idNat_hom, Category.assoc] at M
  have M' : (assocCounit T t u).inv ▷ fM = (λ_ fM).hom ≫ (ρ_ fM).inv ≫ fM ◁ (assocCounit T t (u ⊗ unitObj B)).inv ≫ (α_ _ _ _).inv ≫ (aN').hom ▷ a₄i ≫ (α_ _ _ _).hom ≫ a₃ ◁ (assocNat (𝟙 T) (𝟙 t) (runitInv u)).hom ≫ (α_ _ _ _).inv := by
    rw [M]; simp
  rw [M']; simp

end Head

section Tail

variable (u t T : B)

set_option hygiene false in
local notation "A₁" => (𝟙 T ⊗ₘ assocInv t u (unitObj B))
set_option hygiene false in
local notation "A₁i" => (𝟙 T ⊗ₘ assoc t u (unitObj B))
set_option hygiene false in
local notation "a₂" => (assocInv T (t ⊗ u) (unitObj B))
set_option hygiene false in
local notation "a₂i" => (assoc T (t ⊗ u) (unitObj B))
set_option hygiene false in
local notation "a₃" => (assocInv T t u)
set_option hygiene false in
local notation "a₄" => (assocInv T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "a₄i" => (assoc T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "a₅" => (assocInv (T ⊗ t) u (unitObj B))
set_option hygiene false in
local notation "a₅i" => (assoc (T ⊗ t) u (unitObj B))
set_option hygiene false in
local notation "L₁" => (runit (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "L₁i" => (runitInv (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "L₂" => (runit ((T ⊗ t) ⊗ u))
set_option hygiene false in
local notation "L₂i" => (runitInv ((T ⊗ t) ⊗ u))
set_option hygiene false in
local notation "eA" => (assocInv T t u ⊗ₘ 𝟙 (unitObj B))
set_option hygiene false in
local notation "eAi" => (assoc T t u ⊗ₘ 𝟙 (unitObj B))
set_option hygiene false in
local notation "Gi" => (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "εA₁" => (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm)
set_option hygiene false in
local notation "εV" => (compCounit₂ (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm) (assocUnit T (t ⊗ u) (unitObj B)).symm)
set_option hygiene false in
local notation "ηe" => (whiskerRightEquivUnit (assocCounit T t u).symm (unitObj B))
set_option hygiene false in
local notation "εe" => (whiskerRightEquivCounit (assocUnit T t u).symm (unitObj B))
set_option hygiene false in
local notation "εG" => (compCounit₂ (assocUnit T t (u ⊗ unitObj B)).symm (assocUnit (T ⊗ t) u (unitObj B)).symm)
set_option hygiene false in
local notation "ηG" => (compUnit₂ (assocCounit T t (u ⊗ unitObj B)).symm (assocCounit (T ⊗ t) u (unitObj B)).symm)
set_option hygiene false in
local notation "πh" => (pentRev T t u (unitObj B)).hom
set_option hygiene false in
local notation "Pn" => (lunitPentCellMirror u t T)
set_option hygiene false in
local notation "Pi" => (assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B)))
set_option hygiene false in
local notation "SwP" => (((assocInv T t u ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ≫ ((𝟙 T ⊗ₘ assocInv t u (unitObj B)) ≫ assocInv T (t ⊗ u) (unitObj B)))
set_option hygiene false in
local notation "εPinv" => ((assocUnit T (t ⊗ u) (unitObj B)).hom ≫ assoc T (t ⊗ u) (unitObj B) ◁ ((λ_ (assocInv T (t ⊗ u) (unitObj B))).inv ≫ (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm).inv ▷ assocInv T (t ⊗ u) (unitObj B)))
set_option hygiene false in
local notation "εPhom" => (assoc T (t ⊗ u) (unitObj B) ◁ ((whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm).hom ▷ assocInv T (t ⊗ u) (unitObj B) ≫ (λ_ (assocInv T (t ⊗ u) (unitObj B))).hom) ≫ (assocUnit T (t ⊗ u) (unitObj B)).inv)
set_option hygiene false in
local notation "Y₀" => (𝟙 (SwP ≫ eA) ⊗≫ (eA ≫ Gi) ◁ πh ⊗≫ eA ◁ (εG).hom ⊗≫ 𝟙 (𝟙 ((T ⊗ (t ⊗ u)) ⊗ unitObj B) ≫ eA))

set_option hygiene false in
local notation "ε₁e" => (whiskerRightEquivCounit (assocCounit T t u) (unitObj B))
set_option hygiene false in
local notation "η₁e" => (whiskerRightEquivUnit (assocUnit T t u) (unitObj B))
set_option hygiene false in
local notation "η₂e" => (compUnit₂ (assocUnit T (t ⊗ u) (unitObj B)) (whiskerLeftEquivUnit T (assocUnit t u (unitObj B))))
set_option hygiene false in
local notation "ε₂e" => (compCounit₂ (assocCounit T (t ⊗ u) (unitObj B)) (whiskerLeftEquivCounit T (assocCounit t u (unitObj B))))
set_option hygiene false in
local notation "ηFe" => (compUnit₂ (whiskerRightEquivUnit (assocUnit T t u) (unitObj B)) (compUnit₂ (assocUnit T (t ⊗ u) (unitObj B)) (whiskerLeftEquivUnit T (assocUnit t u (unitObj B)))))
set_option hygiene false in
local notation "εFe" => (compCounit₂ (whiskerRightEquivCounit (assocCounit T t u) (unitObj B)) (compCounit₂ (assocCounit T (t ⊗ u) (unitObj B)) (whiskerLeftEquivCounit T (assocCounit t u (unitObj B)))))
set_option hygiene false in
local notation "ηGe" => (compUnit₂ (assocUnit (T ⊗ t) u (unitObj B)) (assocUnit T t (u ⊗ unitObj B)))
set_option hygiene false in
local notation "πM" => (fullMate (compCounit₂ (whiskerRightEquivCounit (assocCounit T t u) (unitObj B)) (compCounit₂ (assocCounit T (t ⊗ u) (unitObj B)) (whiskerLeftEquivCounit T (assocCounit t u (unitObj B))))) (compUnit₂ (assocUnit (T ⊗ t) u (unitObj B)) (assocUnit T t (u ⊗ unitObj B))) (pentagonator T t u (unitObj B)))

/-- **`lunitPentCellMirror` in letters** (G1 hand EE; not a mirror of a lower lemma): `π⁻¹_{T,t,u,I}` under `a•_{T,t,u} ⊗ U_I`, then the
counit of `a_{T,t,u} ⊗ U_I`. The `a_{T,t,u⊗I} ⊙ a•` inserted by `pentagonCellMirror`'s `varTgtLast` cancels against the `assocCounit`
of `lunitPentCellMirror` by the left triangle of `a_{T,t,u⊗I}` (one interchange). -/
private theorem lunitPentCellMirror_hom_eq :
    (Pn).hom = eA ◁ (pentagonator T t u (unitObj B)).inv ⊗≫ (ε₁e).hom ▷ Pi ⊗≫ 𝟙 Pi := by
  have tri : (assocUnit T t (u ⊗ unitObj B)).hom ▷ assoc T t (u ⊗ unitObj B) ≫ (α_ _ _ _).hom ≫
      assoc T t (u ⊗ unitObj B) ◁ (assocCounit T t (u ⊗ unitObj B)).hom =
      (λ_ (assoc T t (u ⊗ unitObj B))).hom ≫ (ρ_ (assoc T t (u ⊗ unitObj B))).inv :=
    ((assocEquiv B).app (T, t, u ⊗ unitObj B)).adj.left_triangle_explicit
  simp only [lunitPentCellMirror, pentagonCellMirror, varTgtLast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (eA ≫ a₅i) ◁ ((assocUnit T t (u ⊗ unitObj B)).hom ▷ a₄i) ⊗≫
        ((eA ◁ (pentagonator T t u (unitObj B)).inv ≫ (α_ _ _ _).inv ≫ (ε₁e).hom ▷ Pi ≫ (λ_ Pi).hom) ▷ (a₄ ≫ a₄i) ≫
          Pi ◁ (assocCounit T t (u ⊗ unitObj B)).hom) ⊗≫ 𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫ (eA ≫ a₅i) ◁ ((assocUnit T t (u ⊗ unitObj B)).hom ▷ a₄i) ⊗≫
        ((eA ≫ Gi) ◁ (assocCounit T t (u ⊗ unitObj B)).hom ≫
          (eA ◁ (pentagonator T t u (unitObj B)).inv ≫ (α_ _ _ _).inv ≫ (ε₁e).hom ▷ Pi ≫ (λ_ Pi).hom) ▷
            𝟙 (T ⊗ (t ⊗ (u ⊗ unitObj B)))) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (eA ≫ a₅i) ◁ ((assocUnit T t (u ⊗ unitObj B)).hom ▷ a₄i ≫ (α_ _ _ _).hom ≫
          a₄i ◁ (assocCounit T t (u ⊗ unitObj B)).hom) ⊗≫
        eA ◁ (pentagonator T t u (unitObj B)).inv ⊗≫ (ε₁e).hom ▷ Pi ⊗≫ 𝟙 _ := by
        bicat
    _ = _ := by rw [tri]; bicat

/-- **The pentagon letter `lunitPentCellMirror` de-mated** (the mirror of the lower's `lunitPentCell_demate`, NOT its token mirror):
`Π`, whiskered by `(U_T ⊗ a•_{t,u,I}) ⊙ a•_{T,t⊗u,I}` and closed by the composite counit `εV`, is `π• = pentRev` conjugated by the unit
of `a•_{T,t,u} ⊗ U_I` and closed by the counit `εG` of `a_{T⊗t,u,I} ⊙ a_{T,t,u⊗I}`. The lower's `pentagonCell` carries `π⁻¹`
(`varSrcLast`) and its `πh` is `π` itself, so the lower proof is one transfer; the mirror's `pentagonCellMirror` carries `π`
(`varTgtLast`) while `pentRev` is the full reversal of `π`, so the proof goes through `lunitPentCellMirror_hom_eq`, the full reversal
de-mated on the left along `a_{T⊗t,u,I} ⊙ a_{T,t,u⊗I}` (`fullMate_whiskerLeft_demate`), the composite unit `ηF` of
`(a ⊗ U) ⊙ a ⊙ (U ⊗ a)` in its letters (`K`: the triangle of `a•_{T,t,u} ⊗ U_I` and one interchange), then `rightCancel` along the unit of
`a•_{T,t,u} ⊗ U_I` as in the lower (`hA`, `hB`). -/
private theorem lunitPentCell_demate :
    (Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom =
      𝟙 SwP ⊗≫
      SwP ◁ (ηe).hom ⊗≫
      (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
      eA ◁ ((εG).hom ▷ eAi) ⊗≫
      (ηe).inv := by
  have tri₃ :=
      whiskerRightEquiv_left_triangle (assocCounit T t u).symm (assocUnit T t u).symm (assocInv_tri T t u) (unitObj B)
  have tri_a : (assocUnit T t u).hom ▷ assoc T t u ≫ (α_ _ _ _).hom ≫ assoc T t u ◁ (assocCounit T t u).hom =
      (λ_ (assoc T t u)).hom ≫ (ρ_ (assoc T t u)).inv :=
    ((assocEquiv B).app (T, t, u)).adj.left_triangle_explicit
  have tri_a₂ : (assocUnit T (t ⊗ u) (unitObj B)).hom ▷ assoc T (t ⊗ u) (unitObj B) ≫ (α_ _ _ _).hom ≫
      assoc T (t ⊗ u) (unitObj B) ◁ (assocCounit T (t ⊗ u) (unitObj B)).hom =
      (λ_ (assoc T (t ⊗ u) (unitObj B))).hom ≫ (ρ_ (assoc T (t ⊗ u) (unitObj B))).inv :=
    ((assocEquiv B).app (T, t ⊗ u, unitObj B)).adj.left_triangle_explicit
  have tri_a₁ : (assocUnit t u (unitObj B)).hom ▷ assoc t u (unitObj B) ≫ (α_ _ _ _).hom ≫
      assoc t u (unitObj B) ◁ (assocCounit t u (unitObj B)).hom =
      (λ_ (assoc t u (unitObj B))).hom ≫ (ρ_ (assoc t u (unitObj B))).inv :=
    ((assocEquiv B).app (t, u, unitObj B)).adj.left_triangle_explicit
  have triF := compUnit₂_left_triangle (η₁e) (ε₁e) (η₂e) (ε₂e)
    (whiskerRightEquiv_left_triangle (assocUnit T t u) (assocCounit T t u) tri_a (unitObj B))
    (compUnit₂_left_triangle (assocUnit T (t ⊗ u) (unitObj B)) (assocCounit T (t ⊗ u) (unitObj B))
      (whiskerLeftEquivUnit T (assocUnit t u (unitObj B))) (whiskerLeftEquivCounit T (assocCounit t u (unitObj B))) tri_a₂
      (whiskerLeftEquiv_left_triangle T (assocUnit t u (unitObj B)) (assocCounit t u (unitObj B)) tri_a₁))
  have G1 := fullMate_whiskerLeft_demate (εFe) (ηFe) (ηGe) triF (pentagonator T t u (unitObj B))
  have hπ : πh = (α_ _ _ _).inv ≫ (πM).hom := rfl
  have hεG : (εG).hom = (ηGe).inv := by
    rw [compCounit₂_symm_symm_eq, Iso.symm_hom]
  have hεV : (εV).hom = (η₂e).inv := by
    rw [whiskerLeftEquivCounit_symm_eq, compCounit₂_symm_symm_eq, Iso.symm_hom]
  have hεe : (εe).hom = (η₁e).inv := by
    rw [whiskerRightEquivCounit_symm_eq, Iso.symm_hom]
  have hηe : (ηe).inv = (ε₁e).hom := by
    rw [whiskerRightEquivUnit_symm_eq, Iso.symm_inv]
  have t3 : eA ◁ (η₁e).inv = (α_ _ _ _).inv ≫ (ε₁e).hom ▷ eA ≫ (λ_ eA).hom ≫ (ρ_ eA).inv := by
    rw [← hεe, ← tri₃, ← hηe]
    simp
  have hηF : (ηFe).inv =
      ((α_ _ _ _).hom ≫ eAi ◁ (((α_ _ _ _).inv ≫ (η₂e).inv ▷ eA) ≫ (λ_ eA).hom)) ≫ (η₁e).inv := rfl
  have hA : ((Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom) ▷ eA = Y₀ := by
    calc _ = 𝟙 _ ⊗≫ eA ◁ ((pentagonator T t u (unitObj B)).inv ▷ ((A₁ ≫ a₂) ≫ eA)) ⊗≫
          (ε₁e).hom ▷ (Pi ≫ ((A₁ ≫ a₂) ≫ eA)) ⊗≫ (εV).hom ▷ eA ⊗≫ 𝟙 _ := by
          rw [lunitPentCellMirror_hom_eq]; bicat
      _ = 𝟙 _ ⊗≫ eA ◁ ((pentagonator T t u (unitObj B)).inv ▷ ((A₁ ≫ a₂) ≫ eA)) ⊗≫
          ((ε₁e).hom ▷ ((Pi ≫ (A₁ ≫ a₂)) ≫ eA) ≫ 𝟙 _ ◁ ((η₂e).inv ▷ eA)) ⊗≫ 𝟙 _ := by
          rw [hεV]; bicat
      _ = 𝟙 _ ⊗≫ eA ◁ ((pentagonator T t u (unitObj B)).inv ▷ ((A₁ ≫ a₂) ≫ eA)) ⊗≫
          ((eA ≫ eAi) ◁ ((η₂e).inv ▷ eA) ≫ (ε₁e).hom ▷ (𝟙 _ ≫ eA)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ eA ◁ ((pentagonator T t u (unitObj B)).inv ▷ ((A₁ ≫ a₂) ≫ eA)) ⊗≫
          (eA ≫ eAi) ◁ ((η₂e).inv ▷ eA) ⊗≫ eA ◁ (η₁e).inv ⊗≫ 𝟙 _ := by
          rw [t3]; bicat
      _ = 𝟙 _ ⊗≫ eA ◁ ((pentagonator T t u (unitObj B)).inv ▷ ((A₁ ≫ a₂) ≫ eA) ≫ (ηFe).inv) ⊗≫ 𝟙 _ := by
          rw [hηF]; bicat
      _ = 𝟙 _ ⊗≫ eA ◁ (Gi ◁ (πM).hom ≫ (ηGe).inv) ⊗≫ 𝟙 _ := by
          rw [← G1]
      _ = Y₀ := by
          rw [hπ, hεG]; bicat
  have hB : (𝟙 SwP ⊗≫ SwP ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv) ▷ eA = Y₀ := by
    have mir :=
      whiskerLeft_unit_transfer ηe (whiskerRightEquivCounit (assocUnit T t u).symm (unitObj B)) tri₃ (Y₀ ≫ (λ_ eA).hom)
    calc _ = SwP ◁ (λ_ eA).inv ≫ (SwP ◁ ((ηe).hom ▷ eA) ≫ SwP ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ (Y₀ ≫ (λ_ eA).hom) ▷ (eAi ≫ eA) ≫ (α_ _ _ _).inv ≫ (ηe).inv ▷ eA ≫ (λ_ eA).hom) ≫ (λ_ eA).inv := by
          bicat
      _ = SwP ◁ (λ_ eA).inv ≫ (SwP ◁ (λ_ eA).hom ≫ (Y₀ ≫ (λ_ eA).hom)) ≫ (λ_ eA).inv := by rw [mir]
      _ = Y₀ := by bicat
  calc _ = rightCancel ηe (((Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom) ▷ eA) :=
      (rightCancel_whiskerRight _ _).symm
    _ = rightCancel ηe (_ ▷ eA) := by rw [hA, ← hB]
    _ = _ :=
        rightCancel_whiskerRight _ _

set_option hygiene false in
local notation "εL₁" => (εR (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "ηL₂" => (ηR ((T ⊗ t) ⊗ u))
set_option hygiene false in
local notation "εL₂" => (εR ((T ⊗ t) ⊗ u))
set_option hygiene false in
local notation "Wr" => (runitInv ((T ⊗ t) ⊗ u) ≫ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ≫ (𝟙 T ⊗ₘ assocInv t u (unitObj B)) ≫ assocInv T (t ⊗ u) (unitObj B))
set_option hygiene false in
local notation "SwR" => (((assocInv T t u ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B) ≫ (𝟙 T ⊗ₘ assocInv t u (unitObj B))) ≫ assocInv T (t ⊗ u) (unitObj B))
set_option hygiene false in
local notation "ε₃" => (compCounit₂ (assocUnit T t (u ⊗ unitObj B)).symm (compCounit₂ (assocUnit (T ⊗ t) u (unitObj B)).symm (εR ((T ⊗ t) ⊗ u))))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (whiskerRightEquivUnit (assocCounit T t u).symm (unitObj B)) (ηR ((T ⊗ t) ⊗ u)))
set_option hygiene false in
local notation "εE'" => (compCounit₂ (whiskerRightEquivCounit (assocUnit T t u).symm (unitObj B)) (εR ((T ⊗ t) ⊗ u)))
set_option hygiene false in
local notation "Z₂" => (𝟙 (Wr ≫ (eA ≫ L₂)) ⊗≫ (L₂i ≫ Gi) ◁ (πh ▷ L₂) ⊗≫ (ε₃).hom)
set_option hygiene false in
local notation "Θh" => (runitNat (assocInv T t u)).inv
set_option hygiene false in
local notation "Ew" => (((𝟙 T ⊗ₘ assocInv t u (unitObj B)) ≫ assocInv T (t ⊗ u) (unitObj B)) ≫ runit (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "εE" => (compCounit₂ (compCounit₂ (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm) (assocUnit T (t ⊗ u) (unitObj B)).symm) (εR (T ⊗ (t ⊗ u))))
set_option hygiene false in
local notation "Ψ₁" => (𝟙 ((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ⊗≫ (runitInvNaturalityWeak (assocInv T t u)).hom ▷ (Gi ≫ Ew) ⊗≫ L₁i ◁ ((Pn).hom ▷ Ew) ⊗≫ (εE).hom)
set_option hygiene false in
local notation "T₁" => (𝟙 ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ⊗≫ (A₁ ≫ a₂) ◁ Θh ⊗≫ πh ▷ L₂ ⊗≫ 𝟙 (a₄ ≫ (a₅ ≫ L₂)))

/-- Mirror of `lunit_right_tri'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The right triangle identity of `L_{u⊗(t⊗T)}`. -/
private theorem lunit_right_tri' :
    L₂i ◁ (ηL₂).hom ⊗≫ (εL₂).hom ▷ L₂i =
      (ρ_ L₂i).hom ≫ (λ_ L₂i).inv :=
  ((runitEquiv B).app ((T ⊗ t) ⊗ u)).right_triangle_hom

/-- Mirror of `rhsTail_rotation'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The rotation of the de-mated pentagon letter through the unit of `(U_I ⊗ a_{u,t,T}) ⊙ L_{u⊗(t⊗T)}`** (UnitMates
`rhsTail_rotation`, over the weak class): two interchanges and the right triangle identity of `L_{u⊗(t⊗T)}`. -/
private theorem rhsTail_rotation' :
    𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ (Gi ≫ A₁ ≫ a₂)) ⊗≫ SwR ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv =
      𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
      ((eA ≫ L₂) ≫ Wr) ◁ (ηE).hom ⊗≫
      (eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi)) ⊗≫
      (ηE).inv := by
  symm
  calc _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
        ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
        ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ ((A₁ ≫ a₂ ≫ eA) ◁ ((ηL₂).hom ▷ eAi) ≫ πh ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
        ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
        (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
        eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫
        (ηe).inv := by
        simp only [compUnit₂, compCounit₂, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
        bicat
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
          ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ (𝟙 _ ≫ eAi) ≫ (a₄ ≫ a₅) ◁ ((ηL₂).hom ▷ eAi)) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫
          (ηe).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
          ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((Gi ≫ a₄ ≫ a₅) ◁ ((ηL₂).hom ▷ eAi) ≫ (εG).hom ▷ ((L₂ ≫ L₂i) ≫ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫
          (ηe).inv := by
        bicat
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
          ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ (𝟙 _ ≫ eAi) ≫ 𝟙 _ ◁ ((ηL₂).hom ▷ eAi)) ⊗≫
          (eA ≫ L₂) ◁ ((εL₂).hom ▷ (L₂i ≫ eAi)) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫
          (ηe).inv := by
        rw [whisker_exchange]
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
          ((eA ≫ L₂) ≫ Wr) ◁ (ηe).hom ⊗≫
          ((eA ≫ L₂) ≫ L₂i ≫ Gi) ◁ (πh ▷ eAi) ⊗≫
          ((eA ≫ L₂) ≫ L₂i) ◁ ((εG).hom ▷ eAi) ⊗≫
          (eA ≫ L₂) ◁ ((L₂i ◁ (ηL₂).hom ⊗≫ (εL₂).hom ▷ L₂i) ▷ eAi) ⊗≫
          eA ◁ ((ηL₂).inv ▷ eAi) ⊗≫
          (ηe).inv := by
        bicat
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
          eA ◁ ((L₂ ≫ L₂i) ◁ (𝟙 ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 ((T ⊗ (t ⊗ u)) ⊗ unitObj B)) ⊗≫ (Gi ≫ A₁ ≫ a₂) ◁ (ηe).hom ⊗≫ Gi ◁ (πh ▷ eAi) ⊗≫ (εG).hom ▷ eAi ⊗≫ 𝟙 (𝟙 (((T ⊗ t) ⊗ u) ⊗ unitObj B) ≫ eAi)) ≫ (ηL₂).inv ▷ (𝟙 (((T ⊗ t) ⊗ u) ⊗ unitObj B) ≫ eAi)) ⊗≫
          (ηe).inv := by
        rw [lunit_right_tri' u t T]
        bicat
    _ = 𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫
          eA ◁ ((ηL₂).inv ▷ ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 ((T ⊗ (t ⊗ u)) ⊗ unitObj B)) ≫ 𝟙 (((T ⊗ t) ⊗ u) ⊗ unitObj B) ◁ (𝟙 ((Gi ≫ A₁ ≫ a₂) ≫ 𝟙 ((T ⊗ (t ⊗ u)) ⊗ unitObj B)) ⊗≫ (Gi ≫ A₁ ≫ a₂) ◁ (ηe).hom ⊗≫ Gi ◁ (πh ▷ eAi) ⊗≫ (εG).hom ▷ eAi ⊗≫ 𝟙 (𝟙 (((T ⊗ t) ⊗ u) ⊗ unitObj B) ≫ eAi))) ⊗≫
          (ηe).inv := by
        rw [whisker_exchange]
    _ = _ := by bicat

/-- Mirror of `compCounit₂_hom'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The `hom` of `compCounit₂`, written out. -/
private theorem compCounit₂_hom' {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    (compCounit₂ ε₁ ε₂).hom =
      (α_ t₂ t₁ (s₁ ≫ s₂)).hom ≫ t₂ ◁ ((α_ t₁ s₁ s₂).inv ≫ ε₁.hom ▷ s₂ ≫ (λ_ s₂).hom) ≫ ε₂.hom := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]

/-- Mirror of `rhsTail_demate'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The tail of `Φ`(right side) de-mated (Ψ₁)** (LunitTensor `rhsTail_demate`, for the shapes of `runitInvTensorMirror_tensor_weak`): the
letters `L•_{a_{u,t,T}}`, `lunitPentCellMirror` and the counit of `(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}`, whiskered by `a_{u,t,T}` on
the right, are the axiom's head `L_{a}⁻¹ ; π` on the whiskered copy of `L_{(u⊗t)⊗T} ⊙ a_{u,t,T}` closed by the composite counit of
`a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}`. -/
private theorem rhsTail_demate' :
    Ψ₁ ▷ a₃ ≫ (λ_ a₃).hom =
      𝟙 (((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ≫ a₃) ⊗≫
      (a₃ ≫ (L₂i ≫ Gi)) ◁ T₁ ⊗≫
      a₃ ◁ (ε₃).hom ⊗≫
      𝟙 a₃ := by
  have tri_e :=
      whiskerRightEquiv_left_triangle (assocCounit T t u).symm (assocUnit T t u).symm (assocInv_tri T t u) (unitObj B)
  have triE :=
      compUnit₂_left_triangle (whiskerRightEquivUnit (assocCounit T t u).symm (unitObj B)) (whiskerRightEquivCounit (assocUnit T t u).symm (unitObj B)) (ηR ((T ⊗ t) ⊗ u)) (εR ((T ⊗ t) ⊗ u)) tri_e (lunit_tri_mirror ((T ⊗ t) ⊗ u))
  calc _ = 𝟙 _ ⊗≫
        (runitInvNaturalityWeak (assocInv T t u)).hom ▷ (Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
        L₁i ◁ (((Pn).hom ▷ (A₁ ≫ a₂) ≫ (εV).hom) ▷ (L₁ ≫ a₃)) ⊗≫
        (εL₁).hom ▷ a₃ ⊗≫
        𝟙 _ := by
        rw [compCounit₂_hom' (εV) (εL₁)]
        bicat
    _ = 𝟙 _ ⊗≫
          (εL₁).inv ▷ (a₃ ≫ L₂i ≫ Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (Θh ▷ (Wr ≫ (L₁ ≫ a₃)) ≫ (α_ _ _ _).inv ≫ (𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ eA ◁ ((ηL₂).inv ▷ (Gi ≫ A₁ ≫ a₂)) ⊗≫ SwR ◁ (ηe).hom ⊗≫ (eA ≫ Gi) ◁ (πh ▷ eAi) ⊗≫ eA ◁ ((εG).hom ▷ eAi) ⊗≫ (ηe).inv) ▷ (L₁ ≫ a₃)) ⊗≫
          (εL₁).hom ▷ a₃ ⊗≫
          𝟙 _ := by
        rw [lunitPentCell_demate, lunitInvNaturalityWeakMirror_hom_eq]
        bicat
    _ = 𝟙 _ ⊗≫
          (εL₁).inv ▷ (a₃ ≫ L₂i ≫ Gi ≫ A₁ ≫ a₂ ≫ L₁ ≫ a₃) ⊗≫
          L₁i ◁ (Θh ▷ (Wr ≫ (L₁ ≫ a₃)) ≫ (α_ _ _ _).inv ≫ (𝟙 ((eA ≫ L₂) ≫ Wr) ⊗≫ ((eA ≫ L₂) ≫ Wr) ◁ (ηE).hom ⊗≫ (eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi)) ⊗≫ (ηE).inv) ▷ (L₁ ≫ a₃)) ⊗≫
          (εL₁).hom ▷ a₃ ⊗≫
          𝟙 _ := by
        rw [rhsTail_rotation']
    _ = 𝟙 _ ⊗≫
          ((λ_ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃)))).inv ≫ (εL₁).inv ▷ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃))) ≫ (α_ _ _ _).hom ≫ L₁i ◁ ((α_ _ _ _).inv ≫ (Θh ▷ (Wr ≫ L₁ ≫ a₃) ≫ (α_ (eA ≫ L₂) Wr (L₁ ≫ a₃)).inv ≫ ((eA ≫ L₂) ≫ Wr) ◁ (λ_ (L₁ ≫ a₃)).inv ≫ ((eA ≫ L₂) ≫ Wr) ◁ ((ηE).hom ▷ (L₁ ≫ a₃)) ≫ (α_ ((eA ≫ L₂) ≫ Wr) ((eA ≫ L₂) ≫ (L₂i ≫ eAi)) (L₁ ≫ a₃)).inv ≫ ((α_ (eA ≫ L₂) Wr ((eA ≫ L₂) ≫ (L₂i ≫ eAi))).hom ≫ (eA ≫ L₂) ◁ (α_ Wr (eA ≫ L₂) (L₂i ≫ eAi)).inv) ▷ (L₁ ≫ a₃) ≫ ((eA ≫ L₂) ◁ (Z₂ ▷ (L₂i ≫ eAi))) ▷ (L₁ ≫ a₃) ≫ ((eA ≫ L₂) ◁ (λ_ (L₂i ≫ eAi)).hom) ▷ (L₁ ≫ a₃) ≫ (ηE).inv ▷ (L₁ ≫ a₃) ≫ (λ_ (L₁ ≫ a₃)).hom)) ≫ (α_ _ _ _).inv ≫ (εL₁).hom ▷ a₃ ≫ (λ_ a₃).hom) := by
        bicat
    _ = 𝟙 _ ⊗≫
          ((λ_ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃)))).inv ≫ (εL₁).inv ▷ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃))) ≫ (α_ _ _ _).hom ≫ L₁i ◁ ((α_ _ _ _).inv ≫ ((L₁ ≫ a₃) ◁ (Wr ◁ Θh) ≫ (L₁ ≫ a₃) ◁ Z₂ ≫ (ρ_ (L₁ ≫ a₃)).hom)) ≫ (α_ _ _ _).inv ≫ (εL₁).hom ▷ a₃ ≫ (λ_ a₃).hom) := by
        have Mt := mateTail_transfer (ηE) (εE') triE (runitNat (assocInv T t u)).symm Z₂
        simp only [Iso.symm_hom, Iso.symm_inv] at Mt
        rw [Mt]
    _ = 𝟙 _ ⊗≫
          ((λ_ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃)))).inv ≫ (εL₁).inv ▷ (a₃ ≫ (Wr ≫ (L₁ ≫ a₃))) ≫ (α_ _ _ _).hom ≫ L₁i ◁ ((α_ _ _ _).inv ≫ (L₁ ≫ a₃) ◁ (Wr ◁ Θh ≫ Z₂) ≫ (ρ_ (L₁ ≫ a₃)).hom) ≫ (α_ _ _ _).inv ≫ (εL₁).hom ▷ a₃ ≫ (λ_ a₃).hom) := by
        bicat
    _ = 𝟙 _ ⊗≫
          (a₃ ◁ (Wr ◁ Θh ≫ Z₂) ≫ (ρ_ a₃).hom) := by
        rw [counit_conj_transfer (εL₁) (Wr ◁ Θh ≫ Z₂)]
    _ = _ := by
        bicat

end Tail

section LHS

/-- Mirror of `map₂_demate₀` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). Transport of a de-mating identity through a pseudofunctor `F : B ⥤ᵖ B` (the variant of UnitMates' `Pseudofunctor.map₂_demate`
without the middle factor): if `θ : p' ⟶ q'` de-mates to `D : q ⟶ p` along the unit `η` of `p ⊣ p'` and the counit `ε` of
`q' ⊣ q`, then `F.map₂ θ` de-mates to `F.map₂ D` along the carried unit and counit. -/
private theorem map₂_demate₀ (F : B ⥤ᵖ B) {X Y : B} {p : X ⟶ Y} {p' : Y ⟶ X} (η : 𝟙 X ≅ p ≫ p') {q : X ⟶ Y} {q' : Y ⟶ X} (ε : q' ≫ q ≅ 𝟙 Y) (θ : p' ⟶ q') (D : q ⟶ p) (h : (λ_ q).inv ≫ η.hom ▷ q ≫ (α_ p p' q).hom ≫ p ◁ (θ ▷ q ≫ ε.hom) ≫ (ρ_ p).hom = D) :
    (λ_ (F.map q)).inv ≫ ((F.mapId X).inv ≫ F.map₂ η.hom ≫ (F.mapComp p p').hom) ▷ F.map q ≫ (α_ (F.map p) (F.map p') (F.map q)).hom ≫ F.map p ◁ (F.map₂ θ ▷ F.map q ≫ ((F.mapComp q' q).inv ≫ F.map₂ ε.hom ≫ (F.mapId Y).hom)) ≫ (ρ_ (F.map p)).hom =
      F.map₂ D := by
  have h2 : η.hom ▷ q ≫ (α_ p p' q).hom ≫ p ◁ (θ ▷ q ≫ ε.hom) ≫ (ρ_ p).hom = (λ_ q).hom ≫ D := by
    rw [← h]; simp
  have h3 := congrArg F.map₂ h2
  simp only [F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, F.map₂_left_unitor, F.map₂_right_unitor, Category.assoc, whiskerLeft_comp, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc] at h3
  rw [cancel_epi] at h3
  calc _ = (λ_ (F.map q)).inv ≫ (F.mapId X).inv ▷ F.map q ≫ (F.map₂ η.hom ▷ F.map q ≫ (F.mapComp p p').hom ▷ F.map q ≫ (α_ (F.map p) (F.map p') (F.map q)).hom ≫ F.map p ◁ F.map₂ θ ▷ F.map q ≫ F.map p ◁ (F.mapComp q' q).inv ≫ F.map p ◁ F.map₂ ε.hom ≫ F.map p ◁ (F.mapId Y).hom ≫ (ρ_ (F.map p)).hom) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h3]; simp

/-- Mirror of `map₂_compCounit₂` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). A pseudofunctor `F : B ⥤ᵖ B` carries the composite counit `compCounit₂ ε₁ ε₂` to the composite of the carried counits, the
composition constraints of `F` at the two composites in front. -/
private theorem map₂_compCounit₂ (F : B ⥤ᵖ B) {a b c : B} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} (ε₁ : t₁ ≫ s₁ ≅ 𝟙 b) (ε₂ : t₂ ≫ s₂ ≅ 𝟙 c) :
    (F.mapComp (t₂ ≫ t₁) (s₁ ≫ s₂)).inv ≫ F.map₂ (compCounit₂ ε₁ ε₂).hom ≫ (F.mapId c).hom =
      (F.mapComp t₂ t₁).hom ▷ F.map (s₁ ≫ s₂) ≫ (F.map t₂ ≫ F.map t₁) ◁ (F.mapComp s₁ s₂).hom ≫ (α_ _ _ _).hom ≫ F.map t₂ ◁ ((α_ _ _ _).inv ≫ ((F.mapComp t₁ s₁).inv ≫ F.map₂ ε₁.hom ≫ (F.mapId b).hom) ▷ F.map s₂ ≫ (λ_ _).hom) ≫ ((F.mapComp t₂ s₂).inv ≫ F.map₂ ε₂.hom ≫ (F.mapId c).hom) := by
  simp only [compCounit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, Pseudofunctor.map₂_associator_inv, F.map₂_left_unitor, Category.assoc, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight_assoc, hom_inv_whiskerRight_assoc, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  bicat

/-- Mirror of `lunitInvTensor_demate₀` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **D2°: `runitInvTensor u t` de-mated along `L_u ⊗ U_t` and `a_{I,u,t} ⊙ L_{u⊗t}` is `λ_{u,t}⁻¹`** (the `runitInvTensor'_demate` of
UnitMates for `λ•` itself). -/
private theorem lunitInvTensorMirror_demate₀ (u t : B) :
    (λ_ (assocInv t u (unitObj B) ≫ runit (t ⊗ u))).inv ≫ (whiskerLeftEquivUnit t (ηR u)).hom ▷ (assocInv t u (unitObj B) ≫ runit (t ⊗ u)) ≫ (α_ _ _ _).hom ≫ (𝟙 t ⊗ₘ runit u) ◁ ((runitInvTensor t u).hom ▷ (assocInv t u (unitObj B) ≫ runit (t ⊗ u)) ≫ (compCounit₂ (assocUnit t u (unitObj B)).symm (εR (t ⊗ u))).hom) ≫ (ρ_ _).hom =
      (rightTwoUnitorAssocInv t u).hom := by
  have tri := whiskerLeftEquiv_left_triangle t (ηR u) (εR u) (lunit_tri_mirror u)
  have D := lunitInvTensorMirror_demate' u t
  calc _ = 𝟙 _ ⊗≫
        ((whiskerLeftEquivUnit t (ηR u)).hom ▷ (assocInv t u (unitObj B) ≫ runit (t ⊗ u)) ≫ ((𝟙 t ⊗ₘ runit u) ≫ (𝟙 t ⊗ₘ runitInv u)) ◁ (rightTwoUnitorAssocInv t u).hom) ⊗≫
        (𝟙 t ⊗ₘ runit u) ◁ (whiskerLeftEquivCounit t (εR u)).hom ⊗≫
        𝟙 _ := by
        rw [D]; bicat
    _ = 𝟙 _ ⊗≫
          (𝟙 _ ◁ (rightTwoUnitorAssocInv t u).hom ≫ (whiskerLeftEquivUnit t (ηR u)).hom ▷ (𝟙 t ⊗ₘ runit u)) ⊗≫
          (𝟙 t ⊗ₘ runit u) ◁ (whiskerLeftEquivCounit t (εR u)).hom ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫
          (rightTwoUnitorAssocInv t u).hom ⊗≫
          ((whiskerLeftEquivUnit t (ηR u)).hom ▷ (𝟙 t ⊗ₘ runit u) ≫ (α_ _ _ _).hom ≫ (𝟙 t ⊗ₘ runit u) ◁ (whiskerLeftEquivCounit t (εR u)).hom) ⊗≫
          𝟙 _ := by
        bicat
    _ = _ := by rw [tri]; bicat

end LHS

section Final

variable (u t T : B)

set_option hygiene false in
local notation "fM" => (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u))
set_option hygiene false in
local notation "fP" => (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runit u))
set_option hygiene false in
local notation "a₁" => (assocInv t u (unitObj B))
set_option hygiene false in
local notation "a₁i" => (assoc t u (unitObj B))
set_option hygiene false in
local notation "A₁" => (𝟙 T ⊗ₘ assocInv t u (unitObj B))
set_option hygiene false in
local notation "A₁i" => (𝟙 T ⊗ₘ assoc t u (unitObj B))
set_option hygiene false in
local notation "a₂" => (assocInv T (t ⊗ u) (unitObj B))
set_option hygiene false in
local notation "a₂i" => (assoc T (t ⊗ u) (unitObj B))
set_option hygiene false in
local notation "a₃" => (assocInv T t u)
set_option hygiene false in
local notation "a₃i" => (assoc T t u)
set_option hygiene false in
local notation "a₄" => (assocInv T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "a₄i" => (assoc T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "a₅" => (assocInv (T ⊗ t) u (unitObj B))
set_option hygiene false in
local notation "a₅i" => (assoc (T ⊗ t) u (unitObj B))
set_option hygiene false in
local notation "L₀" => (runit (t ⊗ u))
set_option hygiene false in
local notation "L₀i" => (runitInv (t ⊗ u))
set_option hygiene false in
local notation "L₁" => (runit (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "L₁i" => (runitInv (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "L₂" => (runit ((T ⊗ t) ⊗ u))
set_option hygiene false in
local notation "L₂i" => (runitInv ((T ⊗ t) ⊗ u))
set_option hygiene false in
local notation "eA" => (assocInv T t u ⊗ₘ 𝟙 (unitObj B))
set_option hygiene false in
local notation "Gi" => (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "sI" => (𝟙 (T ⊗ t) ⊗ₘ runitInv u)
set_option hygiene false in
local notation "pI" => (𝟙 (T ⊗ t) ⊗ₘ runit u)
set_option hygiene false in
local notation "sII" => ((𝟙 T ⊗ₘ 𝟙 t) ⊗ₘ runitInv u)
set_option hygiene false in
local notation "pII" => ((𝟙 T ⊗ₘ 𝟙 t) ⊗ₘ runit u)
set_option hygiene false in
local notation "aN" => (assocInvNat (𝟙 T) (𝟙 t) (runit u))
set_option hygiene false in
local notation "aN'" => (assocInvNat (𝟙 T) (𝟙 t) (runitInv u))
set_option hygiene false in
local notation "tIR" => (tensorIdLeft T t (runit u))
set_option hygiene false in
local notation "tIR'" => (tensorIdLeft T t (runitInv u))
set_option hygiene false in
local notation "wRU" => (whiskerLeftEquivUnit (T ⊗ t) (ηR u))
set_option hygiene false in
local notation "ηF" => (whiskerLeftEquivUnit T (whiskerLeftEquivUnit t (ηR u)))
set_option hygiene false in
local notation "εF" => (whiskerLeftEquivCounit T (whiskerLeftEquivCounit t (εR u)))
set_option hygiene false in
local notation "εA₁" => (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm)
set_option hygiene false in
local notation "ηA₁" => (whiskerLeftEquivUnit T (assocCounit t u (unitObj B)).symm)
set_option hygiene false in
local notation "εV" => (compCounit₂ (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm) (assocUnit T (t ⊗ u) (unitObj B)).symm)
set_option hygiene false in
local notation "ηV" => (compUnit₂ (whiskerLeftEquivUnit T (assocCounit t u (unitObj B)).symm) (assocCounit T (t ⊗ u) (unitObj B)).symm)
set_option hygiene false in
local notation "εL₁" => (εR (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "Ew" => (((𝟙 T ⊗ₘ assocInv t u (unitObj B)) ≫ assocInv T (t ⊗ u) (unitObj B)) ≫ runit (T ⊗ (t ⊗ u)))
set_option hygiene false in
local notation "Gw" => (runitInv (T ⊗ (t ⊗ u)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B)))
set_option hygiene false in
local notation "εE" => (compCounit₂ (compCounit₂ (whiskerLeftEquivCounit T (assocUnit t u (unitObj B)).symm) (assocUnit T (t ⊗ u) (unitObj B)).symm) (εR (T ⊗ (t ⊗ u))))
set_option hygiene false in
local notation "ηE" => (compUnit₂ (compUnit₂ (whiskerLeftEquivUnit T (assocCounit t u (unitObj B)).symm) (assocCounit T (t ⊗ u) (unitObj B)).symm) (ηR (T ⊗ (t ⊗ u))))
set_option hygiene false in
local notation "Pn" => (lunitPentCellMirror u t T)
set_option hygiene false in
local notation "πh" => (pentRev T t u (unitObj B)).hom
set_option hygiene false in
local notation "ηE₅" => (compUnit₂ (assocCounit (T ⊗ t) u (unitObj B)).symm (ηR ((T ⊗ t) ⊗ u)))
set_option hygiene false in
local notation "λiU" => (rightTwoUnitorAssocInv (T ⊗ t) u).hom
set_option hygiene false in
local notation "Θh" => (runitNat (assocInv T t u)).inv
set_option hygiene false in
local notation "ε₃" => (compCounit₂ (assocUnit T t (u ⊗ unitObj B)).symm (compCounit₂ (assocUnit (T ⊗ t) u (unitObj B)).symm (εR ((T ⊗ t) ⊗ u))))
set_option hygiene false in
local notation "η₃'" => (compUnit₂ (assocCounit T t (u ⊗ unitObj B)).symm (compUnit₂ (assocCounit (T ⊗ t) u (unitObj B)).symm (ηR ((T ⊗ t) ⊗ u))))
set_option hygiene false in
local notation "E₃" => (assocInv T t (u ⊗ unitObj B) ≫ (assocInv (T ⊗ t) u (unitObj B) ≫ runit ((T ⊗ t) ⊗ u)))
set_option hygiene false in
local notation "E₃i" => ((runitInv ((T ⊗ t) ⊗ u) ≫ assoc (T ⊗ t) u (unitObj B)) ≫ assoc T t (u ⊗ unitObj B))
set_option hygiene false in
local notation "T₁" => (𝟙 ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ⊗≫ (A₁ ≫ a₂) ◁ Θh ⊗≫ πh ▷ L₂ ⊗≫ 𝟙 (a₄ ≫ (a₅ ≫ L₂)))
set_option hygiene false in
local notation "T₂e" => (a₄ ◁ (rightTwoUnitorAssocInv (T ⊗ t) u).hom ≫ a₄ ◁ (tensorIdLeft T t (runit u)).inv ≫ (assocInvNat (𝟙 T) (𝟙 t) (runit u)).inv)
set_option hygiene false in
local notation "Ψ₁" => (𝟙 ((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ⊗≫ (runitInvNaturalityWeak (assocInv T t u)).hom ▷ (Gi ≫ Ew) ⊗≫ L₁i ◁ ((Pn).hom ▷ Ew) ⊗≫ (εE).hom)
set_option hygiene false in
local notation "N₀" => ((α_ (𝟙 T ⊗ₘ assocInv t u (unitObj B)) (assocInv T (t ⊗ u) (unitObj B)) (runit (T ⊗ (t ⊗ u)))).hom ≫ (𝟙 T ⊗ₘ assocInv t u (unitObj B)) ◁ (rightTwoUnitorAssocInv T (t ⊗ u)).hom ≫ (tensorLeftIso₁₂ T (rightTwoUnitorAssocInv t u).symm).inv)
set_option hygiene false in
local notation "Φ[" θ "]" => ((λ_ Ew).inv ≫ (ηF).hom ▷ Ew ≫ (α_ fP fM Ew).hom ≫ fP ◁ (θ ▷ Ew ≫ (εE).hom) ≫ (ρ_ fP).hom)
set_option hygiene false in
local notation "LHSc" => ((𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (runitInvTensor t u).hom) ⊗≫ (tensorLeftComp T (runitInv (t ⊗ u)) (assoc t u (unitObj B))).inv ⊗≫ (runitInvTensor T (t ⊗ u)).hom ▷ (𝟙 T ⊗ₘ assoc t u (unitObj B)) ⊗≫ 𝟙 _ : 𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u) ⟶ runitInv (T ⊗ (t ⊗ u)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))))
set_option hygiene false in
local notation "RHSc" => ((𝟙 _ ⊗≫ (assocCounit T t u).inv ▷ (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u)) ⊗≫ assocInv T t u ◁ (assocNat (𝟙 T) (𝟙 t) (runitInv u)).inv ⊗≫ assocInv T t u ◁ ((tensorIdLeft T t (runitInv u)).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫ assocInv T t u ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫ (runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫ runitInv (T ⊗ (t ⊗ u)) ◁ (lunitPentCellMirror u t T).hom ⊗≫ 𝟙 _ : 𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u) ⟶ runitInv (T ⊗ (t ⊗ u)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))))

set_option hygiene false in
local notation "η₄" => (assocCounit T t (u ⊗ unitObj B)).symm
set_option hygiene false in
local notation "Qc" => ((η₄).hom ≫ a₄ ◁ ((λ_ a₄i).inv ≫ ((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i) ≫ (tIR).inv ▷ (L₂i ≫ a₅i)) ▷ a₄i) ≫ (α_ a₄ (pII ≫ (L₂i ≫ a₅i)) a₄i).inv ≫ ((α_ a₄ pII (L₂i ≫ a₅i)).inv ≫ (aN).inv ▷ (L₂i ≫ a₅i)) ▷ a₄i ≫ (α_ (fP ≫ a₃) (L₂i ≫ a₅i) a₄i).hom)
set_option hygiene false in
local notation "ℓ₁" => ((tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (runitInvTensor t u).hom))
set_option hygiene false in
local notation "ℓ₂" => (tensorLeftComp T (runitInv (t ⊗ u)) (assoc t u (unitObj B))).inv
set_option hygiene false in
local notation "λ•₁" => (runitInvTensor T (t ⊗ u)).hom
set_option hygiene false in
local notation "λi₁" => (rightTwoUnitorAssocInv T (t ⊗ u)).hom
set_option hygiene false in
local notation "wRE₀" => (whiskerLeftEquivCounit T (εR (t ⊗ u))).hom
set_option hygiene false in
local notation "tRC₁" => (tensorLeftComp T (assocInv t u (unitObj B)) (runit (t ⊗ u)))
set_option hygiene false in
local notation "s₀" => (𝟙 T ⊗ₘ runitInv (t ⊗ u))
set_option hygiene false in
local notation "p₀" => (𝟙 T ⊗ₘ runit (t ⊗ u))
set_option hygiene false in
local notation "q₀" => (𝟙 T ⊗ₘ (assocInv t u (unitObj B) ≫ runit (t ⊗ u)))

/-- Mirror of `wREC_hom'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `whiskerLeftEquivCounit` on `hom`, written out. -/
private theorem wRECMirror_hom' {Y Z : B} {s : Y ⟶ Z} {s' : Z ⟶ Y} (ε : s' ≫ s ≅ 𝟙 Z) (W : B) :
    (tensorLeftComp W s' s).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ ε.hom) ≫ ((tensorFun B).mapId (W, Z)).hom =
      (whiskerLeftEquivCounit W ε).hom := by
  simp only [whiskerLeftEquivCounit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, Iso.trans_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv]

/-- Mirror of `tRI_inv'` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `(tensorRightIso₁₂ e W)⁻¹` is the tensorator followed by `⊗` of `(e⁻¹, 𝟙)`. -/
private theorem tRIMirror_inv' {X Y U : B} {s : X ⟶ Y} {t₁ : X ⟶ U} {t₂ : U ⟶ Y} (e : s ≅ t₁ ≫ t₂) (W : B) :
    (tensorLeftIso₁₂ W e).inv =
      (tensorLeftComp W t₁ t₂).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ e.inv) := by
  simp only [tensorLeftIso₁₂, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]

set_option hygiene false in
local notation "q₀'" => (𝟙 T ⊗ₘ (runitInv (t ⊗ u) ≫ assoc t u (unitObj B)))
set_option hygiene false in
local notation "εA₁h" => ((tensorLeftComp T (assoc t u (unitObj B)) (assocInv t u (unitObj B))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (assocUnit t u (unitObj B)).inv) ≫ ((tensorFun B).mapId (T, (t ⊗ u) ⊗ unitObj B)).hom)
set_option hygiene false in
local notation "wRE₀h" => ((tensorLeftComp T (runitInv (t ⊗ u)) (runit (t ⊗ u))).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (εR (t ⊗ u)).hom) ≫ ((tensorFun B).mapId (T, t ⊗ u)).hom)

/-- Mirror of `lhs_demate` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The left side of `runitInvTensorMirror_tensor_weak` de-mated (hL):** `Φ` of the left side is `(a_{I,u,t} ⊗ U_T) ◁ λ_{u⊗t,T}⁻¹` followed by
`(λ_{u,t} ⊗ U_T)⁻¹` (`tensorRightIso₁₂`): D1 at `(u ⊗ t, T)`, D2° at `(u, t)` carried by `− ⊗ T` (`map₂_demate₀`, `map₂_compCounit₂`),
and the interchanges. -/
private theorem lhs_demate :
    Φ[LHSc] =
      N₀ := by
  have D1 := lunitInvTensorMirror_demate' (t ⊗ u) T
  rw [← wRECMirror_hom'] at D1
  have D2 :=
      map₂_demate₀ (tensorLeft T) (whiskerLeftEquivUnit t (ηR u)) (compCounit₂ (assocUnit t u (unitObj B)).symm (εR (t ⊗ u))) (runitInvTensor t u).hom (rightTwoUnitorAssocInv t u).hom (lunitInvTensorMirror_demate₀ u t)
  rw [← whiskerLeftEquivUnit_hom_eq, map₂_compCounit₂] at D2
  simp only [tensorLeft_map, tensorLeft_map₂, tensorLeft_mapComp_eq, tensorLeft_mapId, Iso.symm_hom, Iso.symm_inv, Category.assoc] at D2
  have ex₀ : λ•₁ ▷ ((A₁i ≫ A₁) ≫ (a₂ ≫ L₁)) ≫ (L₁i ≫ a₂i) ◁ (εA₁h ▷ (a₂ ≫ L₁)) = s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁)) ≫ λ•₁ ▷ (𝟙 _ ≫ (a₂ ≫ L₁)) := by
    rw [← whisker_exchange]
  have ex₁ : fP ◁ (ℓ₂ ▷ (A₁ ≫ p₀)) ≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).hom) = fP ◁ (q₀' ◁ (tRC₁).hom) ≫ fP ◁ (ℓ₂ ▷ q₀) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
  have ex₂ : fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ≫ fP ◁ (q₀' ◁ (tRC₁).hom) = fP ◁ (fM ◁ (tRC₁).hom) ≫ fP ◁ (ℓ₁ ▷ q₀) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]
  have ex₃ : (ηF).hom ▷ (A₁ ≫ p₀) ≫ (fP ≫ fM) ◁ (tRC₁).hom = 𝟙 _ ◁ (tRC₁).hom ≫ (ηF).hom ▷ q₀ := by
    rw [← whisker_exchange]
  calc _ = 𝟙 _ ⊗≫
        (ηF).hom ▷ Ew ⊗≫
        fP ◁ (ℓ₁ ▷ Ew) ⊗≫
        fP ◁ (ℓ₂ ▷ Ew) ⊗≫
        fP ◁ (λ•₁ ▷ ((A₁i ≫ A₁) ≫ (a₂ ≫ L₁)) ≫ (L₁i ≫ a₂i) ◁ (εA₁h ▷ (a₂ ≫ L₁))) ⊗≫
        fP ◁ (L₁i ◁ ((assocUnit T (t ⊗ u) (unitObj B)).inv ▷ L₁)) ⊗≫
        fP ◁ (εL₁).hom ⊗≫
        𝟙 _ := by
        rw [compCounit₂_hom' (εV) (εL₁), compCounit₂_hom' (εA₁) (assocUnit T (t ⊗ u) (unitObj B)).symm, ← wRECMirror_hom' (assocUnit t u (unitObj B)).symm T]
        bicat
    _ = 𝟙 _ ⊗≫
          (ηF).hom ▷ Ew ⊗≫
          fP ◁ (ℓ₁ ▷ Ew) ⊗≫
          fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁)) ≫ λ•₁ ▷ (𝟙 _ ≫ (a₂ ≫ L₁))) ⊗≫
          fP ◁ (L₁i ◁ ((assocUnit T (t ⊗ u) (unitObj B)).inv ▷ L₁)) ⊗≫
          fP ◁ (εL₁).hom ⊗≫
          𝟙 _ := by
        rw [ex₀]
    _ = 𝟙 _ ⊗≫
          (ηF).hom ▷ Ew ⊗≫
          fP ◁ (ℓ₁ ▷ Ew) ⊗≫
          fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁))) ⊗≫
          fP ◁ (λ•₁ ▷ (a₂ ≫ L₁) ≫ (compCounit₂ (assocUnit T (t ⊗ u) (unitObj B)).symm (εL₁)).hom) ⊗≫
          𝟙 _ := by
        rw [compCounit₂_hom' (assocUnit T (t ⊗ u) (unitObj B)).symm (εL₁)]
        bicat
    _ = 𝟙 _ ⊗≫
          (ηF).hom ▷ Ew ⊗≫
          fP ◁ (ℓ₁ ▷ Ew) ⊗≫
          fP ◁ (ℓ₂ ▷ Ew) ⊗≫
          fP ◁ (s₀ ◁ (εA₁h ▷ (a₂ ≫ L₁))) ⊗≫
          fP ◁ (s₀ ◁ λi₁ ≫ wRE₀h) ⊗≫
          𝟙 _ := by
        rw [D1]
    _ = 𝟙 _ ⊗≫
          ((𝟙 A₁ ⊗≫ (ηF).hom ▷ A₁ ⊗≫ fP ◁ (ℓ₁ ▷ A₁) ⊗≫ fP ◁ (ℓ₂ ▷ A₁) ⊗≫ fP ◁ (s₀ ◁ εA₁h) ⊗≫ 𝟙 (fP ≫ s₀)) ▷ (a₂ ≫ L₁) ≫ (fP ≫ s₀) ◁ λi₁) ⊗≫
          fP ◁ wRE₀h ⊗≫
          𝟙 _ := by
        bicat
    _ = 𝟙 _ ⊗≫
          (A₁ ◁ λi₁ ≫ (𝟙 A₁ ⊗≫ (ηF).hom ▷ A₁ ⊗≫ fP ◁ (ℓ₁ ▷ A₁) ⊗≫ fP ◁ (ℓ₂ ▷ A₁) ⊗≫ fP ◁ (s₀ ◁ εA₁h) ⊗≫ 𝟙 (fP ≫ s₀)) ▷ p₀) ⊗≫
          fP ◁ wRE₀h ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (ηF).hom ▷ (A₁ ≫ p₀) ⊗≫ fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ⊗≫ fP ◁ (ℓ₂ ▷ (A₁ ≫ p₀)) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ ((tRC₁).hom ≫ (tRC₁).inv)) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [Iso.hom_inv_id, whiskerLeft_id]; bicat
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (ηF).hom ▷ (A₁ ≫ p₀) ⊗≫ fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ⊗≫ (fP ◁ (ℓ₂ ▷ (A₁ ≫ p₀)) ≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).hom)) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        bicat
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (ηF).hom ▷ (A₁ ≫ p₀) ⊗≫ (fP ◁ (ℓ₁ ▷ (A₁ ≫ p₀)) ≫ fP ◁ (q₀' ◁ (tRC₁).hom)) ⊗≫ fP ◁ (ℓ₂ ▷ q₀) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [ex₁]; bicat
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ ((ηF).hom ▷ (A₁ ≫ p₀) ≫ (fP ≫ fM) ◁ (tRC₁).hom) ⊗≫ fP ◁ (ℓ₁ ▷ q₀) ⊗≫ fP ◁ (ℓ₂ ▷ q₀) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [ex₂]; bicat
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (𝟙 _ ⊗≫ (𝟙 _ ◁ (tRC₁).hom ≫ (ηF).hom ▷ q₀) ⊗≫ fP ◁ (ℓ₁ ▷ q₀) ⊗≫ fP ◁ (ℓ₂ ▷ q₀) ⊗≫ fP ◁ ((s₀ ≫ A₁i) ◁ (tRC₁).inv) ⊗≫ fP ◁ (s₀ ◁ (εA₁h ▷ p₀)) ⊗≫ fP ◁ wRE₀h ⊗≫ 𝟙 _) := by
        rw [ex₃]
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (tRC₁).hom ≫ ((λ_ q₀).inv ≫ (ηF).hom ▷ q₀ ≫ (α_ fP fM q₀).hom ≫ fP ◁ (ℓ₁ ▷ q₀ ≫ ℓ₂ ▷ q₀ ≫ (s₀ ≫ A₁i) ◁ (tRC₁).inv ≫ (α_ _ _ _).hom ≫ s₀ ◁ ((α_ _ _ _).inv ≫ εA₁h ▷ p₀ ≫ (λ_ p₀).hom) ≫ wRE₀h) ≫ (ρ_ fP).hom) := by
        bicat
    _ = (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (tRC₁).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (rightTwoUnitorAssocInv t u).hom) := by
        exact congrArg (fun x => (α_ A₁ a₂ L₁).hom ≫ A₁ ◁ λi₁ ≫ (tRC₁).hom ≫ x) D2
    _ = _ := by rw [tRIMirror_inv']; rfl

/-- Mirror of `rhs_demate` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **The right side of `runitInvTensorMirror_tensor_weak` de-mated (hR):** `Φ` of the right side is the same normal form as that of the left
side (LunitTensor `runitInvTensor_tensor_rhs_demate`, for the shapes of the weak statement): after `▷ a_{u,t,T}` the letters de-mate
(`head_eq_mirror`, `assocNatMirror_lunitInv_demate'`, `runitInvTensorMirror_unit_eq'`, `rhsTail_demate'`) to the two sides of Stay's `unit_IYZW`, with the
composite left triangle of `a_{I⊗u,t,T} ⊙ a_{I,u,t⊗T} ⊙ L_{u⊗(t⊗T)}` closing the units against the counits. -/
private theorem rhs_demate :
    Φ[RHSc] =
      N₀ := by
  have tri₄ := (assocInv_tri T t (u ⊗ unitObj B))
  have tri₅ := (assocInv_tri (T ⊗ t) u (unitObj B))
  have triE₅ :=
      compUnit₂_left_triangle (assocCounit (T ⊗ t) u (unitObj B)).symm (assocUnit (T ⊗ t) u (unitObj B)).symm (ηR ((T ⊗ t) ⊗ u)) (εR ((T ⊗ t) ⊗ u)) tri₅ (lunit_tri_mirror ((T ⊗ t) ⊗ u))
  have tri₃ :=
      compUnit₂_left_triangle (assocCounit T t (u ⊗ unitObj B)).symm (assocUnit T t (u ⊗ unitObj B)).symm (ηE₅) (compCounit₂ (assocUnit (T ⊗ t) u (unitObj B)).symm (εR ((T ⊗ t) ⊗ u))) tri₄ triE₅
  have c1 : A₁ ◁ a₂ ◁ (runitNat (assocInv T t u)).inv ≫ A₁ ◁ a₂ ◁ (runitNat (assocInv T t u)).hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, whiskerLeft_id]
  have c2 : (aN).hom ≫ a₄ ◁ (tIR).hom ≫ a₄ ◁ (tIR).inv ≫ (aN).inv = 𝟙 _ := by simp
  have key : Φ[RHSc] ▷ a₃ = N₀ ▷ a₃ := by
    calc _ = 𝟙 _ ⊗≫
          (ηF).hom ▷ (Ew ≫ a₃) ⊗≫
          fP ◁ (((assocCounit T t u).inv ▷ fM ≫ (α_ _ _ _).hom ≫ a₃ ◁ (assocNat (𝟙 T) (𝟙 t) (runitInv u)).inv) ▷ (Ew ≫ a₃)) ⊗≫
          fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
          fP ◁ (a₃ ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
          fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
          fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
          fP ◁ ((εE).hom ▷ a₃) ⊗≫
          𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            ((ηF).hom ▷ (𝟙 (T ⊗ (t ⊗ (u ⊗ unitObj B))) ≫ (Ew ≫ a₃)) ≫ (fP ≫ fM) ◁ ((η₄).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((aN').hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ (a₃ ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          rw [head_eq_mirror]; bicat
      _ = 𝟙 _ ⊗≫
            (𝟙 (T ⊗ (t ⊗ (u ⊗ unitObj B))) ◁ ((η₄).hom ▷ (Ew ≫ a₃)) ≫ (ηF).hom ▷ ((a₄ ≫ a₄i) ≫ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((aN').hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (a₃ ◁ ((tIR').hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ (a₃ ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            ((λ_ a₄).inv ≫ (ηF).hom ▷ a₄ ≫ (α_ _ _ _).hom ≫ fP ◁ (aN').hom ≫ fP ◁ (assocInv T t u ◁ (tIR').hom)) ▷ (a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (a₃ ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            ((ρ_ a₄).inv ≫ a₄ ◁ (wRU).hom ≫ a₄ ◁ ((tIR).inv ▷ sI) ≫ (α_ _ _ _).inv ≫ (aN).inv ▷ sI ≫ (α_ _ _ _).hom) ▷ (a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (a₃ ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          rw [assocNatMirror_lunitInv_demate']
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            ((aN).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃) ≫ (fP ≫ a₃) ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            ((a₄ ≫ pII) ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃)) ≫ (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ (sI ≫ a₄i ≫ Ew ≫ a₃) ≫ pII ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃))) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ ((wRU).hom ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ (pI ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ (a₄i ≫ Ew ≫ a₃)) ≫ (tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((wRU).hom ≫ pI ◁ (runitInvTensor (T ⊗ t) u).hom) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ ((runitInvNaturalityWeak (assocInv T t u)).hom ▷ (a₅i ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            fP ◁ (L₁i ◁ ((Pn).hom ▷ (Ew ≫ a₃))) ⊗≫
            fP ◁ ((εE).hom ▷ a₃) ⊗≫
            𝟙 _ := by
          rw [lunitInvTensorMirror_unit_eq']
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (Ψ₁ ▷ a₃ ≫ (λ_ a₃).hom) ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (η₄).hom ▷ (Ew ≫ a₃) ⊗≫
            a₄ ◁ (((ηE₅).hom ≫ λiU ▷ (L₂i ≫ a₅i)) ▷ (a₄i ≫ Ew ≫ a₃)) ⊗≫
            a₄ ◁ ((tIR).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃)) ⊗≫
            (aN).inv ▷ ((L₂i ≫ a₅i) ≫ a₄i ≫ Ew ≫ a₃) ⊗≫
            fP ◁ (𝟙 (((a₃ ≫ L₂i) ≫ (Gi ≫ Ew)) ≫ a₃) ⊗≫ (a₃ ≫ (L₂i ≫ Gi)) ◁ T₁ ⊗≫ a₃ ◁ (ε₃).hom ⊗≫ 𝟙 a₃) ⊗≫
            𝟙 _ := by
          rw [rhsTail_demate']
      _ = 𝟙 _ ⊗≫
            (Qc ▷ ((A₁ ≫ (a₂ ≫ L₁)) ≫ a₃) ≫ ((fP ≫ a₃) ≫ ((L₂i ≫ a₅i) ≫ a₄i)) ◁ T₁) ⊗≫
            (fP ≫ a₃) ◁ (ε₃).hom ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            (𝟙 (T ⊗ (t ⊗ (u ⊗ unitObj B))) ◁ T₁ ≫ Qc ▷ E₃) ⊗≫
            (fP ≫ a₃) ◁ (ε₃).hom ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫
            T₁ ⊗≫
            (η₃').hom ▷ E₃ ⊗≫
            (T₂e ▷ (E₃i ≫ E₃) ≫ (fP ≫ a₃) ◁ (ε₃).hom) ⊗≫
            𝟙 _ := by
          simp only [compUnit₂, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
          bicat
      _ = 𝟙 _ ⊗≫
            T₁ ⊗≫
            (η₃').hom ▷ E₃ ⊗≫
            (E₃ ◁ (ε₃).hom ≫ T₂e ▷ 𝟙 _) ⊗≫
            𝟙 _ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫
            T₁ ⊗≫
            ((η₃').hom ▷ E₃ ≫ (α_ _ _ _).hom ≫ E₃ ◁ (ε₃).hom) ⊗≫
            T₂e ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            T₁ ⊗≫
            ((λ_ E₃).hom ≫ (ρ_ E₃).inv) ⊗≫
            T₂e ⊗≫
            𝟙 _ := by
          rw [tri₃]
      _ = 𝟙 _ ⊗≫
            A₁ ◁ a₂ ◁ (runitNat (assocInv T t u)).inv ⊗≫
            ((pentRev T t u (unitObj B)).hom ▷ runit ((T ⊗ t) ⊗ u) ⊗≫ assocInv T t (u ⊗ unitObj B) ◁ (rightTwoUnitorAssocInv (T ⊗ t) u).hom) ⊗≫
            a₄ ◁ (tIR).inv ⊗≫
            (aN).inv ⊗≫
            𝟙 _ := by
          bicat
      _ = 𝟙 _ ⊗≫
            A₁ ◁ a₂ ◁ (runitNat (assocInv T t u)).inv ⊗≫
            (𝟙 (((𝟙 T ⊗ₘ assocInv t u (unitObj B)) ≫ assocInv T (t ⊗ u) (unitObj B) ≫ (assocInv T t u ⊗ₘ 𝟙 (unitObj B))) ≫ runit ((T ⊗ t) ⊗ u)) ⊗≫ (𝟙 T ⊗ₘ assocInv t u (unitObj B)) ◁ assocInv T (t ⊗ u) (unitObj B) ◁ (runitNat (assocInv T t u)).hom ⊗≫ (𝟙 T ⊗ₘ assocInv t u (unitObj B)) ◁ ((rightTwoUnitorAssocInv T (t ⊗ u)).hom ▷ assocInv T t u) ⊗≫ (tensorLeftIso₁₂ T (rightTwoUnitorAssocInv t u).symm).inv ▷ assocInv T t u ⊗≫ ((assocInvNat (𝟙 T) (𝟙 t) (runit u)).hom ≫ assocInv T t (u ⊗ unitObj B) ◁ (tensorIdLeft T t (runit u)).hom)) ⊗≫
            a₄ ◁ (tIR).inv ⊗≫
            (aN).inv ⊗≫
            𝟙 _ := by
          rw [unit_XYZI_assocInv_form]
      _ = 𝟙 _ ⊗≫
            (A₁ ◁ a₂ ◁ (runitNat (assocInv T t u)).inv ≫ A₁ ◁ a₂ ◁ (runitNat (assocInv T t u)).hom) ⊗≫
            A₁ ◁ ((rightTwoUnitorAssocInv T (t ⊗ u)).hom ▷ a₃) ⊗≫
            (tensorLeftIso₁₂ T (rightTwoUnitorAssocInv t u).symm).inv ▷ a₃ ⊗≫
            ((aN).hom ≫ a₄ ◁ (tIR).hom ≫ a₄ ◁ (tIR).inv ≫ (aN).inv) ⊗≫
            𝟙 _ := by
          bicat
      _ = _ := by
          rw [c1, c2]; bicat
  calc _ = rightCancel (assocCounit T t u).symm (Φ[RHSc] ▷ a₃) :=
      (rightCancel_whiskerRight _ _).symm
    _ = rightCancel (assocCounit T t u).symm (N₀ ▷ a₃) := by rw [key]
    _ = _ :=
        rightCancel_whiskerRight _ _

/-- Mirror of `phi_injective` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `Φ` is injective: its letters are isomorphisms, and whiskering with the equivalence 1-cells `(L_u ⊗ U_t) ⊗ U_T` (on the left) and
`(a_{I,u,t} ⊗ U_T) ⊙ a_{I,u⊗t,T} ⊙ L_{(u⊗t)⊗T}` (on the right) is injective. -/
private theorem phi_injective {θ₁ θ₂ : fM ⟶ Gw} (h : Φ[θ₁] = Φ[θ₂]) :
    θ₁ =
      θ₂ := by
  rw [cancel_epi, cancel_epi, cancel_epi, cancel_mono] at h
  have h₂ := congrArg (leftCancel (εF)) h
  rw [leftCancel_whiskerLeft, leftCancel_whiskerLeft, cancel_mono] at h₂
  have h₃ := congrArg (rightCancel (ηE)) h₂
  rw [rightCancel_whiskerRight, rightCancel_whiskerRight] at h₃
  exact h₃

end Final

end EFProof
/-- Mirror of `lunitInvTensor_tensor_weak` (`SortBotLevelsCoevUnitTensorPent`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **(W2)** Stay's `λ` for `L•` against the pentagon (the weak twin of `SlotUnitForms/LunitTensor.lean`'s `runitInvTensor_tensor u t T`):
`runitInvTensor u t` in the strand `T` followed by `runitInvTensor (u ⊗ t) T` equals `a_{u,t,T} ⊙ a_{u,t,T}` inserted (`assocCounit`), the
naturality of `a` at `(L•_u, U_t, U_T)` with the unit constraint `tensorIdLeft`, `runitInvTensor u (t ⊗ T)`, the naturality of `L•` at
`a_{u,t,T}` (`runitInvNaturalityWeak`) and the pentagon `lunitPentCellMirror u t T`. Both sides are 2-cells
`(L•_u ⊗ U_t) ⊗ U_T ⟹ L•_{(u⊗t)⊗T} ⊙ a_{I,u⊗t,T} ⊙ (a_{I,u,t} ⊗ U_T)`.
PROOF (natural language): `runitInvTensor X Y` is the mate of Stay's 2-unitor `λ_{X,Y} : L_X ⊗ U_Y ≅ a_{I,X,Y} ⊙ L_{X⊗Y}` (`rightTwoUnitorAssocInv`)
through the adjoint equivalence `runitEquiv`; the axiom `MonoidalBicategoryWeak.unit_IYZW u t T` (Stay's (U1), the prism of `λ_{u,t⊗T}`,
`π_{I,u,t,T}`, `λ_{u⊗t,T}`, `λ_{u,t}`) is exactly this equation before mating. Mate both sides of `unit_IYZW` through `runitEquiv` (the
counit of `L` at `(u ⊗ t) ⊗ T`, at `u ⊗ (t ⊗ T)`) and `assocEquiv` (the counits of `a` at `(I, u, t)`, `(I, u ⊗ t, T)`, `(I, u, t ⊗ T)`,
`(I ⊗ u, t, T)`): `λ` becomes `runitInvTensor`, `π` becomes `lunitPentCellMirror` (via `pentagonCellMirror`, which is `π` mated through `assocEquiv`),
`assocInvNat (runit u) (𝟙 t) (𝟙 T)` becomes `assocNat (runitInv u) (𝟙 t) (𝟙 T)` with the same `tensorIdLeft`, `runitNat (assocInv u t T)`
becomes `runitInvNaturalityWeak (assocInv u t T)`, `tensorRightIso₁₂ (rightTwoUnitorAssocInv u t) T` becomes `⊗` applied to `(runitInvTensor u t, 𝟙 (𝟙 T))`
with the tensorator `tensorLeftComp`. In the quasistrict class this derivation is `runitInvTensor_tensor_lhs_demate` (UnitMates),
`runitInvTensor_tensor_rhs_demate` (LunitTensor.lean 377) and the cancellations in `runitInvTensor_tensor` (LunitTensor.lean 520); over
`MonoidalBicategoryWeak` the same steps go through with the weak cells (`assocCounit`/`assocUnit` for the `a`-adjunction,
`runitEquiv`'s unit and counit), the quasistrict normalisation fields being unused there. -/
theorem lunitInvTensorMirror_tensor_weak (u t T : B) :
    (𝟙 _ ⊗≫ (tensorFun B).map₂ (𝟙 (𝟙 T) ×ₘ (runitInvTensor t u).hom) ⊗≫ (tensorLeftComp T (runitInv (t ⊗ u)) (assoc t u (unitObj B))).inv ⊗≫ (runitInvTensor T (t ⊗ u)).hom ▷ (𝟙 T ⊗ₘ assoc t u (unitObj B)) ⊗≫ 𝟙 _ : 𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u) ⟶ runitInv (T ⊗ (t ⊗ u)) ≫ assoc T (t ⊗ u) (unitObj B) ≫ (𝟙 T ⊗ₘ assoc t u (unitObj B))) =
      𝟙 _ ⊗≫
      (assocCounit T t u).inv ▷ (𝟙 T ⊗ₘ (𝟙 t ⊗ₘ runitInv u)) ⊗≫
      assocInv T t u ◁ (assocNat (𝟙 T) (𝟙 t) (runitInv u)).inv ⊗≫
      assocInv T t u ◁ ((tensorIdLeft T t (runitInv u)).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫
      assocInv T t u ◁ ((runitInvTensor (T ⊗ t) u).hom ▷ assoc T t (u ⊗ unitObj B)) ⊗≫
      (runitInvNaturalityWeak (assocInv T t u)).hom ▷ (assoc (T ⊗ t) u (unitObj B) ≫ assoc T t (u ⊗ unitObj B)) ⊗≫
      runitInv (T ⊗ (t ⊗ u)) ◁ (lunitPentCellMirror u t T).hom ⊗≫
      𝟙 _ := by
  exact phi_injective u t T ((lhs_demate u t T).trans (rhs_demate u t T).symm)

end Cattrace.MonoidalBicategory
