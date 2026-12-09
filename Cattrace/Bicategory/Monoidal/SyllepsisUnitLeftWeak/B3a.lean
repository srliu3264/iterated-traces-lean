import Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak.B5c
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Syllepsis
import Cattrace.Bicategory.Monoidal.BraidNatMate

/-!
# Region B3a: the bricks of the u-half — the counit of `Q ⊙ Q'`, `R^•⁻¹` unfolded, the triangle of `P = (b' ⊗ I) ⊙ a_{I,Z,I}`

Part module of DAG node `lem_syllepsis_unit_left_weak` (G1 hand SU2, 2026-11-18; `PAPER_W.md` §7.5). Notation: `Q = hexSSrc I I Z = a^•_{I,I,Z} ⊙ b_{I⊗I,Z} ⊙ a^•_{Z,I,I}`,
`Q' = hexRSrc Z I I = a_{Z,I,I} ⊙ b_{Z,I⊗I} ⊙ a_{I,I,Z}`, `Q^• = a^•_{I,I,Z} ⊙ b^•_{Z,I⊗I} ⊙ a^•_{Z,I,I}`, `T_R^• = (I ⊗ b'^•) ⊙ a^•_{I,Z,I} ⊙ (b'^• ⊗ I)`, `v₂ = syllepsisMate (I⊗I) Z`.
* `hexSSrcSyllepsisCounit Z : Q ⊙ Q' ≅ 𝟙` — `ε_Q := compCounit₂ ε^a_{Z,I,I} (compCounit₂ ν_{I⊗I,Z} ε^a_{I,I,Z})`, the counit of the composite equivalence `Q` with
  inverse `Q'` built from the two associator counits and the syllepsis `ν_{I⊗I,Z} : b_{I⊗I,Z} ⊙ b_{Z,I⊗I} ≅ 𝟙`;
* `hexSSrcSyllepsisCounit_inv_eq`: `ε_Q⁻¹ = εF⁻¹ ; (A₁⁻¹ ▷ Q')` with `εF = compCounit₂ ε^a (compCounit₂ ε^b_{Z,I⊗I} ε^a) : Q^• ⊙ Q' ≅ 𝟙` (the counit `hexRRev` is
  mated along) and `A₁⁻¹ = a^• ◁ (v₂⁻¹ ▷ a^•) : Q^• ≅ Q` — SY's (A) at `(I⊗I, Z)`, `ν_{I⊗I,Z} = (v₂ ▷ b_{Z,I⊗I}) ; ε^b_{Z,I⊗I}`, and one interchange;
* `hexRRev_inv_unfold`: `R^•⁻¹ = (εF⁻¹ ▷ T_R^•) ; ((Q^• ◁ R) ▷ T_R^•) ; (Q^• ◁ ηG⁻¹)` with `ηG = compUnit₂ η^{b'⊗I} (compUnit₂ η^a_{I,Z,I} η^{I⊗b'}) : 𝟙 ≅ T_R ⊙ T_R^•`
  (`hexRRev = a°⁻¹ ; fullMate εF ηG R ; a°`, `fullMate` written out);
* `compUnit₂_nest_inv` (generic): `(compUnit₂ η₁ (compUnit₂ η₂ η₃))⁻¹ = ((s₁ ⊙ s₂) ◁ η₃⁻¹ ▷ (t₂ ⊙ t₁)) ; (compUnit₂ η₁ η₂)⁻¹` — the innermost unit comes
  off first;
* `braidUnitP_zigzag_inv`: the inverse left triangle of the composite `P = (b' ⊗ I) ⊙ a_{I,Z,I}` with `ηP = compUnit₂ η^{b'⊗I} η^a`, `εP = compCounit₂ ε^{b'⊗I} ε^a`:
  `(P ◁ εP⁻¹) ; a°⁻¹ ; (ηP⁻¹ ▷ P) = r° ; l°⁻¹` — G3's `compUnit₂_left_triangle` from the triangles of `b' ⊗ I` (B5c) and of `a_{I,Z,I}`
  (`assoc_left_triangle`), inverted by `zigzag_inv_of_left_triangle`.
Binder: the sylleptic data (`SyllepticMonoidalBicategoryStructWeak`); no axiom. Conventions as in `SyllepsisUnitLeftWeak`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- **The innermost unit of a three-fold `compUnit₂` comes off first**:
`(compUnit₂ η₁ (compUnit₂ η₂ η₃))⁻¹ = ((s₁ ⊙ s₂) ◁ η₃⁻¹ ▷ (t₂ ⊙ t₁)) ; (compUnit₂ η₁ η₂)⁻¹` (with the structure cells of `C`). -/
theorem compUnit₂_nest_inv {a b c d : C} {s₁ : a ⟶ b} {t₁ : b ⟶ a} {s₂ : b ⟶ c} {t₂ : c ⟶ b} {s₃ : c ⟶ d} {t₃ : d ⟶ c}
    (η₁ : 𝟙 a ≅ s₁ ≫ t₁) (η₂ : 𝟙 b ≅ s₂ ≫ t₂) (η₃ : 𝟙 c ≅ s₃ ≫ t₃) :
    (compUnit₂ η₁ (compUnit₂ η₂ η₃)).inv =
      𝟙 _ ⊗≫ (s₁ ≫ s₂) ◁ (η₃.inv ▷ (t₂ ≫ t₁)) ⊗≫ (compUnit₂ η₁ η₂).inv := by
  simp only [compUnit₂, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc]
  bicategory

end Generic

namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **`ε_Q : Q ⊙ Q' ≅ 𝟙`**, the counit of the composite equivalence `Q = hexSSrc I I Z` with inverse `Q' = hexRSrc Z I I`:
`compCounit₂ ε^a_{Z,I,I} (compCounit₂ ν_{I⊗I,Z} ε^a_{I,I,Z})` (the associator of `B` regroups `Q`). Named apart from G3's `hexSSrcCounit`
(`BraidingUnitAgreeWeak/BraidPseudonatAtUnitMain`), which is a DIFFERENT cell: at `Z = I` only, the counit of `Q_{I,I,I}` against the inverse path
`a ⊙ b^•_{I⊗I,I} ⊙ a` built from the braiding's own unit `η^b_{I⊗I,I}`; this one is `Q ⊙ Q'` at general `Z` with `Q' = a ⊙ b_{Z,I⊗I} ⊙ a` through the
syllepsis `ν_{I⊗I,Z}`. -/
def hexSSrcSyllepsisCounit (Z : B) :
    hexSSrc (unitObj B) (unitObj B) Z ≫ hexRSrc Z (unitObj B) (unitObj B) ≅ 𝟙 (unitObj B ⊗ (unitObj B ⊗ Z)) :=
  whiskerRightIso (α_ (assocInv (unitObj B) (unitObj B) Z) (braid (unitObj B ⊗ unitObj B) Z)
      (assocInv Z (unitObj B) (unitObj B))).symm (hexRSrc Z (unitObj B) (unitObj B)) ≪≫
    compCounit₂ (assocCounit Z (unitObj B) (unitObj B))
      (compCounit₂ (syllepsis (unitObj B ⊗ unitObj B) Z) (assocCounit (unitObj B) (unitObj B) Z))

/-- **`ε_Q⁻¹ = εF⁻¹ ; (A₁⁻¹ ▷ Q')`**: the counit of `Q ⊙ Q'` against the counit `εF : Q^• ⊙ Q' ≅ 𝟙` of `hexRRev` and the syllepsis cell
`A₁⁻¹ = a^• ◁ (v₂⁻¹ ▷ a^•) : Q^• ⇒ Q` (SY's (A) at `(I⊗I, Z)`: `ν_{I⊗I,Z} = (v₂ ▷ b_{Z,I⊗I}) ; ε^b_{Z,I⊗I}`; `v₂⁻¹` passes the insertion `ε^a_{Z,I,I}⁻¹`). -/
theorem hexSSrcSyllepsisCounit_inv_eq (Z : B) :
    (hexSSrcSyllepsisCounit Z).inv =
      𝟙 _ ⊗≫
        (compCounit₂ (assocCounit Z (unitObj B) (unitObj B))
          (compCounit₂ (braidCounit Z (unitObj B ⊗ unitObj B)) (assocCounit (unitObj B) (unitObj B) Z))).inv ⊗≫
        (assocInv (unitObj B) (unitObj B) Z ◁
          ((syllepsisMate (unitObj B ⊗ unitObj B) Z).inv ▷ assocInv Z (unitObj B) (unitObj B))) ▷
            hexRSrc Z (unitObj B) (unitObj B) ⊗≫ 𝟙 _ := by
  have hν : (syllepsis (unitObj B ⊗ unitObj B) Z).inv =
      (braidCounit Z (unitObj B ⊗ unitObj B)).inv ≫
        (syllepsisMate (unitObj B ⊗ unitObj B) Z).inv ▷ braid Z (unitObj B ⊗ unitObj B) := by
    have h := congrArg Iso.inv (syllepsisMate_whiskerRight_braid_trans_counit (unitObj B ⊗ unitObj B) Z)
    simpa only [Iso.trans_inv, whiskerRightIso_inv] using h.symm
  simp only [hexSSrcSyllepsisCounit, compCounit₂, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Iso.symm_hom, hν, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (assocCounit (unitObj B) (unitObj B) Z).inv ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁ ((braidCounit Z (unitObj B ⊗ unitObj B)).inv ▷ assoc (unitObj B) (unitObj B) Z) ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁
            ((syllepsisMate (unitObj B ⊗ unitObj B) Z).inv ▷ (braid Z (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) Z) ≫
              braid (unitObj B ⊗ unitObj B) Z ◁
                ((λ_ (braid Z (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) Z)).inv ≫
                  (assocCounit Z (unitObj B) (unitObj B)).inv ▷ (braid Z (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) Z))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (assocCounit (unitObj B) (unitObj B) Z).inv ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁ ((braidCounit Z (unitObj B ⊗ unitObj B)).inv ▷ assoc (unitObj B) (unitObj B) Z) ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁
            (braidInv Z (unitObj B ⊗ unitObj B) ◁
                ((λ_ (braid Z (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) Z)).inv ≫
                  (assocCounit Z (unitObj B) (unitObj B)).inv ▷ (braid Z (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) Z)) ≫
              (syllepsisMate (unitObj B ⊗ unitObj B) Z).inv ▷
                ((assocInv Z (unitObj B) (unitObj B) ≫ assoc Z (unitObj B) (unitObj B)) ≫
                  (braid Z (unitObj B ⊗ unitObj B) ≫ assoc (unitObj B) (unitObj B) Z))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **`R^•⁻¹` written out**: `(hexRRev Z I I)⁻¹ = (εF⁻¹ ▷ T_R^•) ; ((Q^• ◁ R) ▷ T_R^•) ; (Q^• ◁ ηG⁻¹)` with `εF`, `ηG` the composite counit and unit of
`hexRRev`'s `fullMate` (`hexRRev = a°⁻¹ ; fullMate εF ηG R ; a°`). -/
theorem hexRRev_inv_unfold (Z : B) :
    (hexRRev Z (unitObj B) (unitObj B)).inv =
      𝟙 _ ⊗≫
        (compCounit₂ (assocCounit Z (unitObj B) (unitObj B))
          (compCounit₂ (braidCounit Z (unitObj B ⊗ unitObj B)) (assocCounit (unitObj B) (unitObj B) Z))).inv ▷
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫
            (braidInv Z (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ⊗≫
        ((assocInv (unitObj B) (unitObj B) Z ≫ braidInv Z (unitObj B ⊗ unitObj B) ≫ assocInv Z (unitObj B) (unitObj B)) ◁
            (hexR Z (unitObj B) (unitObj B)).hom) ▷
          ((𝟙 (unitObj B) ⊗ₘ braidInv Z (unitObj B)) ≫ assocInv (unitObj B) Z (unitObj B) ≫
            (braidInv Z (unitObj B) ⊗ₘ 𝟙 (unitObj B))) ⊗≫
        (assocInv (unitObj B) (unitObj B) Z ≫ braidInv Z (unitObj B ⊗ unitObj B) ≫ assocInv Z (unitObj B) (unitObj B)) ◁
          (compUnit₂ (whiskerRightEquivUnit (braidUnit Z (unitObj B)) (unitObj B))
            (compUnit₂ (assocUnit (unitObj B) Z (unitObj B)) (whiskerLeftEquivUnit (unitObj B) (braidUnit Z (unitObj B))))).inv ⊗≫
        𝟙 _ := by
  simp only [hexRRev, fullMate, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_hom,
    Category.assoc]
  bicategory

/-- **The inverse left triangle of `P = (b_{Z,I} ⊗ I) ⊙ a_{I,Z,I}`** with `ηP = compUnit₂ η^{b'⊗I} η^a_{I,Z,I}`, `εP = compCounit₂ ε^{b'⊗I} ε^a_{I,Z,I}`:
`(P ◁ εP⁻¹) ; a°⁻¹ ; (ηP⁻¹ ▷ P) = r° ; l°⁻¹` — `compUnit₂_left_triangle` from the triangle of `b' ⊗ I` (`whiskerRightEquiv_braidUnit_braidCounit_left`,
B5c) and of `a_{I,Z,I}` (`assoc_left_triangle`), inverted by `zigzag_inv_of_left_triangle`. -/
theorem braidUnitP_zigzag_inv (Z : B) :
    ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) ◁
          (compCounit₂ (whiskerRightEquivCounit (braidCounit Z (unitObj B)) (unitObj B))
            (assocCounit (unitObj B) Z (unitObj B))).inv ≫
        (α_ _ _ _).inv ≫
        (compUnit₂ (whiskerRightEquivUnit (braidUnit Z (unitObj B)) (unitObj B)) (assocUnit (unitObj B) Z (unitObj B))).inv ▷
          ((braid Z (unitObj B) ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B)) =
      (ρ_ _).hom ≫ (λ_ _).inv :=
  zigzag_inv_of_left_triangle _ _
    (compUnit₂_left_triangle _ _ _ _ (whiskerRightEquiv_braidUnit_braidCounit_left Z (unitObj B) (unitObj B))
      (assoc_left_triangle (unitObj B) Z (unitObj B)))

end BraidedMonoidalBicategory
end Cattrace
