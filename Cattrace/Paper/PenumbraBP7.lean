import Cattrace.Paper.Penumbra
import Cattrace.Paper.PenumbraFunctorsB
import Cattrace.Paper.PenumbraMapsB
import Cattrace.Bicategory.Monoidal.UnitEndomorphismMultiplication
import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.TensorInterchange
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# The penumbra axiom (P7) for the functors and maps of Theorem 6.18

DAG node `lem_penumbra_B_P7` (G3): equation (P7) of Definition 5.1 (Campbell–Ponto, *Iterated traces in
2-categories and Lefschetz theorems*, figure `def:penumbra`, fourth row left, `iterated_traces.tex` lines
857-860), `κ_⟨⟩ ; (id_⟨M⟩ ⊗ ι_⟩⟩) ; r_T = ⟨r_B⟩ : ⟨M ⊙ U_A⟩ → ⟨M⟩`, for the four functors
(`Cattrace.Paper.PenumbraFunctorsB`, DAG node `def_penumbra_functors_B`) and the structure maps
(`Cattrace.Paper.PenumbraMapsB`, DAG node `def_penumbra_maps_B`) that the proof of Theorem 6.18 builds from
2-dualizability data `data : ∀ A, TwoDualizableData A` on a symmetric monoidal bicategory `B`, valued in
`T = (I ⟶ I)` with the monoidal structure `⊗ = ≫`, unit `𝟙 I` of `Cattrace.EndMonoidal.endMonoidalCategory`
(DAG node `def_unit_endomorphism_category`; its whiskerings and unitors are those of `B`). The paper proves
the axioms in one sentence (lines 1262-1264: "the required commutative diagrams follow from conditions on the
bicategory and the triangle identities in Figures `fig:coeval_1_cell` and `fig:coeval_1_cell_2`").

The theorem `Cattrace.PenumbraFunctorsB.right_unitality_sh` states (P7) in exactly the shape of the field
`right_unitality_sh` of `Cattrace.Penumbra` for the families `PenumbraFunctorsB.sh data`,
`PenumbraMapsB.kappa_sh data`, `PenumbraMapsB.iota_esh data`, so that it can be that field of the penumbra
of Theorem 6.18. The monoidal operations of `T` are written by name (`MonoidalCategoryStruct.whiskerLeft`,
`MonoidalCategoryStruct.rightUnitor`, found through `open scoped Cattrace.EndMonoidal`), to keep them apart
from the whiskering `◁` and unitor `ρ_` of `B` that they are definitionally; the unitor of `B(A, A)` on the
right side is named `Bicategory.rightUnitor M`, as in the field.

## Proof (the node's steps, G3's; carried out below)

0. Conventions: composition diagrammatic (`f ≫ g` = "`f` then `g`", the paper's `f ⊙ g`); in `T = B(I, I)`
   the product is `≫`, `id_⟨M⟩ ⊗ ι_esh` is the whiskering `⟨M⟩ ◁ ι_esh` and `r_T` the right unitor `ρ_ ⟨M⟩`
   of `B`; associators of `B` are left implicit (any two insertions differ by structural 2-cells, unique
   between given 1-cells: `mathlib_bicategory_coherence`). Abbreviations of `def_penumbra_maps_B`:
   `Ũ = U_{A*}`, `b = b_{A,A*}`, `1' = U_{A*⊗A}`, `X_f = f ⊗ Ũ`, `Y_g = Ũ ⊗ g`, `χ = mapComp`, `ι = mapId`,
   `φ_{f,g} = χ⁻¹ ; (id ⊗ l_Ũ) : X_f ⊙ X_g ⇒ X_{f⊙g}`, `b_{(f,g)}` the pseudonaturality 2-cell of `b`.
1. Unfolding, with `f := M`, `g := U_A`: `⟨M⟩ = C ⊙ X_M ⊙ b ⊙ E`, `⟨M ⊙ U_A⟩ = C ⊙ X_{M⊙U_A} ⊙ b ⊙ E`,
   `⟨r_M⟩ = C ◁ ((r_M ⊗ 1_Ũ) ▷ (b ⊙ E))`; `⟨U_A⟩⟩ = E* ⊙ Y_{U_A} ⊙ E`; `ι_esh = (E* ◁ ψ) ; L_E` with
   `ψ := (ι_{A*,A} ▷ E) ; l_E : Y := Y_{U_A} ⊙ E ⇒ E` ((L) [L1]-[L3]); `κ_sh(M, U_A) = C ◁ Κ` with
   `Κ := (φ⁻¹_{M,U_A} ▷ (b ⊙ E)) ; (X_M ◁ (b_{(U_A,Ũ)} ▷ E)) ; (X_M ◁ (r_b⁻¹ ▷ Y)) ; ((X_M ⊙ b) ◁ (C_E ▷ Y))`
   ((J) [J1]-[J4]; `C_E` the coevaluation of the dual pair `E ⊣ E*`).
2. Factoring out the common left whiskering `X := C ⊙ X_M ⊙ b` (`⟨M⟩ = X ⊙ E`): by the triangle axiom of `B`,
   `[J3]` is `X ◁ l_Y⁻¹`; with `⟨M⟩ ◁ ι_esh = X ◁ (((E ⊙ E*) ◁ ψ) ; (E ◁ L_E))` and
   `r_⟨M⟩ = a ; (X ◁ r_E)` (`whiskerLeft_rightUnitor`), LHS `= (C ◁ (φ⁻¹ ▷ (b ⊙ E))) ; ((C ⊙ X_M) ◁ (b_{(U_A,Ũ)} ▷ E)) ; (X ◁ φ)`
   with `φ := l_Y⁻¹ ; (C_E ▷ Y) ; ((E ⊙ E*) ◁ ψ) ; (E ◁ L_E) ; r_E : Y ⇒ E`.
3. Interchange law (`whisker_exchange`): `(C_E ▷ Y) ; ((E ⊙ E*) ◁ ψ) = (1' ◁ ψ) ; (C_E ▷ E)`.
4. Naturality of the left unitor at `ψ` (`leftUnitor_naturality`): `φ = ψ ; Δ` with
   `Δ := l_E⁻¹ ; (C_E ▷ E) ; a ; (E ◁ L_E) ; r_E : E ⇒ E`.
5. Triangle identity (T1) of the dual pair `E ⊣ E*` (`Bicategory.Adjunction.left_triangle`, the first triangle
   of Figure `fig:coeval_1_cell_2`): `Δ = 𝟙_E`, so `φ = ψ`; this is the paper's "triangle identities".
6. Moving the unitor of `ψ` onto `b` (triangle axiom, `whisker_assoc`): `X ◁ ψ = (C ⊙ X_M) ◁ (((b ◁ ι_{A*,A}) ; r_b) ▷ E)`,
   so LHS `= (C ◁ (φ⁻¹ ▷ (b ⊙ E))) ; ((C ⊙ X_M) ◁ (Β ▷ E))` with `Β := b_{(U_A,Ũ)} ; (b ◁ ι_{A*,A}) ; r_b`.
7. Unit axiom of the pseudonatural transformation `b` at `(A, A*)` (`StrongTrans.naturality_id`,
   `mathlib_pseudonatural_transformation_unit_axiom`): `Β = (ι_{A,A*} ▷ b) ; l_b`.
8. Moving the unitor from `b` onto `M ⊗ Ũ` (triangle axiom, `whisker_assoc`, `whiskerRight_comp`):
   LHS `= C ◁ ((Φ ▷ b) ▷ E)` with `Φ := φ⁻¹_{M,U_A} ; (X_M ◁ ι_{A,A*}) ; r_{X_M} : (M ⊙ U_A) ⊗ Ũ ⇒ X_M`.
9. Right unit axiom of the pseudofunctor `⊗` at the 1-cell `(M, Ũ)` of `B × B` (`Pseudofunctor.map₂_right_unitor`,
   `mathlib_pseudofunctor_right_unitor`): `r_M ⊗ r_Ũ = χ ; (X_M ◁ ι_{A,A*}) ; r_{X_M}`; with
   `φ⁻¹ = (id ⊗ l_Ũ⁻¹) ; χ`, the functoriality of `⊗` on 2-cells and `l_Ũ = r_Ũ` (`unitors_equal`),
   `Φ = r_M ⊗ 1_Ũ`.
10. Conclusion: LHS `= C ◁ ((r_M ⊗ 1_Ũ) ▷ (b ⊙ E)) = ⟨r_M⟩`. Beyond the bicategory axioms of `B` the proof
    uses (T1) of `E ⊣ E*`, the unit axiom of the pseudonatural braiding and the right unit axiom of `⊗`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory Cattrace.EndMonoidal CategoryTheory.Prod
  CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section Lemmas

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The right unit axiom of `⊗` on the strand `M ⊗ U_Z`** (step 9 of the module docstring; DAG node
`mathlib_pseudofunctor_right_unitor`): splitting `(M ⊙ U_X) ⊗ U_Z` by `φ⁻¹_{M,U_X} = (tensorRightComp M (𝟙 X) Z).inv`
into `(M ⊗ U_Z) ⊙ (U_X ⊗ U_Z)`, absorbing `U_X ⊗ U_Z` by the unit constraint `ι_{X,Z}` and removing the unit
1-cell by `r_{M ⊗ U_Z}` is `⊗` applied to `(r_M, 1_{U_Z})`:
`φ⁻¹_{M,U_X} ; ((M ⊗ U_Z) ◁ ι_{X,Z}) ; r_{M ⊗ U_Z} = r_M ⊗ 1_{U_Z}` as 2-cells `(M ⊙ U_X) ⊗ U_Z ⇒ M ⊗ U_Z`.

Proof: `φ⁻¹ = (𝟙 ⊗ l_{U_Z}⁻¹) ; χ_{(M,U_Z),(U_X,U_Z)}` (`tensorRightComp`), and Mathlib's
`Pseudofunctor.map₂_right_unitor` for `⊗` at the 1-cell `(M, U_Z)` of `B × B` says
`χ ; ((M ⊗ U_Z) ◁ ι_{X,Z}) ; r_{M ⊗ U_Z} = r_M ⊗ r_{U_Z}` (the right unitor of the product bicategory being the
pair of right unitors); so the left side is `⊗` applied to `(𝟙 ; r_M, l_{U_Z}⁻¹ ; r_{U_Z})` (`map₂_comp`,
composition in `B × B` componentwise), and `l_{U_Z}⁻¹ ; r_{U_Z} = 𝟙` because `l_U = r_U` on a unit 1-cell
(`Bicategory.unitors_inv_equal`). -/
theorem MonoidalBicategory.tensorRightComp_inv_mapId_rightUnitor [MonoidalBicategoryStruct B] {X : B}
    (M : X ⟶ X) (Z : B) :
    (tensorRightComp M (𝟙 X) Z).inv ≫ (M ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).mapId (X, Z)).hom ≫
        (ρ_ (M ⊗ₘ 𝟙 Z)).hom =
      (tensorFun B).map₂ ((ρ_ M).hom ×ₘ 𝟙 (𝟙 Z)) := by
  -- `map₂_right_unitor` for `⊗` at `(M, U_Z)`, with `𝟙 (X, Z) = (𝟙 X, 𝟙 Z)` and `ρ_ (M, U_Z) = (ρ_ M, ρ_ U_Z)`
  -- in the product bicategory (both definitional).
  have h : ((tensorFun B).mapComp (M ×ₘ 𝟙 Z) (𝟙 X ×ₘ 𝟙 Z)).hom ≫
        (M ⊗ₘ 𝟙 Z) ◁ ((tensorFun B).mapId (X, Z)).hom ≫ (ρ_ (M ⊗ₘ 𝟙 Z)).hom =
      (tensorFun B).map₂ ((ρ_ M).hom ×ₘ (ρ_ (𝟙 Z)).hom) :=
    ((tensorFun B).map₂_right_unitor (M ×ₘ 𝟙 Z)).symm
  simp only [tensorRightComp, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv, Category.assoc]
  rw [h, ← PrelaxFunctor.map₂_comp, prod_comp]
  dsimp only
  rw [Category.id_comp, unitors_inv_equal, Iso.inv_hom_id]

end Lemmas

namespace TwoDualizableData

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : TwoDualizableData A)

/-- (P7) for one datum `d`, in the bicategory `B`: `κ_sh(M, U_A) ; (⟨M⟩ ◁ ι_esh) ; r_⟨M⟩ = ⟨r_M⟩`. The proof
follows the module docstring step by step; the coherence of `B` between the named cells is `bicategory`. -/
theorem kappaSh_iotaEsh_rightUnitor (M : A ⟶ A) :
    d.kappaSh M (𝟙 A) ≫ d.sh.obj M ◁ d.iotaEsh ≫ (ρ_ (d.sh.obj M)).hom = d.sh.map (ρ_ M).hom := by
  -- The 1-cells written out (`sh_obj`, `sh_map` are `rfl`), so that `⊗≫` can see their factors.
  show d.kappaSh M (𝟙 A) ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ◁ d.iotaEsh ≫
      (ρ_ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))).hom =
    d.coev ◁ ((tensorFun B).map₂ ((ρ_ M).hom ×ₘ 𝟙 (𝟙 d.dual)) ▷ (braid A d.dual ≫ d.ev))
  -- The named cells: `a1 = φ⁻¹_{M,U_A}`, `a2 = b_{(U_A,Ũ)}`, `a3 = C_E`, `a4 = ι_{A*,A}`, `a5 = L_E`.
  -- Steps 1-2: unfold `κ_sh`, `ι_esh` and factor; the interchange square is written as one block.
  have s1 : d.kappaSh M (𝟙 A) ≫ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) ◁ d.iotaEsh ≫
        (ρ_ (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev)))).hom =
      d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁
          (d.adjEv.unit ▷ ((𝟙 d.dual ⊗ₘ 𝟙 A) ≫ d.ev) ≫
            (d.ev ≫ d.evDual) ◁ (((tensorFun B).mapId (d.dual, A)).hom ▷ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (d.ev ◁ d.adjEv.counit))) ⊗≫ 𝟙 (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) := by
    simp only [kappaSh, iotaEsh, evUnit, evCounit]
    bicategory
  -- Step 3: the interchange law (`C_E` and `ι_{A*,A} ▷ E` act on disjoint factors); steps 4-5: the
  -- naturality of `l°` (coherence) brings `C_E` and `L_E` together into the left zigzag of `E ⊣ E*`.
  have s2 : d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁
          (d.adjEv.unit ▷ ((𝟙 d.dual ⊗ₘ 𝟙 A) ≫ d.ev) ≫
            (d.ev ≫ d.evDual) ◁ (((tensorFun B).mapId (d.dual, A)).hom ▷ d.ev)))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (d.ev ◁ d.adjEv.counit))) ⊗≫ 𝟙 (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) =
      d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (((tensorFun B).mapId (d.dual, A)).hom ▷ d.ev))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ leftZigzag d.adjEv.unit d.adjEv.counit)) ⊗≫
        𝟙 _ := by
    rw [← whisker_exchange]
    bicategory
  -- Step 5: the triangle identity (T1) of `E ⊣ E*`.
  have s3 : d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ ((braidNat (𝟙 A) (𝟙 d.dual)).hom ▷ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ (((tensorFun B).mapId (d.dual, A)).hom ▷ d.ev))) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁ (braid A d.dual ◁ leftZigzag d.adjEv.unit d.adjEv.counit)) ⊗≫
        𝟙 _ =
      d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
          (((braidNat (𝟙 A) (𝟙 d.dual)).hom ≫ braid A d.dual ◁ ((tensorFun B).mapId (d.dual, A)).hom) ▷
            d.ev)) ⊗≫ 𝟙 (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) := by
    rw [d.adjEv.left_triangle]
    bicategory
  -- Step 7: the unit axiom of the pseudonatural braiding at `(A, A*)`.
  have s4 : d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
          (((braidNat (𝟙 A) (𝟙 d.dual)).hom ≫ braid A d.dual ◁ ((tensorFun B).mapId (d.dual, A)).hom) ▷
            d.ev)) ⊗≫ 𝟙 (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) =
      d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
          ((((tensorFun B).mapId (A, d.dual)).hom ▷ braid A d.dual ≫ (λ_ (braid A d.dual)).hom ≫
            (ρ_ (braid A d.dual)).inv) ▷ d.ev)) ⊗≫ 𝟙 (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) := by
    rw [braidNat_id_id]
  -- Steps 8-9: collect on the strand `M ⊗ U_{A*}` and apply the right unit axiom of `⊗`.
  have s5 : d.coev ◁ ((tensorRightComp M (𝟙 A) d.dual).inv ▷ (braid A d.dual ≫ d.ev)) ⊗≫
        d.coev ◁ ((M ⊗ₘ 𝟙 d.dual) ◁
          ((((tensorFun B).mapId (A, d.dual)).hom ▷ braid A d.dual ≫ (λ_ (braid A d.dual)).hom ≫
            (ρ_ (braid A d.dual)).inv) ▷ d.ev)) ⊗≫ 𝟙 (d.coev ≫ ((M ⊗ₘ 𝟙 d.dual) ≫ (braid A d.dual ≫ d.ev))) =
      d.coev ◁ (((tensorRightComp M (𝟙 A) d.dual).inv ≫
        (M ⊗ₘ 𝟙 d.dual) ◁ ((tensorFun B).mapId (A, d.dual)).hom ≫ (ρ_ (M ⊗ₘ 𝟙 d.dual)).hom) ▷
          (braid A d.dual ≫ d.ev)) := by
    bicategory
  -- Step 10: `⟨r_M⟩ = C ◁ ((r_M ⊗ 1) ▷ (b ⊙ E))` (`sh_map`).
  rw [s1, s2, s3, s4, s5, tensorRightComp_inv_mapId_rightUnitor]

end TwoDualizableData

namespace PenumbraFunctorsB

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]
  (data : ∀ A : B, TwoDualizableData A)

/-- **(P7)** (DAG node `lem_penumbra_B_P7`; Definition 5.1, figure `def:penumbra`, fourth row left, lines
857-860), for the functors and maps of Theorem 6.18: `κ_⟨⟩ ; (id_⟨M⟩ ⊗ ι_⟩⟩) ; r_T = ⟨r_B⟩` as maps
`⟨M ⊙ U_A⟩ → ⟨M⟩` of `T = (I ⟶ I)`, with `κ_⟨⟩` at `(M, U_A)` — the field `right_unitality_sh` of
`Cattrace.Penumbra` for `sh := PenumbraFunctorsB.sh data`, `kappa_sh := PenumbraMapsB.kappa_sh data`,
`iota_esh := PenumbraMapsB.iota_esh data`, under the monoidal structure `Cattrace.EndMonoidal.endMonoidalCategory`
on `I ⟶ I` (`⊗ = ≫`; `MonoidalCategoryStruct.whiskerLeft` and `MonoidalCategoryStruct.rightUnitor` are the
whiskering `◁` and the unitor `ρ_` of `B`, written by name). The right side is `⟨−⟩` applied to the right
unitor `Bicategory.rightUnitor M : M ≫ 𝟙 A ≅ M` of `B(A, A)`.

Proof (the module docstring, steps 1-10): unfold `κ_sh(M, U_A)` (`(J)`: `φ⁻¹`, `b_{(U_A,Ũ)}`, `r_b⁻¹`, `C_E`)
and `ι_esh` (`(L)`: `ι_{A*,A}`, `l_E`, `L_E`); factor out `X = C ⊙ X_M ⊙ b`; one interchange and the naturality
of `l°` bring `C_E` next to `L_E`, where the triangle identity (T1) of `E ⊣ E*` cancels them; the unit axiom
of the pseudonatural braiding absorbs the pair of unit 1-cells carried across `b`; the right unit axiom of
the pseudofunctor `⊗` turns what is left into `r_M ⊗ 1_Ũ`, i.e. `⟨r_M⟩`. -/
theorem right_unitality_sh {A : B} (M : A ⟶ A) :
    PenumbraMapsB.kappa_sh data M (𝟙 A) ≫
        MonoidalCategoryStruct.whiskerLeft ((sh data A).obj M) (PenumbraMapsB.iota_esh data A) ≫
        (MonoidalCategoryStruct.rightUnitor ((sh data A).obj M)).hom =
      (sh data A).map (Bicategory.rightUnitor M).hom :=
  (data A).kappaSh_iotaEsh_rightUnitor M

end Cattrace.PenumbraFunctorsB
