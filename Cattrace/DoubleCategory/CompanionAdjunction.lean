import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Cattrace.DoubleCategory.Horizontal
import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.CompanionUnit
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.ConjointOfIso
import Cattrace.DoubleCategory.Theta

/-!
# The companion–conjoint adjunction (Shulman's Lemma 3.21)

DAG node `shulman_symmetric_3_21`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 3.21
(`thm:compconj-adj`, statement lines 1133-1137, proof lines 1139-1183): "If `f : A → B` has both a
companion `f̂` and a conjoint `f̌`, then we have an adjunction `f̂ ⊣ f̌` in `H(D)`. If `f` is an
isomorphism, then this is an adjoint equivalence." The unit and counit are the pastings of lines
1139-1174, "the triangle identities follow from (3.2)", and in the isomorphism case "the above unit
and counit actually are the isomorphisms `θ`" (lines 1181-1182), through Lemmas 3.20 and 3.13.

## What is defined

* `Companion.adjUnit c k : U_A → f̂ ⊙ f̌`, the globular square `l_{U_A}⁻¹` then `η ⊙ₘ η'`, and
  `Companion.adjCounit c k : f̌ ⊙ f̂ → U_B`, the globular square `ε' ⊙ₘ ε` then `l_{U_B}`; as
2-cells
  of the horizontal bicategory `H(D)` (`Cattrace.DoubleCategory.Horizontal`) they are the unit
  `𝟙 ⟨A⟩ ⟶ f̂ ≫ f̌` and counit `f̌ ≫ f̂ ⟶ 𝟙 ⟨B⟩`. (`Companion.hatH`, `Conjoint.checkH` are `f̂`,
`f̌`
  retyped as 1-cells of `H(D)`.)
* `Companion.adj c k : f̂ ⊣ f̌`, Mathlib's `Bicategory.Adjunction` (the project's dual pairs of
1-cells,
  node `def_dual_pair`), with the two triangle identities **proved**: `adj_left_triangle_sq`,
  `adj_right_triangle_sq` as equations of globular squares, `adj_left_triangle`,
`adj_right_triangle`
  in Mathlib's `leftZigzag`/`rightZigzag` form.
* For a vertical isomorphism `e : A ≅ B`: `Companion.hatCheckCompanion e c k : Companion (𝟙 A)` and
  `Companion.checkHatCompanion e c k : Companion (𝟙 B)`, the composite companion structures of
  Lemma 3.13 (`Companion.comp`) on `f̂ ⊙ f̌` and `f̌ ⊙ f̂`, with `f̌` a companion of `e.inv` by the
dual of
  Lemma 3.20 (`Conjoint.companionOfIso`), transported along `e.hom_inv_id`, `e.inv_hom_id`
  (`Companion.cast`); `Companion.adjEquiv e c k : ⟨A⟩ ≌ ⟨B⟩`, Mathlib's `Bicategory.Equivalence`
  (node `mathlib_bicategory_equivalence`) with `hom = f̂`, `inv = f̌`, unit `θ_{U_A, f̂ ⊙ f̌}` and
counit
  `θ_{f̌ ⊙ f̂, U_B}` (Lemma 3.8, `Companion.theta`, with the structures of Lemma 3.12,
  `Companion.unit`); `Companion.adjEquiv_adj`: its adjunction is `adj c k`.

## The proofs

*The triangle identities* (node steps 2-4), in the calculus of `Cattrace.DoubleCategory.Theta`.
Left: `(unit ⊙ₘ 1_f̂)` then `a` then `(1_f̂ ⊙ₘ counit)`; the whiskerings split by the functoriality
of `⊙` (`gcomp_hcompSq_idSq`, `idSq_hcompSq_gcomp`); `((η ⊙ₘ η') ⊙ₘ 1_f̂)` then `a = a` then
`(η ⊙ₘ (η' ⊙ₘ 1_f̂))` by `associator_naturality` at the non-globular squares `η`, `η'`; the
interchange law (`hcompSq_vcomp_gcomp`, `hcompSq_vcomp`) turns `(η ⊙ₘ (η' ⊙ₘ 1_f̂))` then
`(1_f̂ ⊙ₘ (ε' ⊙ₘ ε))` into `η ⊙ₘ ((η'` then `ε') ⊙ₘ ε) = η ⊙ₘ (U_f ⊙ₘ ε)` by (C1') for `f̌`;
`U_f ⊙ₘ ε = l_f̂` then `ε` then `l_{U_B}⁻¹` by `leftUnitor_naturality` at `ε`; the interchange law
again gives `(1_{U_A} ⊙ₘ l_f̂)` then `(η ⊙ₘ ε)` then `(1_f̂ ⊙ₘ l_{U_B}⁻¹)`, and `η ⊙ₘ ε = l_f̂`
then `r_f̂⁻¹` by (C2) for `f̂`; what remains is the left unitor block `(l_{U_A}⁻¹ ⊙ₘ 1)` then `a`
then `(1 ⊙ₘ l_f̂)`, the identity by the triangle and `l_{U_A} = r_{U_A}` (`leftUnitor_block`), and
`(1_f̂ ⊙ₘ l_{U_B}⁻¹)` then `(1_f̂ ⊙ₘ l_{U_B}) = 1`. Right: the mirror image, with `a⁻¹`
(`GlobularIso.inv_vcomp_eq_vcomp_inv` on the naturality of `a`), (C1) for `f̂`,
`rightUnitor_naturality` at `ε'`, (C2') for `f̌` and the right unitor block (`rightUnitor_block`).
The bridge to Mathlib's statement is that the coherence isomorphism `⊗≫` inserts in `leftZigzag`
and `rightZigzag` is the associator (`leftZigzag_eq`, `rightZigzag_eq`, by the `bicategory` tactic).

*The isomorphism case* (node steps 5-8). The data of `adjEquiv` are the two `θ`'s, globular
isomorphisms by Lemma 3.8; its triangle identity is `adj_left_triangle` once the unit and counit are
identified with Shulman's: `adjUnit_eq_theta`, `adjCounit_eq_theta`, by the uniqueness of `θ`
(`Companion.thetaHom_unique`) and the observation that Shulman's unit and counit *are* the squares
`η`, `ε` of the transported composite structures (`hatCheckCompanion_η`, `checkHatCompanion_ε`: the
interchange law, `U_{e.hom}` then `U_{e⁻¹} = U_{𝟙 A}`, `vcomp_assoc`, `vcomp_id`), so that (3.9) is
their (C1).
Nothing in this module is `sorry`.

## Conventions

Those of `Cattrace.DoubleCategory.Basic`, `Companion`, `Horizontal` and `Theta`: `Sq f g M N` has
top `M`, bottom `N`, left `f`, right `g`; `vcomp α β hf hg` is "`α` then `β`" over the boundary
named by the proofs `hf`, `hg`; `gcomp` the same for globular squares; `α ⊙ₘ β` the horizontal
composite of squares and `M ⊙ N` of 1-cells, both diagrammatic (`M ≫ N` in `H(D)`). Inside
`namespace Companion` the horizontal unit is written `DoubleCategoryStruct.unit`, since `unit`
there is Lemma 3.12's `Companion.unit`.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]
variable {A B : D₀} {f : A ⟶ B}

/-- The companion 1-cell `f̂ : A ⇸ B` as a 1-cell `⟨A⟩ ⟶ ⟨B⟩` of the horizontal bicategory `H(D)`
(`Cattrace.DoubleCategory.Horizontal`); the same 1-cell, retyped. -/
abbrev Companion.hatH (c : Companion f) : Horizontal.mk A ⟶ Horizontal.mk B := c.hat

/-- The conjoint 1-cell `f̌ : B ⇸ A` as a 1-cell `⟨B⟩ ⟶ ⟨A⟩` of `H(D)`; the same 1-cell, retyped. -/
abbrev Conjoint.checkH (k : Conjoint f) : Horizontal.mk B ⟶ Horizontal.mk A := k.check

section ZigzagBridge

/-! The two zigzags of Mathlib's `Bicategory.Adjunction` with the coherence isomorphism that `⊗≫`
inserts written out: it is the associator. Stated in any bicategory. -/

universe w₁ v₁ u₁

variable {𝒞 : Type u₁} [Bicategory.{w₁, v₁} 𝒞] {a b : 𝒞} {F : a ⟶ b} {G : b ⟶ a}

open Bicategory in
private theorem leftZigzag_eq (η : 𝟙 a ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 b) :
    leftZigzag η ε = η ▷ F ≫ (α_ F G F).hom ≫ F ◁ ε := by
  dsimp only [leftZigzag]; bicategory

open Bicategory in
private theorem rightZigzag_eq (η : 𝟙 a ⟶ F ≫ G) (ε : G ≫ F ⟶ 𝟙 b) :
    rightZigzag η ε = G ◁ η ≫ (α_ G F G).inv ≫ ε ▷ G := by
  dsimp only [rightZigzag]; bicategory

end ZigzagBridge

namespace Companion

open Bicategory

section Adjunction

variable (c : Companion f) (k : Conjoint f)

/-- The unit of the adjunction `f̂ ⊣ f̌` (Shulman, Lemma 3.21, the first pasting, lines 1139-1174):
`l_{U_A}⁻¹` then `η ⊙ₘ η' : U_A → U_A ⊙ U_A → f̂ ⊙ f̌`, where `η : U_A → f̂` lies over `(𝟙 A, f)`
and `η' : U_A → f̌` over `(f, 𝟙 A)`, so that `η ⊙ₘ η'` is globular; a 2-cell `𝟙 ⟨A⟩ ⟶ f̂ ≫ f̌` of
`H(D)`. -/
def adjUnit : Sq (𝟙 A) (𝟙 A) (DoubleCategoryStruct.unit A) (c.hat ⊙ k.check) :=
  gcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (c.η ⊙ₘ k.η')

/-- The counit of the adjunction `f̂ ⊣ f̌` (Shulman, Lemma 3.21, the second pasting):
`ε' ⊙ₘ ε` then `l_{U_B} : f̌ ⊙ f̂ → U_B ⊙ U_B → U_B`, where `ε' : f̌ → U_B` lies over `(𝟙 B, f)` and
`ε : f̂ → U_B` over `(f, 𝟙 B)`; a 2-cell `f̌ ≫ f̂ ⟶ 𝟙 ⟨B⟩` of `H(D)`. -/
def adjCounit : Sq (𝟙 B) (𝟙 B) (k.check ⊙ c.hat) (DoubleCategoryStruct.unit B) :=
  gcomp (k.ε' ⊙ₘ c.ε) (leftUnitor (DoubleCategoryStruct.unit B)).hom

/-- The left triangle identity of `f̂ ⊣ f̌` as an equation of globular squares
`U_A ⊙ f̂ → f̂ ⊙ U_B`: `(unit ⊙ₘ 1_f̂)` then `a` then `(1_f̂ ⊙ₘ counit) = l_f̂` then `r_f̂⁻¹`
(Shulman: "the triangle identities follow from (3.2)"; the node's steps 2-4). -/
theorem adj_left_triangle_sq :
    gcomp (adjUnit c k ⊙ₘ idSq c.hat)
        (gcomp (associator c.hat k.check c.hat).hom (idSq c.hat ⊙ₘ adjCounit c k)) =
      gcomp (leftUnitor c.hat).hom (rightUnitor c.hat).inv := by
  -- the two whiskerings as composites (`⊙` is functorial)
  unfold adjUnit adjCounit
  rw [gcomp_hcompSq_idSq, idSq_hcompSq_gcomp]
  -- the naturality of `a` at `(η, η', 1_f̂)`
  have h3 : gcomp ((c.η ⊙ₘ k.η') ⊙ₘ idSq c.hat) (associator c.hat k.check c.hat).hom =
      gcomp (associator (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A) c.hat).hom
        (c.η ⊙ₘ (k.η' ⊙ₘ idSq c.hat)) :=
    associator_naturality c.η k.η' (idSq c.hat)
  -- the middle: interchange, `η then 1 = η`, `η' then ε' = U_f` (C1'), `1 then ε = ε`
  have h4 : gcomp (c.η ⊙ₘ (k.η' ⊙ₘ idSq c.hat)) (idSq c.hat ⊙ₘ (k.ε' ⊙ₘ c.ε)) =
      c.η ⊙ₘ (unitSq f ⊙ₘ c.ε) := by
    rw [← hcompSq_vcomp_gcomp c.η (k.η' ⊙ₘ idSq c.hat) (idSq c.hat) (k.ε' ⊙ₘ c.ε)
      (Category.comp_id f), vcomp_id,
      ← DoubleCategory.hcompSq_vcomp k.η' (idSq c.hat) k.ε' c.ε (Category.comp_id f)
        (Category.id_comp f) (Category.id_comp (𝟙 B)), k.vcomp_eq, id_vcomp]
  -- `U_f ⊙ₘ ε = l_f̂ then ε then l_{U_B}⁻¹`: the naturality of `l` at `ε`
  have h7 : unitSq f ⊙ₘ c.ε =
      vcomp (vcomp (leftUnitor c.hat).hom c.ε (Category.id_comp f) (Category.id_comp (𝟙 B)))
        (leftUnitor (DoubleCategoryStruct.unit B)).inv (Category.comp_id f)
        (Category.comp_id (𝟙 B)) := by
    rw [← leftUnitor_naturality c.ε, (leftUnitor _).vcomp_hom_vcomp_inv]
  -- `η ⊙ₘ (l_f̂ then ε then l_{U_B}⁻¹) = (1_U ⊙ₘ l_f̂) then (η ⊙ₘ ε) then (1_f̂ ⊙ₘ l_{U_B}⁻¹)`,
  -- and (C2)
  have h8 : c.η ⊙ₘ (unitSq f ⊙ₘ c.ε) =
      gcomp (gcomp (idSq (DoubleCategoryStruct.unit A) ⊙ₘ (leftUnitor c.hat).hom)
          (gcomp (leftUnitor c.hat).hom (rightUnitor c.hat).inv))
        (idSq c.hat ⊙ₘ (leftUnitor (DoubleCategoryStruct.unit B)).inv) := by
    rw [h7]
    conv_lhs => rw [← vcomp_id c.η, ← id_vcomp c.η]
    rw [DoubleCategory.hcompSq_vcomp _ _ (idSq c.hat) (leftUnitor _).inv (Category.comp_id (𝟙 A))
        (Category.comp_id f) (Category.comp_id (𝟙 B)),
      DoubleCategory.hcompSq_vcomp (idSq _) (leftUnitor c.hat).hom c.η c.ε (Category.id_comp (𝟙 A))
        (Category.id_comp f) (Category.id_comp (𝟙 B)), c.hcomp_eq]
  -- assemble: `(1_f̂ ⊙ₘ l_{U_B}⁻¹) then (1_f̂ ⊙ₘ l_{U_B})` cancels, and the left unitor block
  rw [gcomp_assoc, ← gcomp_assoc ((c.η ⊙ₘ k.η') ⊙ₘ idSq c.hat), h3, gcomp_assoc,
    ← gcomp_assoc (c.η ⊙ₘ (k.η' ⊙ₘ idSq c.hat)), h4, h8]
  simp only [gcomp_assoc]
  rw [← idSq_hcompSq_gcomp, (leftUnitor _).inv_hom_id, hcompSq_id, gcomp_id]
  exact leftUnitor_block _

/-- The right triangle identity of `f̂ ⊣ f̌` as an equation of globular squares
`f̌ ⊙ U_A → U_B ⊙ f̌`: `(1_f̌ ⊙ₘ unit)` then `a⁻¹` then `(counit ⊙ₘ 1_f̌) = r_f̌` then `l_f̌⁻¹`
(the dual computation: (C1) for `f̂`, (C2') for `f̌`). -/
theorem adj_right_triangle_sq :
    gcomp (idSq k.check ⊙ₘ adjUnit c k)
        (gcomp (associator k.check c.hat k.check).inv (adjCounit c k ⊙ₘ idSq k.check)) =
      gcomp (rightUnitor k.check).hom (leftUnitor k.check).inv := by
  unfold adjUnit adjCounit
  rw [idSq_hcompSq_gcomp, gcomp_hcompSq_idSq]
  -- the naturality of `a` at `(1_f̌, η, η')`, in its inverse form
  have h3 : gcomp (idSq k.check ⊙ₘ (c.η ⊙ₘ k.η')) (associator k.check c.hat k.check).inv =
      gcomp (associator k.check (DoubleCategoryStruct.unit A) (DoubleCategoryStruct.unit A)).inv
        ((idSq k.check ⊙ₘ c.η) ⊙ₘ k.η') :=
    ((associator _ _ _).inv_vcomp_eq_vcomp_inv (associator _ _ _)
      (associator_naturality (idSq k.check) c.η k.η')).symm
  -- the middle: interchange, `η' then 1 = η'`, `1 then ε' = ε'`, `η then ε = U_f` (C1)
  have h4 : gcomp ((idSq k.check ⊙ₘ c.η) ⊙ₘ k.η') ((k.ε' ⊙ₘ c.ε) ⊙ₘ idSq k.check) =
      (k.ε' ⊙ₘ unitSq f) ⊙ₘ k.η' := by
    rw [← hcompSq_vcomp_gcomp (idSq k.check ⊙ₘ c.η) k.η' (k.ε' ⊙ₘ c.ε) (idSq k.check)
      (Category.comp_id f), vcomp_id k.η',
      ← DoubleCategory.hcompSq_vcomp (idSq k.check) c.η k.ε' c.ε (Category.id_comp (𝟙 B))
        (Category.id_comp f) (Category.comp_id f), id_vcomp, c.vcomp_eq]
  -- `ε' ⊙ₘ U_f = r_f̌ then ε' then r_{U_B}⁻¹`: the naturality of `r` at `ε'`
  have h7 : k.ε' ⊙ₘ unitSq f =
      vcomp (vcomp (rightUnitor k.check).hom k.ε' (Category.id_comp (𝟙 B)) (Category.id_comp f))
        (rightUnitor (DoubleCategoryStruct.unit B)).inv (Category.comp_id (𝟙 B))
        (Category.comp_id f) := by
    rw [← rightUnitor_naturality k.ε', (rightUnitor _).vcomp_hom_vcomp_inv]
  -- `(r_f̌ then ε' then r_{U_B}⁻¹) ⊙ₘ η' = (r_f̌ ⊙ₘ 1_U) then (ε' ⊙ₘ η') then (r_{U_B}⁻¹ ⊙ₘ
  -- 1_f̌)`, (C2')
  have h8 : (k.ε' ⊙ₘ unitSq f) ⊙ₘ k.η' =
      gcomp (gcomp ((rightUnitor k.check).hom ⊙ₘ idSq (DoubleCategoryStruct.unit A))
          (gcomp (rightUnitor k.check).hom (leftUnitor k.check).inv))
        ((rightUnitor (DoubleCategoryStruct.unit B)).inv ⊙ₘ idSq k.check) := by
    rw [h7]
    conv_lhs => rw [← vcomp_id k.η', ← id_vcomp k.η']
    rw [DoubleCategory.hcompSq_vcomp _ _ (rightUnitor _).inv (idSq k.check) (Category.comp_id (𝟙 B))
        (Category.comp_id f) (Category.comp_id (𝟙 A)),
      DoubleCategory.hcompSq_vcomp (rightUnitor k.check).hom (idSq _) k.ε' k.η'
        (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 A)), k.hcomp_eq]
  -- assemble: `(r_{U_B}⁻¹ ⊙ₘ 1_f̌) then (l_{U_B} ⊙ₘ 1_f̌)` cancels by `l_U = r_U`, and the right
  -- unitor block
  rw [gcomp_assoc, ← gcomp_assoc (idSq k.check ⊙ₘ (c.η ⊙ₘ k.η')), h3, gcomp_assoc,
    ← gcomp_assoc ((idSq k.check ⊙ₘ c.η) ⊙ₘ k.η'), h4, h8]
  simp only [gcomp_assoc]
  rw [← gcomp_hcompSq_idSq, leftUnitor_unit_eq_rightUnitor_unit, (rightUnitor _).inv_hom_id,
    hcompSq_id, gcomp_id]
  exact rightUnitor_block _

/-- The left triangle identity in Mathlib's form (`Bicategory.Adjunction.left_triangle`):
`leftZigzag unit counit = (λ_ f̂).hom ≫ (ρ_ f̂).inv` in `H(D)`; the coherence isomorphism that `⊗≫`
inserts is the associator, and the rest is `adj_left_triangle_sq` read as 2-cells. -/
theorem adj_left_triangle :
    Bicategory.leftZigzag (f := c.hatH) (g := k.checkH) (adjUnit c k) (adjCounit c k) =
      (λ_ c.hatH).hom ≫ (ρ_ c.hatH).inv := by
  rw [leftZigzag_eq]
  exact adj_left_triangle_sq c k

/-- The right triangle identity in Mathlib's form (`Bicategory.Adjunction.right_triangle`):
`rightZigzag unit counit = (ρ_ f̌).hom ≫ (λ_ f̌).inv` in `H(D)`. -/
theorem adj_right_triangle :
    Bicategory.rightZigzag (f := c.hatH) (g := k.checkH) (adjUnit c k) (adjCounit c k) =
      (ρ_ k.checkH).hom ≫ (λ_ k.checkH).inv := by
  rw [rightZigzag_eq]
  exact adj_right_triangle_sq c k

/-- **Shulman's Lemma 3.21, first part** (`smbicat.tex` lines 1133-1137, proof 1139-1175; node
`shulman_symmetric_3_21`): if `f : A ⟶ B` has a companion `f̂` and a conjoint `f̌`, then `f̂ ⊣ f̌`
in the horizontal bicategory `H(D)` (Mathlib's `Bicategory.Adjunction`, the project's dual pairs of
1-cells), with unit `l_{U_A}⁻¹` then `η ⊙ₘ η'` and counit `ε' ⊙ₘ ε` then `l_{U_B}`
(`adjUnit`, `adjCounit`); the triangle identities follow from (C1), (C2) and their conjoint forms.
-/
def adj : Bicategory.Adjunction c.hatH k.checkH where
  unit := adjUnit c k
  counit := adjCounit c k
  left_triangle := adj_left_triangle c k
  right_triangle := adj_right_triangle c k

@[simp] theorem adj_unit : (adj c k).unit = adjUnit c k := rfl
@[simp] theorem adj_counit : (adj c k).counit = adjCounit c k := rfl

end Adjunction

section Isomorphism

variable (e : A ≅ B) (c : Companion e.hom) (k : Conjoint e.hom)

/-- For a vertical isomorphism `e : A ≅ B` with a companion `f̂` of `e.hom` and a conjoint `f̌` of
`e.hom`, the 1-cell `f̂ ⊙ f̌ : A ⇸ A` as a companion of `𝟙 A`: `f̌` is a companion of `e.inv` (the
dual of Lemma 3.20, `Conjoint.companionOfIso`), so `f̂ ⊙ f̌` carries the composite companion
structure of Lemma 3.13 (`Companion.comp`) as a companion of `e.hom ≫ e.inv`, transported along
`e.hom_inv_id` (Shulman, proof of Lemma 3.21, lines 1177-1179). -/
def hatCheckCompanion : Companion (𝟙 A) :=
  Companion.cast e.hom_inv_id (c.comp (Conjoint.companionOfIso e k))

@[simp] theorem hatCheckCompanion_hat : (hatCheckCompanion e c k).hat = c.hat ⊙ k.check := rfl

/-- The 1-cell `f̌ ⊙ f̂ : B ⇸ B` as a companion of `𝟙 B`: the composite companion structure of
Lemma 3.13 on `f̌` (a companion of `e.inv`, the dual of Lemma 3.20) and `f̂`, a companion of
`e.inv ≫ e.hom`, transported along `e.inv_hom_id` (Shulman, proof of Lemma 3.21, lines 1177-1179).
-/
def checkHatCompanion : Companion (𝟙 B) :=
  Companion.cast e.inv_hom_id ((Conjoint.companionOfIso e k).comp c)

@[simp] theorem checkHatCompanion_hat : (checkHatCompanion e c k).hat = k.check ⊙ c.hat := rfl

/-- The square `η` of the companion structure `hatCheckCompanion` on `f̂ ⊙ f̌` is Shulman's unit
`adjUnit`: `compEta = l_{U_A}⁻¹` then `(η ⊙ₘ U_{e.hom})` then `(1_f̂ ⊙ₘ (U_{e⁻¹}` then `η'))`, and
by
the interchange law its last two rows are `(η` then `1_f̂) ⊙ₘ (U_{e.hom}` then `U_{e⁻¹}` then `η') =
η ⊙ₘ η'` (`unitSq_comp` with `e.hom_inv_id`, `unitSq_id`); the transport along `e.hom_inv_id` is
(`Companion.cast`: the composite with an identity square, re-witnessed) is absorbed by `vcomp_assoc`
and `vcomp_id`. -/
theorem hatCheckCompanion_η : (hatCheckCompanion e c k).η = adjUnit c k := by
  show vcomp (c.compEta (Conjoint.companionOfIso e k)) (idSq _) (Category.comp_id (𝟙 A))
    ((Category.comp_id (e.hom ≫ e.inv)).trans e.hom_inv_id) = _
  unfold adjUnit Companion.compEta
  rw [DoubleCategory.vcomp_assoc (leftUnitor _).inv _ (idSq _) (Category.id_comp (𝟙 A))
      (Category.id_comp (e.hom ≫ e.inv)) (Category.comp_id (𝟙 A))
      ((Category.comp_id (e.hom ≫ e.inv)).trans e.hom_inv_id) (Category.comp_id (𝟙 A))
      ((Category.comp_id (e.hom ≫ e.inv)).trans e.hom_inv_id) (Category.id_comp (𝟙 A))
      (Category.id_comp (𝟙 A)),
    DoubleCategory.vcomp_assoc _ _ (idSq _) (Category.id_comp (𝟙 A)) rfl (Category.comp_id (𝟙 A))
      (Category.comp_id e.inv) (Category.comp_id (𝟙 A))
      ((Category.comp_id (e.hom ≫ e.inv)).trans e.hom_inv_id) (Category.id_comp (𝟙 A))
      e.hom_inv_id, vcomp_id]
  -- the inner two rows
  rw [← DoubleCategory.hcompSq_vcomp c.η (unitSq e.hom) (idSq c.hat) (Conjoint.companionOfIso e k).η
    (Category.id_comp (𝟙 A)) (Category.comp_id e.hom) e.hom_inv_id, vcomp_id c.η]
  dsimp only [Conjoint.companionOfIso]
  rw [← DoubleCategory.vcomp_assoc (unitSq e.hom) (unitSq e.inv) k.η' e.hom_inv_id e.hom_inv_id
    e.inv_hom_id (Category.comp_id e.inv) (Category.id_comp e.hom) (Category.id_comp (𝟙 A))
    (Category.comp_id e.hom) e.hom_inv_id,
    ← DoubleCategory.unitSq_comp e.hom_inv_id, unitSq_id, id_vcomp]

/-- The square `ε` of the companion structure `checkHatCompanion` on `f̌ ⊙ f̂` is Shulman's counit
`adjCounit`: `compEps = ((ε'` then `U_{e⁻¹}) ⊙ₘ 1_f̂)` then `(U_{e.hom} ⊙ₘ ε)` then `l_{U_B}`, and
by the
interchange law its first two rows are `(ε'` then `U_{e⁻¹}` then `U_{e.hom}) ⊙ₘ (1_f̂` then `ε) =
ε' ⊙ₘ ε` (`unitSq_comp` with `e.inv_hom_id`, `unitSq_id`); the transport along `e.inv_hom_id` is
(`Companion.cast`) is absorbed by `vcomp_assoc` and `vcomp_id`. -/
theorem checkHatCompanion_ε : (checkHatCompanion e c k).ε = adjCounit c k := by
  show vcomp ((Conjoint.companionOfIso e k).compEps c) (idSq _)
    ((Category.comp_id (e.inv ≫ e.hom)).trans e.inv_hom_id) (Category.comp_id (𝟙 B)) = _
  unfold adjCounit Companion.compEps
  rw [DoubleCategory.vcomp_assoc _ (leftUnitor _).hom (idSq _) (Category.comp_id (e.inv ≫ e.hom))
      (Category.id_comp (𝟙 B)) (Category.comp_id (𝟙 B)) (Category.comp_id (𝟙 B))
      ((Category.comp_id (e.inv ≫ e.hom)).trans e.inv_hom_id) (Category.comp_id (𝟙 B))
      ((Category.comp_id (e.inv ≫ e.hom)).trans e.inv_hom_id) (Category.id_comp (𝟙 B)), vcomp_id,
    DoubleCategory.vcomp_assoc _ _ (leftUnitor _).hom rfl (Category.id_comp (𝟙 B))
      (Category.comp_id e.hom) (Category.id_comp (𝟙 B))
      ((Category.comp_id (e.inv ≫ e.hom)).trans e.inv_hom_id) (Category.id_comp (𝟙 B))
      e.inv_hom_id (Category.id_comp (𝟙 B)),
    ← DoubleCategory.vcomp_assoc _ _ (leftUnitor _).hom e.inv_hom_id (Category.id_comp (𝟙 B))
      (Category.comp_id e.hom) (Category.id_comp (𝟙 B)) (Category.comp_id (𝟙 B))
      (Category.id_comp (𝟙 B)) e.inv_hom_id (Category.id_comp (𝟙 B))]
  -- the inner two rows
  rw [← DoubleCategory.hcompSq_vcomp (Conjoint.companionOfIso e k).ε (idSq c.hat) (unitSq e.hom)
    c.ε e.inv_hom_id (Category.id_comp e.hom) (Category.id_comp (𝟙 B)), id_vcomp c.ε]
  dsimp only [Conjoint.companionOfIso]
  rw [DoubleCategory.vcomp_assoc k.ε' (unitSq e.inv) (unitSq e.hom) (Category.id_comp e.inv)
    e.hom_inv_id e.inv_hom_id e.inv_hom_id e.inv_hom_id (Category.id_comp e.hom)
    (Category.id_comp (𝟙 B)) (Category.comp_id e.hom),
    ← DoubleCategory.unitSq_comp e.inv_hom_id, unitSq_id, vcomp_id]

/-- **The unit is a `θ`** (Shulman, proof of Lemma 3.21, lines 1181-1182: "the above unit and counit
actually are the isomorphisms `θ`"; node `shulman_symmetric_3_21`, step 6): for a vertical
isomorphism `e`, the unit `l_{U_A}⁻¹` then `η ⊙ₘ η'` of `f̂ ⊣ f̌` is the canonical isomorphism
`θ_{U_A, f̂ ⊙ f̌}` of Lemma 3.8 (`Companion.theta`) between the companion structures of `𝟙 A` on
`U_A` (Lemma 3.12, `Companion.unit`) and on `f̂ ⊙ f̌` (`hatCheckCompanion`).

**Proof.** By the uniqueness in Lemma 3.8 (`Companion.thetaHom_unique`) it suffices to check (3.9):
`η_{U_A}` then `adjUnit` then `ε_{f̂ ⊙ f̌} = U_{𝟙 A}`. Here `η_{U_A} = U_{𝟙 A} = 1_{U_A}`
(`unitSq_id`),
and `adjUnit` is the square `η_{f̂ ⊙ f̌}` of the structure `hatCheckCompanion` itself
(`hatCheckCompanion_η`: `compEta` transported along `e.hom_inv_id` collapses to `l_{U_A}⁻¹` then
`η ⊙ₘ η'` by the interchange law and `U_{e.hom}` then `U_{e⁻¹} = U_{𝟙 A} = 1_{U_A}`), so (3.9) is
(C1) of that structure, `hatCheckCompanion.vcomp_eq`, which `Companion.cast` transports from
`Companion.comp_vcomp_eq` (Lemma 3.13). The direct computation (the node's step 6) is the same
one row lower: `(η ⊙ₘ η')` then `(ε ⊙ₘ 1_f̌)` then `(U_{e⁻¹} ⊙ₘ (ε'` then `U_{e⁻¹}))` is, by the
interchange law, `(η` then `ε` then `U_{e⁻¹}) ⊙ₘ (η'` then `ε'` then
`U_{e⁻¹}) = U_{𝟙 A} ⊙ₘ U_{𝟙 A}` by
(C1), (C1') and `unitSq_comp`, and `l_{U_A}⁻¹` then `(U_{𝟙 A} ⊙ₘ U_{𝟙 A})` then `l_{U_A} = U_{𝟙 A}`
by the
naturality of `l`. ∎ -/
theorem adjUnit_eq_theta :
    adjUnit c k = (Companion.theta (Companion.unit A) (hatCheckCompanion e c k)).hom := by
  refine thetaHom_unique (Companion.unit A) (hatCheckCompanion e c k) (adjUnit c k) ?_
  rw [← hatCheckCompanion_η e c k]
  dsimp only [Companion.unit]
  conv_lhs => rw [unitSq_id, id_vcomp]
  exact (hatCheckCompanion e c k).vcomp_eq

/-- **The counit is a `θ`** (Shulman, proof of Lemma 3.21, lines 1181-1182; node
`shulman_symmetric_3_21`, step 7): for a vertical isomorphism `e`, the counit `ε' ⊙ₘ ε` then
`l_{U_B}` of `f̂ ⊣ f̌` is the canonical isomorphism `θ_{f̌ ⊙ f̂, U_B}` of Lemma 3.8 between the
companion structures of `𝟙 B` on `f̌ ⊙ f̂` (`checkHatCompanion`) and on `U_B` (Lemma 3.12).

**Proof.** The dual of `adjUnit_eq_theta`: by `Companion.thetaHom_unique` it suffices that
`η_{f̌ ⊙ f̂}` then `adjCounit` then `ε_{U_B} = U_{𝟙 B}`, where `ε_{U_B} = 1_{U_B}` and `adjCounit`
is the
square `ε_{f̌ ⊙ f̂}` of the structure `checkHatCompanion` itself (`checkHatCompanion_ε`: `compEps`
transported along `e.inv_hom_id` collapses to `ε' ⊙ₘ ε` then `l_{U_B}` by the interchange law and
`U_{e⁻¹}` then `U_{e.hom} = U_{𝟙 B} = 1_{U_B}`), so the equation is (C1) of that structure,
`checkHatCompanion.vcomp_eq`. ∎ -/
theorem adjCounit_eq_theta :
    adjCounit c k = (Companion.theta (checkHatCompanion e c k) (Companion.unit B)).hom := by
  refine thetaHom_unique (checkHatCompanion e c k) (Companion.unit B) (adjCounit c k) ?_
  rw [← checkHatCompanion_ε e c k]
  dsimp only [Companion.unit]
  conv_lhs => rw [unitSq_id, vcomp_id]
  exact (checkHatCompanion e c k).vcomp_eq

/-- **Shulman's Lemma 3.21, second part** (`smbicat.tex` lines 1136-1137 and 1175-1183; node
`shulman_symmetric_3_21`): if `e : A ≅ B` is a vertical isomorphism with a companion `f̂` and a
conjoint `f̌` (of `e.hom`), then `f̂ ⊣ f̌` is an adjoint equivalence `⟨A⟩ ≌ ⟨B⟩` in `H(D)`
(Mathlib's `Bicategory.Equivalence`), with `f̌` the adjoint inverse of `f̂`. Its unit and counit
are the canonical isomorphisms `θ_{U_A, f̂ ⊙ f̌}` and `θ_{f̌ ⊙ f̂, U_B}` of Lemma 3.8 between the
companion structures of `𝟙 A` on `U_A` and `f̂ ⊙ f̌` (Lemmas 3.12, 3.13, 3.20) and of `𝟙 B` on
`f̌ ⊙ f̂` and `U_B`, which are Shulman's unit and counit (`adjUnit_eq_theta`,
`adjCounit_eq_theta`); the left triangle identity is `adj_left_triangle`. The underlying adjunction
is `adj c k` (`adjEquiv_adj`). -/
def adjEquiv : Bicategory.Equivalence (Horizontal.mk A) (Horizontal.mk B) where
  hom := c.hatH
  inv := k.checkH
  unit :=
    { hom := (Companion.theta (Companion.unit A) (hatCheckCompanion e c k)).hom
      inv := (Companion.theta (Companion.unit A) (hatCheckCompanion e c k)).inv
      hom_inv_id := (Companion.theta (Companion.unit A) (hatCheckCompanion e c k)).hom_inv_id
      inv_hom_id := (Companion.theta (Companion.unit A) (hatCheckCompanion e c k)).inv_hom_id }
  counit :=
    { hom := (Companion.theta (checkHatCompanion e c k) (Companion.unit B)).hom
      inv := (Companion.theta (checkHatCompanion e c k) (Companion.unit B)).inv
      hom_inv_id := (Companion.theta (checkHatCompanion e c k) (Companion.unit B)).hom_inv_id
      inv_hom_id := (Companion.theta (checkHatCompanion e c k) (Companion.unit B)).inv_hom_id }
  left_triangle := by
    apply Iso.ext
    rw [Bicategory.leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom]
    dsimp only
    rw [← adjUnit_eq_theta e c k, ← adjCounit_eq_theta e c k]
    exact adj_left_triangle c k

@[simp] theorem adjEquiv_hom : (adjEquiv e c k).hom = c.hatH := rfl
@[simp] theorem adjEquiv_inv : (adjEquiv e c k).inv = k.checkH := rfl
theorem adjEquiv_unit_hom :
    (adjEquiv e c k).unit.hom =
      (Companion.theta (Companion.unit A) (hatCheckCompanion e c k)).hom :=
  rfl
theorem adjEquiv_counit_hom :
    (adjEquiv e c k).counit.hom =
      (Companion.theta (checkHatCompanion e c k) (Companion.unit B)).hom :=
  rfl

/-- The adjunction underlying the adjoint equivalence `adjEquiv` is Shulman's adjunction `adj`:
its unit and counit are `adjUnit` and `adjCounit` (`adjUnit_eq_theta`, `adjCounit_eq_theta`). -/
theorem adjEquiv_adj : (adjEquiv e c k).adj = adj c k := by
  apply Bicategory.Adjunction.ext
  · exact (adjUnit_eq_theta e c k).symm
  · exact (adjCounit_eq_theta e c k).symm

end Isomorphism

end Companion

end Cattrace.DoubleCategory
