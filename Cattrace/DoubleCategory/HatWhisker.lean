import Cattrace.DoubleCategory.Hat
import Cattrace.DoubleCategory.CompanionTensor
import Cattrace.DoubleCategory.ThetaMap
import Cattrace.DoubleCategory.ThetaHComp
import Cattrace.DoubleCategory.ThetaUnit
import Cattrace.DoubleCategory.ThetaFunctorConstraints
import Cattrace.DoubleCategory.ThetaAssoc
import Cattrace.DoubleCategory.CompanionTransportFunctorial
import Cattrace.Bicategory.StrongTransWhisker

/-!
# The hat of a whiskered or horizontally composed transformation (Shulman, Theorem 4.9)

DAG node `shulman_symmetric_4_9`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Theorem 4.9
(`thm:h-functor`, line 1560, proof lines 1563-1616), the parts the targets use: for transformations
`α : F ⇒ G : C → D` and `β : H ⇒ K : D → E` between double categories with `D`, `E` fibrant with chosen
companions, the **Godement product** `β * α : H ∘ F ⇒ K ∘ G` in the 2-category `Dbl`, with components
`(β * α)_A = β_{G A} ∘ H(α_A)`; its counterpart `β̂ * α̂ := (𝓗(H) ∘ α̂) ⊙ (β̂ ∘ 𝓗(G))` in `Bicat_ps`, with
components `H(α̂_A) ⊙ β̂_{G A}`, "a companion of `(β * α)_A` by Lemmas 3.13 and 3.16" (line 1592); the
**invertible modification `χ : β̂ * α̂ ≅ (β * α)^`** with components `χ_A := θ_{H(α̂_A) ⊙ β̂_{G A}, (β * α)^_A}`
(line 1596; "(eq:modif-ax) … as usual follows from (3.2)", line 1598); the **unit constraint `ι`**
(line 1603), which is `Transformation.hatId` of `Cattrace.DoubleCategory.Hat` (Theorem 4.6 (iv)) and is
not declared again here; the **special cases** (a) post-whiskering by a double functor `H`,
`𝓗(H) ∘ α̂ ≅ (H ∘ α)^` with components `θ_{H(α̂_A), (H ∘ α)^_A}`, and its instance `H = ⊗`, `α × 1`, with
components `θ_{α̂_A ⊗ U_B, (α_A ⊗ 1_B)^}` (Lemma 3.17); (b) pre-whiskering by `K : B → C`,
`α̂ ∘ 𝓗(K) = (α ∘ K)^` on the nose; and the **three coherence assertions** (lines 1607-1616): the
associativity of `χ` and the two unit laws, each "by Lemma 3.11".

## The two layers, and what is on the nose

The library has the hat `α̂ = hat e : 𝓗(F) ⟶ 𝓗(G)` of an invertible transformation `e : F ≅ G`
(`Cattrace.DoubleCategory.Hat`, namespace `Transformation`), built as `hatOf e c` from the family `c` of
chosen companions, with naturality cells the hat cells `Transformation.hatCell`
(`Cattrace.DoubleCategory.HatChangeOfCompanions`); the whiskerings `postcomp σ 𝓗(H)` and `precomp σ 𝓗(K)`
of a strong transformation by a pseudofunctor (`Cattrace.Bicategory.StrongTransWhisker`); the strict
functoriality `Horizontal.map_comp : 𝓗(F.comp H) = 𝓗(F).comp 𝓗(H)` of `Cattrace.DoubleCategory.HorizontalMap`,
an equality of pseudofunctors that is **propositional, not definitional** (the 2-cell actions differ by
the boundary witnesses of `mapSq`); and the identities of Lemma 4.8 (A) (`hat_theta_modification_eq'`)
and of `lem_hat_comp_structures` (`hatCell_vcomp'`, `Cattrace.DoubleCategory.HatComp`).

Consequently (the node's steps 4-7) `β̂ * α̂` and `(β * α)^` live over different, equal pseudofunctors:
`hatGodement e e' := postcomp (hat e) 𝓗(H) ≫ precomp (hat e') 𝓗(G)` is a strong transformation
`𝓗(F).comp 𝓗(H) ⟶ 𝓗(G).comp 𝓗(K)`, while `hat (godementIso e e')` is one `𝓗(F.comp H) ⟶ 𝓗(G.comp K)`.
An equality or an isomorphism between them cannot be typed without transporting along `map_comp`; what
is stated instead is the **closest faithful form**:

* **`hatGodement_app`, `hatGodement_naturality_hom`** — `β̂ * α̂` has, component by component, the data of
  the hat of `β * α` formed with the σ-structures `godementCompanion e e' A := (α̂_A).map H ⊙ β̂_{G A}`
  (Lemma 3.16 then Lemma 3.13): same 1-cell components (by definition) and same naturality cells
  (`hatCell_whiskerRight` for the post-whiskered half, which is the hat of `H ∘ α` in the transported
  structures; `hatCell_whiskerLeft`, on the nose, for the pre-whiskered half; `hatCell_vcomp'` for their
  composite). This is Shulman's "`(β̂ * α̂)_A = β̂_{G A} ∘ H(α̂_A)` is a companion of `(β * α)_A` by
  Lemmas 3.13 and 3.16" made precise, and it makes `hatOf (godementIso e e') (godementCompanion e e')`
  the transcription of `β̂ * α̂` to the type of `(β * α)^`.
* **`chi e e' : hatOf (godementIso e e') (godementCompanion e e') ≅ hat (godementIso e e')`** — the
  invertible modification `χ`, with components `θ_{H(α̂_A) ⊙ β̂_{G A}, (β * α)^_A}` (`chi_hom_app`); its
  modification axiom is `hat_theta_modification_eq'` (Lemma 4.8 (A), "two applications of (3.2)"), so
  `chi` is a definition with no proof obligation left open.
* **Case (a)**: `postcomp_hat_app`, `postcomp_hat_naturality_hom` identify `𝓗(H) ∘ α̂` componentwise with
  `hatOf (whiskerRightIso e H) (fun A => (α̂_A).map H)` (the hat of `H ∘ α` in the transported structures,
  the node's step 4; the cell identity `hatCell_whiskerRight`, proved in stage 3), and
  `chiPost e H`, more generally `chiPostOf e c H` for any family `c`, is the invertible modification
  `𝓗(H) ∘ α̂ ≅ (H ∘ α)^` with components `θ_{H(ĉ_A), (H ∘ α)^_A}`. The instance `H = ⊗`, `α × 1` is
  `chiTensor`, with components `θ_{α̂_A ⊗ U_B, (α_A ⊗ 1_B)^}` (`chiTensor_hom_app`), the family on
  `(α_A, 1_B)` being the pair of the chosen `α̂_A` and the unit structure `U_B` of Lemma 3.12, as the node
  prescribes, and the transport along `⊗` being `Companion.tensor` of Lemma 3.17 (`tensor_eq_map`, `rfl`).
* **Case (b)**: `precomp_hat_app`, `precomp_hat_naturality_hom`, both `rfl`: `α̂ ∘ 𝓗(K)` and `(α ∘ K)^`
  have literally the same components and cells (`hatCell_whiskerLeft`); only the typing over
  `𝓗(K).comp 𝓗(F)` versus `𝓗(K.comp F)` keeps the equality from being one of strong transformations.
* **The three assertions** (`chi_assoc`, `chi_unit_left`, `chi_unit_right`) are stated **componentwise**,
  at every `A`, as equations of 2-cells of `𝓗(E')`, in the `eqToHom` shape of `Hat.lean`'s
  `hatComp_assoc`: the chosen companions of `(γ * (β * α))_A` and `((γ * β) * α)_A` (resp. of `α_A ≫ 𝟙`
  and `α_A`) are different terms, so the two ends are identified by the cast along the equation of
  vertical arrows (`godement_assoc_app`, `Category.comp_id`, `F.map_id`). Shulman's interchange constraint
  `Ψ` enters through its component `psiApp e e' e'' A = (L_⊙⁻¹ ▷ γ̂_{K G A}) ≫ a`. A componentwise
  equation of modifications is the equation itself (`Pseudofunctor.StrongTrans.homCategory.ext`); the
  packaging as modifications is what the non-definitional associativity of `Pseudofunctor.comp` and
  `DoubleFunctor.comp` forbids. These three are unused downstream (the node's step 13: `lem_hat_coherence`
  replaces them by the uniqueness of `θ`).

## What is stated, what is proved

Stage 2: every definition's data is complete, and every proof a definition needs is a proved theorem
(`whiskerLeft_comp`, `whiskerLeft_id`, `whiskerRight_comp`, `whiskerRight_id`, `pair_comp`, `pair_id` for the
isomorphisms `whiskerLeftIso`, `whiskerRightIso`, `godementIso`, `pairIso`, `prodIdIso`; the modification
axioms of `chi`, `chiPostOf`, `chiPost`, `chiTensor` are the landed `hat_theta_modification_eq'`). Proved
here besides: `godement_app`, `godement_sq`, `godementIso_hom(_app)`, `hatCell_whiskerLeft`, `hatGodement_app`,
`godementCompanion_hat`, `chi_hom_app`, `chi_inv_app`, `postcomp_hat_app`, `postcomp_hat_naturality_hom`
(from `hatCell_whiskerRight`), `chiPostOf_hom_app`, `chiPost_hom_app`, `precomp_hat_app`,
`precomp_hat_naturality_hom`, `precomp_hatOf_naturality_hom`, `prodIdIso_hom_app`, `tensorFamily_map`,
`chiTensor_hom_app`, `godement_assoc_app`, `godement_id_right_app`, `godement_id_left_app`.

Stage 3 (G3, 2026-11-12/13): the five theorems first left as named `sorry`s are proved, each along its
docstring: `hatCell_whiskerRight` (step 4; three rows by `mapHcomp_naturality'`, `map_associator'`,
`map_leftUnitor'`, `map_rightUnitor'`, assembled by the interchange law), `hatGodement_naturality_hom`
(steps 6-7; from `hatCell_whiskerRight`, `hatCell_whiskerLeft` and `hatCell_vcomp'`), `chi_unit_left`,
`chi_unit_right` (step 12) and `chi_assoc` (step 11) by the `θ`-calculus (`theta_unit_left/right`,
`theta_mapUnit`, `theta_mapComp`, `thetaHom_assoc`, `map_theta`, `theta_hcomp_idSq`, `idSq_hcomp_theta`,
`thetaHom_trans`, `thetaHom_self`, with `Companion.cast` moved between the arguments of `θ`). No `sorry`
remains: `#print axioms` of every theorem shows `propext`, `Classical.choice`, `Quot.sound` only.

## Conventions

Those of `Cattrace.DoubleCategory.Hat`: an invertible transformation is `e : F ≅ G` in `DoubleFunctor D₀ E₀`;
composition is diagrammatic (`M ⊙ N`, `≫`, `vcomp α β hf hg` = "`α` then `β`"); `F.comp H` is "`F` then
`H`" (Shulman's `H ∘ F`); `whiskerRight α H` is `H ∘ α`, `whiskerLeft K α` is `α ∘ K`; the bicategory of
pseudofunctors is Mathlib's scoped `Pseudofunctor.StrongTrans.instBicategory` (`≫` of strong
transformations is `StrongTrans.vcomp`, an invertible modification is an `Iso` of its hom-category,
`Pseudofunctor.StrongTrans.isoMk`); `(map H).map₂ x = H.mapG x`, `(map H).mapComp = (H.mapHcomp).symm`.
Inside `namespace Transformation` the double category's vertical composite is written
`DoubleCategoryStruct.vcomp` (bare `vcomp` is `Transformation.vcomp`).
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂ w₃ v₃' v₃ u₃ w₄ v₄' v₄ u₄

open CategoryTheory
open scoped Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

namespace Transformation

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]
  {K₀ : Type u₃} [Category.{v₃} K₀] [DoubleCategory.{w₃, v₃'} K₀]

/-! ### The Godement product in `Dbl` (the node's step 1) -/

section Godement

variable {F G : DoubleFunctor D₀ E₀} {H K : DoubleFunctor E₀ K₀}

/-- The **Godement product** `β * α : H ∘ F ⇒ K ∘ G` of `α : F ⇒ G : D → E` and `β : H ⇒ K : E → K` in
the 2-category `Dbl` (Shulman, Theorem 4.9, line 1587: "`*` for the Godement product of 2-cells in
`Dbl`"): the vertical composite `(H ∘ α)` then `(β ∘ G)` of the two whiskerings of
`Cattrace.DoubleCategory.Transformation`, with components `(β * α)_A = H(α_A) ≫ β_{G A}` (Shulman's
`β_{G A} ∘ H(α_A)`, line 1593) and squares `(β * α)_M = H(α_M)` then `β_{G M}`. -/
def godement (α : F ⟶ G) (β : H ⟶ K) : F.comp H ⟶ G.comp K :=
  whiskerRight α H ≫ whiskerLeft G β

@[simp] theorem godement_app (α : F ⟶ G) (β : H ⟶ K) (A : D₀) :
    (godement α β).app A = H.map (α.app A) ≫ β.app (G.obj A) := rfl

@[simp] theorem godement_sq (α : F ⟶ G) (β : H ⟶ K) {A B : D₀} (M : Hor A B) :
    (godement α β).sq M =
      DoubleCategoryStruct.vcomp (H.mapSq (α.sq M) rfl rfl) (β.sq (G.mapHor M)) rfl rfl := rfl

/-- Pre-whiskering is strictly functorial in the transformation: `(α ≫ β) ∘ K = (α ∘ K) ≫ (β ∘ K)`
(components `α_{K X} ≫ β_{K X}` on both sides). -/
theorem whiskerLeft_comp {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]
    (L : DoubleFunctor C₀ D₀) {F' : DoubleFunctor D₀ E₀} (α : F ⟶ G) (β : G ⟶ F') :
    whiskerLeft L (α ≫ β) =
      @CategoryStruct.comp (DoubleFunctor C₀ E₀) _ (L.comp F) (L.comp G) (L.comp F')
        (whiskerLeft L α) (whiskerLeft L β) := rfl

/-- `1_F ∘ K = 1_{F ∘ K}`. -/
theorem whiskerLeft_id {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]
    (L : DoubleFunctor C₀ D₀) (F : DoubleFunctor D₀ E₀) :
    whiskerLeft L (𝟙 F) = 𝟙 (L.comp F) := rfl

/-- Post-whiskering is strictly functorial in the transformation: `H ∘ (α ≫ β) = (H ∘ α) ≫ (H ∘ β)`
(`H.map_comp` on the components, `H.mapSq_vcomp'` on the squares, through `Transformation.ext`). -/
theorem whiskerRight_comp {F' : DoubleFunctor D₀ E₀} (α : F ⟶ G) (β : G ⟶ F')
    (H : DoubleFunctor E₀ K₀) :
    whiskerRight (α ≫ β) H =
      @CategoryStruct.comp (DoubleFunctor D₀ K₀) _ (F.comp H) (G.comp H) (F'.comp H)
        (whiskerRight α H) (whiskerRight β H) :=
  Transformation.ext (fun A => H.map_comp (α.app A) (β.app A)) (fun M => by
    show Sq.cast (H.map_comp _ _) (H.map_comp _ _)
        (H.mapSq (DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl) rfl rfl) =
      DoubleCategoryStruct.vcomp (H.mapSq (α.sq M) rfl rfl) (H.mapSq (β.sq M) rfl rfl) rfl rfl
    rw [← DoubleFunctor.mapSq_eq_cast]
    exact H.mapSq_vcomp' (α.sq M) (β.sq M) rfl rfl rfl rfl rfl rfl rfl rfl
      (H.map_comp _ _) (H.map_comp _ _))

/-- `H ∘ 1_F = 1_{H ∘ F}` (`H.map_id`, `H.mapSq_id`). -/
theorem whiskerRight_id (F : DoubleFunctor D₀ E₀) (H : DoubleFunctor E₀ K₀) :
    whiskerRight (𝟙 F) H = 𝟙 (F.comp H) :=
  Transformation.ext (fun A => H.map_id (F.obj A)) (fun M => by
    show Sq.cast (H.map_id _) (H.map_id _) (H.mapSq (idSq (F.mapHor M)) rfl rfl) =
      idSq (H.mapHor (F.mapHor M))
    rw [← DoubleFunctor.mapSq_eq_cast]
    exact H.mapSq_id (F.mapHor M))

/-- The pre-whiskering `e ∘ L : L ∘ F ≅ L ∘ G` of an invertible transformation `e : F ≅ G` by a double
functor `L : C → D`, an isomorphism of `DoubleFunctor C₀ E₀` with `hom = whiskerLeft L e.hom` and
`inv = whiskerLeft L e.inv` (`whiskerLeft_comp`, `whiskerLeft_id`). -/
@[simps] def whiskerLeftIso {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]
    (L : DoubleFunctor C₀ D₀) (e : F ≅ G) : L.comp F ≅ L.comp G where
  hom := whiskerLeft L e.hom
  inv := whiskerLeft L e.inv
  hom_inv_id := by rw [← whiskerLeft_comp, e.hom_inv_id, whiskerLeft_id]
  inv_hom_id := by rw [← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id]

/-- The post-whiskering `H ∘ e : H ∘ F ≅ H ∘ G` of an invertible transformation `e : F ≅ G` by a double
functor `H : E → K`, an isomorphism of `DoubleFunctor D₀ K₀` with `hom = whiskerRight e.hom H` and
`inv = whiskerRight e.inv H` (`whiskerRight_comp`, `whiskerRight_id`). -/
@[simps] def whiskerRightIso (e : F ≅ G) (H : DoubleFunctor E₀ K₀) : F.comp H ≅ G.comp H where
  hom := whiskerRight e.hom H
  inv := whiskerRight e.inv H
  hom_inv_id := by rw [← whiskerRight_comp, e.hom_inv_id, whiskerRight_id]
  inv_hom_id := by rw [← whiskerRight_comp, e.inv_hom_id, whiskerRight_id]

/-- The Godement product `β * α` of two invertible transformations `e : F ≅ G` (`α = e.hom`) and
`e' : H ≅ K` (`β = e'.hom`), as an isomorphism `H ∘ F ≅ K ∘ G` of `DoubleFunctor D₀ K₀`:
`(H ∘ e) ≪≫ (e' ∘ G)`; its `hom` is `godement e.hom e'.hom` (`godementIso_hom`). -/
def godementIso (e : F ≅ G) (e' : H ≅ K) : F.comp H ≅ G.comp K :=
  whiskerRightIso e H ≪≫ whiskerLeftIso G e'

@[simp] theorem godementIso_hom (e : F ≅ G) (e' : H ≅ K) :
    (godementIso e e').hom = godement e.hom e'.hom := rfl

theorem godementIso_hom_app (e : F ≅ G) (e' : H ≅ K) (A : D₀) :
    (godementIso e e').hom.app A = H.map (e.hom.app A) ≫ e'.hom.app (G.obj A) := rfl

end Godement

/-! ### The hat cells of whiskered transformations (the node's steps 4 and 5) -/

section WhiskerCells

variable {F G : DoubleFunctor D₀ E₀}

/-- The node's step 5, on the nose (special case (b) at the level of cells): the hat cell of the
pre-whiskered transformation `α ∘ L` at `M : X ⇸ Y` of `C`, for the family `c ∘ L` of companion
structures on its components `(α ∘ L)_X = α_{L X}`, is the hat cell of `α` at `L M` — the two are the
same term, `(α ∘ L)_M = α_{L M}` being the definition of the pre-whiskering. -/
theorem hatCell_whiskerLeft {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]
    (L : DoubleFunctor C₀ D₀) (α : F ⟶ G) (c : ∀ A, Companion (α.app A)) {X Y : C₀} (M : Hor X Y) :
    (whiskerLeft L α).hatCell (fun X => c (L.obj X)) M = α.hatCell c (L.mapHor M) := rfl

/-- **The post-whiskered hat is the hat with the transported structures** (the node's step 4; special
case (a) at the level of cells). For a transformation `α : F ⇒ G : D → E`, a family `c` of companion
structures on its components and a double functor `H : E → K`, the naturality cell of the
post-whiskering `𝓗(H) ∘ α̂` at `M : A ⇸ B` — `H_⊙` then `H(α̂_M)` then `H_⊙⁻¹`, Mathlib's
`(H.mapComp _ _).inv ≫ H.map₂ (α̂_M) ≫ (H.mapComp _ _).hom` with `mapComp = (mapHcomp).symm`
(`Cattrace.Pseudofunctor.StrongTrans.postcomp_naturality_hom`, `Horizontal.map_mapComp_hom`) — equals
the hat cell of the post-whiskered transformation `H ∘ α` formed with the transported companion
structures `(c A).map H` of Lemma 3.16 (`Cattrace.DoubleCategory.CompanionMap`: `ε^H_A = H(ε_A)` then
`H_U⁻¹`, `η^H_A = H_U` then `H(η_A)`), as globular squares `H F M ⊙ H ĉ_B → H ĉ_A ⊙ H G M`.

**Proof** (the node's step 4). `H_⊙` then `H(α̂_M)` then `H_⊙⁻¹ = H_⊙` then `H(l⁻¹)` then
`H(η_A ⊙ₘ (α_M ⊙ₘ ε_B))` then `H(1 ⊙ₘ r)` then `H_⊙⁻¹`, since `H` is a functor on globular squares
(`mapG_gcomp`). `H_⊙` is natural with respect to all squares (`DoubleFunctor.mapHcomp_naturality`), so
`H_⊙` then `H(X ⊙ₘ Y) = (H X ⊙ₘ H Y)` then `H_⊙` for horizontally composable squares, and, applied twice
with the associativity axiom of `H` for the threefold `⊙` (`DoubleFunctor.map_associator'`),
`H(η_A ⊙ₘ (α_M ⊙ₘ ε_B)) = H_⊙⁻¹` then `(H η_A ⊙ₘ (H α_M ⊙ₘ H ε_B))` then `H_⊙`, the outer constraints being
those of `U_{F A} ⊙ (F M ⊙ ĉ_B)` and `ĉ_A ⊙ (G M ⊙ U_{G B})`. The left unit axiom of `H`
(`DoubleFunctor.map_leftUnitor'`: `(H_U ⊙ₘ 1_{H M})` then `H_⊙` then `H(l_M) = l_{H M}`) turns `H_⊙` then
`H(l⁻¹)` then `H_⊙⁻¹` into `l⁻¹` then `(H_U ⊙ₘ 1)`, and the right unit axiom (`map_rightUnitor'`) turns
`H_⊙` then `H(1 ⊙ₘ r)` then `H_⊙⁻¹` into `(1 ⊙ₘ H_U⁻¹)` then `(1 ⊙ₘ r)`. By the interchange law
(`hcompSq_vcomp`) the three rows assemble to `l⁻¹` then `((H_U` then `H η_A) ⊙ₘ (H α_M ⊙ₘ (H ε_B` then
`H_U⁻¹)))` then `(1 ⊙ₘ r) = l⁻¹` then `(η^H_A ⊙ₘ ((H ∘ α)_M ⊙ₘ ε^H_B))` then `(1 ⊙ₘ r)`, which is
`hatCell (whiskerRight α H) (fun A => (c A).map H) M` since `(H ∘ α)_M = H(α_M)` (`whiskerRight_sq`). -/
theorem hatCell_whiskerRight (α : F ⟶ G) (c : ∀ A, Companion (α.app A)) (H : DoubleFunctor E₀ K₀)
    {A B : D₀} (M : Hor A B) :
    gcomp (H.mapHcomp (F.mapHor M) (c B).hat).hom
        (gcomp (H.mapG (α.hatCell c M)) (H.mapHcomp (c A).hat (G.mapHor M)).inv) =
      (whiskerRight α H).hatCell (fun A => (c A).map H) M := by
  -- the right side unfolded: the transported structures `(c A).map H`, `(c B).map H` and
  -- `(F.comp H).mapHor M = H.mapHor (F.mapHor M)` (all definitional)
  show _ = gcomp (leftUnitor (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)).inv
    (gcomp (hcompSq
        (DoubleCategoryStruct.vcomp (H.mapUnit (F.obj A)).hom (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
          (Category.id_comp _) (Category.id_comp _))
        (hcompSq (H.mapSq (α.sq M) rfl rfl)
          (DoubleCategoryStruct.vcomp (H.mapSq (c B).ε rfl (H.map_id (G.obj B))) (H.mapUnit (G.obj B)).inv
            (Category.comp_id _) (Category.id_comp _))))
      (hcompSq (idSq (H.mapHor (c A).hat)) (rightUnitor (H.mapHor (G.mapHor M))).hom))
  -- the left side: `H` is a functor on globular squares
  unfold Transformation.hatCell
  rw [H.mapG_gcomp, H.mapG_gcomp]
  -- (C1) `H(l⁻¹) = l⁻¹ then (H_U ⊙ₘ 1) then H_⊙`, the left unit axiom of `H` at `F M ⊙ ĉ_B`
  have C1 : H.mapG (leftUnitor (F.mapHor M ⊙ (c B).hat)).inv =
      gcomp (leftUnitor (H.mapHor (F.mapHor M ⊙ (c B).hat))).inv
        (gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M ⊙ (c B).hat))))
          (H.mapHcomp (unit (F.obj A)) (F.mapHor M ⊙ (c B).hat)).hom) := by
    symm
    apply (leftUnitor (H.mapHor (F.mapHor M ⊙ (c B).hat))).gcomp_inv_eq_of_eq_gcomp_hom
    rw [← H.map_leftUnitor' (F.mapHor M ⊙ (c B).hat)]
    simp only [gcomp_assoc]
    rw [← H.mapG_gcomp, (leftUnitor (F.mapHor M ⊙ (c B).hat)).hom_inv_id, H.mapG_idSq, gcomp_id]
  -- (C2) `H_⊙ then H(r) = (1 ⊙ₘ H_U⁻¹) then r`, the right unit axiom of `H` at `G M`
  have C2 : gcomp (H.mapHcomp (G.mapHor M) (unit (G.obj B))).hom (H.mapG (rightUnitor (G.mapHor M)).hom) =
      gcomp (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv)
        (rightUnitor (H.mapHor (G.mapHor M))).hom := by
    rw [← H.map_rightUnitor' (G.mapHor M),
      ← gcomp_assoc (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv)
        (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).hom),
      ← hcompSq_idSq_gcomp, (H.mapUnit (G.obj B)).inv_hom_id, hcompSq_id, id_gcomp]
  -- (C3) the mate of the naturality of `l` at the globular `H_⊙`
  have C3 : gcomp (H.mapHcomp (F.mapHor M) (c B).hat).hom
        (leftUnitor (H.mapHor (F.mapHor M ⊙ (c B).hat))).inv =
      gcomp (leftUnitor (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)).inv
        (hcompSq (idSq (unit (H.obj (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).hom) := by
    have h := (leftUnitor (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)).inv_vcomp_eq_vcomp_inv
      (leftUnitor (H.mapHor (F.mapHor M ⊙ (c B).hat)))
      (leftUnitor_naturality (H.mapHcomp (F.mapHor M) (c B).hat).hom)
    rw [unitSq_id] at h
    exact h.symm
  -- (C4) `H(1 ⊙ₘ r) = H_⊙⁻¹ then (1 ⊙ₘ H r) then H_⊙`, the naturality of `H_⊙` at `(1, r)`
  have C4 : H.mapG (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).hom) =
      gcomp (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).inv
        (gcomp (hcompSq (idSq (H.mapHor (c A).hat)) (H.mapG (rightUnitor (G.mapHor M)).hom))
          (H.mapHcomp (c A).hat (G.mapHor M)).hom) := by
    symm
    apply (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).gcomp_inv_eq_of_eq_gcomp_hom
    exact H.mapG_hcompSq_idSq_left (c A).hat (rightUnitor (G.mapHor M)).hom
  -- (C5) `H_⊙ then H(η ⊙ₘ (α_M ⊙ₘ ε)) then H_⊙⁻¹ = H η ⊙ₘ H(α_M ⊙ₘ ε)`, the naturality of `H_⊙`
  have C5 : gcomp (H.mapHcomp (unit (F.obj A)) (F.mapHor M ⊙ (c B).hat)).hom
        (gcomp (H.mapG (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε)))
          (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).inv) =
      hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
        (H.mapSq (hcompSq (α.sq M) (c B).ε) rfl (H.map_id (G.obj B))) := by
    have h := H.mapHcomp_naturality' (c A).η (hcompSq (α.sq M) (c B).ε) (H.map_id (F.obj A)) rfl
      (H.map_id (G.obj B))
    rw [vcomp_comp_id_eq_gcomp] at h
    rw [← gcomp_assoc, show gcomp (H.mapHcomp (unit (F.obj A)) (F.mapHor M ⊙ (c B).hat)).hom
        (H.mapG (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε))) =
        gcomp (hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
          (H.mapSq (hcompSq (α.sq M) (c B).ε) rfl (H.map_id (G.obj B))))
          (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).hom from h.symm,
      (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).gcomp_hom_gcomp_inv]
  -- (C6) `H(α_M ⊙ₘ ε) = H_⊙⁻¹ then (H α_M ⊙ₘ H ε) then H_⊙`, the naturality of `H_⊙` at `(α_M, ε)`
  have C6 : H.mapSq (hcompSq (α.sq M) (c B).ε) rfl (H.map_id (G.obj B)) =
      DoubleCategoryStruct.vcomp
        (DoubleCategoryStruct.vcomp (H.mapHcomp (F.mapHor M) (c B).hat).inv
          (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B))))
          (Category.id_comp _) (Category.id_comp _))
        (H.mapHcomp (G.mapHor M) (unit (G.obj B))).hom (Category.comp_id _) (Category.comp_id _) := by
    have h := H.mapHcomp_naturality' (α.sq M) (c B).ε rfl rfl (H.map_id (G.obj B))
    rw [(H.mapHcomp (F.mapHor M) (c B).hat).inv_vcomp_eq_vcomp_inv
      (H.mapHcomp (G.mapHor M) (unit (G.obj B))) h,
      (H.mapHcomp (G.mapHor M) (unit (G.obj B))).vcomp_inv_vcomp_hom]
  -- (C7) the middle `H η ⊙ₘ H(α_M ⊙ₘ ε)` as three globular rows (interchange, padding on the left)
  have C7 : hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
        (H.mapSq (hcompSq (α.sq M) (c B).ε) rfl (H.map_id (G.obj B))) =
      gcomp (gcomp (hcompSq (idSq (H.mapHor (unit (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).inv)
          (hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
            (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B))))))
        (hcompSq (idSq (H.mapHor (c A).hat)) (H.mapHcomp (G.mapHor M) (unit (G.obj B))).hom) := by
    rw [C6, hcompSq_vcomp_glob_left]
  -- (C8) `(1 ⊙ₘ H_⊙) then (H_U ⊙ₘ 1) then (1 ⊙ₘ H_⊙⁻¹) = H_U ⊙ₘ 1` (interchange, `H_⊙` cancelled)
  have C8 : gcomp (hcompSq (idSq (unit (H.obj (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).hom)
        (gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M ⊙ (c B).hat))))
          (hcompSq (idSq (H.mapHor (unit (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).inv)) =
      hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)) := by
    rw [← gcomp_assoc, ← hcompSq_gcomp, id_gcomp, gcomp_id, ← hcompSq_gcomp, gcomp_id,
      (H.mapHcomp (F.mapHor M) (c B).hat).hom_inv_id]
  -- (C9) the 3×2 interchange grid assembles the transported `η`, `ε` (padding, interchange twice)
  have hi : hcompSq (H.mapSq (α.sq M) rfl rfl)
        (DoubleCategoryStruct.vcomp (H.mapSq (c B).ε rfl (H.map_id (G.obj B))) (H.mapUnit (G.obj B)).inv
          (Category.comp_id _) (Category.id_comp _)) =
      DoubleCategoryStruct.vcomp
        (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B))))
        (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv)
        (Category.comp_id _) (Category.id_comp _) := by
    rw [← hcompSq_vcomp (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B)))
      (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv (Category.comp_id _) (Category.comp_id _)
      (Category.id_comp _), vcomp_id]
  have C9 : gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)))
        (gcomp (hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
            (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B)))))
          (hcompSq (idSq (H.mapHor (c A).hat))
            (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv))) =
      hcompSq
        (DoubleCategoryStruct.vcomp (H.mapUnit (F.obj A)).hom (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
          (Category.id_comp _) (Category.id_comp _))
        (hcompSq (H.mapSq (α.sq M) rfl rfl)
          (DoubleCategoryStruct.vcomp (H.mapSq (c B).ε rfl (H.map_id (G.obj B))) (H.mapUnit (G.obj B)).inv
            (Category.comp_id _) (Category.id_comp _))) := by
    rw [hi]
    conv_rhs => rw [← vcomp_id (DoubleCategoryStruct.vcomp (H.mapUnit (F.obj A)).hom
        (H.mapSq (c A).η (H.map_id (F.obj A)) rfl) (Category.id_comp _) (Category.id_comp _)),
      ← id_vcomp (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B))))]
    rw [hcompSq_vcomp (DoubleCategoryStruct.vcomp (H.mapUnit (F.obj A)).hom
        (H.mapSq (c A).η (H.map_id (F.obj A)) rfl) (Category.id_comp _) (Category.id_comp _))
        (DoubleCategoryStruct.vcomp (idSq (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat))
          (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B))))
          (Category.id_comp _) (Category.id_comp _))
        (idSq (H.mapHor (c A).hat)) (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv)
        (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
      hcompSq_vcomp (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat))
        (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
        (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B))))
        (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)]
    exact (gcomp_assoc _ _ _).symm
  -- the continuation forms of (C1), (C3), (C4), (C5), (C8), for the right-nested goal
  have C1c : ∀ {P'} (Z : Sq (𝟙 (H.obj (F.obj A))) (𝟙 (H.obj (G.obj B)))
      (H.mapHor (unit (F.obj A) ⊙ (F.mapHor M ⊙ (c B).hat))) P'),
      gcomp (H.mapG (leftUnitor (F.mapHor M ⊙ (c B).hat)).inv) Z =
        gcomp (leftUnitor (H.mapHor (F.mapHor M ⊙ (c B).hat))).inv
          (gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M ⊙ (c B).hat))))
            (gcomp (H.mapHcomp (unit (F.obj A)) (F.mapHor M ⊙ (c B).hat)).hom Z)) := by
    intro P' Z; rw [C1]; simp only [gcomp_assoc]
  have C4c : ∀ {P'} (Z : Sq (𝟙 (H.obj (F.obj A))) (𝟙 (H.obj (G.obj B)))
      (H.mapHor ((c A).hat ⊙ G.mapHor M)) P'),
      gcomp (H.mapG (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).hom)) Z =
        gcomp (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).inv
          (gcomp (hcompSq (idSq (H.mapHor (c A).hat)) (H.mapG (rightUnitor (G.mapHor M)).hom))
            (gcomp (H.mapHcomp (c A).hat (G.mapHor M)).hom Z)) := by
    intro P' Z; rw [C4]; simp only [gcomp_assoc]
  have C5c : ∀ {P'} (Z : Sq (𝟙 (H.obj (F.obj A))) (𝟙 (H.obj (G.obj B)))
      (H.mapHor (c A).hat ⊙ H.mapHor (G.mapHor M ⊙ unit (G.obj B))) P'),
      gcomp (H.mapHcomp (unit (F.obj A)) (F.mapHor M ⊙ (c B).hat)).hom
        (gcomp (H.mapG (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε)))
          (gcomp (H.mapHcomp (c A).hat (G.mapHor M ⊙ unit (G.obj B))).inv Z)) =
        gcomp (hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
          (H.mapSq (hcompSq (α.sq M) (c B).ε) rfl (H.map_id (G.obj B)))) Z := by
    intro P' Z; rw [← C5]; simp only [gcomp_assoc]
  have C3c : ∀ {P'} (Z : Sq (𝟙 (H.obj (F.obj A))) (𝟙 (H.obj (G.obj B)))
      (unit (H.obj (F.obj A)) ⊙ H.mapHor (F.mapHor M ⊙ (c B).hat)) P'),
      gcomp (H.mapHcomp (F.mapHor M) (c B).hat).hom
        (gcomp (leftUnitor (H.mapHor (F.mapHor M ⊙ (c B).hat))).inv Z) =
        gcomp (leftUnitor (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)).inv
          (gcomp (hcompSq (idSq (unit (H.obj (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).hom) Z) := by
    intro P' Z; rw [← gcomp_assoc, C3, gcomp_assoc]
  have C8c : ∀ {P'} (Z : Sq (𝟙 (H.obj (F.obj A))) (𝟙 (H.obj (G.obj B)))
      (H.mapHor (unit (F.obj A)) ⊙ (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)) P'),
      gcomp (hcompSq (idSq (unit (H.obj (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).hom)
        (gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M ⊙ (c B).hat))))
          (gcomp (hcompSq (idSq (H.mapHor (unit (F.obj A)))) (H.mapHcomp (F.mapHor M) (c B).hat).inv) Z)) =
        gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat))) Z := by
    intro P' Z; rw [← C8]; simp only [gcomp_assoc]
  -- assembly
  simp only [gcomp_assoc]
  rw [C1c, C4c, (H.mapHcomp (c A).hat (G.mapHor M)).hom_inv_id, gcomp_id, C5c, C3c, C7]
  simp only [gcomp_assoc]
  have C9c : ∀ {P'} (Z : Sq (𝟙 (H.obj (F.obj A))) (𝟙 (H.obj (G.obj B)))
      (H.mapHor (c A).hat ⊙ (H.mapHor (G.mapHor M) ⊙ unit (H.obj (G.obj B)))) P'),
      gcomp (hcompSq (H.mapUnit (F.obj A)).hom (idSq (H.mapHor (F.mapHor M) ⊙ H.mapHor (c B).hat)))
        (gcomp (hcompSq (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
            (hcompSq (H.mapSq (α.sq M) rfl rfl) (H.mapSq (c B).ε rfl (H.map_id (G.obj B)))))
          (gcomp (hcompSq (idSq (H.mapHor (c A).hat))
            (hcompSq (idSq (H.mapHor (G.mapHor M))) (H.mapUnit (G.obj B)).inv)) Z)) =
        gcomp (hcompSq
          (DoubleCategoryStruct.vcomp (H.mapUnit (F.obj A)).hom (H.mapSq (c A).η (H.map_id (F.obj A)) rfl)
            (Category.id_comp _) (Category.id_comp _))
          (hcompSq (H.mapSq (α.sq M) rfl rfl)
            (DoubleCategoryStruct.vcomp (H.mapSq (c B).ε rfl (H.map_id (G.obj B))) (H.mapUnit (G.obj B)).inv
              (Category.comp_id _) (Category.id_comp _)))) Z := by
    intro P' Z; rw [← C9]; simp only [gcomp_assoc]
  rw [← hcompSq_idSq_gcomp (H.mapHor (c A).hat) (H.mapHcomp (G.mapHor M) (unit (G.obj B))).hom
      (H.mapG (rightUnitor (G.mapHor M)).hom), C2, hcompSq_idSq_gcomp, C8c, C9c]

end WhiskerCells

/-! ### `β̂ * α̂` in `Bicat_ps`, the σ-structures, and `χ` (the node's steps 2, 3, 6-9) -/

section HatGodement

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀] [Fibrant.{w₃, v₃', v₃, u₃} K₀]
  {F G : DoubleFunctor D₀ E₀} {H K : DoubleFunctor E₀ K₀}

/-- **`β̂ * α̂` in `Bicat_ps`** (Shulman, Theorem 4.9, lines 1577-1596; the node's step 2): the horizontal
composite `(𝓗(H) ∘ α̂) ⊙ (β̂ ∘ 𝓗(G))` of the post-whiskering of `α̂ = hat e` by the pseudofunctor `𝓗(H)` and
the pre-whiskering of `β̂ = hat e'` by `𝓗(G)` (`Cattrace.Pseudofunctor.StrongTrans.postcomp`, `precomp`),
composed in the bicategory of pseudofunctors `𝓗(D) → 𝓗(K)` (`StrongTrans.vcomp`): a strong transformation
`𝓗(F).comp 𝓗(H) ⟶ 𝓗(G).comp 𝓗(K)` with components `H(α̂_A) ⊙ β̂_{G A}` (`hatGodement_app`). Its source and
target are the pseudofunctors `𝓗(H ∘ F)`, `𝓗(K ∘ G)` of `(β * α)^` only up to the propositional
equality `Horizontal.map_comp` (module docstring). -/
def hatGodement (e : F ≅ G) (e' : H ≅ K) :
    (Horizontal.map F).comp (Horizontal.map H) ⟶ (Horizontal.map G).comp (Horizontal.map K) :=
  Cattrace.Pseudofunctor.StrongTrans.postcomp (hat e) (Horizontal.map H) ≫
    Cattrace.Pseudofunctor.StrongTrans.precomp (hat e') (Horizontal.map G)

/-- **The σ-structures** (the node's step 3; Shulman line 1592, "by Lemmas 3.13 and 3.16"): the
companion structure on `σ_A := H(α̂_A) ⊙ β̂_{G A}` as a companion of `(β * α)_A = H(α_A) ≫ β_{G A}`: the
composite (Lemma 3.13, `Companion.comp`) of the transport along `H` (Lemma 3.16, `Companion.map`) of the
chosen companion of `α_A` and the chosen companion of `β_{G A}`. Its squares are
`ε^σ_A = (ε^H_A ⊙ₘ 1_{β̂_{G A}})` then `(U_{β_{G A}} ⊙ₘ ε_{β_{G A}})` then `l` and
`η^σ_A = l⁻¹` then `(η^H_A ⊙ₘ U_{H α_A})` then `(1_{H α̂_A} ⊙ₘ η_{β_{G A}})` (`Companion.compEps`, `compEta`). -/
def godementCompanion (e : F ≅ G) (e' : H ≅ K) (A : D₀) :
    Companion ((godementIso e e').hom.app A) :=
  ((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))

@[simp] theorem godementCompanion_hat (e : F ≅ G) (e' : H ≅ K) (A : D₀) :
    (godementCompanion e e' A).hat =
      H.mapHor (Fibrant.companion (e.hom.app A)).hat ⊙ (Fibrant.companion (e'.hom.app (G.obj A))).hat :=
  rfl

/-- The components of `β̂ * α̂` are the 1-cells `σ_A = H(α̂_A) ⊙ β̂_{G A}` of the σ-structures (Shulman line
1592), by definition of the whiskerings and of `StrongTrans.vcomp`. -/
@[simp] theorem hatGodement_app (e : F ≅ G) (e' : H ≅ K) (a : Horizontal D₀) :
    (hatGodement e e').app a = (godementCompanion e e' a.as).hat := rfl

/-- **`β̂ * α̂` is the hat of `β * α` in the σ-structures** (the node's steps 4-7, Shulman's "by Lemmas
3.13 and 3.16" at the level of the naturality cells): the naturality cell of `β̂ * α̂` at `M : A ⇸ B`
equals the hat cell `(β * α)^σ_M = l⁻¹` then `(η^σ_A ⊙ₘ ((β * α)_M ⊙ₘ ε^σ_B))` then `(1 ⊙ₘ r)` of the
Godement product formed with the σ-structures — the two sides being 2-cells of `𝓗(K)` between
`H F M ⊙ (H α̂_B ⊙ β̂_{G B})` and `(H α̂_A ⊙ β̂_{G A}) ⊙ K G M`, since `(𝓗(F).comp 𝓗(H)).map M = (F.comp H).mapHor M`
on the nose. Together with `hatGodement_app` this says that `β̂ * α̂` and
`hatOf (godementIso e e') (godementCompanion e e')` are the same pseudonatural transformation, written over
the two sides of `Horizontal.map_comp`.

**Proof** (the node's steps 6-7). The naturality cell of a vertical composite of strong transformations
is `a⁻¹` then `(σ_M ▷ τ_B)` then `a` then `(σ_A ◁ τ_M)` then `a⁻¹`
(`Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom`), here with `σ = 𝓗(H) ∘ α̂` and
`τ = β̂ ∘ 𝓗(G)`. By `hatCell_whiskerRight` (step 4) `σ_M` is the hat cell of `H ∘ α` in the structures
`(α̂_A).map H`, and by `hatCell_whiskerLeft` (step 5, `rfl`) `τ_M = β̂_{G M}` is the hat cell of `β ∘ G` in
the chosen structures; so the composite is the left side of `Transformation.hatCell_vcomp'`
(`lem_hat_comp_structures`, module `Cattrace.DoubleCategory.HatComp`, proved) for the transformations
`H ∘ α`, `β ∘ G` and these two families, whose right side is the hat cell of `(H ∘ α) ≫ (β ∘ G) = β * α`
in the composite structures `((α̂_A).map H).comp β̂_{G A} = godementCompanion e e' A`. -/
theorem hatGodement_naturality_hom (e : F ≅ G) (e' : H ≅ K) {a b : Horizontal D₀} (M : a ⟶ b) :
    ((hatGodement e e').naturality M).hom =
      (godementIso e e').hom.hatCell (godementCompanion e e') M := by
  -- the naturality cell of the vertical composite `(𝓗(H) ∘ α̂) ⊙ (β̂ ∘ 𝓗(G))` is, definitionally, the
  -- pasting `a⁻¹ ≫ σ_M ▷ τ_B ≫ a ≫ σ_A ◁ τ_M ≫ a⁻¹` of `hatCell_vcomp'`, with `σ_M = H_⊙ ; H(α̂_M) ; H_⊙⁻¹`
  -- (`postcomp_naturality_hom`, `map_mapComp_hom/inv`, `map_map₂`), which is the hat cell of `H ∘ α` in the
  -- transported structures by `hatCell_whiskerRight` (step 4), and `τ_M = β̂_{G M}` (`hatCell_whiskerLeft`, rfl)
  have h := Transformation.hatCell_vcomp' (whiskerRight e.hom H) (whiskerLeft G e'.hom)
    (fun A => (Fibrant.companion (e.hom.app A)).map H)
    (fun A => Fibrant.companion (e'.hom.app (G.obj A))) M
  rw [← hatCell_whiskerRight e.hom (fun A => Fibrant.companion (e.hom.app A)) H M] at h
  exact h

/-- **Shulman, Theorem 4.9: the invertible modification `χ : β̂ * α̂ ≅ (β * α)^`** (lines 1577-1598; the
node's steps 3 and 9), with `β̂ * α̂` written over `𝓗(H ∘ F)`, `𝓗(K ∘ G)` as `hatOf (godementIso e e')
(godementCompanion e e')` (its components and cells are those of `hatGodement e e'`:
`hatGodement_app`, `hatGodement_naturality_hom`). Its components are the canonical isomorphisms
`χ_A = θ_{H(α̂_A) ⊙ β̂_{G A}, (β * α)^_A}` of Lemma 3.8 (`Companion.theta`) between the σ-structure and the
chosen companion of `(β * α)_A` (`chi_hom_app`); its modification axiom is Lemma 4.8 (A),
`Transformation.hat_theta_modification_eq'` — "Equation (eq:modif-ax), saying that these form a
modification, becomes the equality of two large composites of 2-cells in `D`, which as usual follows
from (3.2)" (line 1598): one application of (C1) for `σ_A` and one for `(β * α)^_B`. An isomorphism of
the hom-category of the bicategory of pseudofunctors (`Pseudofunctor.StrongTrans.isoMk`,
`mathlib_invertible_modification`). -/
def chi (e : F ≅ G) (e' : H ≅ K) :
    hatOf (godementIso e e') (godementCompanion e e') ≅ hat (godementIso e e') :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => (Companion.theta (godementCompanion e e' a.as)
      (Fibrant.companion ((godementIso e e').hom.app a.as))).toIso)
    (fun M => (godementIso e e').hom.hat_theta_modification_eq' (godementCompanion e e')
      (fun A => Fibrant.companion ((godementIso e e').hom.app A)) M)

/-- `χ_A = θ_{H(α̂_A) ⊙ β̂_{G A}, (β * α)^_A}` (Shulman line 1596). -/
@[simp] theorem chi_hom_app (e : F ≅ G) (e' : H ≅ K) (a : Horizontal D₀) :
    (chi e e').hom.as.app a =
      Companion.thetaHom (godementCompanion e e' a.as)
        (Fibrant.companion ((godementIso e e').hom.app a.as)) := rfl

/-- `χ_A⁻¹ = θ_{(β * α)^_A, H(α̂_A) ⊙ β̂_{G A}}` (Lemma 3.11, the inverse clause). -/
@[simp] theorem chi_inv_app (e : F ≅ G) (e' : H ≅ K) (a : Horizontal D₀) :
    (chi e e').inv.as.app a =
      Companion.thetaHom (Fibrant.companion ((godementIso e e').hom.app a.as))
        (godementCompanion e e' a.as) := rfl

end HatGodement

/-! ### Special case (a): post-whiskering by a double functor `H` (the node's steps 4 and 9) -/

section PostWhisker

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀] [Fibrant.{w₃, v₃', v₃, u₃} K₀]
  {F G : DoubleFunctor D₀ E₀}

omit [Fibrant.{w₃, v₃', v₃, u₃} K₀] in
/-- Case (a), the components: `(𝓗(H) ∘ α̂)_A = H(α̂_A)` is the component of the hat of `H ∘ α` formed with
the transported structures `(α̂_A).map H` (Lemma 3.16), by definition. -/
theorem postcomp_hat_app (e : F ≅ G) (H : DoubleFunctor E₀ K₀) (a : Horizontal D₀) :
    (Cattrace.Pseudofunctor.StrongTrans.postcomp (hat e) (Horizontal.map H)).app a =
      (hatOf (whiskerRightIso e H) (fun A => (Fibrant.companion (e.hom.app A)).map H)).app a := rfl

omit [Fibrant.{w₃, v₃', v₃, u₃} K₀] in
/-- Case (a), the cells (the node's step 4): the naturality cell of `𝓗(H) ∘ α̂` at `M` is the hat cell of
`H ∘ α` in the transported structures; `hatCell_whiskerRight` at the chosen companions. With
`postcomp_hat_app` it says that `𝓗(H) ∘ α̂` is `(H ∘ α)^{tr}`, the hat of `H ∘ α` with the transported
structures, written over the two sides of `Horizontal.map_comp F H`. -/
theorem postcomp_hat_naturality_hom (e : F ≅ G) (H : DoubleFunctor E₀ K₀) {a b : Horizontal D₀}
    (M : a ⟶ b) :
    ((Cattrace.Pseudofunctor.StrongTrans.postcomp (hat e) (Horizontal.map H)).naturality M).hom =
      ((hatOf (whiskerRightIso e H) (fun A => (Fibrant.companion (e.hom.app A)).map H)).naturality
        M).hom :=
  e.hom.hatCell_whiskerRight (fun A => Fibrant.companion (e.hom.app A)) H M

omit [Fibrant.{w₂, v₂', v₂, u₂} E₀] in
/-- Case (a) for an arbitrary family `c` of companion structures on the components of `α` (the node's
step 9, "any structure is allowed by steps 6 and 8"): the invertible modification
`(H ∘ α)^{tr} ≅ (H ∘ α)^` from the hat of `H ∘ α` in the transported structures `(c A).map H` to its
hat in the chosen companions, with components `θ_{H(ĉ_A), (H ∘ α)^_A}`; the modification axiom is
`hat_theta_modification_eq'` (Lemma 4.8 (A)). At `c` = the chosen companions this is `chiPost`; at
`H = ⊗` and `c` = (chosen, unit) it is `chiTensor`. -/
def chiPostOf (e : F ≅ G) (c : ∀ A, Companion (e.hom.app A)) (H : DoubleFunctor E₀ K₀) :
    hatOf (whiskerRightIso e H) (fun A => (c A).map H) ≅ hat (whiskerRightIso e H) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => (Companion.theta ((c a.as).map H)
      (Fibrant.companion ((whiskerRightIso e H).hom.app a.as))).toIso)
    (fun M => (whiskerRight e.hom H).hat_theta_modification_eq' (fun A => (c A).map H)
      (fun A => Fibrant.companion ((whiskerRightIso e H).hom.app A)) M)

omit [Fibrant.{w₂, v₂', v₂, u₂} E₀] in
@[simp] theorem chiPostOf_hom_app (e : F ≅ G) (c : ∀ A, Companion (e.hom.app A))
    (H : DoubleFunctor E₀ K₀) (a : Horizontal D₀) :
    (chiPostOf e c H).hom.as.app a =
      Companion.thetaHom ((c a.as).map H) (Fibrant.companion (H.map (e.hom.app a.as))) := rfl

/-- **Special case (a) of Theorem 4.9** (the node's step 9; `β = 1_H`): the invertible modification
`𝓗(H) ∘ α̂ ≅ (H ∘ α)^` with components `θ_{H(α̂_A), (H ∘ α)^_A}`, `𝓗(H) ∘ α̂` being written as the hat of
`H ∘ α` in the transported structures `(α̂_A).map H` (`postcomp_hat_app`, `postcomp_hat_naturality_hom`).
This is `chiPostOf` at the chosen companions. -/
def chiPost (e : F ≅ G) (H : DoubleFunctor E₀ K₀) :
    hatOf (whiskerRightIso e H) (fun A => (Fibrant.companion (e.hom.app A)).map H) ≅
      hat (whiskerRightIso e H) :=
  chiPostOf e (fun A => Fibrant.companion (e.hom.app A)) H

/-- `(χ^{(a)})_A = θ_{H(α̂_A), (H ∘ α)^_A}`. -/
@[simp] theorem chiPost_hom_app (e : F ≅ G) (H : DoubleFunctor E₀ K₀) (a : Horizontal D₀) :
    (chiPost e H).hom.as.app a =
      Companion.thetaHom ((Fibrant.companion (e.hom.app a.as)).map H)
        (Fibrant.companion (H.map (e.hom.app a.as))) := rfl

end PostWhisker

/-! ### Special case (b): pre-whiskering by a double functor `L`, on the nose (the node's step 5) -/

section PreWhisker

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀] {F G : DoubleFunctor D₀ E₀}
  {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]

/-- Case (b), the components: `(α̂ ∘ 𝓗(L))_X = α̂_{L X} = (α ∘ L)^_X`, the chosen companion of
`α_{L X} = (α ∘ L)_X`; the same term. -/
theorem precomp_hat_app (L : DoubleFunctor C₀ D₀) (e : F ≅ G) (x : Horizontal C₀) :
    (Cattrace.Pseudofunctor.StrongTrans.precomp (hat e) (Horizontal.map L)).app x =
      (hat (whiskerLeftIso L e)).app x := rfl

/-- **Special case (b) of Theorem 4.9, on the nose** (the node's step 5): the naturality cell of
`α̂ ∘ 𝓗(L)` at `M : X ⇸ Y` is `α̂_{L M}`, which is the hat cell of `α ∘ L` at `M` (`hatCell_whiskerLeft`);
the same term. With `precomp_hat_app`: `α̂ ∘ 𝓗(L)` and `(α ∘ L)^` have the same components and the same
cells, and differ only in being typed over `𝓗(L).comp 𝓗(F)` and over `𝓗(L.comp F)`
(`Horizontal.map_comp L F`). -/
theorem precomp_hat_naturality_hom (L : DoubleFunctor C₀ D₀) (e : F ≅ G) {x y : Horizontal C₀}
    (M : x ⟶ y) :
    ((Cattrace.Pseudofunctor.StrongTrans.precomp (hat e) (Horizontal.map L)).naturality M).hom =
      ((hat (whiskerLeftIso L e)).naturality M).hom := rfl

omit [Fibrant.{w₂, v₂', v₂, u₂} E₀] in
/-- Case (b) for an arbitrary family `c`: the pre-whiskering of `hatOf e c` by `𝓗(L)` has the components
and cells of `hatOf (whiskerLeftIso L e) (c ∘ L)`, on the nose. -/
theorem precomp_hatOf_naturality_hom (L : DoubleFunctor C₀ D₀) (e : F ≅ G)
    (c : ∀ A, Companion (e.hom.app A)) {x y : Horizontal C₀} (M : x ⟶ y) :
    ((Cattrace.Pseudofunctor.StrongTrans.precomp (hatOf e c) (Horizontal.map L)).naturality M).hom =
      ((hatOf (whiskerLeftIso L e) (fun X => c (L.obj X))).naturality M).hom := rfl

end PreWhisker

/-! ### The instance `H = ⊗`, `α × 1` of special case (a) (the node's step 9, Lemma 3.17) -/

section PairIso

variable {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]
  {F G F₂ : DoubleFunctor C₀ D₀} {F' G' F₂' : DoubleFunctor C₀ E₀}

/-- The pairing of transformations (`Transformation.pair`, `Cattrace.DoubleCategory.MonoidalPseudomonoid`)
is strictly functorial: `(α ≫ α', β ≫ β') = (α, β) ≫ (α', β')` (componentwise in `D × E`). -/
theorem pair_comp (α : F ⟶ G) (α' : G ⟶ F₂) (β : F' ⟶ G') (β' : G' ⟶ F₂') :
    pair (α ≫ α') (β ≫ β') =
      @CategoryStruct.comp (DoubleFunctor C₀ (D₀ × E₀)) _ (DoubleFunctor.pair F F')
        (DoubleFunctor.pair G G') (DoubleFunctor.pair F₂ F₂') (pair α β) (pair α' β') := rfl

/-- `(1_F, 1_{F'}) = 1_{(F, F')}`. -/
theorem pair_id (F : DoubleFunctor C₀ D₀) (F' : DoubleFunctor C₀ E₀) :
    pair (𝟙 F) (𝟙 F') = 𝟙 (DoubleFunctor.pair F F') := rfl

/-- The pairing `(e, e') : (F, F') ≅ (G, G')` of two invertible transformations, an isomorphism of
`DoubleFunctor C₀ (D₀ × E₀)` (`pair_comp`, `pair_id`). -/
@[simps] def pairIso (e : F ≅ G) (e' : F' ≅ G') : DoubleFunctor.pair F F' ≅ DoubleFunctor.pair G G' where
  hom := pair e.hom e'.hom
  inv := pair e.inv e'.inv
  hom_inv_id := by rw [← pair_comp, e.hom_inv_id, e'.hom_inv_id, pair_id]
  inv_hom_id := by rw [← pair_comp, e.inv_hom_id, e'.inv_hom_id, pair_id]

end PairIso

section Tensor

open scoped MonoidalCategory

variable {C₀ : Type u₄} [Category.{v₄} C₀] [DoubleCategory.{w₄, v₄'} C₀]
  {M₀ : Type u₃} [Category.{v₃} M₀] [MonoidalCategory M₀] [DoubleCategory.{w₃, v₃'} M₀]
  [MonoidalDoubleCategory.{w₃, v₃'} M₀] [Fibrant.{w₃, v₃', v₃, u₃} M₀]
  {F G : DoubleFunctor C₀ M₀}

/-- The double functor `F × 1 : C × D → D × D` (the node's step 9; `def_double_functor_constructions`):
the pairing `(F ∘ π₁, π₂)` of `Cattrace.DoubleCategory.Prod`. -/
abbrev prodId (F : DoubleFunctor C₀ M₀) : DoubleFunctor (C₀ × M₀) (M₀ × M₀) :=
  DoubleFunctor.pair ((DoubleFunctor.fst C₀ M₀).comp F) (DoubleFunctor.snd C₀ M₀)

/-- The transformation `α × 1 : F × 1 ≅ G × 1 : C × D → D × D` with components `(α_A, 1_B)` (the node's
step 9): the pairing of `α ∘ π₁` with the identity of `π₂`. -/
def prodIdIso (e : F ≅ G) : prodId F ≅ prodId G :=
  pairIso (whiskerLeftIso (DoubleFunctor.fst C₀ M₀) e) (Iso.refl (DoubleFunctor.snd C₀ M₀))

omit [MonoidalCategory M₀] [MonoidalDoubleCategory.{w₃, v₃'} M₀] [Fibrant.{w₃, v₃', v₃, u₃} M₀] in
theorem prodIdIso_hom_app (e : F ≅ G) (AB : C₀ × M₀) :
    (prodIdIso e).hom.app AB = (e.hom.app AB.1, 𝟙 AB.2) := rfl

/-- The family of companion structures on the components `(α_A, 1_B)` of `α × 1` that the node
prescribes for the `⊗` instance: the pair (`Companion.prod`, `Cattrace.DoubleCategory.ProdCompanion`) of
the chosen companion `α̂_A` and the unit structure `(U_B, 1, 1)` of Lemma 3.12 (`Companion.unit`) — not
the chosen companion of `1_B`, so that the components of `𝓗(⊗) ∘ (α̂ × 1)` are `α̂_A ⊗ U_B`. -/
def tensorFamily (e : F ≅ G) (AB : C₀ × M₀) : Companion ((prodIdIso e).hom.app AB) :=
  Companion.prod (g := (prodIdIso e).hom.app AB) (Fibrant.companion (e.hom.app AB.1))
    (Companion.unit AB.2)

/-- The transport of the family along `⊗` is the tensor companion structure of Lemma 3.17 on
`α̂_A ⊗ U_B` (`Companion.tensorUnit`, `Cattrace.DoubleCategory.CompanionTensor`; `tensor_eq_map`). -/
theorem tensorFamily_map (e : F ≅ G) (AB : C₀ × M₀) :
    (tensorFamily e AB).map (MonoidalDoubleCategory.tensorFunctor M₀) =
      Companion.tensorUnit (Fibrant.companion (e.hom.app AB.1)) AB.2 := rfl

/-- **Special case (a) at `H = ⊗`, `α × 1`** (the node's step 9; Shulman's Lemma 3.17): the invertible
modification `𝓗(⊗) ∘ (α̂ × 1) ≅ (⊗ ∘ (α × 1))^`, from the hat of `⊗ ∘ (α × 1)` in the tensor structures
`α̂_A ⊗ U_B` of Lemma 3.17 (the transport along `⊗` of the pair (chosen `α̂_A`, unit `U_B`),
`tensorFamily_map`) to its hat in the chosen companions, with components
`θ_{α̂_A ⊗ U_B, (α_A ⊗ 1_B)^}` (`chiTensor_hom_app`); `chiPostOf` at `H = ⊗` and the family `tensorFamily`. -/
def chiTensor (e : F ≅ G) :
    hatOf (whiskerRightIso (prodIdIso e) (MonoidalDoubleCategory.tensorFunctor M₀))
        (fun AB => (tensorFamily e AB).map (MonoidalDoubleCategory.tensorFunctor M₀)) ≅
      hat (whiskerRightIso (prodIdIso e) (MonoidalDoubleCategory.tensorFunctor M₀)) :=
  chiPostOf (prodIdIso e) (tensorFamily e) (MonoidalDoubleCategory.tensorFunctor M₀)

/-- `(χ^⊗)_{(A, B)} = θ_{α̂_A ⊗ U_B, (α_A ⊗ 1_B)^}`. -/
theorem chiTensor_hom_app (e : F ≅ G) (ab : Horizontal (C₀ × M₀)) :
    (chiTensor e).hom.as.app ab =
      Companion.thetaHom (Companion.tensorUnit (Fibrant.companion (e.hom.app ab.as.1)) ab.as.2)
        (Fibrant.companion (e.hom.app ab.as.1 ⊗ₘ 𝟙 ab.as.2)) := rfl

end Tensor

/-! ### The three coherence assertions (Shulman lines 1607-1616; the node's steps 11-12), componentwise -/

section Assoc

variable {L₀ : Type u₄} [Category.{v₄} L₀] [DoubleCategory.{w₄, v₄'} L₀]
  [Fibrant.{w₂, v₂', v₂, u₂} E₀] [Fibrant.{w₃, v₃', v₃, u₃} K₀] [Fibrant.{w₄, v₄', v₄, u₄} L₀]
  {F G : DoubleFunctor D₀ E₀} {H K : DoubleFunctor E₀ K₀} {L N : DoubleFunctor K₀ L₀}

/-- `γ̂ * (β̂ * α̂) := (𝓗(L) ∘ (β̂ * α̂)) ⊙ (γ̂ ∘ (𝓗(G) ∘ 𝓗(K)))`, one bracketing of Shulman's `γ̂ * β̂ * α̂`
(the node's step 11), with components `L(H α̂_A ⊙ β̂_{G A}) ⊙ γ̂_{K G A}`. -/
def hatGodementAssocR (e : F ≅ G) (e' : H ≅ K) (e'' : L ≅ N) :
    ((Horizontal.map F).comp (Horizontal.map H)).comp (Horizontal.map L) ⟶
      ((Horizontal.map G).comp (Horizontal.map K)).comp (Horizontal.map N) :=
  Cattrace.Pseudofunctor.StrongTrans.postcomp (hatGodement e e') (Horizontal.map L) ≫
    Cattrace.Pseudofunctor.StrongTrans.precomp (hat e'') ((Horizontal.map G).comp (Horizontal.map K))

/-- `(γ̂ * β̂) * α̂ := ((𝓗(H) ∘ 𝓗(L)) ∘ α̂) ⊙ ((γ̂ * β̂) ∘ 𝓗(G))`, the other bracketing, with components
`L H α̂_A ⊙ (L β̂_{G A} ⊙ γ̂_{K G A})`. -/
def hatGodementAssocL (e : F ≅ G) (e' : H ≅ K) (e'' : L ≅ N) :
    (Horizontal.map F).comp ((Horizontal.map H).comp (Horizontal.map L)) ⟶
      (Horizontal.map G).comp ((Horizontal.map K).comp (Horizontal.map N)) :=
  Cattrace.Pseudofunctor.StrongTrans.postcomp (hat e) ((Horizontal.map H).comp (Horizontal.map L)) ≫
    Cattrace.Pseudofunctor.StrongTrans.precomp (hatGodement e' e'') (Horizontal.map G)

/-- The component at `A` of Shulman's interchange constraint `Ψ : γ̂ * (β̂ * α̂) ≅ (γ̂ * β̂) * α̂` of the
tricategory `Bicat` (the node's step 11): `(L_⊙⁻¹ ▷ γ̂_{K G A}) ≫ a`, from `L(H α̂_A ⊙ β̂_{G A}) ⊙ γ̂_{K G A}`
to `L H α̂_A ⊙ (L β̂_{G A} ⊙ γ̂_{K G A})`, with `L_⊙⁻¹ = (L.mapHcomp _ _).inv : L(M ⊙ N) → L M ⊙ L N`. That
the family `(Ψ_A)_A` is a modification (by the naturality of `L_⊙` in 2-cells and the pseudofunctor
axioms of `𝓗(L)`) cannot be typed between `hatGodementAssocR` and `hatGodementAssocL`, which live over
the two bracketings of `Pseudofunctor.comp`; only the components are used. -/
def psiApp (e : F ≅ G) (e' : H ≅ K) (e'' : L ≅ N) (A : D₀) :
    (hatGodementAssocR e e' e'').app ⟨A⟩ ⟶ (hatGodementAssocL e e' e'').app ⟨A⟩ :=
  Bicategory.whiskerRight (B := Horizontal L₀) (a := ⟨L.obj (H.obj (F.obj A))⟩)
      (b := ⟨L.obj (K.obj (G.obj A))⟩) (c := ⟨N.obj (K.obj (G.obj A))⟩)
      (L.mapHcomp (H.mapHor (Fibrant.companion (e.hom.app A)).hat)
        (Fibrant.companion (e'.hom.app (G.obj A))).hat).inv
      (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat ≫
    (Bicategory.associator (B := Horizontal L₀) (a := ⟨L.obj (H.obj (F.obj A))⟩)
      (b := ⟨L.obj (H.obj (G.obj A))⟩) (c := ⟨L.obj (K.obj (G.obj A))⟩)
      (d := ⟨N.obj (K.obj (G.obj A))⟩)
      (L.mapHor (H.mapHor (Fibrant.companion (e.hom.app A)).hat))
      (L.mapHor (Fibrant.companion (e'.hom.app (G.obj A))).hat)
      (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat).hom

omit [Fibrant.{w₂, v₂', v₂, u₂} E₀] [Fibrant.{w₃, v₃', v₃, u₃} K₀] [Fibrant.{w₄, v₄', v₄, u₄} L₀] in
/-- The Godement product is strictly associative in `Dbl` on the components (the node's step 1):
`(γ * (β * α))_A = L(H α_A ≫ β_{G A}) ≫ γ_{K G A}` and `((γ * β) * α)_A = L H α_A ≫ (L β_{G A} ≫ γ_{K G A})`
are equal by `L.map_comp` and associativity. The two bracketed Godement products are transformations
between different (equal) composites of double functors, so the identity is stated componentwise. -/
theorem godement_assoc_app (e : F ≅ G) (e' : H ≅ K) (e'' : L ≅ N) (A : D₀) :
    (godementIso (godementIso e e') e'').hom.app A = (godementIso e (godementIso e' e'')).hom.app A := by
  show L.map (H.map (e.hom.app A) ≫ e'.hom.app (G.obj A)) ≫ e''.hom.app (K.obj (G.obj A)) =
    L.map (H.map (e.hom.app A)) ≫ (L.map (e'.hom.app (G.obj A)) ≫ e''.hom.app (K.obj (G.obj A)))
  rw [L.map_comp, Category.assoc]

/-- **The first assertion of Theorem 4.9, the associativity of `χ`** (Shulman lines 1607-1611, "this
follows from Lemma 3.11"; the node's step 11), stated componentwise at `A`, in the `eqToHom` shape of
`Hat.lean`'s `hatComp_assoc`: as 2-cells `(γ̂ * (β̂ * α̂))_A ⟶ ((γ * β) * α)^_A` of `𝓗(E')`,

`Ψ_A ≫ (L H α̂_A ◁ (χ_{γ,β})_{G A}) ≫ (χ_{γ * β, α})_A = (𝓗(L)(χ_{β,α})_A ▷ γ̂_{K G A}) ≫ (χ_{γ, β * α})_A ≫ eqToHom`,

where the cast identifies the chosen companions of `(γ * (β * α))_A` and `((γ * β) * α)_A`, two terms
for one vertical arrow (`godement_assoc_app`). Shulman writes a single `γ̂ * β̂ * α̂` and no `Ψ`, since he
suppresses the constraints; the equation of modifications is this equation at every `A`
(`Pseudofunctor.StrongTrans.homCategory.ext`), and the modifications themselves cannot be typed over one
pair of pseudofunctors (module docstring).

**Proof** (the node's step 11). Every 2-cell in sight is a `θ` between companion structures of the one
vertical arrow `v_A = L H α_A ≫ L β_{G A} ≫ γ_{K G A}` (up to the cast), and the structures match end to end:
(i) `Ψ_A`: `L_⊙⁻¹` is the inverse (Lemma 3.11) of the `θ` of `lem_theta_double_functor_constraints`
(`Companion.theta_mapComp`: `L_⊙ = θ` from the composite of the transported structures to the transport of
the composite), whiskered by `1_{γ̂}` a `θ` by Lemmas 3.14 and 3.10 (`Companion.theta_hcomp`,
`thetaHom_self`), and `a` is a `θ` by `lem_theta_assoc`; (ii) `(χ_{γ,β})_{G A} = θ_{L β̂_{G A} ⊙ γ̂_{K G A},
(γ * β)^_{G A}}` whiskered by `1_{L H α̂_A}` is a `θ` by 3.14 and 3.10, the transport along `H.comp L` being
the transport along `L` of the transport along `H` (`lem_companion_transport_functorial` (b)); (iii)
`𝓗(L)(χ_{β,α})_A = L(θ_{σ_A, τ_A}) = θ_{L σ_A, L τ_A}` for the transported structures by Lemma 3.18
(`Companion.map_theta`), whiskered by `1_{γ̂}` a `θ` by 3.14; (iv) the two outer `χ`'s are `θ`'s into the
chosen structures by definition (`chi_hom_app`). Each side is thus a composite of `θ`'s whose structures
match, hence by Lemma 3.11 (`Companion.thetaHom_trans`) a single `θ` from the syntactic structure of
`(γ̂ * (β̂ * α̂))_A` to the chosen structure of `(γ * β * α)^_A`, the cast being absorbed by
`Companion.theta_cast_eq`; two `θ`'s between the same two structures are equal (Lemma 3.8, uniqueness). -/
theorem chi_assoc (e : F ≅ G) (e' : H ≅ K) (e'' : L ≅ N) (A : D₀) :
    psiApp e e' e'' A ≫
        (((Fibrant.companion (e.hom.app A)).map (H.comp L)).hat ◁ (chi e' e'').hom.as.app ⟨G.obj A⟩) ≫
        (chi e (godementIso e' e'')).hom.as.app ⟨A⟩ =
      ((Horizontal.map L).map₂ ((chi e e').hom.as.app ⟨A⟩) ▷
          (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat) ≫
        (chi (godementIso e e') e'').hom.as.app ⟨A⟩ ≫
        eqToHom (congrArg (fun v => (Fibrant.companion v).hat) (godement_assoc_app e e' e'' A)) := by
  -- the cast calculus of the `θ`'s, as local facts (the pattern of `hatComp_id_left` in `Hat.lean`):
  -- a cast along a reflexivity proof is the structure itself (`Companion.ext`), the `eqToHom` of a cast
  -- is a `θ` (Lemma 3.10), a cast moves between the two arguments of `θ`, two casts compose, a cast on
  -- the first factor of a composite structure (Lemma 3.13) is a cast of the composite, and `θ` respects
  -- equalities of structures (the types depend on the structures: `HEq`)
  have hcastrfl : ∀ {X Y : L₀} {f : X ⟶ Y} (h : f = f) (c : Companion f), c.cast h = c := by
    intro X Y f h c
    exact Companion.ext rfl (heq_of_eq (DoubleCategory.vcomp_id _))
      (heq_of_eq (DoubleCategory.vcomp_id _))
  have eθ : ∀ {X Y : L₀} (f g : X ⟶ Y) (p : f = g),
      (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
          ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal L₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
        Companion.thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) := by
    intro X Y f g p
    subst p
    show idSq (Fibrant.companion f).hat =
      gcomp (gcomp (leftUnitor (Fibrant.companion f).hat).inv (hcompSq (Fibrant.companion f).η
        (DoubleCategoryStruct.vcomp (Fibrant.companion f).ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor (Fibrant.companion f).hat).hom
    rw [DoubleCategory.vcomp_id]
    exact (Companion.thetaHom_self (Fibrant.companion f)).symm
  have hswapL : ∀ {X Y : L₀} {f g : X ⟶ Y} (q : g = f) (c : Companion f) (c' : Companion g),
      Companion.thetaHom c (c'.cast q) = Companion.thetaHom (c.cast q.symm) c' := by
    intro X Y f g q c c'
    subst q
    show gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq (DoubleCategoryStruct.vcomp c'.η (idSq c'.hat) _ _) c.ε)) (rightUnitor c'.hat).hom =
      gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq c'.η (DoubleCategoryStruct.vcomp c.ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor c'.hat).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
  have hswapR : ∀ {X Y : L₀} {f g : X ⟶ Y} (p : f = g) (c : Companion f) (c' : Companion g),
      Companion.thetaHom (c.cast p) c' = Companion.thetaHom c (c'.cast p.symm) := by
    intro X Y f g p c c'
    subst p
    show gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq c'.η (DoubleCategoryStruct.vcomp c.ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor c'.hat).hom =
      gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq (DoubleCategoryStruct.vcomp c'.η (idSq c'.hat) _ _) c.ε)) (rightUnitor c'.hat).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
  have hcastcast : ∀ {X Y : L₀} {f g h : X ⟶ Y} (p : f = g) (p' : g = h) (c : Companion f),
      (c.cast p).cast p' = c.cast (p.trans p') := by
    intro X Y f g h p p' c
    subst p
    subst p'
    simp only [hcastrfl]
  have hcc : ∀ {X Y Z : L₀} {i i' : X ⟶ Y} (q : i = i') (u : Companion i) {f : Y ⟶ Z}
      (c : Companion f),
      (u.cast q).comp c = (u.comp c).cast (congrArg (fun z => z ≫ f) q) := by
    intro X Y Z i i' q u f c
    subst q
    simp only [hcastrfl]
  have hθcongr : ∀ {X Y : L₀} {f : X ⟶ Y} (x y x' y' : Companion f), x = y → x' = y' →
      HEq (Companion.thetaHom x x') (Companion.thetaHom y y') := by
    intro X Y f x y x' y' h h'
    subst h
    subst h'
    rfl
  -- the goal read in `D`: `Ψ_A = (L_⊙⁻¹ ⊙ₘ 1) then a`, the whiskerings are `hcompSq` with identity
  -- squares, the components of `χ` are `θ`'s (`chi_hom_app`), `𝓗(L)(χ) = L.mapG χ`
  show gcomp
      (gcomp (hcompSq (L.mapHcomp (H.mapHor (Fibrant.companion (e.hom.app A)).hat) (Fibrant.companion (e'.hom.app (G.obj A))).hat).inv (idSq (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat))
        (DoubleCategory.associator (L.mapHor (H.mapHor (Fibrant.companion (e.hom.app A)).hat)) (L.mapHor (Fibrant.companion (e'.hom.app (G.obj A))).hat) (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat).hom)
      (gcomp (hcompSq (idSq (((Fibrant.companion (e.hom.app A)).map H).map L).hat) (Companion.thetaHom (((Fibrant.companion (e'.hom.app (G.obj A))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))))
        (Companion.thetaHom (Companion.comp (f := L.map (H.map (e.hom.app A))) ((Fibrant.companion (e.hom.app A)).map (H.comp L)) (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) (Fibrant.companion (L.map (H.map (e.hom.app A)) ≫ (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))))) =
    gcomp (hcompSq (L.mapG (Companion.thetaHom (((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))) (Fibrant.companion (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A)))))) (idSq (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat))
      (gcomp (Companion.thetaHom (((Fibrant.companion (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A)))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) (Fibrant.companion (L.map (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A))) ≫ (e''.hom.app (K.obj (G.obj A)))))) _)
  -- (i) `L_⊙⁻¹ = θ` (`theta_mapComp`, inverse clause), whiskered (Lemma 3.14 with 3.10), the cast moved
  -- to the composite; `a = θ` (`thetaHom_assoc`)
  have hΨ1 : (L.mapHcomp (H.mapHor (Fibrant.companion (e.hom.app A)).hat) (Fibrant.companion (e'.hom.app (G.obj A))).hat).inv =
      Companion.thetaHom ((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L) (((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).cast (L.map_comp (H.map (e.hom.app A)) (e'.hom.app (G.obj A))).symm) :=
    congrArg GlobularIso.inv (Companion.theta_mapComp L ((Fibrant.companion (e.hom.app A)).map H) (Fibrant.companion (e'.hom.app (G.obj A)))).symm
  have h1 : hcompSq (Companion.thetaHom ((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L) (((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).cast (L.map_comp (H.map (e.hom.app A)) (e'.hom.app (G.obj A))).symm)) (idSq (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat) =
      Companion.thetaHom (((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) ((((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).cast (L.map_comp (H.map (e.hom.app A)) (e'.hom.app (G.obj A))).symm).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) :=
    Companion.theta_hcomp_idSq _ _ _
  have h1' : Companion.thetaHom (((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) ((((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).cast (L.map_comp (H.map (e.hom.app A)) (e'.hom.app (G.obj A))).symm).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) =
      Companion.thetaHom (((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) ((((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))).cast (congrArg (fun z => z ≫ (e''.hom.app (K.obj (G.obj A)))) (L.map_comp (H.map (e.hom.app A)) (e'.hom.app (G.obj A))).symm)) :=
    eq_of_heq (hθcongr _ _ _ _ rfl (hcc _ _ _))
  have h2 : (DoubleCategory.associator (L.mapHor (H.mapHor (Fibrant.companion (e.hom.app A)).hat)) (L.mapHor (Fibrant.companion (e'.hom.app (G.obj A))).hat) (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat).hom =
      Companion.thetaHom ((((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))).cast (Category.assoc (L.map (H.map (e.hom.app A))) (L.map (e'.hom.app (G.obj A))) (e''.hom.app (K.obj (G.obj A))))) ((((Fibrant.companion (e.hom.app A)).map H).map L).comp (((Fibrant.companion (e'.hom.app (G.obj A))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))))) :=
    (Companion.thetaHom_assoc (((Fibrant.companion (e.hom.app A)).map H).map L) ((Fibrant.companion (e'.hom.app (G.obj A))).map L) (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))).symm
  -- (ii) `1 ⊙ₘ (χ_{γ,β})_{G A} = θ` (Lemma 3.14 with 3.10); (iv) `(χ_{γ, β * α})_A = θ` from the structure
  -- with the transport along `H.comp L`, which is the transport along `L` of that along `H`
  -- (`Companion.map_comp`)
  have h3 : hcompSq (idSq (((Fibrant.companion (e.hom.app A)).map H).map L).hat) (Companion.thetaHom (((Fibrant.companion (e'.hom.app (G.obj A))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) =
      Companion.thetaHom ((((Fibrant.companion (e.hom.app A)).map H).map L).comp (((Fibrant.companion (e'.hom.app (G.obj A))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))))) ((((Fibrant.companion (e.hom.app A)).map H).map L).comp (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) :=
    Companion.idSq_hcomp_theta _ _ _
  have h4 : Companion.thetaHom (Companion.comp (f := L.map (H.map (e.hom.app A))) ((Fibrant.companion (e.hom.app A)).map (H.comp L)) (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) (Fibrant.companion (L.map (H.map (e.hom.app A)) ≫ (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) =
      Companion.thetaHom (Companion.comp (f := L.map (H.map (e.hom.app A))) (((Fibrant.companion (e.hom.app A)).map H).map L) (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) (Fibrant.companion (L.map (H.map (e.hom.app A)) ≫ (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) :=
    eq_of_heq (hθcongr _ _ _ _
      (congrArg (fun z : Companion ((H.comp L).map (e.hom.app A)) =>
        Companion.comp (f := L.map (H.map (e.hom.app A))) z (Fibrant.companion (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))) (Companion.map_comp H L (Fibrant.companion (e.hom.app A)))) rfl)
  -- (iii) `𝓗(L)(χ_{β,α})_A = θ` of the transported structures (Lemma 3.18), whiskered (3.14 with 3.10);
  -- the `eqToHom` of the cast is a `θ` (Lemma 3.10)
  have h5 : L.mapG (Companion.thetaHom (((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))) (Fibrant.companion (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A))))) =
      Companion.thetaHom ((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L) ((Fibrant.companion (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A)))).map L) :=
    Companion.map_theta L _ _
  have h6 : hcompSq (Companion.thetaHom ((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L) ((Fibrant.companion (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A)))).map L)) (idSq (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))).hat) =
      Companion.thetaHom (((((Fibrant.companion (e.hom.app A)).map H).comp (Fibrant.companion (e'.hom.app (G.obj A)))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) (((Fibrant.companion (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A)))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) :=
    Companion.theta_hcomp_idSq _ _ _
  have hE := eθ (L.map (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A))) ≫ (e''.hom.app (K.obj (G.obj A)))) (L.map (H.map (e.hom.app A)) ≫ (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A))))) (godement_assoc_app e e' e'' A)
  -- Lemma 3.11 on each side, the casts moved to the first argument (`erw`: the implicit boundaries of
  -- `gcomp`, `hcompSq`, `mapG` in the goal are `(c.comp d).hat`, `(c.cast p).hat`, `(c.map F).hat`,
  -- which unfold to the written ones only at default transparency)
  rw [hΨ1]
  erw [h1, h1', h2, h3, h4, Companion.thetaHom_trans, hswapL,
    hswapR (Category.assoc (L.map (H.map (e.hom.app A))) (L.map (e'.hom.app (G.obj A))) (e''.hom.app (K.obj (G.obj A)))) (((((Fibrant.companion (e.hom.app A)).map H).map L).comp ((Fibrant.companion (e'.hom.app (G.obj A))).map L)).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A))))) ((((Fibrant.companion (e.hom.app A)).map H).map L).comp (((Fibrant.companion (e'.hom.app (G.obj A))).map L).comp (Fibrant.companion (e''.hom.app (K.obj (G.obj A)))))), Companion.thetaHom_trans, hswapL,
    Companion.thetaHom_trans]
  erw [h5, h6, hE, hswapR (godement_assoc_app e e' e'' A) (Fibrant.companion (L.map (H.map (e.hom.app A) ≫ (e'.hom.app (G.obj A))) ≫ (e''.hom.app (K.obj (G.obj A))))) (Fibrant.companion (L.map (H.map (e.hom.app A)) ≫ (L.map (e'.hom.app (G.obj A)) ≫ (e''.hom.app (K.obj (G.obj A)))))), Companion.thetaHom_trans, Companion.thetaHom_trans,
    hswapL]
  -- both sides are `θ` from `(γ̂ * (β̂ * α̂))_A`, cast to the chosen `((γ * β) * α)^_A`'s arrow, to that
  -- chosen structure: two casts compose, and the proofs of the arrow equality are irrelevant
  exact eq_of_heq (hθcongr _ _ _ _ (hcastcast _ _ _) rfl)

end Assoc

section Units

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀] {F G : DoubleFunctor D₀ E₀}

omit [Fibrant.{w₂, v₂', v₂, u₂} E₀] in
/-- `(1_{1_D} * α)_A = α_A ≫ 𝟙 = α_A` (the node's step 1, the unit law of the Godement product on the
components; the two transformations have different source functors `F.comp (id)`, `F`). -/
theorem godement_id_right_app (e : F ≅ G) (A : D₀) :
    (godementIso e (Iso.refl (DoubleFunctor.id E₀))).hom.app A = e.hom.app A :=
  Category.comp_id _

/-- **The second assertion of Theorem 4.9, the first unit law** (Shulman lines 1611-1614, the triangle
`α̂ → (1_F)^ * α̂ → α̂`, "again this follows from Lemma 3.11"; the node's step 12 (U1)), componentwise at
`A`, with Shulman's `1_F` read as `1_{1_D}`, the identity transformation of the identity double functor
of `D` (`Iso.refl (DoubleFunctor.id E₀)`), and `ι = hatId (DoubleFunctor.id E₀)` (Theorem 4.6 (iv)):

`r⁻¹_{α̂_A} ≫ (α̂_A ◁ ι⁻¹_{G A}) ≫ (χ_{1_{1_D}, α})_A = eqToHom`,

the composite `α̂ → α̂ ⊙ 1_{𝓗(G)} → α̂ ⊙ ((1_{1_D})^ ∘ 𝓗(G)) = (1_{1_D})^ * α̂ → (1_{1_D} * α)^` being the identity of
`α̂` up to the cast identifying the chosen companions of `α_A ≫ 𝟙` and `α_A` (`godement_id_right_app`).

**Proof** (the node's step 12 (U1)). Componentwise, every cell is a `θ` and the structures match:
`r⁻¹_{α̂_A} = θ_{α̂_A, α̂_A ⊙ U_{G A}}` (Lemma 3.15, `Companion.theta_unit_right`, the target carrying the
structure 3.13(chosen, 3.12)); `1 ◁ ι⁻¹_{G A} = θ_{α̂_A ⊙ U_{G A}, α̂_A ⊙ (1_{1_D})^_{G A}}` (3.14, 3.10, 3.11:
`ι⁻¹_{G A} = θ_{U_{G A}, (1_{1_D})^_{G A}}`); `(χ_{1_{1_D}, α})_A = θ_{α̂_A ⊙ (1_{1_D})^_{G A}, (1_{1_D} * α)^_A}`,
whose source structure 3.13(transport along `1_D` of the chosen `α̂_A`, chosen `(1_{1_D})^_{G A}`) is the
target structure of the previous cell — the transport along the identity double functor is the chosen
structure itself up to `(1_D)_U = 1`, `(1_D)_⊙ = 1` (`lem_companion_transport_functorial` (a)). By Lemma
3.11 the composite is `θ_{α̂_A, α̂_A}` for the chosen structure on both sides, modulo the cast
(`Companion.theta_cast_eq`), which is `1_{α̂_A}` by Lemma 3.10 (`Companion.thetaHom_self`). -/
theorem chi_unit_left (e : F ≅ G) (A : D₀) :
    (ρ_ ((hat e).app ⟨A⟩)).inv ≫
        ((hat e).app ⟨A⟩ ◁ (hatId (DoubleFunctor.id E₀)).inv.as.app ⟨G.obj A⟩) ≫
        (chi e (Iso.refl (DoubleFunctor.id E₀))).hom.as.app ⟨A⟩ =
      eqToHom (congrArg (fun v => (Fibrant.companion v).hat) (godement_id_right_app e A).symm) := by
  -- the cast along a reflexivity proof is the structure itself (`Companion.ext`)
  have hcastrfl : ∀ {X Y : E₀} {f : X ⟶ Y} (h : f = f) (c : Companion f), c.cast h = c := by
    intro X Y f h c
    exact Companion.ext rfl (heq_of_eq (DoubleCategory.vcomp_id _))
      (heq_of_eq (DoubleCategory.vcomp_id _))
  -- the cast `eqToHom` is a `θ` (Lemma 3.10; the pattern of `hatComp_id_left`), and a cast moves
  -- from one argument of `θ` to the other
  have eθ : ∀ {X Y : E₀} (f g : X ⟶ Y) (p : f = g),
      (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
          ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal E₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
        Companion.thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) := by
    intro X Y f g p
    subst p
    show idSq (Fibrant.companion f).hat =
      gcomp (gcomp (leftUnitor (Fibrant.companion f).hat).inv (hcompSq (Fibrant.companion f).η
        (DoubleCategoryStruct.vcomp (Fibrant.companion f).ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor (Fibrant.companion f).hat).hom
    rw [DoubleCategory.vcomp_id]
    exact (Companion.thetaHom_self (Fibrant.companion f)).symm
  have hswapL : ∀ {X Y : E₀} {f g : X ⟶ Y} (q : g = f) (c : Companion f) (c' : Companion g),
      Companion.thetaHom c (c'.cast q) = Companion.thetaHom (c.cast q.symm) c' := by
    intro X Y f g q c c'
    subst q
    show gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq (DoubleCategoryStruct.vcomp c'.η (idSq c'.hat) _ _) c.ε)) (rightUnitor c'.hat).hom =
      gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq c'.η (DoubleCategoryStruct.vcomp c.ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor c'.hat).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
  -- `θ` respects equalities of structures (the types depend on the structures: `HEq`)
  have hθcongr : ∀ {X Y : E₀} {f : X ⟶ Y} (x y c'' : Companion f), x = y →
      HEq (Companion.thetaHom x c'') (Companion.thetaHom y c'') := by
    intro X Y f x y c'' h
    subst h
    rfl
  -- every factor is a `θ` (Lemmas 3.15, 3.14 with 3.10, `chi_hom_app`), read in `D`
  show gcomp (rightUnitor (Fibrant.companion (e.hom.app A)).hat).inv
      (gcomp (hcompSq (idSq (Fibrant.companion (e.hom.app A)).hat)
          (Companion.thetaHom (Companion.unit (G.obj A)) (Fibrant.companion (𝟙 (G.obj A)))))
        (Companion.thetaHom
          (Companion.comp (f := e.hom.app A)
            ((Fibrant.companion (e.hom.app A)).map (DoubleFunctor.id E₀))
            (Fibrant.companion (𝟙 (G.obj A))))
          (Fibrant.companion (e.hom.app A ≫ 𝟙 (G.obj A))))) =
    eqToHom (congrArg (fun v => (Fibrant.companion v).hat) (godement_id_right_app e A).symm)
  have h1 : (rightUnitor (Fibrant.companion (e.hom.app A)).hat).inv =
      Companion.thetaHom (Fibrant.companion (e.hom.app A))
        (((Fibrant.companion (e.hom.app A)).comp (Companion.unit (G.obj A))).cast
          (Category.comp_id (e.hom.app A))) :=
    (Companion.theta_unit_right (Fibrant.companion (e.hom.app A))).symm
  -- Lemma 3.11 twice, then the cast
  have h2 : hcompSq (idSq (Fibrant.companion (e.hom.app A)).hat)
        (Companion.thetaHom (Companion.unit (G.obj A)) (Fibrant.companion (𝟙 (G.obj A)))) =
      Companion.thetaHom ((Fibrant.companion (e.hom.app A)).comp (Companion.unit (G.obj A)))
        ((Fibrant.companion (e.hom.app A)).comp (Fibrant.companion (𝟙 (G.obj A)))) :=
    Companion.idSq_hcomp_theta _ _ _
  have h3 : Companion.thetaHom
        (Companion.comp (f := e.hom.app A)
          ((Fibrant.companion (e.hom.app A)).map (DoubleFunctor.id E₀))
          (Fibrant.companion (𝟙 (G.obj A))))
        (Fibrant.companion (e.hom.app A ≫ 𝟙 (G.obj A))) =
      Companion.thetaHom
        ((Fibrant.companion (e.hom.app A)).comp (Fibrant.companion (𝟙 (G.obj A))))
        (Fibrant.companion (e.hom.app A ≫ 𝟙 (G.obj A))) :=
    eq_of_heq (hθcongr _ _ _
      (congrArg (fun x : Companion ((DoubleFunctor.id E₀).map (e.hom.app A)) =>
        Companion.comp (f := e.hom.app A) x (Fibrant.companion (𝟙 (G.obj A)))) (Companion.map_id _)))
  -- Lemma 3.11 twice, then the cast (`erw`: the implicit boundaries of `gcomp` are `(c.comp d).hat`,
  -- `(c.cast p).hat`, which unfold to the written ones only at default transparency)
  rw [h1]
  erw [h2, h3, Companion.thetaHom_trans, hswapL, Companion.thetaHom_trans]
  exact (eθ (e.hom.app A) _ (godement_id_right_app e A).symm).symm

variable [Fibrant.{w₁, v₁', v₁, u₁} D₀]

omit [Fibrant.{w₂, v₂', v₂, u₂} E₀] [Fibrant.{w₁, v₁', v₁, u₁} D₀] in
/-- `(α * 1_{1_C})_A = F(𝟙 A) ≫ α_A = α_A`. -/
theorem godement_id_left_app (e : F ≅ G) (A : D₀) :
    (godementIso (Iso.refl (DoubleFunctor.id D₀)) e).hom.app A = e.hom.app A := by
  show F.map (𝟙 A) ≫ e.hom.app A = e.hom.app A
  rw [F.map_id, Category.id_comp]

/-- **The third assertion of Theorem 4.9, the second unit law** (Shulman lines 1614-1616, the triangle
`α̂ → α̂ * (1_F)^ → α̂`; the node's step 12 (U2)), componentwise at `A`, with `1_F` read as `1_{1_C}`, the
identity transformation of the identity double functor of `C` (which must have chosen companions for
`(1_{1_C})^` to exist: `[Fibrant D₀]`), and `ι = hatId (DoubleFunctor.id D₀)`:

`l⁻¹_{α̂_A} ≫ ((F_U ≫ 𝓗(F)(ι⁻¹_A)) ▷ α̂_A) ≫ (χ_{α, 1_{1_C}})_A = eqToHom`,

the composite `α̂ → 1_{𝓗(F)} ⊙ α̂ → (𝓗(F) ∘ (1_{1_C})^) ⊙ α̂ = α̂ * (1_{1_C})^ → (α * 1_{1_C})^` — where
`1_{𝓗(F)} ≅ 𝓗(F) ∘ 1_{𝓗(C)} ≅ 𝓗(F) ∘ (1_{1_C})^` has components `F_U` then `F(ι⁻¹_A) : U_{F A} → F(U_A) →
F((1_{1_C})^_A)` — being the identity of `α̂` up to the cast identifying the chosen companions of
`F(𝟙 A) ≫ α_A` and `α_A` (`godement_id_left_app`).

**Proof** (the node's step 12 (U2)). `l⁻¹_{α̂_A} = θ_{α̂_A, U_{F A} ⊙ α̂_A}` (Lemma 3.15,
`Companion.theta_unit_left`); `F_U = θ_{U_{F A}, F(U_A)}` from the unit structure to the transported unit
structure (`lem_theta_double_functor_constraints` (2), `Companion.theta_mapUnit`); `F(ι⁻¹_A) = θ_{F(U_A),
F((1_{1_C})^_A)}` for the transported structures (Lemma 3.18, `Companion.map_theta`); whiskered by
`1_{α̂_A}`, `θ`'s by Lemmas 3.14 and 3.10; `(χ_{α, 1_{1_C}})_A = θ_{F((1_{1_C})^_A) ⊙ α̂_A, (α * 1_{1_C})^_A}` with
source structure 3.13(transport along `F` of the chosen `(1_{1_C})^_A`, chosen `α̂_A`), matching the previous
target. By Lemmas 3.11 and 3.10 the composite is `θ_{α̂_A, α̂_A} = 1`, modulo the cast
(`Companion.theta_cast_eq`). -/
theorem chi_unit_right (e : F ≅ G) (A : D₀) :
    (λ_ ((hat e).app ⟨A⟩)).inv ≫
        (((F.mapUnit A).hom ≫
            (Horizontal.map F).map₂ ((hatId (DoubleFunctor.id D₀)).inv.as.app ⟨A⟩)) ▷ (hat e).app ⟨A⟩) ≫
        (chi (Iso.refl (DoubleFunctor.id D₀)) e).hom.as.app ⟨A⟩ =
      eqToHom (congrArg (fun v => (Fibrant.companion v).hat) (godement_id_left_app e A).symm) := by
  -- the cast along a reflexivity proof is the structure itself (`Companion.ext`)
  have hcastrfl : ∀ {X Y : E₀} {f : X ⟶ Y} (h : f = f) (c : Companion f), c.cast h = c := by
    intro X Y f h c
    exact Companion.ext rfl (heq_of_eq (DoubleCategory.vcomp_id _))
      (heq_of_eq (DoubleCategory.vcomp_id _))
  -- the cast `eqToHom` is a `θ` (Lemma 3.10; the pattern of `hatComp_id_left`); a cast moves from
  -- one argument of `θ` to the other, two casts compose, and a cast on the first factor of a
  -- composite structure (Lemma 3.13) is a cast of the composite
  have eθ : ∀ {X Y : E₀} (f g : X ⟶ Y) (p : f = g),
      (eqToHom (congrArg (fun k : X ⟶ Y => (Fibrant.companion k).hat) p) :
          ((Fibrant.companion f).hat : (⟨X⟩ : Horizontal E₀) ⟶ ⟨Y⟩) ⟶ (Fibrant.companion g).hat) =
        Companion.thetaHom ((Fibrant.companion f).cast p) (Fibrant.companion g) := by
    intro X Y f g p
    subst p
    show idSq (Fibrant.companion f).hat =
      gcomp (gcomp (leftUnitor (Fibrant.companion f).hat).inv (hcompSq (Fibrant.companion f).η
        (DoubleCategoryStruct.vcomp (Fibrant.companion f).ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor (Fibrant.companion f).hat).hom
    rw [DoubleCategory.vcomp_id]
    exact (Companion.thetaHom_self (Fibrant.companion f)).symm
  have hswapL : ∀ {X Y : E₀} {f g : X ⟶ Y} (q : g = f) (c : Companion f) (c' : Companion g),
      Companion.thetaHom c (c'.cast q) = Companion.thetaHom (c.cast q.symm) c' := by
    intro X Y f g q c c'
    subst q
    show gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq (DoubleCategoryStruct.vcomp c'.η (idSq c'.hat) _ _) c.ε)) (rightUnitor c'.hat).hom =
      gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq c'.η (DoubleCategoryStruct.vcomp c.ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor c'.hat).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
  have hswapR : ∀ {X Y : E₀} {f g : X ⟶ Y} (p : f = g) (c : Companion f) (c' : Companion g),
      Companion.thetaHom (c.cast p) c' = Companion.thetaHom c (c'.cast p.symm) := by
    intro X Y f g p c c'
    subst p
    show gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq c'.η (DoubleCategoryStruct.vcomp c.ε (idSq (DoubleCategoryStruct.unit Y)) _ _)))
        (rightUnitor c'.hat).hom =
      gcomp (gcomp (leftUnitor c.hat).inv
        (hcompSq (DoubleCategoryStruct.vcomp c'.η (idSq c'.hat) _ _) c.ε)) (rightUnitor c'.hat).hom
    rw [DoubleCategory.vcomp_id, DoubleCategory.vcomp_id]
  have hcastcast : ∀ {X Y : E₀} {f g h : X ⟶ Y} (p : f = g) (p' : g = h) (c : Companion f),
      (c.cast p).cast p' = c.cast (p.trans p') := by
    intro X Y f g h p p' c
    subst p
    subst p'
    simp only [hcastrfl]
  have hcc : ∀ {X Y : E₀} (i : X ⟶ X) (q : 𝟙 X = i) (u : Companion (𝟙 X)) {f : X ⟶ Y}
      (c : Companion f),
      (u.cast q).comp c = (u.comp c).cast (congrArg (fun k => k ≫ f) q) := by
    intro X Y i q u f c
    subst q
    simp only [hcastrfl]
  -- `θ` respects equalities of structures (the types depend on the structures: `HEq`)
  have hθcongr : ∀ {X Y : E₀} {f : X ⟶ Y} (x y c'' : Companion f), x = y →
      HEq (Companion.thetaHom x c'') (Companion.thetaHom y c'') := by
    intro X Y f x y c'' h
    subst h
    rfl
  -- every factor is a `θ` (Lemmas 3.15, 3.18 with `theta_mapUnit`, 3.14 with 3.10, `chi_hom_app`),
  -- read in `D`
  show gcomp (leftUnitor (Fibrant.companion (e.hom.app A)).hat).inv
      (gcomp (hcompSq (gcomp (F.mapUnit A).hom
            (F.mapG (Companion.thetaHom (Companion.unit A) (Fibrant.companion (𝟙 A)))))
          (idSq (Fibrant.companion (e.hom.app A)).hat))
        (Companion.thetaHom
          (((Fibrant.companion (𝟙 A)).map F).comp (Fibrant.companion (e.hom.app A)))
          (Fibrant.companion (F.map (𝟙 A) ≫ e.hom.app A)))) =
    eqToHom (congrArg (fun v => (Fibrant.companion v).hat) (godement_id_left_app e A).symm)
  have h1 : (leftUnitor (Fibrant.companion (e.hom.app A)).hat).inv =
      Companion.thetaHom (Fibrant.companion (e.hom.app A))
        (((Companion.unit (F.obj A)).comp (Fibrant.companion (e.hom.app A))).cast
          (Category.id_comp (e.hom.app A))) :=
    (Companion.theta_unit_left (Fibrant.companion (e.hom.app A))).symm
  have h2 : (F.mapUnit A).hom =
      Companion.thetaHom ((Companion.unit (F.obj A)).cast (F.map_id A).symm)
        ((Companion.unit A).map F) :=
    congrArg GlobularIso.hom (Companion.theta_mapUnit F A).symm
  have h3 : F.mapG (Companion.thetaHom (Companion.unit A) (Fibrant.companion (𝟙 A))) =
      Companion.thetaHom ((Companion.unit A).map F) ((Fibrant.companion (𝟙 A)).map F) :=
    Companion.map_theta F (Companion.unit A) (Fibrant.companion (𝟙 A))
  -- Lemma 3.11 three times, Lemma 3.14, then the casts
  have h4 : hcompSq (Companion.thetaHom ((Companion.unit (F.obj A)).cast (F.map_id A).symm)
          ((Fibrant.companion (𝟙 A)).map F)) (idSq (Fibrant.companion (e.hom.app A)).hat) =
      Companion.thetaHom
        (((Companion.unit (F.obj A)).cast (F.map_id A).symm).comp (Fibrant.companion (e.hom.app A)))
        (((Fibrant.companion (𝟙 A)).map F).comp (Fibrant.companion (e.hom.app A))) :=
    Companion.theta_hcomp_idSq _ _ _
  have h5 : Companion.thetaHom
        (((Companion.unit (F.obj A)).cast (F.map_id A).symm).comp (Fibrant.companion (e.hom.app A)))
        (Fibrant.companion (F.map (𝟙 A) ≫ e.hom.app A)) =
      Companion.thetaHom
        (((Companion.unit (F.obj A)).comp (Fibrant.companion (e.hom.app A))).cast
          (congrArg (fun k => k ≫ e.hom.app A) (F.map_id A).symm))
        (Fibrant.companion (F.map (𝟙 A) ≫ e.hom.app A)) :=
    eq_of_heq (hθcongr _ _ _ (hcc _ _ _ _))
  -- Lemma 3.11 three times, Lemma 3.14, then the casts (`erw`: the implicit boundaries of `gcomp`,
  -- `mapG` are `(c.comp d).hat`, `(c.cast p).hat`, `(Companion.unit A).hat`, which unfold to the
  -- written ones only at default transparency)
  rw [h1, h2]
  erw [h3, Companion.thetaHom_trans, h4, Companion.thetaHom_trans, h5, hswapR, hswapL,
    Companion.thetaHom_trans, hswapL]
  have h6 : Companion.thetaHom
        (((Fibrant.companion (e.hom.app A)).cast (Category.id_comp (e.hom.app A)).symm).cast
          (congrArg (fun k => k ≫ e.hom.app A) (F.map_id A).symm).symm.symm)
        (Fibrant.companion (F.map (𝟙 A) ≫ e.hom.app A)) =
      Companion.thetaHom
        ((Fibrant.companion (e.hom.app A)).cast (godement_id_left_app e A).symm)
        (Fibrant.companion (F.map (𝟙 A) ≫ e.hom.app A)) :=
    eq_of_heq (hθcongr _ _ _ (hcastcast _ _ _))
  exact h6.trans (eθ (e.hom.app A) _ (godement_id_left_app e A).symm).symm

end Units

end Transformation

end Cattrace.DoubleCategory
