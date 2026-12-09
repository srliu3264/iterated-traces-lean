import Cattrace.DoubleCategory.HatChangeOfCompanions
import Cattrace.DoubleCategory.CompanionComp
import Cattrace.DoubleCategory.Horizontal
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The composite of two hats is the hat of the composite transformation

DAG node `lem_hat_comp_structures`: the identity Shulman, *Constructing symmetric monoidal
bicategories* (`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`),
uses without stating it in the functoriality part of the proof of Theorem 4.6 (lines 1400-1428),
passing from "`β̂_A ⊙ α̂_A` is a companion of `β_A ∘ α_A`" (Lemma 3.13, lines 830-860) to the
composition constraint `θ`: the 2-cells of the vertical composite `α̂ ⊙ β̂` of the two oplax
transformations are the hat cells of `β ∘ α` taken in the composite companion structures. The hat
cell is Shulman's (eq:oplax-2cell), lines 1357-1366 (`Transformation.hatCell`, module
`Cattrace.DoubleCategory.HatChangeOfCompanions`); the composite companion structure is
`Companion.comp` (module `Cattrace.DoubleCategory.CompanionComp`).

## What is stated

For double functors `F, G, K : D → E`, transformations `α : F ⇒ G`, `β : G ⇒ K`
(`Cattrace.DoubleCategory.Transformation`; the composite `α.vcomp β = α ≫ β` has components
`α_A ≫ β_A` and squares `α_M` then `β_M`), and families `cα`, `cβ` of companion structures on the
components `α_A`, `β_A`, let `comp_A := (cα A).comp (cβ A)` be the composite structure on
`α_A ≫ β_A` (Lemma 3.13: `hat = α̂_A ⊙ β̂_A`, `η^{comp} = l⁻¹` then `(η^α_A ⊙ₘ U_{α_A})` then
`(1 ⊙ₘ η^β_A)`, `ε^{comp} = (ε^α_B ⊙ₘ 1)` then `(U_{β_B} ⊙ₘ ε^β_B)` then `l`). Then, for every
`M : A ⇸ B`,

`a⁻¹` then `(hatCell α cα M ⊙ₘ 1_{β̂_B})` then `a` then `(1_{α̂_A} ⊙ₘ hatCell β cβ M)` then `a⁻¹`
`= hatCell (α.vcomp β) comp M`,

as globular squares `F M ⊙ (α̂_B ⊙ β̂_B) → (α̂_A ⊙ β̂_A) ⊙ K M` — in the horizontal bicategory `H(E)`
exactly the naturality 2-cell of Mathlib's `Oplax.OplaxTrans.vcomp` (`(α_ _ _ _).inv ≫
η.naturality f ▷ θ.app b ≫ (α_ _ _ _).hom ≫ η.app a ◁ θ.naturality f ≫ (α_ _ _ _).inv`) for the
hats of `α` and `β`, against the hat of `β ∘ α` in the structures `comp` (`hatCell_vcomp'`).

## Proof (the node's steps 1-4, carried out below: the helper identities, the four computations
`hatCell_vcomp_middle`, `_row1`, `_row2`, `_whiskerRight`, and the coherence step `hatCell_vcomp_assembly`)

1. *Boundaries.* `hatCell α cα M ⊙ₘ 1_{β̂_B} = (l⁻¹ ⊙ₘ 1)` then `((η^α_A ⊙ₘ (α_M ⊙ₘ ε^α_B)) ⊙ₘ 1_{β̂_B})`
   then `((1 ⊙ₘ r) ⊙ₘ 1)` (interchange with identity squares, `hcompSq_gcomp_idSq`), a globular
   square `(U_{F A} ⊙ (F M ⊙ α̂_B)) ⊙ β̂_B → (α̂_A ⊙ (G M ⊙ U_{G B})) ⊙ β̂_B` up to the unitors; likewise
   `1_{α̂_A} ⊙ₘ hatCell β cβ M` on `α̂_A ⊙ (U_{G A} ⊙ (G M ⊙ β̂_B)) → α̂_A ⊙ (β̂_A ⊙ (K M ⊙ U_{K B}))`. The
   two are joined through `a` and the unitor isomorphism `α̂_A ⊙ (G M ⊙ U_{G B}) ≅ α̂_A ⊙ G M ≅
   α̂_A ⊙ (U_{G A} ⊙ G M)`, the whiskering of `r_{G M}` then `l_{G M}⁻¹`.
2. *Padding.* Insert unit squares so that both rows are horizontal composites of squares over
   matching boundaries: row 1 `:= (η^α_A ⊙ₘ U_{α_A}) ⊙ₘ (α_M ⊙ₘ (ε^α_B ⊙ₘ 1_{β̂_B}))`, over `(𝟙, 𝟙)`
   (`η^α_A` over `(𝟙, α_A)`, `U_{α_A}` over `(α_A, α_A)`, `α_M` over `(α_A, α_B)`, `ε^α_B` over `(α_B, 𝟙)`);
   row 2 `:= (1_{α̂_A} ⊙ₘ η^β_A) ⊙ₘ (β_M ⊙ₘ (U_{β_B} ⊙ₘ ε^β_B))`, over `(𝟙, 𝟙)`. Row 1 is
   `hatCell α cα M ⊙ₘ 1` and row 2 is `1 ⊙ₘ hatCell β cβ M`, up to the unitors of step 1:
   `U_{α_A} ⊙ₘ α_M = l_{F M}` then `α_M` then `l_{G M}⁻¹` and `β_M ⊙ₘ U_{β_B} = r_{G M}` then `β_M` then
   `r_{K M}⁻¹` (`leftUnitor_naturality`, `rightUnitor_naturality` of `E` at the non-globular squares
   `α_M`, `β_M`, the boundary proofs of `vcomp` carrying `𝟙 ≫ α_A = α_A` etc.), and the inserted
   `U_{F A}`, `U_{K B}` are removed by `l_{U_{F A}}`, `l_{U_{K B}}`.
3. *Interchange.* By the interchange law of `E` (`DoubleCategory.hcompSq_vcomp`, with the middle
   boundaries agreeing row by row, `(α_A, α_B)` then `(β_A, β_B)`), row 1 then row 2
   `= [(η^α_A ⊙ₘ U_{α_A})` then `(1_{α̂_A} ⊙ₘ η^β_A)] ⊙ₘ [α_M` then `β_M] ⊙ₘ [(ε^α_B ⊙ₘ 1_{β̂_B})` then
   `(U_{β_B} ⊙ₘ ε^β_B)]`, whose three factors are `compEta` without its leading `l_{U_{F A}}⁻¹`
   (`Companion.compEta`), `(α.vcomp β).sq M` (`Transformation.vcomp_sq`, `rfl`) and `compEps`
   without its trailing `l_{U_{K B}}` (`Companion.compEps`); the two unitors are exactly those
   removed in step 2. Conjugating with `l⁻¹` and `(1 ⊙ₘ r)` gives `hatCell (α.vcomp β) comp M`.
4. *Coherence.* The two bookkeepings of unitors and associators (`a`, `l`, `r` of `E` on the words
   `F M ⊙ α̂_B ⊙ β̂_B`, `α̂_A ⊙ G M ⊙ β̂_B`, `α̂_A ⊙ β̂_A ⊙ K M` and their unit-padded forms) are
   composites of structural 2-cells of the bicategory `H(E)` (`Cattrace.DoubleCategory.Horizontal`)
   between the same 1-cells and agree by the coherence theorem for bicategories (Mathlib's
   `bicategory_coherence` / `bicategory` tactic on `Horizontal E₀`, through `whiskerLeft_def`,
   `associator_def`, ...). Hence `α̂ ⊙ β̂` (Mathlib `Oplax.OplaxTrans.vcomp`) has exactly the
   2-cells of the hat of `β ∘ α` in the structures `comp`.

Conventions are those of `Cattrace.DoubleCategory.Basic`: `gcomp` is the vertical composite of
globular squares, `α ⊙ₘ β` the horizontal composite of squares and `M ⊙ N` of 1-cells, both in
diagrammatic order (Shulman's `β ⊙ α`, `N ⊙ M`); `α.vcomp β` is Shulman's `β ∘ α`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]


/-! ### Helper identities (named theorems of this module; general ones may move to `Basic` later)

The non-globular steps of the proof: a unit square `U_f` absorbed into a neighbouring square by the
naturality of `l` or `r`, and the associator naturality solved for a doubly whiskered square. -/

section Helpers

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

/-- `U_f ⊙ₘ γ = l_X` then `γ` then `l_Y⁻¹`: the naturality of `l` at a square `γ : X → Y` over
`(f, f')`, solved for the padded square. -/
theorem hcompSq_unitSq_left_eq {A B A' B' : D₀} {f : A ⟶ A'} {f' : B ⟶ B'} {X : Hor A B}
    {Y : Hor A' B'} (γ : Sq f f' X Y) :
    hcompSq (unitSq f) γ =
      vcomp (vcomp (leftUnitor X).hom γ (Category.id_comp f) (Category.id_comp f'))
        (leftUnitor Y).inv (Category.comp_id f) (Category.comp_id f') := by
  rw [← (leftUnitor Y).vcomp_hom_vcomp_inv (hcompSq (unitSq f) γ), leftUnitor_naturality]

/-- `γ ⊙ₘ U_{f'} = r_X` then `γ` then `r_Y⁻¹`: the naturality of `r` at `γ : X → Y` over `(f, f')`,
solved for the padded square. -/
theorem hcompSq_unitSq_right_eq {A B A' B' : D₀} {f : A ⟶ A'} {f' : B ⟶ B'} {X : Hor A B}
    {Y : Hor A' B'} (γ : Sq f f' X Y) :
    hcompSq γ (unitSq f') =
      vcomp (vcomp (rightUnitor X).hom γ (Category.id_comp f) (Category.id_comp f'))
        (rightUnitor Y).inv (Category.comp_id f) (Category.comp_id f') := by
  rw [← (rightUnitor Y).vcomp_hom_vcomp_inv (hcompSq γ (unitSq f')), rightUnitor_naturality]

/-- `(α ⊙ₘ β) ⊙ₘ γ = a` then `(α ⊙ₘ (β ⊙ₘ γ))` then `a⁻¹`: the naturality of the associator at three
squares, solved for the left-nested composite. -/
theorem hcompSq_hcompSq_eq {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {k : D ⟶ D'} {M : Hor A B} {N : Hor B C} {P : Hor C D} {M' : Hor A' B'} {N' : Hor B' C'}
    {P' : Hor C' D'} (α : Sq f g M M') (β : Sq g h N N') (γ : Sq h k P P') :
    hcompSq (hcompSq α β) γ =
      vcomp (vcomp (associator M N P).hom (hcompSq α (hcompSq β γ)) (Category.id_comp f)
        (Category.id_comp k)) (associator M' N' P').inv (Category.comp_id f) (Category.comp_id k) := by
  rw [← (associator M' N' P').vcomp_hom_vcomp_inv (hcompSq (hcompSq α β) γ), associator_naturality]

/-- The inverse form: `α ⊙ₘ (β ⊙ₘ γ) = a⁻¹` then `((α ⊙ₘ β) ⊙ₘ γ)` then `a`. -/
theorem hcompSq_hcompSq_eq' {A B C D A' B' C' D' : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
    {k : D ⟶ D'} {M : Hor A B} {N : Hor B C} {P : Hor C D} {M' : Hor A' B'} {N' : Hor B' C'}
    {P' : Hor C' D'} (α : Sq f g M M') (β : Sq g h N N') (γ : Sq h k P P') :
    hcompSq α (hcompSq β γ) =
      vcomp (vcomp (associator M N P).inv (hcompSq (hcompSq α β) γ) (Category.id_comp f)
        (Category.id_comp k)) (associator M' N' P').hom (Category.comp_id f) (Category.comp_id k) := by
  rw [← (associator M' N' P').vcomp_inv_vcomp_hom (hcompSq α (hcompSq β γ)),
    (associator M N P).inv_vcomp_eq_vcomp_inv (associator M' N' P') (associator_naturality α β γ)]

/-- Padding on the left: for `η : M → M'` over `(𝟙 A, f)` and a right column `s` then `W` then `s'`
with `s`, `s'` globular and `W` over `(f, 𝟙 C)`, `η ⊙ₘ (s then W then s') = (1_M ⊙ₘ s)` then
`(η ⊙ₘ W)` then `(1_{M'} ⊙ₘ s')` (the interchange law with `η = 1_M` then `η` then `1_{M'}`). -/
theorem hcompSq_vcomp_glob_left {A B B' C : D₀} {f : B ⟶ B'} {M : Hor A B} {M' : Hor A B'}
    {N₀ N₁ : Hor B C} {N₂ N₃ : Hor B' C} (η : Sq (𝟙 A) f M M') (s : Sq (𝟙 B) (𝟙 C) N₀ N₁)
    (W : Sq f (𝟙 C) N₁ N₂) (s' : Sq (𝟙 B') (𝟙 C) N₂ N₃) :
    hcompSq η (vcomp (vcomp s W (Category.id_comp f) (Category.id_comp (𝟙 C))) s'
        (Category.comp_id f) (Category.comp_id (𝟙 C))) =
      vcomp (vcomp (hcompSq (idSq M) s) (hcompSq η W) (Category.id_comp (𝟙 A))
        (Category.id_comp (𝟙 C))) (hcompSq (idSq M') s') (Category.comp_id (𝟙 A))
        (Category.comp_id (𝟙 C)) := by
  have h := hcompSq_vcomp (vcomp (idSq M) η (Category.id_comp (𝟙 A)) (Category.id_comp f))
    (vcomp s W (Category.id_comp f) (Category.id_comp (𝟙 C))) (idSq M') s'
    (Category.comp_id (𝟙 A)) (Category.comp_id f) (Category.comp_id (𝟙 C))
  rw [hcompSq_vcomp (idSq M) s η W (Category.id_comp (𝟙 A)) (Category.id_comp f)
    (Category.id_comp (𝟙 C)), vcomp_id, id_vcomp] at h
  exact h

/-- Padding on the right: for `ε : N → N'` over `(g, 𝟙 C)` and a left column `s` then `W` then `s'`
with `s`, `s'` globular and `W` over `(f, g)`, `(s then W then s') ⊙ₘ ε = (s ⊙ₘ 1_N)` then
`(W ⊙ₘ ε)` then `(s' ⊙ₘ 1_{N'})`, over `(f, 𝟙 C)`. -/
theorem hcompSq_vcomp_glob_right {A B A' B' C : D₀} {f : A ⟶ A'} {g : B ⟶ B'} {M₀ M₁ : Hor A B}
    {M₂ M₃ : Hor A' B'} {N : Hor B C} {N' : Hor B' C} (s : Sq (𝟙 A) (𝟙 B) M₀ M₁) (W : Sq f g M₁ M₂)
    (s' : Sq (𝟙 A') (𝟙 B') M₂ M₃) (ε : Sq g (𝟙 C) N N') :
    hcompSq (vcomp (vcomp s W (Category.id_comp f) (Category.id_comp g)) s' (Category.comp_id f)
        (Category.comp_id g)) ε =
      vcomp (vcomp (hcompSq s (idSq N)) (hcompSq W ε) (Category.id_comp f) (Category.id_comp (𝟙 C)))
        (hcompSq s' (idSq N')) (Category.comp_id f) (Category.comp_id (𝟙 C)) := by
  have h := hcompSq_vcomp (vcomp s W (Category.id_comp f) (Category.id_comp g))
    (vcomp (idSq N) ε (Category.id_comp g) (Category.id_comp (𝟙 C))) s' (idSq N')
    (Category.comp_id f) (Category.comp_id g) (Category.comp_id (𝟙 C))
  rw [hcompSq_vcomp s (idSq N) W ε (Category.id_comp f) (Category.id_comp g)
    (Category.id_comp (𝟙 C)), vcomp_id, id_vcomp] at h
  exact h

/-- `vcomp` over identities with the witnesses `comp_id` is `gcomp` (by proof irrelevance). -/
theorem vcomp_comp_id_eq_gcomp {A B : D₀} {M N P : Hor A B} (α : Sq (𝟙 A) (𝟙 B) M N)
    (β : Sq (𝟙 A) (𝟙 B) N P) :
    vcomp α β (Category.comp_id (𝟙 A)) (Category.comp_id (𝟙 B)) = gcomp α β := rfl

end Helpers

/-! ### The coherence step (step 4 of the node), in an arbitrary bicategory

Both sides of the identity, once the two rows are padded and the interchange law applied, are
composites of structural morphisms and of the two atoms `q₁` (the padded hat square of `α`,
`η^α_A ⊙ₘ (α_M ⊙ₘ (ε^α_B ⊙ₘ 1_{β̂_B}))`) and `a ◁ p₂` (the hat square of `β`, whiskered by `α̂_A`), in
the same order; they agree by the coherence theorem for bicategories (Mathlib's `bicategory`
tactic), stated here for any bicategory and instantiated at `H(E)` in `hatCell_vcomp`. -/

section Assembly

open Bicategory

universe wb vb ub

variable {𝔹 : Type ub} [Bicategory.{wb, vb} 𝔹]

/-- The structural identity behind `hatCell_vcomp`: for 1-cells `x : fa ⟶ fb`, `a : fa ⟶ ga`,
`a' : fb ⟶ gb`, `y : ga ⟶ gb`, `b : ga ⟶ ka`, `b' : gb ⟶ kb`, `z : ka ⟶ kb` and 2-cells
`q₁ : 𝟙 fa ≫ (x ≫ (a' ≫ b')) ⟶ a ≫ (y ≫ (𝟙 gb ≫ b'))`, `p₂ : 𝟙 ga ≫ (y ≫ b') ⟶ b ≫ (z ≫ 𝟙 kb)`, the
two bookkeepings of associators and unitors around `q₁` and `a ◁ p₂` agree (`bicategory`). -/
theorem hatCell_vcomp_assembly {fa fb ga gb ka kb : 𝔹} (x : fa ⟶ fb) (a : fa ⟶ ga) (a' : fb ⟶ gb)
    (y : ga ⟶ gb) (b : ga ⟶ ka) (b' : gb ⟶ kb) (z : ka ⟶ kb)
    (q₁ : 𝟙 fa ≫ (x ≫ (a' ≫ b')) ⟶ a ≫ (y ≫ (𝟙 gb ≫ b')))
    (p₂ : 𝟙 ga ≫ (y ≫ b') ⟶ b ≫ (z ≫ 𝟙 kb)) :
    (α_ x a' b').inv ≫
      ((λ_ (x ≫ a')).inv ▷ b') ≫
      (α_ (𝟙 fa) (x ≫ a') b').hom ≫
      (𝟙 fa ◁ (α_ x a' b').hom) ≫
      q₁ ≫
      (a ◁ (α_ y (𝟙 gb) b').inv) ≫
      (α_ a (y ≫ 𝟙 gb) b').inv ≫
      ((a ◁ (ρ_ y).hom) ▷ b') ≫
      (α_ a y b').hom ≫
      (a ◁ (λ_ (y ≫ b')).inv) ≫
      (a ◁ p₂) ≫
      (a ◁ (b ◁ (ρ_ z).hom)) ≫
      (α_ a b z).inv =
    (λ_ (x ≫ (a' ≫ b'))).inv ≫
      ((λ_ (𝟙 fa)).inv ▷ (x ≫ (a' ≫ b'))) ≫
      (α_ (𝟙 fa) (𝟙 fa) (x ≫ (a' ≫ b'))).hom ≫
      (𝟙 fa ◁ (λ_ (x ≫ (a' ≫ b'))).hom) ≫
      q₁ ≫
      (a ◁ (λ_ (y ≫ (𝟙 gb ≫ b'))).inv) ≫
      (α_ a (𝟙 ga) (y ≫ (𝟙 gb ≫ b'))).inv ≫
      (α_ a (𝟙 ga) (y ≫ (𝟙 gb ≫ b'))).hom ≫
      (a ◁ (𝟙 ga ◁ (α_ y (𝟙 gb) b').inv)) ≫
      (a ◁ (𝟙 ga ◁ ((ρ_ y).hom ▷ b'))) ≫
      (a ◁ p₂) ≫
      (a ◁ (b ◁ ((ρ_ z).inv ▷ 𝟙 kb))) ≫
      (a ◁ (b ◁ (α_ z (𝟙 kb) (𝟙 kb)).hom)) ≫
      (α_ a b (z ≫ (𝟙 kb ≫ 𝟙 kb))).inv ≫
      ((a ≫ b) ◁ (z ◁ (λ_ (𝟙 kb)).hom)) ≫
      ((a ≫ b) ◁ (ρ_ z).hom) := by
  bicategory

end Assembly

namespace Transformation

variable {F G K : DoubleFunctor D₀ E₀} (α : Transformation F G) (β : Transformation G K)

/-! ### The four computations of the proof (named theorems) -/

/-- `vcomp` over identities with the witnesses `id_comp` is `gcomp` (syntactically, for `rw`). -/
theorem vcomp_id_comp_eq_gcomp' {A' B' : E₀} {M N P : Hor A' B'} (x : Sq (𝟙 A') (𝟙 B') M N)
    (y : Sq (𝟙 A') (𝟙 B') N P) :
    DoubleCategoryStruct.vcomp x y (Category.id_comp (𝟙 A')) (Category.id_comp (𝟙 B')) = gcomp x y := rfl

/-- Step 3 of the node (the interchange law): the middle square of `hatCell (α.vcomp β) comp M` is
the unit-padded rows `Row₁ := (η^α_A ⊙ₘ U_{α_A}) ⊙ₘ (α_M ⊙ₘ (ε^α_B ⊙ₘ 1_{β̂_B}))` and
`Row₂ := (1_{α̂_A} ⊙ₘ η^β_A) ⊙ₘ (β_M ⊙ₘ (U_{β_B} ⊙ₘ ε^β_B))` between the two unitors of `compEta`
and `compEps`. -/
theorem hatCell_vcomp_middle (cα : ∀ A, Companion (α.app A)) (cβ : ∀ A, Companion (β.app A))
    {A B : D₀} (M : Hor A B) :
    hcompSq ((cα A).compEta (cβ A))
        (hcompSq (DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl) ((cα B).compEps (cβ B))) =
      gcomp (hcompSq (leftUnitor (unit (F.obj A))).inv
          (idSq (F.mapHor M ⊙ ((cα B).hat ⊙ (cβ B).hat))))
        (gcomp (hcompSq (hcompSq (cα A).η (unitSq (α.app A)))
            (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))))
          (gcomp (hcompSq (hcompSq (idSq (cα A).hat) (cβ A).η)
              (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε)))
            (hcompSq (idSq ((cα A).hat ⊙ (cβ A).hat))
              (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)))) := by
  -- the right column: `(α_M then β_M) ⊙ₘ compEps`, as three rows
  have hW : hcompSq (DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl) ((cα B).compEps (cβ B)) =
      DoubleCategoryStruct.vcomp (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat)))
        (DoubleCategoryStruct.vcomp (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε))
          (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)
          (Category.comp_id (β.app A)) (Category.id_comp (𝟙 (K.obj B))))
        rfl (Category.id_comp (𝟙 (K.obj B))) := by
    rw [Companion.compEps,
      ← vcomp_id (DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl),
      hcompSq_vcomp (DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl)
        (DoubleCategoryStruct.vcomp (hcompSq (cα B).ε (idSq (cβ B).hat)) (hcompSq (unitSq (β.app B)) (cβ B).ε) rfl
          (Category.id_comp (𝟙 (K.obj B))))
        (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom
        (Category.comp_id (α.app A ≫ β.app A)) (Category.comp_id (α.app B ≫ β.app B))
        (Category.id_comp (𝟙 (K.obj B))),
      hcompSq_vcomp (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat)) (β.sq M)
        (hcompSq (unitSq (β.app B)) (cβ B).ε) rfl rfl (Category.id_comp (𝟙 (K.obj B))),
      vcomp_assoc (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat)))
        (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε))
        (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)
        rfl (Category.id_comp _) (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)
        (Category.id_comp _) rfl (Category.id_comp _)]
  -- the last row of the left column against the last two rows of the right column
  have h2 : hcompSq (hcompSq (idSq (cα A).hat) (cβ A).η)
        (DoubleCategoryStruct.vcomp (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε))
          (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)
          (Category.comp_id (β.app A)) (Category.id_comp (𝟙 (K.obj B)))) =
      gcomp (hcompSq (hcompSq (idSq (cα A).hat) (cβ A).η)
          (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε)))
        (hcompSq (idSq ((cα A).hat ⊙ (cβ A).hat))
          (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)) := by
    have h := hcompSq_vcomp (hcompSq (idSq (cα A).hat) (cβ A).η)
      (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε)) (idSq ((cα A).hat ⊙ (cβ A).hat))
      (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)
      (Category.comp_id (𝟙 (F.obj A))) (Category.comp_id (β.app A)) (Category.id_comp (𝟙 (K.obj B)))
    rw [vcomp_id] at h
    exact h
  rw [hW, Companion.compEta]
  set W := DoubleCategoryStruct.vcomp (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat)))
    (DoubleCategoryStruct.vcomp (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε))
      (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)
      (Category.comp_id (β.app A)) (Category.id_comp (𝟙 (K.obj B))))
    rfl (Category.id_comp (𝟙 (K.obj B))) with hWdef
  rw [← id_vcomp W,
    hcompSq_vcomp (leftUnitor (unit (F.obj A))).inv (idSq (F.mapHor M ⊙ ((cα B).hat ⊙ (cβ B).hat)))
      (DoubleCategoryStruct.vcomp (hcompSq (cα A).η (unitSq (α.app A))) (hcompSq (idSq (cα A).hat) (cβ A).η)
        (Category.id_comp (𝟙 (F.obj A))) rfl) W
      (Category.id_comp (𝟙 (F.obj A))) (Category.id_comp (α.app A ≫ β.app A))
      (Category.id_comp (𝟙 (K.obj B))),
    hWdef,
    hcompSq_vcomp (hcompSq (cα A).η (unitSq (α.app A)))
      (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))) (hcompSq (idSq (cα A).hat) (cβ A).η)
      (DoubleCategoryStruct.vcomp (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε))
        (hcompSq (idSq (K.mapHor M)) (leftUnitor (unit (K.obj B))).hom)
        (Category.comp_id (β.app A)) (Category.id_comp (𝟙 (K.obj B))))
      (Category.id_comp (𝟙 (F.obj A))) rfl (Category.id_comp (𝟙 (K.obj B))),
    h2]

/-- Step 2 of the node for the first row: the padding unit `U_{α_A}` is absorbed into `α_M` by the
naturality of `l`, so `Row₁ = a` then `(1 ⊙ₘ l)` then `Q₁` then `(1 ⊙ₘ l⁻¹)` then `a⁻¹`, with
`Q₁ := η^α_A ⊙ₘ (α_M ⊙ₘ (ε^α_B ⊙ₘ 1_{β̂_B}))`. -/
theorem hatCell_vcomp_row1 (cα : ∀ A, Companion (α.app A)) (cβ : ∀ A, Companion (β.app A))
    {A B : D₀} (M : Hor A B) :
    hcompSq (hcompSq (cα A).η (unitSq (α.app A)))
        (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))) =
      gcomp (associator (unit (F.obj A)) (unit (F.obj A))
          (F.mapHor M ⊙ ((cα B).hat ⊙ (cβ B).hat))).hom
        (gcomp (hcompSq (idSq (unit (F.obj A)))
            (leftUnitor (F.mapHor M ⊙ ((cα B).hat ⊙ (cβ B).hat))).hom)
          (gcomp (hcompSq (cα A).η (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))))
            (gcomp (hcompSq (idSq (cα A).hat)
                (leftUnitor (G.mapHor M ⊙ (unit (G.obj B) ⊙ (cβ B).hat))).inv)
              (associator (cα A).hat (unit (G.obj A))
                (G.mapHor M ⊙ (unit (G.obj B) ⊙ (cβ B).hat))).inv))) := by
  rw [hcompSq_hcompSq_eq (cα A).η (unitSq (α.app A))
      (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))),
    hcompSq_unitSq_left_eq (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))),
    hcompSq_vcomp_glob_left (cα A).η (leftUnitor (F.mapHor M ⊙ ((cα B).hat ⊙ (cβ B).hat))).hom
      (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat)))
      (leftUnitor (G.mapHor M ⊙ (unit (G.obj B) ⊙ (cβ B).hat))).inv,
    vcomp_comp_id_eq_gcomp, vcomp_comp_id_eq_gcomp, vcomp_id_comp_eq_gcomp',
    vcomp_id_comp_eq_gcomp']
  simp only [gcomp_assoc]

/-- Step 1 of the node: `(η^α_A ⊙ₘ (α_M ⊙ₘ ε^α_B)) ⊙ₘ 1_{β̂_B}` (the whiskered middle square of
`hatCell α cα M`) is `a` then `(1 ⊙ₘ a)` then `Q₁` then `(1 ⊙ₘ a⁻¹)` then `a⁻¹`, by the naturality of
the associator twice. -/
theorem hatCell_vcomp_whiskerRight (cα : ∀ A, Companion (α.app A)) (cβ : ∀ A, Companion (β.app A))
    {A B : D₀} (M : Hor A B) :
    hcompSq (hcompSq (cα A).η (hcompSq (α.sq M) (cα B).ε)) (idSq (cβ B).hat) =
      gcomp (associator (unit (F.obj A)) (F.mapHor M ⊙ (cα B).hat) (cβ B).hat).hom
        (gcomp (hcompSq (idSq (unit (F.obj A)))
            (associator (F.mapHor M) (cα B).hat (cβ B).hat).hom)
          (gcomp (hcompSq (cα A).η (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))))
            (gcomp (hcompSq (idSq (cα A).hat)
                (associator (G.mapHor M) (unit (G.obj B)) (cβ B).hat).inv)
              (associator (cα A).hat (G.mapHor M ⊙ unit (G.obj B)) (cβ B).hat).inv))) := by
  rw [hcompSq_hcompSq_eq (cα A).η (hcompSq (α.sq M) (cα B).ε) (idSq (cβ B).hat),
    hcompSq_hcompSq_eq (α.sq M) (cα B).ε (idSq (cβ B).hat),
    hcompSq_vcomp_glob_left (cα A).η (associator (F.mapHor M) (cα B).hat (cβ B).hat).hom
      (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat)))
      (associator (G.mapHor M) (unit (G.obj B)) (cβ B).hat).inv,
    vcomp_comp_id_eq_gcomp, vcomp_comp_id_eq_gcomp, vcomp_id_comp_eq_gcomp',
    vcomp_id_comp_eq_gcomp']
  simp only [gcomp_assoc]

/-- Step 2 of the node for the second row: the padding unit `U_{β_B}` is absorbed into `β_M` by the
naturality of `r` (after re-associating by `a`), so `Row₂` is `1_{α̂_A} ⊙ₘ (η^β_A ⊙ₘ (β_M ⊙ₘ ε^β_B))`
conjugated by whiskered associators and unitors. -/
theorem hatCell_vcomp_row2 (cα : ∀ A, Companion (α.app A)) (cβ : ∀ A, Companion (β.app A))
    {A B : D₀} (M : Hor A B) :
    hcompSq (hcompSq (idSq (cα A).hat) (cβ A).η)
        (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε)) =
      gcomp (associator (cα A).hat (unit (G.obj A))
          (G.mapHor M ⊙ (unit (G.obj B) ⊙ (cβ B).hat))).hom
        (gcomp (hcompSq (idSq (cα A).hat) (hcompSq (idSq (unit (G.obj A)))
            (associator (G.mapHor M) (unit (G.obj B)) (cβ B).hat).inv))
          (gcomp (hcompSq (idSq (cα A).hat) (hcompSq (idSq (unit (G.obj A)))
              (hcompSq (rightUnitor (G.mapHor M)).hom (idSq (cβ B).hat))))
            (gcomp (hcompSq (idSq (cα A).hat) (hcompSq (cβ A).η (hcompSq (β.sq M) (cβ B).ε)))
              (gcomp (hcompSq (idSq (cα A).hat) (hcompSq (idSq (cβ A).hat)
                  (hcompSq (rightUnitor (K.mapHor M)).inv (idSq (unit (K.obj B))))))
                (gcomp (hcompSq (idSq (cα A).hat) (hcompSq (idSq (cβ A).hat)
                    (associator (K.mapHor M) (unit (K.obj B)) (unit (K.obj B))).hom))
                  (associator (cα A).hat (cβ A).hat
                    (K.mapHor M ⊙ (unit (K.obj B) ⊙ unit (K.obj B)))).inv))))) := by
  rw [hcompSq_hcompSq_eq (idSq (cα A).hat) (cβ A).η
      (hcompSq (β.sq M) (hcompSq (unitSq (β.app B)) (cβ B).ε)),
    hcompSq_hcompSq_eq' (β.sq M) (unitSq (β.app B)) (cβ B).ε,
    hcompSq_unitSq_right_eq (β.sq M),
    hcompSq_vcomp_glob_right (rightUnitor (G.mapHor M)).hom (β.sq M) (rightUnitor (K.mapHor M)).inv
      (cβ B).ε,
    hcompSq_vcomp_glob_left (cβ A).η (associator (G.mapHor M) (unit (G.obj B)) (cβ B).hat).inv
      (DoubleCategoryStruct.vcomp
        (DoubleCategoryStruct.vcomp (hcompSq (rightUnitor (G.mapHor M)).hom (idSq (cβ B).hat))
          (hcompSq (β.sq M) (cβ B).ε) (Category.id_comp (β.app A)) (Category.id_comp (𝟙 (K.obj B))))
        (hcompSq (rightUnitor (K.mapHor M)).inv (idSq (unit (K.obj B))))
        (Category.comp_id (β.app A)) (Category.comp_id (𝟙 (K.obj B))))
      (associator (K.mapHor M) (unit (K.obj B)) (unit (K.obj B))).hom,
    hcompSq_vcomp_glob_left (cβ A).η (hcompSq (rightUnitor (G.mapHor M)).hom (idSq (cβ B).hat))
      (hcompSq (β.sq M) (cβ B).ε) (hcompSq (rightUnitor (K.mapHor M)).inv (idSq (unit (K.obj B)))),
    vcomp_comp_id_eq_gcomp, vcomp_comp_id_eq_gcomp, vcomp_comp_id_eq_gcomp,
    vcomp_id_comp_eq_gcomp', vcomp_id_comp_eq_gcomp', vcomp_id_comp_eq_gcomp']
  simp only [gcomp_assoc, hcompSq_idSq_gcomp]

/-- **The composite of two hats is the hat of the composite** (DAG node `lem_hat_comp_structures`;
the identity Shulman uses without stating it in the proof of Theorem 4.6, lines 1400-1428, after
Lemma 3.13). For families `cα`, `cβ` of companion structures on the components of `α : F ⇒ G`,
`β : G ⇒ K` and `comp_A := (cα A).comp (cβ A)` the composite structures on `α_A ≫ β_A`
(`Companion.comp`, Lemma 3.13), at every `M : A ⇸ B`:
`a⁻¹` then `(hatCell α cα M ⊙ₘ 1_{β̂_B})` then `a` then `(1_{α̂_A} ⊙ₘ hatCell β cβ M)` then `a⁻¹`
`= hatCell (α.vcomp β) comp M`, as globular squares `F M ⊙ (α̂_B ⊙ β̂_B) → (α̂_A ⊙ β̂_A) ⊙ K M`.

Proof (the node's steps 1-4, module docstring): the two rows are padded with the unit squares
`U_{α_A}`, `U_{β_B}` (naturality of `l`, `r` at `α_M`, `β_M`), the interchange law `hcompSq_vcomp`
turns row 1 then row 2 into `η^{comp}_A ⊙ₘ (α_M then β_M) ⊙ₘ ε^{comp}_B` with the unitors of
`compEta`, `compEps` being the ones inserted, and the structural isomorphisms agree by the
coherence of the bicategory `H(E)` (`hatCell_vcomp_assembly`, Mathlib's `bicategory` tactic, instantiated at
`Horizontal E₀` by definitional unfolding). No `sorry`: (C2) of the composite structure is not used, only
the definitions `compEta`, `compEps`. -/
theorem hatCell_vcomp (cα : ∀ A, Companion (α.app A)) (cβ : ∀ A, Companion (β.app A))
    {A B : D₀} (M : Hor A B) :
    gcomp (associator (F.mapHor M) (cα B).hat (cβ B).hat).inv
      (gcomp (hcompSq (α.hatCell cα M) (idSq (cβ B).hat))
        (gcomp (associator (cα A).hat (G.mapHor M) (cβ B).hat).hom
          (gcomp (hcompSq (idSq (cα A).hat) (β.hatCell cβ M))
            (associator (cα A).hat (cβ A).hat (K.mapHor M)).inv))) =
      (α.vcomp β).hatCell (fun A => (cα A).comp (cβ A)) M := by
  rw [show (α.vcomp β).hatCell (fun A => (cα A).comp (cβ A)) M =
      gcomp (leftUnitor (F.mapHor M ⊙ ((cα B).hat ⊙ (cβ B).hat))).inv
        (gcomp (hcompSq ((cα A).compEta (cβ A))
          (hcompSq (DoubleCategoryStruct.vcomp (α.sq M) (β.sq M) rfl rfl) ((cα B).compEps (cβ B))))
          (hcompSq (idSq ((cα A).hat ⊙ (cβ A).hat)) (rightUnitor (K.mapHor M)).hom)) from rfl,
    α.hatCell_vcomp_middle β cα cβ M, α.hatCell_vcomp_row1 β cα cβ M, α.hatCell_vcomp_row2 β cα cβ M]
  unfold hatCell
  rw [hcompSq_gcomp_idSq, hcompSq_gcomp_idSq, α.hatCell_vcomp_whiskerRight β cα cβ M,
    hcompSq_idSq_gcomp, hcompSq_idSq_gcomp]
  simp only [gcomp_assoc]
  exact hatCell_vcomp_assembly (𝔹 := Horizontal E₀) (fa := ⟨F.obj A⟩) (fb := ⟨F.obj B⟩)
    (ga := ⟨G.obj A⟩) (gb := ⟨G.obj B⟩) (ka := ⟨K.obj A⟩) (kb := ⟨K.obj B⟩)
    (F.mapHor M) (cα A).hat (cα B).hat (G.mapHor M) (cβ A).hat (cβ B).hat (K.mapHor M)
    (hcompSq (cα A).η (hcompSq (α.sq M) (hcompSq (cα B).ε (idSq (cβ B).hat))))
    (hcompSq (cβ A).η (hcompSq (β.sq M) (cβ B).ε))

/-- `hatCell_vcomp` in the language of the horizontal bicategory `H(E)`
(`Cattrace.DoubleCategory.Horizontal`): the naturality 2-cell of Mathlib's `Oplax.OplaxTrans.vcomp`
of the hats, `(α_ _ _ _).inv ≫ hatCell α cα M ▷ β̂_B ≫ (α_ _ _ _).hom ≫ α̂_A ◁ hatCell β cβ M ≫
(α_ _ _ _).inv`, is the hat cell of `α.vcomp β` in the composite structures. -/
theorem hatCell_vcomp' (cα : ∀ A, Companion (α.app A)) (cβ : ∀ A, Companion (β.app A))
    {A B : D₀} (M : Hor A B) :
    (Bicategory.associator (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨F.obj B⟩) (c := ⟨G.obj B⟩)
        (d := ⟨K.obj B⟩) (F.mapHor M) (cα B).hat (cβ B).hat).inv ≫
      Bicategory.whiskerRight (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨G.obj B⟩)
        (c := ⟨K.obj B⟩) (α.hatCell cα M) (cβ B).hat ≫
      (Bicategory.associator (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨G.obj A⟩) (c := ⟨G.obj B⟩)
        (d := ⟨K.obj B⟩) (cα A).hat (G.mapHor M) (cβ B).hat).hom ≫
      Bicategory.whiskerLeft (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨G.obj A⟩)
        (c := ⟨K.obj B⟩) (cα A).hat (β.hatCell cβ M) ≫
      (Bicategory.associator (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨G.obj A⟩) (c := ⟨K.obj A⟩)
        (d := ⟨K.obj B⟩) (cα A).hat (cβ A).hat (K.mapHor M)).inv =
    (α.vcomp β).hatCell (fun A => (cα A).comp (cβ A)) M :=
  α.hatCell_vcomp β cα cβ M

end Transformation

end Cattrace.DoubleCategory

