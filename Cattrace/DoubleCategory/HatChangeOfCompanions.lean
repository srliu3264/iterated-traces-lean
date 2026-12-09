import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.Transformation

/-!
# Change of companions for a hat: the modification clause of Shulman's Lemma 4.8

DAG node `lem_hat_change_of_companions`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 4.8
(`thm:h-locfr-uniq`, lines 1492-1501), the modification part of its proof, lines 1502-1536: "for a
given transformation `α : F → G : D → E` in `Dbl`, the isomorphisms `θ` form an invertible
modification `α̂ ≅ α̂'`. Substituting (eq:oplax-2cell) and the definition of `θ` into (eq:modif-ax),
this becomes the assertion that [two pastings are equal]. This follows from two applications of
(3.2), one for `α̂_A` and one for `α̂'_B`."

## What is stated

Let `F, G : D → E` be double functors, `α : F ⇒ G` a transformation
(`Cattrace.DoubleCategory.Transformation`), and `c : ∀ A, Companion (α.app A)` a family of
companion structures on the vertical components `α_A` (`Cattrace.DoubleCategory.Companion`). The
**hat cell** of `α` at a horizontal 1-cell `M : A ⇸ B` for the family `c` is Shulman's
(eq:oplax-2cell) (lines 1357-1366), with the unitors his strict convention suppresses written out:

`hatCell α c M := l⁻¹` then `(η_A ⊙ₘ (α_M ⊙ₘ ε_B))` then `(1_{ĉ_A} ⊙ₘ r)`,

a globular square `F M ⊙ ĉ_B → ĉ_A ⊙ G M` (diagrammatic order; Mathlib's direction
`F.map M ≫ app B ⟶ app A ≫ G.map M` of an oplax or strong transformation): `η_A : U_{F A} → ĉ_A` is
over `(𝟙, α_A)`, `α_M : F M → G M` over `(α_A, α_B)` and `ε_B : ĉ_B → U_{G B}` over `(α_B, 𝟙)`, so their
horizontal composite is a globular square `U_{F A} ⊙ (F M ⊙ ĉ_B) → ĉ_A ⊙ (G M ⊙ U_{G B})`, which the
left unitor of `F M ⊙ ĉ_B` and the right unitor of `G M` (whiskered by `ĉ_A`) bring to the stated
boundary. These are the 2-cells of the oplax transformation `α̂ : H(F) ⇒ H(G)` of Shulman's
Theorem 4.6 (node `shulman_symmetric_4_6`), which is not needed here.

**Theorem** (`Transformation.hat_theta_modification_eq`). For ANY two families `c`, `c'` of
companion structures on the components of the same `α` — not necessarily cut from two global choice
systems of companions on `E`, and with no invertibility of `α` — and `θ_A := θ_{c_A, c'_A}` the
canonical isomorphism of Lemma 3.8 (`Companion.thetaHom`, module `Cattrace.DoubleCategory.Theta`),
the modification equation (eq:modif-ax) holds at every `M : A ⇸ B`:

`(1_{F M} ⊙ₘ θ_B)` then `hatCell α c' M = hatCell α c M` then `(θ_A ⊙ₘ 1_{G M})`,

as globular squares `F M ⊙ ĉ_B → ĉ'_A ⊙ G M`. In the language of the horizontal bicategory `H(E)`
(`Cattrace.DoubleCategory.Horizontal`, whose `M ◁ η` is `1_M ⊙ₘ η` and `η ▷ N` is `η ⊙ₘ 1_N`) this is
`F M ◁ θ_B ≫ hatCell c' M = hatCell c M ≫ θ_A ▷ G M`, Mathlib's `Modification.naturality` for the
family `(θ_A)_A` (`hat_theta_modification_eq'`). Consequently, whenever the hat cells are the 2-cells of
oplax (or strong) transformations `α̂, α̂' : H(F) ⇒ H(G)`, the family `θ_α := (θ_A)_A` is an invertible
modification `α̂ ≅ α̂'` (Mathlib `Oplax.OplaxTrans.Modification`, `StrongTrans.isoMk`; the components
are invertible by `Companion.theta`); the pseudofunctors `H(F)` are not in the library yet, so this
consequence is a remark, not a declaration.

## The proof (the node's steps, in the weak setting)

Two identities of `θ`, each one use of (C1) `Companion.vcomp_eq` (the first equation (3.2)), the
interchange law and a unitor naturality, with `l_U = r_U` (`leftUnitor_unit_eq_rightUnitor_unit`):

* (θa) `Companion.η_vcomp_thetaHom_eq`: `η` then `θ_{c,c'} = η'`, as squares `U_A → ĉ'` over `(𝟙, f)`
  — from `η_vcomp_thetaHom` of `Theta` (`η` then `θ = l_U⁻¹` then `(η' ⊙ₘ U_f)` then `r_{ĉ'}`, which used
  (C1) for `c`) and the naturality of `r` at `η'`.
* (θb) `Companion.thetaHom_vcomp_ε_eq`: `θ_{c,c'}` then `ε' = ε`, as squares `ĉ → U_B` over `(f, 𝟙)`
  — from `thetaHom_vcomp_ε` of `Theta` ((C1) for `c'`) and the naturality of `l` at `ε`.

Then both sides of the modification equation are brought to the common square
`l⁻¹` then `(η'_A ⊙ₘ (α_M ⊙ₘ ε_B))` then `(1_{ĉ'_A} ⊙ₘ r)` (the node: "both sides equal `η'_A ⊙ α_M ⊙ ε_B`
conjugated by unitors"): on the left, the naturality of `l` at the globular square `1_{F M} ⊙ₘ θ_B`
moves it past `l⁻¹`, the interchange law (twice, through the nested horizontal composite) puts it
in the column of `η'_A`, `α_M`, `ε'_B`, and (θb) at `B` — Shulman's "(3.2) for `α̂'_B`" — turns
`θ_B` then `ε'_B` into `ε_B`; on the right, the interchange law puts `θ_A ⊙ₘ 1` in the column of `η_A`,
and (θa) at `A` — "(3.2) for `α̂_A`" — turns `η_A` then `θ_A` into `η'_A`. Neither (C2), nor the
invertibility of `α`, nor any relation between the structures at different objects is used.

Misprint in the source: in the right pasting of the displayed equation (line 1522) the top
1-cell of the `η'_B` square is written `U_{FA}`; it is `U_{FB}` (`η'_B : U_{FB} → α̂'_B` over `(1, α_B)`).

Conventions are those of `Cattrace.DoubleCategory.Basic`: `vcomp α β hf hg` is "`α` then `β`" over
the boundary named by the proofs `hf`, `hg`; `gcomp` the same for globular squares; `α ⊙ₘ β` the
horizontal composite of squares and `M ⊙ N` of 1-cells, both in diagrammatic order (Shulman's
`β ⊙ α`, `N ⊙ M`).
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

section ThetaIdentities

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]

namespace Companion

variable {A B : D₀} {f : A ⟶ B}

/-- (θa): `η` then `θ_{c,c'}` is `η'`, as squares `U_A → ĉ'` over `(𝟙 A, f)` — the first of
Shulman's "two applications of (3.2)" in the proof of Lemma 4.8 (line 1535), in the form the
modification equation uses. From `η_vcomp_thetaHom` (`Theta`: `η` then `θ = l_{U_A}⁻¹` then
`(η' ⊙ₘ U_f)` then `r_{ĉ'}`, by the interchange law and (C1) for `c`), the naturality of `r` at `η'`
(`(η' ⊙ₘ U_f)` then `r_{ĉ'} = r_{U_A}` then `η'`) and `l_{U_A} = r_{U_A}`. -/
theorem η_vcomp_thetaHom_eq (c c' : Companion f) :
    vcomp c.η (thetaHom c c') (Category.id_comp (𝟙 A)) (Category.comp_id f) = c'.η := by
  rw [η_vcomp_thetaHom,
    vcomp_assoc (leftUnitor (unit A)).inv (hcompSq c'.η (unitSq f)) (rightUnitor c'.hat).hom
      (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.comp_id (𝟙 A)) (Category.comp_id f)
      (Category.comp_id (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp f),
    rightUnitor_naturality c'.η, ← leftUnitor_unit_eq_rightUnitor_unit,
    (leftUnitor (unit A)).inv_vcomp_hom_vcomp]

/-- (θb): `θ_{c,c'}` then `ε'` is `ε`, as squares `ĉ → U_B` over `(f, 𝟙 B)` — the second of Shulman's
"two applications of (3.2)" (line 1536). From `thetaHom_vcomp_ε` (`Theta`: `θ` then `ε' = l_{ĉ}⁻¹`
then `(U_f ⊙ₘ ε)` then `r_{U_B}`, by the interchange law and (C1) for `c'`), `r_{U_B} = l_{U_B}` and the
naturality of `l` at `ε` (`(U_f ⊙ₘ ε)` then `l_{U_B} = l_{ĉ}` then `ε`). -/
theorem thetaHom_vcomp_ε_eq (c c' : Companion f) :
    vcomp (thetaHom c c') c'.ε (Category.id_comp f) (Category.comp_id (𝟙 B)) = c.ε := by
  rw [thetaHom_vcomp_ε,
    vcomp_assoc (leftUnitor c.hat).inv (hcompSq (unitSq f) c.ε) (rightUnitor (unit B)).hom
      (Category.id_comp f) (Category.id_comp (𝟙 B)) (Category.comp_id f) (Category.comp_id (𝟙 B))
      (Category.comp_id f) (Category.comp_id (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 B)),
    ← leftUnitor_unit_eq_rightUnitor_unit, leftUnitor_naturality c.ε,
    (leftUnitor c.hat).inv_vcomp_hom_vcomp]

end Companion

end ThetaIdentities

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

namespace Transformation

variable {F G : DoubleFunctor D₀ E₀} (α : Transformation F G)

/-- The **hat cell** of a transformation `α : F ⇒ G` at a horizontal 1-cell `M : A ⇸ B`, for a family
`c` of companion structures on the components `α_A` (Shulman's (eq:oplax-2cell), lines 1357-1366,
the 2-cell `α̂_M` of the oplax transformation `α̂` of Theorem 4.6, with the unitors written out):
`l⁻¹` then `(η_A ⊙ₘ (α_M ⊙ₘ ε_B))` then `(1_{ĉ_A} ⊙ₘ r)`, a globular square `F M ⊙ ĉ_B → ĉ_A ⊙ G M`,
where `η_A ⊙ₘ (α_M ⊙ₘ ε_B) : U_{F A} ⊙ (F M ⊙ ĉ_B) → ĉ_A ⊙ (G M ⊙ U_{G B})` is the horizontal composite
of `η_A` (over `(𝟙, α_A)`), `α_M` (over `(α_A, α_B)`) and `ε_B` (over `(α_B, 𝟙)`), `l` the left unitor of
`F M ⊙ ĉ_B` and `r` the right unitor of `G M`. -/
def hatCell (c : ∀ A, Companion (α.app A)) {A B : D₀} (M : Hor A B) :
    Sq (𝟙 (F.obj A)) (𝟙 (G.obj B)) (F.mapHor M ⊙ (c B).hat) ((c A).hat ⊙ G.mapHor M) :=
  gcomp (leftUnitor (F.mapHor M ⊙ (c B).hat)).inv
    (gcomp (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε))
      (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).hom))

/-- Shulman, Lemma 4.8, the modification clause (lines 1502-1536), for any two families `c`, `c'`
of companion structures on the components of `α` (DAG node `lem_hat_change_of_companions`): with
`θ_A := θ_{c_A, c'_A}` (`Companion.thetaHom`), `(1_{F M} ⊙ₘ θ_B)` then `hatCell c' M` equals
`hatCell c M` then `(θ_A ⊙ₘ 1_{G M})`, as globular squares `F M ⊙ ĉ_B → ĉ'_A ⊙ G M` — the
modification axiom (eq:modif-ax) for the family `(θ_A)_A` between the hats built from `c` and from
`c'`, "two applications of (3.2), one for `α̂_A` and one for `α̂'_B`" (`Companion.η_vcomp_thetaHom_eq`
at `A`, `Companion.thetaHom_vcomp_ε_eq` at `B`). Both sides are brought to `l⁻¹` then
`(η'_A ⊙ₘ (α_M ⊙ₘ ε_B))` then `(1_{ĉ'_A} ⊙ₘ r)` by the naturality of `l`, the interchange law and the two
identities. No invertibility of `α`, no (C2), no global system of choices is used. -/
theorem hat_theta_modification_eq (c c' : ∀ A, Companion (α.app A)) {A B : D₀} (M : Hor A B) :
    gcomp (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B))) (α.hatCell c' M) =
      gcomp (α.hatCell c M) (hcompSq (Companion.thetaHom (c A) (c' A)) (idSq (G.mapHor M))) := by
  -- (L1) the naturality of `l` at the globular square `1_{F M} ⊙ₘ θ_B`, solved for `l⁻¹`.
  have hL : gcomp (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B)))
        (leftUnitor (F.mapHor M ⊙ (c' B).hat)).inv =
      gcomp (leftUnitor (F.mapHor M ⊙ (c B).hat)).inv
        (hcompSq (idSq (unit (F.obj A)))
          (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B)))) := by
    have h1 := leftUnitor_naturality_g (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B)))
    rw [unitSq_id] at h1
    exact ((leftUnitor (F.mapHor M ⊙ (c B).hat)).inv_vcomp_eq_vcomp_inv
      (leftUnitor (F.mapHor M ⊙ (c' B).hat)) h1).symm
  -- (L2) the interchange law puts `1_{F M} ⊙ₘ θ_B` into the columns of `η'_A`, `α_M`, `ε'_B`; (θb) at `B`.
  have hL2 : gcomp (hcompSq (idSq (unit (F.obj A)))
          (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B))))
        (hcompSq (c' A).η (hcompSq (α.sq M) (c' B).ε)) =
      hcompSq (c' A).η (hcompSq (α.sq M) (c B).ε) := by
    rw [← hcompSq_vcomp_gcomp (idSq (unit (F.obj A)))
        (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B))) (c' A).η
        (hcompSq (α.sq M) (c' B).ε) (Category.id_comp (α.app A)),
      id_vcomp,
      ← hcompSq_vcomp (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B)) (α.sq M) (c' B).ε
        (Category.id_comp (α.app A)) (Category.id_comp (α.app B)) (Category.id_comp (𝟙 (G.obj B))),
      id_vcomp, Companion.thetaHom_vcomp_ε_eq]
  -- (R1) `(1_{ĉ_A} ⊙ₘ r)` then `(θ_A ⊙ₘ 1_{G M}) = θ_A ⊙ₘ r = (θ_A ⊙ₘ 1)` then `(1_{ĉ'_A} ⊙ₘ r)`.
  have hR1 : gcomp (hcompSq (idSq (c A).hat) (rightUnitor (G.mapHor M)).hom)
        (hcompSq (Companion.thetaHom (c A) (c' A)) (idSq (G.mapHor M))) =
      gcomp (hcompSq (Companion.thetaHom (c A) (c' A)) (idSq (G.mapHor M ⊙ unit (G.obj B))))
        (hcompSq (idSq (c' A).hat) (rightUnitor (G.mapHor M)).hom) := by
    rw [← hcompSq_gcomp, id_gcomp, gcomp_id, hcompSq_eq_gcomp_hcompSq_idSq]
  -- (R2) the interchange law puts `θ_A ⊙ₘ 1` into the column of `η_A`; (θa) at `A`.
  have hR2 : gcomp (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε))
        (hcompSq (Companion.thetaHom (c A) (c' A)) (idSq (G.mapHor M ⊙ unit (G.obj B)))) =
      hcompSq (c' A).η (hcompSq (α.sq M) (c B).ε) := by
    rw [← hcompSq_vcomp_gcomp (c A).η (hcompSq (α.sq M) (c B).ε)
        (Companion.thetaHom (c A) (c' A)) (idSq (G.mapHor M ⊙ unit (G.obj B)))
        (Category.comp_id (α.app A)),
      Companion.η_vcomp_thetaHom_eq, vcomp_id]
  -- Assemble: both sides are `l⁻¹` then `(η'_A ⊙ₘ (α_M ⊙ₘ ε_B))` then `(1_{ĉ'_A} ⊙ₘ r)`.
  unfold hatCell
  simp only [gcomp_assoc]
  rw [← gcomp_assoc (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B))), hL,
    gcomp_assoc,
    ← gcomp_assoc (hcompSq (idSq (unit (F.obj A)))
      (hcompSq (idSq (F.mapHor M)) (Companion.thetaHom (c B) (c' B)))), hL2,
    hR1, ← gcomp_assoc (hcompSq (c A).η (hcompSq (α.sq M) (c B).ε)), hR2]

/-- `hat_theta_modification_eq` in the language of the horizontal bicategory `H(E)`
(`Cattrace.DoubleCategory.Horizontal`): `F M ◁ θ_B ≫ hatCell c' M = hatCell c M ≫ θ_A ▷ G M`, the
shape of Mathlib's `Modification.naturality` for the family `(θ_A)_A`. -/
theorem hat_theta_modification_eq' (c c' : ∀ A, Companion (α.app A)) {A B : D₀} (M : Hor A B) :
    Bicategory.whiskerLeft (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨F.obj B⟩) (c := ⟨G.obj B⟩)
        (F.mapHor M) (Companion.thetaHom (c B) (c' B)) ≫ α.hatCell c' M =
      α.hatCell c M ≫ Bicategory.whiskerRight (B := Horizontal E₀) (a := ⟨F.obj A⟩) (b := ⟨G.obj A⟩)
        (c := ⟨G.obj B⟩) (Companion.thetaHom (c A) (c' A)) (G.mapHor M) :=
  α.hat_theta_modification_eq c c' M

end Transformation

end Cattrace.DoubleCategory
