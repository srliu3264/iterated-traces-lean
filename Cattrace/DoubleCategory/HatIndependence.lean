import Cattrace.DoubleCategory.Hat
import Cattrace.DoubleCategory.ConjointTheta
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Core

/-!
# Independence of the hat from the choices of companions and conjoints

DAG node `shulman_symmetric_4_8`: Shulman, *Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), Lemma 4.8
(`thm:h-locfr-uniq`, statement lines 1492-1501, proof lines 1503-1546: the displayed modification
equation 1508-1534, "two applications of (3.2), one for `α̂_A` and one for `α̂'_B`" 1535-1536, "The mate
of `θ` is, of course, uniquely determined" 1536-1537, the pseudonaturality axioms 1537-1546). Two
systems of choices of companions and conjoints on a fibrant double category `E` give two functors
`H, H'` from the double functors `D → E` with their invertible transformations to the bicategory of
pseudofunctors `H(D) → H(E)` (Theorem 4.6, `Cattrace.DoubleCategory.Hat`), and the canonical
isomorphisms `θ` of Lemma 3.8 fit together into a pseudonatural adjoint equivalence `H ≃ H'`, the
identity on objects.

## What is stated

* (A) `Transformation.hatThetaModification e c c' : hatOf e c ≅ hatOf e c'`: for an invertible
  transformation `e : F ≅ G` and ANY two families `c`, `c'` of companion structures on its components,
  the `θ_A := θ_{ĉ_A, ĉ'_A}` form an invertible modification between the hats built from them (the
  node's (A), `lem_hat_change_of_companions`). Its modification axiom is the landed theorem
  `Transformation.hat_theta_modification_eq'` (`Cattrace.DoubleCategory.HatChangeOfCompanions`), so the
  isomorphism is PROVED here, not postponed. Shulman's two global systems are the special case
  `hatTheta 𝒸₁ 𝒸₂ e : hat[𝒸₁] e ≅ hat[𝒸₂] e`, the two systems being two instances `𝒸₁ 𝒸₂ : Fibrant E₀`
  passed explicitly (a class has one implicit instance at a time). For a non-invertible `α` the
  statement (A) is the landed cell equation itself (there is no oplax hat in the library; the node's
  REMARK form is not formalized).
* (A') `checkThetaModification e k k' : checkOf e k ≅ checkOf e k'` for two families of conjoint
  structures, with components the conjoint `θ`'s (`Conjoint.thetaHom`, `lem_theta_conjoint`;
  `checkThetaModification_hom_app`), and the mate clause `Companion.conjugateEquiv_thetaHom`: the mate
  of `θ_{ĉ,ĉ'}` under the adjunctions `ĉ' ⊣ ǩ'`, `ĉ ⊣ ǩ` of Lemma 3.21 (`Companion.adj`, Mathlib's
  `Bicategory.conjugateEquiv`) is the conjoint `θ'_{ǩ',ǩ} = (θ'_{ǩ,ǩ'})⁻¹`. The "lax transformations
  `α̌`" of the node are, in this library, the checks of Theorem 4.6 (ii): pseudonatural transformations
  whose naturality isomorphisms are Shulman's lax 2-cells reversed. Shulman's bicategory `Conj` of
  conjunctional transformations is not a node and not formalized.
* (B) `hatPseudofunctor 𝒸 : Pseudofunctor (LocallyDiscrete (Core (DoubleFunctor D₀ E₀)))
  (Pseudofunctor (Horizontal D₀) (Horizontal E₀))`: the functor `H` of Theorem 4.6 as a pseudofunctor
  from the locally discrete bicategory on the groupoid `Dbl(D, E)_iso = Core (DoubleFunctor D₀ E₀)` of
  double functors and invertible transformations (Mathlib `pseudofunctorOfIsLocallyDiscrete`,
  `LocallyDiscrete`, `Core`), with `map e := hat e`, `mapId := hatId`, `mapComp := hatComp`, and the
  associativity axiom `hatPseudofunctor_assoc` derived from Theorem 4.6 (iv) (`hatComp_assoc`) and the two
  unit axioms being Theorem 4.6 (iv)'s `hatComp_id_left`, `hatComp_id_right` verbatim (stated there in
  exactly the constructor's shape; `land.sh` refuses a restatement, so they are cited, not repeated).
  Then `hatIndepTrans 𝒸₁ 𝒸₂ : hatPseudofunctor 𝒸₁ ⟶ hatPseudofunctor 𝒸₂` (Shulman's `Φ`, the identity
  on objects, with 2-cell components `ρ` then `θ_α` then `λ⁻¹`), `Ψ := hatIndepTrans 𝒸₂ 𝒸₁`, the unit and
  counit `hatIndepUnit`, `hatIndepCounit` (the unitors `1 ≅ 1 ⊙ 1` componentwise) and the pseudonatural
  adjoint equivalence `hatIndependence 𝒸₁ 𝒸₂ : Cattrace.Pseudofunctor.AdjEquiv (hatPseudofunctor 𝒸₁)
  (hatPseudofunctor 𝒸₂)`.

## The `sorry` theorems (each carries the node's step)

None: this module has no `sorry`. The seven theorems that were named `sorry`s in its stage-2 version are
proved: `Companion.conjugateEquiv_thetaHom` (step 3: the mate of `θ` is the mate of `1_{ĉ'}` between
`ĉ' ⊣ ǩ'` and `ĉ' ⊣ ǩ`, by (θa) and its conjoint form (θa'), which the right triangle of `ĉ' ⊣ ǩ'`
reduces to `θ'_{ǩ',ǩ}`); `hatIndepTrans_naturality_naturality` (step 5, vacuous);
`hatIndepTrans_naturality_id` (step 6) and `hatIndepTrans_naturality_comp` (step 7), componentwise in
`H(E)` from Lemmas 3.11 and 3.14 and the coherence of `H(E)`; `hatIndepUnit_naturality`,
`hatIndepCounit_naturality`, `hatIndependence_left_triangle` (step 8), componentwise by the coherence of
`H(E)`. The associativity axiom of `hatPseudofunctor` is proved from Theorem 4.6's `hatComp_assoc` by
cancelling the two invertible factors, and its unit axioms are `hatComp_id_left`, `hatComp_id_right`
themselves, so the pseudofunctor inherits whatever `sorry` remains among those three theorems (stage 3 of
`shulman_symmetric_4_6`, `Cattrace.DoubleCategory.Hat`; at this writing `hatComp_assoc` alone) and adds
none: `#print axioms` of a declaration built on `hatPseudofunctor` shows `sorryAx` for that reason alone.

## LEAN SHAPE (for `shulman_symmetric_5_1`, `lem_hat_coherence`)

(a) Two systems of choices are two explicit instance arguments `(𝒸₁ 𝒸₂ : Fibrant E₀)`; `hat[𝒸] e` is
written `letI := 𝒸; hat e` (or `hatOf e (fun A => 𝒸.companion _)`, which it is by `rfl`). (b) The
source of `hatPseudofunctor` is `LocallyDiscrete (Core (DoubleFunctor D₀ E₀))`: an object `X` is
`⟨⟨F⟩⟩` with `X.as.of = F`, a 1-cell `f : X ⟶ Y` has `f.as.iso : F ≅ G`, `(f ≫ g).as.iso = f.as.iso ≪≫
g.as.iso` and `(𝟙 X).as.iso = Iso.refl F` by `rfl`; its 2-cells are equalities, so `map₂` is an
`eqToHom`. (c) The mate clause is a statement per component in `H(E)` (`Bicategory.conjugateEquiv`
between the adjunctions `Companion.adj`), not a modification.

Conventions as in `Cattrace.DoubleCategory.Hat`: `open scoped Pseudofunctor.StrongTrans` for the
bicategories of pseudofunctors; diagrammatic order; Mathlib's directions.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

/-! ### (A') the mate clause, per component -/

namespace Companion

variable {A B : E₀} {f : A ⟶ B}

/-- **Shulman, Lemma 4.8, the mate** ("The mate of `θ` is, of course, uniquely determined", line
1536; the node's (A') and step 3). For two companions `c, c'` and two conjoints `k, k'` of one vertical
`f : A ⟶ B`, the mate of `θ_{ĉ,ĉ'} : ĉ → ĉ'` under the adjunctions `ĉ' ⊣ ǩ'` and `ĉ ⊣ ǩ` of Lemma 3.21
(`Companion.adj`; Mathlib `Bicategory.conjugateEquiv (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) : (l₂ ⟶ l₁) ≃
(r₁ ⟶ r₂)`) is the conjoint `θ'_{ǩ',ǩ} : ǩ' → ǩ` (`Conjoint.thetaHom k' k`, `lem_theta_conjoint`), the
inverse of `θ'_{ǩ,ǩ'}` (`Conjoint.thetaHom_trans`, `thetaHom_self`).

**Proof** (the node's step 3). The adjunction `ĉ ⊣ ǩ` has unit `η ⊙ₘ η'` and counit `ε' ⊙ₘ ε` up to
unitors (`Companion.adjUnit`, `adjCounit`), and `ĉ' ⊣ ǩ'` likewise with primes. The mate is the
composite `ǩ' ≅ ǩ' ⊙ U_A → ǩ' ⊙ ĉ ⊙ ǩ → ǩ' ⊙ ĉ' ⊙ ǩ → U_B ⊙ ǩ ≅ ǩ`, i.e. `[1 ⊙ₘ (η ⊙ₘ η')]` then
`[1 ⊙ₘ θ ⊙ₘ 1]` then `[(ε'' ⊙ₘ ε') ⊙ₘ 1]` (with `ε''` the counit square of `ǩ'`). Expanding `θ = η'_{c'} ⊙ₘ ε_c`
(with its unitors) gives a three-row, four-column grid of squares; by the interchange law it is the
horizontal composite of the column composites: column 1 (`1` then `1` then `ε''`) `= ε''`; column 2
(`1_{U_A}` then `η_{c'}` then `ε_{c'}`) `= U_f` by (C1) for `ĉ'`; column 3 (`η_c` then `ε_c` then `1_{U_B}`) `= U_f` by
(C1) for `ĉ`; column 4 (`η'_k` then `1` then `1`) `= η'_k`. So the mate is `ε'' ⊙ₘ U_f ⊙ₘ U_f ⊙ₘ η'_k = ε'' ⊙ₘ η'_k`
up to unitors, which is `θ'_{ǩ',ǩ}` by the formula of `Conjoint.thetaHom` (`r⁻¹` then `(ε' ⊙ₘ η'')` then
`l`). In Lean the grid is not pasted: by the interchange law (`hcompSq_vcomp_gcomp`) and (θa)
(`η_vcomp_thetaHom_eq`), the unit of `ĉ ⊣ ǩ` followed by `θ ▷ ǩ` is the unit of `ĉ' ⊣ ǩ`, and by the
conjoint form (θa') of `Conjoint.η'_vcomp_thetaHom` that unit is the unit of `ĉ' ⊣ ǩ'` followed by
`ĉ' ◁ θ'_{ǩ',ǩ}`; so the mate of `θ` is the mate of `1_{ĉ'}` conjugated by `θ'_{ǩ',ǩ}`, and the right
triangle of `ĉ' ⊣ ǩ'` (`adj_right_triangle_sq`) with the naturality of `l` leaves `θ'_{ǩ',ǩ}`. -/
theorem conjugateEquiv_thetaHom (c c' : Companion f) (k k' : Conjoint f) :
    Bicategory.conjugateEquiv (Companion.adj c' k') (Companion.adj c k) (Companion.thetaHom c c') =
      Conjoint.thetaHom k' k := by
  -- (θa'), the conjoint form of `η_vcomp_thetaHom_eq`: `η'_{k'}` then `θ'_{k',k}` is `η'_k`, from the
  -- rearrangement `Conjoint.η'_vcomp_thetaHom`, the naturality of `l` at `η'_k` and `l_U = r_U`
  have hθa' : vcomp k'.η' (Conjoint.thetaHom k' k) (Category.comp_id f) (Category.id_comp (𝟙 A)) =
      k.η' := by
    rw [Conjoint.η'_vcomp_thetaHom,
      vcomp_assoc (rightUnitor (DoubleCategoryStruct.unit A)).inv (hcompSq (unitSq f) k.η') (leftUnitor k.check).hom
        (Category.id_comp f) (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.comp_id (𝟙 A))
        (Category.comp_id f) (Category.comp_id (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 A)),
      leftUnitor_naturality k.η', leftUnitor_unit_eq_rightUnitor_unit,
      (rightUnitor (DoubleCategoryStruct.unit A)).inv_vcomp_hom_vcomp]
  -- the unit of `ĉ ⊣ ǩ` followed by `θ ▷ ǩ` is the unit of `ĉ' ⊣ ǩ`: the interchange law and (θa)
  have hR2 : (adjUnit c k : 𝟙 (Horizontal.mk A) ⟶ c.hatH ≫ k.checkH) ≫
      thetaHom c c' ▷ k.checkH = adjUnit c' k := by
    show gcomp (gcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (c.η ⊙ₘ k.η')) (thetaHom c c' ⊙ₘ idSq k.check) =
      gcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (c'.η ⊙ₘ k.η')
    rw [gcomp_assoc, ← hcompSq_vcomp_gcomp c.η k.η' (thetaHom c c') (idSq k.check) (Category.comp_id f),
      η_vcomp_thetaHom_eq, vcomp_id]
  -- the unit of `ĉ' ⊣ ǩ'` followed by `ĉ' ◁ θ'_{k',k}` is the unit of `ĉ' ⊣ ǩ`: the interchange law and (θa')
  have hR4 : (adjUnit c' k' : 𝟙 (Horizontal.mk A) ⟶ c'.hatH ≫ k'.checkH) ≫
      c'.hatH ◁ Conjoint.thetaHom k' k = adjUnit c' k := by
    show gcomp (gcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (c'.η ⊙ₘ k'.η'))
        (idSq c'.hat ⊙ₘ Conjoint.thetaHom k' k) =
      gcomp (leftUnitor (DoubleCategoryStruct.unit A)).inv (c'.η ⊙ₘ k.η')
    rw [gcomp_assoc, ← hcompSq_vcomp_gcomp c'.η k'.η' (idSq c'.hat) (Conjoint.thetaHom k' k)
      (Category.comp_id f), vcomp_id, hθa']
  -- the right triangle of `ĉ' ⊣ ǩ'`, with the coherence isomorphism of `rightZigzag` written out
  have hT : k'.checkH ◁ adjUnit c' k' ≫ (α_ k'.checkH c'.hatH k'.checkH).inv ≫
      adjCounit c' k' ▷ k'.checkH = (ρ_ k'.checkH).hom ≫ (λ_ k'.checkH).inv :=
    adj_right_triangle_sq c' k'
  -- the mate of `θ` is the mate of `1_{ĉ'}` between `ĉ' ⊣ ǩ'` and `ĉ' ⊣ ǩ`, which `θ'_{k',k}` reduces to
  -- the right triangle of `ĉ' ⊣ ǩ'` and the naturality of `l`
  rw [Bicategory.conjugateEquiv_apply', adj_unit, adj_counit, ← Bicategory.whiskerLeft_comp_assoc, hR2,
    ← hR4, Bicategory.whiskerLeft_comp_assoc, Bicategory.associator_inv_naturality_right_assoc,
    Bicategory.whisker_exchange_assoc, reassoc_of% hT]
  simp

end Companion

namespace Transformation

variable {F G K L : DoubleFunctor D₀ E₀}

/-! ### (A) the change of companion structures -/

/-- **Shulman, Lemma 4.8 (A)** (`lem_hat_change_of_companions` packaged as an invertible modification;
the node's step 1). For an invertible transformation `e : F ≅ G` and ANY two families `c`, `c'` of
companion structures on its components `α_A = e.hom.app A`, the canonical isomorphisms
`θ_A := θ_{ĉ_A, ĉ'_A}` of Lemma 3.8 (`Companion.theta`) form an invertible modification
`θ_α : hatOf e c ≅ hatOf e c'` between the hats of Theorem 4.6 built from `c` and from `c'` — an
isomorphism of the hom-category of the bicategory of pseudofunctors `H(D) → H(E)`
(`Pseudofunctor.StrongTrans.isoMk`). The modification axiom `F M ◁ θ_B ≫ α̂'_M = α̂_M ≫ θ_A ▷ G M` is
the landed theorem `Transformation.hat_theta_modification_eq'`: "two applications of (3.2), one for
`α̂_A` and one for `α̂'_B`" (Shulman lines 1535-1536; (C1) of `def_companion` at `A` and at `B`). No
invertibility of `e` is used by the axiom; the packaging as a `StrongTrans` isomorphism is where `e`
enters (the hats are pseudonatural). -/
def hatThetaModification (e : F ≅ G) (c c' : ∀ A, Companion (e.hom.app A)) :
    hatOf e c ≅ hatOf e c' :=
  Pseudofunctor.StrongTrans.isoMk (fun a => (Companion.theta (c a.as) (c' a.as)).toIso)
    (fun M => e.hom.hat_theta_modification_eq' c c' M)

theorem hatThetaModification_hom_app (e : F ≅ G) (c c' : ∀ A, Companion (e.hom.app A))
    (a : Horizontal D₀) :
    (hatThetaModification e c c').hom.as.app a = Companion.thetaHom (c a.as) (c' a.as) :=
  rfl

theorem hatThetaModification_inv_app (e : F ≅ G) (c c' : ∀ A, Companion (e.hom.app A))
    (a : Horizontal D₀) :
    (hatThetaModification e c c').inv.as.app a = Companion.thetaHom (c' a.as) (c a.as) :=
  rfl

/-- Shulman's two global systems of choices (the node's (A), last sentence): for two instances
`𝒸₁ 𝒸₂ : Fibrant E₀` (passed explicitly: a class has one implicit instance at a time), the invertible
modification `θ_α : hat[𝒸₁] e ≅ hat[𝒸₂] e` between the hats of Theorem 4.6 formed with the chosen
companions of each system, with components `θ_{α̂_A, α̂'_A}`. -/
def hatTheta (𝒸₁ 𝒸₂ : Fibrant.{w₂, v₂', v₂, u₂} E₀) (e : F ≅ G) :
    (letI := 𝒸₁; hat e) ≅ (letI := 𝒸₂; hat e) :=
  hatThetaModification e (fun A => 𝒸₁.companion (e.hom.app A)) (fun A => 𝒸₂.companion (e.hom.app A))

/-! ### (A') the change of conjoint structures -/

/-- The companion structure of `α_A⁻¹` carried by a conjoint `ǩ_A` of `α_A` (the dual of Lemma 3.20,
`Conjoint.companionOfIso`), for an arbitrary family `k` of conjoint structures; `Transformation.c20 e`
of `Cattrace.DoubleCategory.Hat` is the case of the chosen conjoints. -/
def c20Of (e : F ≅ G) (k : ∀ A, Conjoint (e.hom.app A)) (A : D₀) : Companion (e.inv.app A) :=
  Conjoint.companionOfIso (appIso e A) (k A)

/-- The check of Theorem 4.6 (ii) built from an arbitrary family `k` of conjoint structures on the
components of `e`: the hat of `e⁻¹` in the structures `c20Of e k`; `Transformation.check e` is the
case of the chosen conjoints (`check_eq_checkOf`). -/
def checkOf (e : F ≅ G) (k : ∀ A, Conjoint (e.hom.app A)) :
    Horizontal.map G ⟶ Horizontal.map F :=
  hatOf e.symm (c20Of e k)

theorem check_eq_checkOf [Fibrant.{w₂, v₂', v₂, u₂} E₀] (e : F ≅ G) :
    check e = checkOf e (fun A => Fibrant.conjoint (e.hom.app A)) :=
  rfl

/-- **Shulman, Lemma 4.8 (A'), the dual** (the node's step 2): for two families `k`, `k'` of conjoint
structures on the components of `e`, the checks built from them are isomorphic by the invertible
modification whose components are the conjoint `θ`'s `θ'_{ǩ_A, ǩ'_A}` of Lemma 3.8 read in `E^{h·op}`
(`Conjoint.thetaHom`, `lem_theta_conjoint`): it is `hatThetaModification` for `e⁻¹` and the companion
structures `c20Of`, whose components are the companion `θ`'s of those structures, equal to the
conjoint `θ`'s by `Conjoint.thetaHom_eq_companion_thetaHom` (`checkThetaModification_hom_app`). "The
construction of `α̌` is dual, using conjoints" (line 1382); the two applications of (C1') for `ǩ_A`
and `ǩ'_B` are, through `Conjoint.companionOfIso`, the two applications of (C1) in
`hat_theta_modification_eq'`. -/
def checkThetaModification (e : F ≅ G) (k k' : ∀ A, Conjoint (e.hom.app A)) :
    checkOf e k ≅ checkOf e k' :=
  hatThetaModification e.symm (c20Of e k) (c20Of e k')

theorem checkThetaModification_hom_app (e : F ≅ G) (k k' : ∀ A, Conjoint (e.hom.app A))
    (a : Horizontal D₀) :
    (checkThetaModification e k k').hom.as.app a = Conjoint.thetaHom (k a.as) (k' a.as) :=
  (Conjoint.thetaHom_eq_companion_thetaHom (appIso e a.as) (k a.as) (k' a.as)).symm

/-! ### (B) `H` as a pseudofunctor from the locally discrete groupoid of invertible transformations -/

section Pseudofunctor

variable [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-- The associativity axiom of `H` in the shape of Mathlib's `pseudofunctorOfIsLocallyDiscrete`
(`map₂_associator`), from Theorem 4.6 (iv) (`Transformation.hatComp_assoc`) by cancelling the two
invertible factors `hat e ◁ (hatComp e' e'').hom` and `(hatComp e (e' ≪≫ e'')).hom`. -/
theorem hatPseudofunctor_assoc (e : F ≅ G) (e' : G ≅ K) (e'' : K ≅ L) :
    (hatComp (e ≪≫ e') e'').hom ≫ (hatComp e e').hom ▷ hat e'' ≫
        (α_ (hat e) (hat e') (hat e'')).hom ≫ hat e ◁ (hatComp e' e'').inv ≫
        (hatComp e (e' ≪≫ e'')).inv =
      eqToHom (congrArg (hat (F := F) (G := L)) (Iso.trans_assoc e e' e'')) := by
  rw [reassoc_of% (hatComp_assoc e e' e''), ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
    Bicategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

end Pseudofunctor

/-- **Shulman, Theorem 4.6 (iv) / Lemma 4.8 (B), the functor `H`.** For a system of choices
`𝒸 : Fibrant E₀`, the pseudofunctor `H : Dbl(D, E)_iso → Bicat_ps(H(D), H(E))` from the locally
discrete bicategory on the groupoid `Core (DoubleFunctor D₀ E₀)` of double functors and invertible
transformations (Mathlib `LocallyDiscrete`, `Core`, `pseudofunctorOfIsLocallyDiscrete`) to the
bicategory of pseudofunctors `H(D) → H(E)`: `F ↦ H(F)` (`Horizontal.map`), `e ↦ ê` (`hat`), unit
constraint `i^F = hatId F`, composition constraint `m^{e,e'} = hatComp e e'`; the axioms are
`hatPseudofunctor_assoc`, `hatComp_id_left`, `hatComp_id_right`, and `map₂` of the (identity) 2-cells of the
source is an `eqToHom`. The system of choices is an explicit argument (the node's "two sets of
choices"). -/
def hatPseudofunctor (𝒸 : Fibrant.{w₂, v₂', v₂, u₂} E₀) :
    Pseudofunctor (LocallyDiscrete (Core (DoubleFunctor D₀ E₀)))
      (Pseudofunctor (Horizontal D₀) (Horizontal E₀)) :=
  letI := 𝒸
  pseudofunctorOfIsLocallyDiscrete (fun X => Horizontal.map X.as.of) (fun f => hat f.as.iso)
    (fun X => hatId X.as.of) (fun f g => hatComp f.as.iso g.as.iso)
    (fun f g h => hatPseudofunctor_assoc f.as.iso g.as.iso h.as.iso)
    (fun f => hatComp_id_left f.as.iso)
    (fun f => hatComp_id_right f.as.iso)

section Independence

variable (𝒸₁ 𝒸₂ : Fibrant.{w₂, v₂', v₂, u₂} E₀)

@[simp] theorem hatPseudofunctor_obj (X : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₁).obj X = Horizontal.map X.as.of := rfl

theorem hatPseudofunctor_map {X Y : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))} (f : X ⟶ Y) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₁).map f = (letI := 𝒸₁; hat f.as.iso) := rfl

/-- The 1-cell component `Φ_F := 1_{H(F)}` of Shulman's `Φ : H ⇒ H'` (the node's step 4): `H` and `H'`
agree on the double functors (`Horizontal.map` does not use the choices), so `Φ` is the identity on
objects. -/
def hatIndepApp (X : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₁).obj X ⟶ (hatPseudofunctor (D₀ := D₀) 𝒸₂).obj X :=
  𝟙 (Horizontal.map X.as.of)

/-- The 2-cell component `Φ_α := ρ_{α̂}` then `θ_α` then `λ_{α̂'}⁻¹ : α̂ ⊙ 1 ⇒ 1 ⊙ α̂'` of Shulman's `Φ`
(the node's step 4), with `θ_α = hatTheta 𝒸₁ 𝒸₂ e` and the unitors of the bicategory of pseudofunctors
(componentwise those of `H(E)`). Its component at `A` is `r_{α̂_A}` then `θ_{α̂_A, α̂'_A}` then `l_{α̂'_A}⁻¹`, a
`θ` between the composite companion structures of `α_A = 1 ∘ α_A = α_A ∘ 1` (Lemmas 3.12, 3.13, 3.15,
3.11). -/
def hatIndepNaturality {X Y : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))} (f : X ⟶ Y) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₁).map f ≫ hatIndepApp 𝒸₁ 𝒸₂ Y ≅
      hatIndepApp 𝒸₁ 𝒸₂ X ≫ (hatPseudofunctor (D₀ := D₀) 𝒸₂).map f :=
  ρ_ ((hatPseudofunctor (D₀ := D₀) 𝒸₁).map f) ≪≫ hatTheta 𝒸₁ 𝒸₂ f.as.iso ≪≫
    (λ_ ((hatPseudofunctor (D₀ := D₀) 𝒸₂).map f)).symm

/-- (B), naturality of `Φ` in 2-cells (Mathlib `StrongTrans.naturality_naturality`; Shulman's
(eq:laxtransf-nat); the node's step 5): vacuous, "since `Dbl(D, E)` has no nonidentity 2-cells" (line
1542). **Proof.** A 2-cell `η : f ⟶ g` of the locally discrete source forces `f = g`
(`LocallyDiscrete.eq_of_hom`) and is the identity (`Subsingleton (f ⟶ g)`); `H` and `H'` send it to
`eqToHom rfl = 𝟙` (`pseudofunctorOfIsLocallyDiscrete`'s `map₂`), so both sides are `Φ_f` after
`Category.id_comp`, `whiskerLeft_id`, `whiskerRight_id`. -/
theorem hatIndepTrans_naturality_naturality {X Y : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))}
    {f g : X ⟶ Y} (η : f ⟶ g) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₁).map₂ η ▷ hatIndepApp 𝒸₁ 𝒸₂ Y ≫ (hatIndepNaturality 𝒸₁ 𝒸₂ g).hom =
      (hatIndepNaturality 𝒸₁ 𝒸₂ f).hom ≫ hatIndepApp 𝒸₁ 𝒸₂ X ◁ (hatPseudofunctor (D₀ := D₀) 𝒸₂).map₂ η := by
  -- the source is locally discrete: `η` forces `f = g` and is the identity 2-cell
  obtain rfl := obj_ext_of_isDiscrete η
  obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
  simp only [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]

/-- (B), the unit axiom of `Φ` (Mathlib `StrongTrans.naturality_id`; the first equation of Shulman's
(eq:laxtransf-ax); the node's step 6): `Φ_{1_F}` then `(1 ◁ H'.mapId_F) = (H.mapId_F ▷ 1)` then `λ` then
`ρ⁻¹`, with `H.mapId_F = i^F = θ_{(1_F)^, 1_{H(F)}}` (`hatId` for `𝒸₁`) and `H'.mapId_F` the same for `𝒸₂`.

**Proof.** Both sides are modifications `(1_F)^ ⊙ 1_{H(F)} ⇒ 1_{H(F)} ⊙ 1_{H(F)}`; the component of each at
`A` is a vertical composite of `θ`'s (the constraints `i^F_A`, `i'^F_A` and `θ_A`) whiskered by `U_{F A}`
(`θ`'s by Lemma 3.14 with 3.10) and of unitors (`θ`'s by Lemma 3.15), hence by Lemma 3.11 a `θ` from the
composite structure of `(1_F)^_A ⊙ U_{F A}` to that of `U_{F A} ⊙ U_{F A}`, both companions of `1_{F A}`;
by the uniqueness of Lemma 3.8 (`Companion.theta_unique`) the two components agree, and modifications
with equal components are equal (`Pseudofunctor.StrongTrans.homCategory.ext`). -/
theorem hatIndepTrans_naturality_id (X : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))) :
    (hatIndepNaturality 𝒸₁ 𝒸₂ (𝟙 X)).hom ≫
        hatIndepApp 𝒸₁ 𝒸₂ X ◁ ((hatPseudofunctor (D₀ := D₀) 𝒸₂).mapId X).hom =
      ((hatPseudofunctor (D₀ := D₀) 𝒸₁).mapId X).hom ▷ hatIndepApp 𝒸₁ 𝒸₂ X ≫
        (λ_ (hatIndepApp 𝒸₁ 𝒸₂ X)).hom ≫ (ρ_ (hatIndepApp 𝒸₁ 𝒸₂ X)).inv := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  -- componentwise in `H(E)`: once `θ_{(1_F)^_A, (1_F)^'_A}` then `i'^F_A = i^F_A` (Lemma 3.11), the rest is
  -- the naturality of the unitors and `l_U = r_U`
  have key : ∀ {P : Horizontal E₀} {x₁ x₂ : P ⟶ P} (θ : x₁ ⟶ x₂) (i₁ : x₁ ⟶ 𝟙 P) (i₂ : x₂ ⟶ 𝟙 P),
      θ ≫ i₂ = i₁ →
      ((ρ_ x₁).hom ≫ θ ≫ (λ_ x₂).inv) ≫ 𝟙 P ◁ i₂ = i₁ ▷ 𝟙 P ≫ (λ_ (𝟙 P)).hom ≫ (ρ_ (𝟙 P)).inv := by
    intro P x₁ x₂ θ i₁ i₂ h
    rw [← h]
    simp
  exact key
    (Companion.thetaHom (𝒸₁.companion (𝟙 (X.as.of.obj a.as))) (𝒸₂.companion (𝟙 (X.as.of.obj a.as))))
    (Companion.thetaHom (𝒸₁.companion (𝟙 (X.as.of.obj a.as))) (Companion.unit (X.as.of.obj a.as)))
    (Companion.thetaHom (𝒸₂.companion (𝟙 (X.as.of.obj a.as))) (Companion.unit (X.as.of.obj a.as)))
    (Companion.thetaHom_trans _ _ _)

/-- (B), the composition axiom of `Φ` (Mathlib `StrongTrans.naturality_comp`; the second equation of
Shulman's (eq:laxtransf-ax); the node's step 7): `Φ_{βα}` then `(1 ◁ H'.mapComp_{α,β}) =
(H.mapComp_{α,β} ▷ 1)` then `a` then `(α̂ ◁ Φ_β)` then `a⁻¹` then `(Φ_α ▷ β̂')` then `a`, with
`H.mapComp_{α,β} = m^{α,β} = θ_{(βα)^, α̂ ⊙ β̂}` (`hatComp` for `𝒸₁`) and `H'.mapComp` the same for `𝒸₂`.

**Proof.** Componentwise at `A`: the associators of the bicategory of pseudofunctors are those of `H(E)`,
`θ`'s between the two iterated composite structures by `lem_theta_assoc`; whiskerings of `θ`'s by
companion 1-cells are `θ`'s (Lemma 3.14 with 3.10), unitors are `θ`'s (Lemma 3.15), vertical composites
of `θ`'s are `θ`'s (Lemma 3.11); so each side is a `θ` from the composite structure of `(βα)^_A ⊙ U_{K A}`
to that of `U_{F A} ⊙ (α̂'_A ⊙ β̂'_A)`, both companions of `β_A ∘ α_A`, and the two agree by the uniqueness of
Lemma 3.8; modifications with equal components are equal. Shulman: "(4.4) follows from Lemmas 3.11 and
3.14 since all the constraints involved are also instances of `θ`" (lines 1543-1546). -/
theorem hatIndepTrans_naturality_comp {X Y Z : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (hatIndepNaturality 𝒸₁ 𝒸₂ (f ≫ g)).hom ≫
        hatIndepApp 𝒸₁ 𝒸₂ X ◁ ((hatPseudofunctor (D₀ := D₀) 𝒸₂).mapComp f g).hom =
      ((hatPseudofunctor (D₀ := D₀) 𝒸₁).mapComp f g).hom ▷ hatIndepApp 𝒸₁ 𝒸₂ Z ≫
        (α_ _ _ _).hom ≫ (hatPseudofunctor (D₀ := D₀) 𝒸₁).map f ◁ (hatIndepNaturality 𝒸₁ 𝒸₂ g).hom ≫
        (α_ _ _ _).inv ≫ (hatIndepNaturality 𝒸₁ 𝒸₂ f).hom ▷ (hatPseudofunctor (D₀ := D₀) 𝒸₂).map g ≫
        (α_ _ _ _).hom := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  -- componentwise in `H(E)`: the two sides are the square `θ_{(βα)^} then m'^{α,β} = m^{α,β} then (θ_α ⊙ₘ θ_β)`
  -- of `θ`'s (Lemmas 3.11, 3.14) conjugated by unitors and associators
  have key : ∀ {P Q R : Horizontal E₀} {x₁ x₂ : P ⟶ R} {y₁ z₁ : P ⟶ Q} {y₂ z₂ : Q ⟶ R}
      (θ : x₁ ⟶ x₂) (θa : y₁ ⟶ z₁) (θb : y₂ ⟶ z₂) (m₁ : x₁ ⟶ y₁ ≫ y₂) (m₂ : x₂ ⟶ z₁ ≫ z₂),
      θ ≫ m₂ = m₁ ≫ (y₁ ◁ θb ≫ θa ▷ z₂) →
      ((ρ_ x₁).hom ≫ θ ≫ (λ_ x₂).inv) ≫ 𝟙 P ◁ m₂ =
        m₁ ▷ 𝟙 R ≫ (α_ y₁ y₂ (𝟙 R)).hom ≫ y₁ ◁ ((ρ_ y₂).hom ≫ θb ≫ (λ_ z₂).inv) ≫
          (α_ y₁ (𝟙 Q) z₂).inv ≫ ((ρ_ y₁).hom ≫ θa ≫ (λ_ z₁).inv) ▷ z₂ ≫ (α_ (𝟙 P) z₁ z₂).hom := by
    intro P Q R x₁ x₂ y₁ z₁ y₂ z₂ θ θa θb m₁ m₂ h
    have e1 : ((ρ_ x₁).hom ≫ θ ≫ (λ_ x₂).inv) ≫ 𝟙 P ◁ m₂ =
        (ρ_ x₁).hom ≫ (θ ≫ m₂) ≫ (λ_ (z₁ ≫ z₂)).inv := by
      simp
    rw [e1, h]
    simp
  -- the square of `θ`'s, with the components written over `α_A ≫ β_A`
  have h : gcomp
      (Companion.thetaHom (𝒸₁.companion (f.as.iso.hom.app a.as ≫ g.as.iso.hom.app a.as))
        (𝒸₂.companion (f.as.iso.hom.app a.as ≫ g.as.iso.hom.app a.as)))
      (Companion.thetaHom (𝒸₂.companion (f.as.iso.hom.app a.as ≫ g.as.iso.hom.app a.as))
        ((𝒸₂.companion (f.as.iso.hom.app a.as)).comp (𝒸₂.companion (g.as.iso.hom.app a.as)))) =
      gcomp
      (Companion.thetaHom (𝒸₁.companion (f.as.iso.hom.app a.as ≫ g.as.iso.hom.app a.as))
        ((𝒸₁.companion (f.as.iso.hom.app a.as)).comp (𝒸₁.companion (g.as.iso.hom.app a.as))))
      (Companion.thetaHom
        ((𝒸₁.companion (f.as.iso.hom.app a.as)).comp (𝒸₁.companion (g.as.iso.hom.app a.as)))
        ((𝒸₂.companion (f.as.iso.hom.app a.as)).comp (𝒸₂.companion (g.as.iso.hom.app a.as)))) := by
    rw [Companion.thetaHom_trans, Companion.thetaHom_trans]
  exact key
    (Companion.thetaHom (𝒸₁.companion ((f ≫ g).as.iso.hom.app a.as))
      (𝒸₂.companion ((f ≫ g).as.iso.hom.app a.as)))
    (Companion.thetaHom (𝒸₁.companion (f.as.iso.hom.app a.as)) (𝒸₂.companion (f.as.iso.hom.app a.as)))
    (Companion.thetaHom (𝒸₁.companion (g.as.iso.hom.app a.as)) (𝒸₂.companion (g.as.iso.hom.app a.as)))
    (Companion.thetaHom (𝒸₁.companion ((f ≫ g).as.iso.hom.app a.as))
      ((𝒸₁.companion (f.as.iso.hom.app a.as)).comp (𝒸₁.companion (g.as.iso.hom.app a.as))))
    (Companion.thetaHom (𝒸₂.companion ((f ≫ g).as.iso.hom.app a.as))
      ((𝒸₂.companion (f.as.iso.hom.app a.as)).comp (𝒸₂.companion (g.as.iso.hom.app a.as))))
    (by rw [← Horizontal.hcompSq_eq_whiskerLeft_comp_whiskerRight, Companion.theta_hcomp]; exact h)

/-- **Shulman, Lemma 4.8 (B), the transformation `Φ : H ⇒ H'`** (the node's steps 4-7): the
pseudonatural transformation between the pseudofunctors `H = hatPseudofunctor 𝒸₁` and
`H' = hatPseudofunctor 𝒸₂` with components `Φ_F = 1_{H(F)}` (`hatIndepApp`) and `Φ_α = ρ` then `θ_α` then
`λ⁻¹` (`hatIndepNaturality`); its axioms are `hatIndepTrans_naturality_naturality` (vacuous),
`hatIndepTrans_naturality_id` and `hatIndepTrans_naturality_comp` (by the uniqueness of `θ`). Shulman's
`Ψ : H' ⇒ H` is `hatIndepTrans 𝒸₂ 𝒸₁`. -/
def hatIndepTrans : hatPseudofunctor (D₀ := D₀) 𝒸₁ ⟶ hatPseudofunctor (D₀ := D₀) 𝒸₂ where
  app X := hatIndepApp 𝒸₁ 𝒸₂ X
  naturality f := hatIndepNaturality 𝒸₁ 𝒸₂ f
  naturality_naturality η := hatIndepTrans_naturality_naturality 𝒸₁ 𝒸₂ η
  naturality_id X := hatIndepTrans_naturality_id 𝒸₁ 𝒸₂ X
  naturality_comp f g := hatIndepTrans_naturality_comp 𝒸₁ 𝒸₂ f g

/-- The component `1_{H(F)} ≅ 1_{H(F)} ⊙ 1_{H(F)}` of the unit `u : 1_H ≅ Φ ⊙ Ψ` (the node's step 8): the
inverse left unitor of the bicategory of pseudofunctors. -/
def hatIndepUnitApp (X : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))) :
    (Pseudofunctor.StrongTrans.id (hatPseudofunctor (D₀ := D₀) 𝒸₁)).app X ≅
      (Pseudofunctor.StrongTrans.vcomp (hatIndepTrans 𝒸₁ 𝒸₂) (hatIndepTrans 𝒸₂ 𝒸₁)).app X :=
  (λ_ (𝟙 (Horizontal.map X.as.of))).symm

/-- The component `1_{H(F)} ⊙ 1_{H(F)} ≅ 1_{H(F)}` of the counit `c : Ψ ⊙ Φ ≅ 1_{H'}` (the node's step 8):
the left unitor. -/
def hatIndepCounitApp (X : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))) :
    (Pseudofunctor.StrongTrans.vcomp (hatIndepTrans 𝒸₂ 𝒸₁) (hatIndepTrans 𝒸₁ 𝒸₂)).app X ≅
      (Pseudofunctor.StrongTrans.id (hatPseudofunctor (D₀ := D₀) 𝒸₂)).app X :=
  λ_ (𝟙 (Horizontal.map X.as.of))

/-- (B), the modification axiom of the unit `u` (the node's step 8): the 2-cell of `Φ ⊙ Ψ` at `α` (the
pasting of `Φ_α` and `Ψ_α` with associators) and that of `1_H` (`ρ` then `λ⁻¹`) are, componentwise, `θ`'s
between the same two composite structures of `α_A` — all cells `θ`'s by Lemma 3.15, `lem_theta_assoc`,
Lemma 3.14, and `θ_A` then `θ_A⁻¹ = 1` (Lemmas 3.11, 3.10) — hence equal by the uniqueness of Lemma 3.8. -/
theorem hatIndepUnit_naturality {X Y : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))} (f : X ⟶ Y) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₁).map f ◁ (hatIndepUnitApp 𝒸₁ 𝒸₂ Y).hom ≫
        ((Pseudofunctor.StrongTrans.vcomp (hatIndepTrans 𝒸₁ 𝒸₂) (hatIndepTrans 𝒸₂ 𝒸₁)).naturality f).hom =
      ((Pseudofunctor.StrongTrans.id (hatPseudofunctor (D₀ := D₀) 𝒸₁)).naturality f).hom ≫
        (hatIndepUnitApp 𝒸₁ 𝒸₂ X).hom ▷ (hatPseudofunctor (D₀ := D₀) 𝒸₁).map f := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  -- componentwise in `H(E)`: for the invertible 2-cell `θ_A : α̂_A ≅ α̂'_A`, the pasting of `Φ_α` and
  -- `Ψ_α` with the unitors collapses to `ρ` then `λ⁻¹` because `θ_A` then `θ_A⁻¹ = 1`
  have key : ∀ {P Q : Horizontal E₀} {x y : P ⟶ Q} (θ : x ≅ y),
      x ◁ (λ_ (𝟙 Q)).inv ≫ (α_ x (𝟙 Q) (𝟙 Q)).inv ≫ ((ρ_ x).hom ≫ θ.hom ≫ (λ_ y).inv) ▷ 𝟙 Q ≫
        (α_ (𝟙 P) y (𝟙 Q)).hom ≫ 𝟙 P ◁ ((ρ_ y).hom ≫ θ.inv ≫ (λ_ x).inv) ≫ (α_ (𝟙 P) (𝟙 P) x).inv =
      ((ρ_ x).hom ≫ (λ_ x).inv) ≫ (λ_ (𝟙 P)).inv ▷ x := by
    intro P Q x y θ
    simp
    bicategory
  exact key (Companion.theta (𝒸₁.companion (f.as.iso.hom.app a.as))
    (𝒸₂.companion (f.as.iso.hom.app a.as))).toIso

/-- (B), the modification axiom of the counit `c` (the node's step 8): as `hatIndepUnit_naturality`,
with the two systems exchanged. -/
theorem hatIndepCounit_naturality {X Y : LocallyDiscrete (Core (DoubleFunctor D₀ E₀))} (f : X ⟶ Y) :
    (hatPseudofunctor (D₀ := D₀) 𝒸₂).map f ◁ (hatIndepCounitApp 𝒸₁ 𝒸₂ Y).hom ≫
        ((Pseudofunctor.StrongTrans.id (hatPseudofunctor (D₀ := D₀) 𝒸₂)).naturality f).hom =
      ((Pseudofunctor.StrongTrans.vcomp (hatIndepTrans 𝒸₂ 𝒸₁) (hatIndepTrans 𝒸₁ 𝒸₂)).naturality f).hom ≫
        (hatIndepCounitApp 𝒸₁ 𝒸₂ X).hom ▷ (hatPseudofunctor (D₀ := D₀) 𝒸₂).map f := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  -- componentwise in `H(E)`, as `hatIndepUnit_naturality` with the two systems exchanged
  have key : ∀ {P Q : Horizontal E₀} {x y : P ⟶ Q} (θ : x ≅ y),
      x ◁ (λ_ (𝟙 Q)).hom ≫ ((ρ_ x).hom ≫ (λ_ x).inv) =
      ((α_ x (𝟙 Q) (𝟙 Q)).inv ≫ ((ρ_ x).hom ≫ θ.hom ≫ (λ_ y).inv) ▷ 𝟙 Q ≫
        (α_ (𝟙 P) y (𝟙 Q)).hom ≫ 𝟙 P ◁ ((ρ_ y).hom ≫ θ.inv ≫ (λ_ x).inv) ≫ (α_ (𝟙 P) (𝟙 P) x).inv) ≫
        (λ_ (𝟙 P)).hom ▷ x := by
    intro P Q x y θ
    simp
  exact key (Companion.theta (𝒸₂.companion (f.as.iso.hom.app a.as))
    (𝒸₁.companion (f.as.iso.hom.app a.as))).toIso

/-- The unit `u : 1_H ≅ Φ ⊙ Ψ` of the adjoint equivalence `H ≃ H'` (the node's step 8), an invertible
modification with components the inverse unitors `1 ≅ 1 ⊙ 1`. -/
def hatIndepUnit : 𝟙 (hatPseudofunctor (D₀ := D₀) 𝒸₁) ≅ hatIndepTrans 𝒸₁ 𝒸₂ ≫ hatIndepTrans 𝒸₂ 𝒸₁ :=
  Pseudofunctor.StrongTrans.isoMk (fun X => hatIndepUnitApp 𝒸₁ 𝒸₂ X)
    (fun f => hatIndepUnit_naturality 𝒸₁ 𝒸₂ f)

/-- The counit `c : Ψ ⊙ Φ ≅ 1_{H'}` of the adjoint equivalence `H ≃ H'` (the node's step 8), an
invertible modification with components the unitors `1 ⊙ 1 ≅ 1`. -/
def hatIndepCounit : hatIndepTrans 𝒸₂ 𝒸₁ ≫ hatIndepTrans 𝒸₁ 𝒸₂ ≅ 𝟙 (hatPseudofunctor (D₀ := D₀) 𝒸₂) :=
  Pseudofunctor.StrongTrans.isoMk (fun X => hatIndepCounitApp 𝒸₁ 𝒸₂ X)
    (fun f => hatIndepCounit_naturality 𝒸₁ 𝒸₂ f)

/-- (B), the triangle identity of `(Φ, Ψ, u, c)` (the node's step 8): an equation between modifications
whose components are built from the unitors and associators of `H(E)` alone — the coherence of
bicategories (`mathlib_bicategory_coherence`), componentwise through
`Pseudofunctor.StrongTrans.homCategory.ext`. -/
theorem hatIndependence_left_triangle :
    Bicategory.leftZigzagIso (hatIndepUnit (D₀ := D₀) 𝒸₁ 𝒸₂) (hatIndepCounit (D₀ := D₀) 𝒸₁ 𝒸₂) =
      Bicategory.leftUnitor (hatIndepTrans (D₀ := D₀) 𝒸₁ 𝒸₂) ≪≫
        (Bicategory.rightUnitor (hatIndepTrans (D₀ := D₀) 𝒸₁ 𝒸₂)).symm := by
  apply Iso.ext
  rw [Bicategory.leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom]
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro X
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  -- the components: `leftZigzag` unfolded (its `⊗≫` is the associator of the pseudofunctor
  -- bicategory), then the whole equation read in `H(E)` at the 1-cell `𝟙 ⟨F a⟩`, where it is the
  -- coherence of unitors and associator.
  simp [Bicategory.leftZigzag, bicategoricalComp]
  show (λ_ (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀))).inv ▷ 𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀) ≫
      (α_ (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀)) (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀))
        (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀))).hom ≫
      𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀) ◁ (λ_ (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀))).hom =
    (λ_ (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀))).hom ≫
      (ρ_ (𝟙 (⟨X.as.of.obj a.as⟩ : Horizontal E₀))).inv
  bicategory

/-- **Shulman, Lemma 4.8 (B).** For two systems of choices `𝒸₁ 𝒸₂ : Fibrant E₀`, the pseudonatural
adjoint equivalence `H ≃ H'` (`Cattrace.Pseudofunctor.AdjEquiv`: Mathlib's `Bicategory.Equivalence`
in the bicategory of pseudofunctors `LocallyDiscrete (Core (DoubleFunctor D₀ E₀)) → Bicat_ps(H(D),
H(E))`) between `H = hatPseudofunctor 𝒸₁` and `H' = hatPseudofunctor 𝒸₂`: hom `Φ = hatIndepTrans 𝒸₁ 𝒸₂`,
inv `Ψ = hatIndepTrans 𝒸₂ 𝒸₁`, unit `hatIndepUnit`, counit `hatIndepCounit`, triangle
`hatIndependence_left_triangle`. It is the identity on objects, and its 2-cell components are the
canonical isomorphisms `θ` of Lemma 3.8 (`hatTheta`). -/
def hatIndependence :
    Cattrace.Pseudofunctor.AdjEquiv (hatPseudofunctor (D₀ := D₀) 𝒸₁) (hatPseudofunctor (D₀ := D₀) 𝒸₂) where
  hom := hatIndepTrans 𝒸₁ 𝒸₂
  inv := hatIndepTrans 𝒸₂ 𝒸₁
  unit := hatIndepUnit 𝒸₁ 𝒸₂
  counit := hatIndepCounit 𝒸₁ 𝒸₂
  left_triangle := hatIndependence_left_triangle 𝒸₁ 𝒸₂

@[simp] theorem hatIndependence_hom : (hatIndependence (D₀ := D₀) 𝒸₁ 𝒸₂).hom = hatIndepTrans 𝒸₁ 𝒸₂ := rfl
@[simp] theorem hatIndependence_inv : (hatIndependence (D₀ := D₀) 𝒸₁ 𝒸₂).inv = hatIndepTrans 𝒸₂ 𝒸₁ := rfl

end Independence

end Transformation

end Cattrace.DoubleCategory
