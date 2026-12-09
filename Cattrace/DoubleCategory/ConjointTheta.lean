import Cattrace.DoubleCategory.Theta
import Cattrace.DoubleCategory.ConjointOfIso

/-!
# The canonical isomorphism `θ'` between two conjoints

DAG node `lem_theta_conjoint`: Shulman's Lemma 3.8 (`thm:theta`, `smbicat.tex` lines 704-719, proof
lines 721-780) read in the horizontally opposite double category `D^{h·op}` (Definition 3.1, line
600: "a conjoint of `f` ... is a companion of `f` in the double category `D^{h·op}`"; lines
701-702: "we state most of them only for companions, but all have dual versions for conjoints").
Let `f : A ⟶ B` be a vertical 1-morphism and `(f̌, ε', η')`, `(f̌', ε'', η'')` two conjoints of `f`
(`Cattrace.DoubleCategory.Conjoint`: `f̌ : B ⇸ A`, `ε' : f̌ → U_B` over `(𝟙 B, f)`, `η' : U_A → f̌` over
`(f, 𝟙 A)`).

* (1) `Conjoint.thetaHom c c'` is `r_{f̌}⁻¹` then `(ε' ⊙ₘ η'')` then `l_{f̌'}` — Shulman's composite
  (eq:theta) in `D^{h·op}` read back in `D` (`⊙` reversed, `l` and `r` exchanged): the unique globular
  square `θ'_{f̌,f̌'} : f̌ → f̌'` with (3.9') `η'` then `θ'` then `ε'' = U_f` (`Conjoint.thetaHom_spec`,
  `Conjoint.thetaHom_unique`); `Conjoint.theta c c' : GlobularIso c.check c'.check` bundles it with
  `thetaHom c' c` as inverse.
* (2) The duals of Shulman's Lemmas 3.10 and 3.11 are `Conjoint.thetaHom_self` (`θ'_{f̌,f̌} = 1`) and
  `Conjoint.thetaHom_trans` (`θ'_{f̌,f̌''} = θ'_{f̌,f̌'}` then `θ'_{f̌',f̌''}`). The dual of Lemma 3.12 (`U_A`
  is a conjoint of `𝟙 A`) is `Conjoint.unit` of `Cattrace.DoubleCategory.CompanionUnit`. The duals of
  Lemmas 3.13-3.15 (the conjoint of a composite, `θ'` of composites, `θ'` at the unitors) are stated
  with their companion forms (nodes `shulman_symmetric_3_13`, `3_14`, `3_15`, G1's modules) and
  are not repeated here.
* (3) For a vertical isomorphism `f : A ≅ B`, a conjoint of `f.hom` is a companion of `f.inv`
  (`Conjoint.companionOfIso`, module `Cattrace.DoubleCategory.ConjointOfIso`, the dual of Lemma
  3.20), and the conjoint `θ'` between two conjoints of `f.hom` is the companion `θ` between the
  companion structures of `f.inv` they induce: `Conjoint.thetaHom_eq_companion_thetaHom`.

## The proofs

Every proof is the mirror image of the one in `Cattrace.DoubleCategory.Theta` (companions): the
roles of `l` and `r`, of `A` and `B`, and of the two witnesses of each `vcomp` are exchanged, and
the same calculus (`GlobularCalculus` of `Theta`, the interchange law, (C1') `vcomp_eq`, (C2')
`hcomp_eq`, `l_{U} = r_{U}`) carries them. The two rearrangements are `η'_vcomp_thetaHom`
(`η'` then `θ' = r_{U_A}⁻¹` then `(U_f ⊙ₘ η'')` then `l_{f̌'}`) and `thetaHom_vcomp_ε'` (`θ'` then `ε'' =
r_{f̌}⁻¹` then `(ε' ⊙ₘ U_f)` then `l_{U_B}`). Conventions as in `Basic`, `Companion` and `Theta`.
-/

universe w v' v u

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u} [Category.{v} D₀] [DoubleCategory.{w, v'} D₀]

namespace Conjoint

variable {A B : D₀} {f : A ⟶ B}

/-- The underlying globular square of the canonical isomorphism `θ'_{f̌,f̌'} : f̌ → f̌'` between two
conjoints `c = (f̌, ε', η')` and `c' = (f̌', ε'', η'')` of `f`: `r_{f̌}⁻¹` then `(ε' ⊙ₘ η'')` then `l_{f̌'}`,
where `ε' ⊙ₘ η'' : f̌ ⊙ U_A → U_B ⊙ f̌'` is the horizontal composite (1-cells `B ⇸ A`, diagrammatic
order) of `ε' : f̌ → U_B` (over `(𝟙 B, f)`) and `η'' : U_A → f̌'` (over `(f, 𝟙 A)`). Shulman's (eq:theta)
in `D^{h·op}` read in `D`. It is the `hom` of `Conjoint.theta c c'`; its inverse is `thetaHom c' c`. -/
def thetaHom (c c' : Conjoint f) : Sq (𝟙 B) (𝟙 A) c.check c'.check :=
  gcomp (gcomp (rightUnitor c.check).inv (hcompSq c.ε' c'.η')) (leftUnitor c'.check).hom

/-- The dual of Shulman's Lemma 3.10 (node `lem_theta_conjoint` (2)): `θ'_{f̌,f̌} = 1_{f̌}`, by (C2'),
`ε' ⊙ₘ η' = r_{f̌}` then `l_{f̌}⁻¹`. -/
theorem thetaHom_self (c : Conjoint f) : thetaHom c c = idSq c.check := by
  unfold thetaHom
  rw [c.hcomp_eq, (rightUnitor c.check).inv_gcomp_hom_gcomp, (leftUnitor c.check).inv_hom_id]

/-- The first rearrangement in general (the mirror of `Companion.vcomp_gcomp_of_vcomp_eq_unitSq`):
for `φ : U_A → N` over `(f, 𝟙 A)` and `ψ : N → U_B` over `(𝟙 B, f)` with `φ` then `ψ = U_f`, and any
conjoint `c''` of `f`, `φ` then `(r_N⁻¹` then `(ψ ⊙ₘ η'')` then `l_{f̌''}) = r_{U_A}⁻¹` then `(U_f ⊙ₘ η'')` then
`l_{f̌''}`: by the mate of the naturality of `r` for `φ`, the interchange law and the hypothesis. -/
theorem vcomp_gcomp_of_vcomp_eq_unitSq {N : Hor B A} (φ : Sq f (𝟙 A) (unit A) N)
    (ψ : Sq (𝟙 B) f N (unit B))
    (hφψ : vcomp φ ψ (Category.comp_id f) (Category.id_comp f) = unitSq f) (c'' : Conjoint f) :
    vcomp φ (gcomp (gcomp (rightUnitor N).inv (hcompSq ψ c''.η')) (leftUnitor c''.check).hom)
      (Category.comp_id f) (Category.id_comp (𝟙 A)) =
      vcomp (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c''.η')
        (Category.id_comp f) (Category.id_comp (𝟙 A))) (leftUnitor c''.check).hom
        (Category.comp_id f) (Category.comp_id (𝟙 A)) := by
  have hr := (rightUnitor (unit A)).inv_vcomp_eq_vcomp_inv (rightUnitor N)
    (x := hcompSq φ (unitSq (𝟙 A))) (y := φ) (rightUnitor_naturality φ)
  simp only [gcomp]
  rw [← vcomp_assoc φ (vcomp (rightUnitor N).inv (hcompSq ψ c''.η') (Category.id_comp _)
      (Category.id_comp _)) (leftUnitor c''.check).hom (Category.comp_id f) (Category.id_comp (𝟙 A))
      (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.comp_id (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)),
    ← vcomp_assoc φ (rightUnitor N).inv (hcompSq ψ c''.η') (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A)),
    ← hr,
    vcomp_assoc (rightUnitor (unit A)).inv (hcompSq φ (unitSq (𝟙 A))) (hcompSq ψ c''.η')
      (Category.id_comp f) (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A))
      (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 A)),
    ← hcompSq_vcomp φ (unitSq (𝟙 A)) ψ c''.η' (Category.comp_id f) (Category.id_comp f)
      (Category.id_comp (𝟙 A)),
    unitSq_id, id_vcomp, hφψ]

/-- The first rearrangement: `η'` then `θ'_{f̌,f̌'} = r_{U_A}⁻¹` then `(U_f ⊙ₘ η'')` then `l_{f̌'}`, as squares
`U_A → f̌'` over `(f, 𝟙 A)` — `vcomp_gcomp_of_vcomp_eq_unitSq` with `φ = η'`, `ψ = ε'` and (C1') for `c`. -/
theorem η'_vcomp_thetaHom (c c' : Conjoint f) :
    vcomp c.η' (thetaHom c c') (Category.comp_id f) (Category.id_comp (𝟙 A)) =
      vcomp (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c'.η')
        (Category.id_comp f) (Category.id_comp (𝟙 A))) (leftUnitor c'.check).hom
        (Category.comp_id f) (Category.comp_id (𝟙 A)) :=
  vcomp_gcomp_of_vcomp_eq_unitSq c.η' c.ε' c.vcomp_eq c'

/-- The second rearrangement: `θ'_{f̌,f̌'}` then `ε'' = r_{f̌}⁻¹` then `(ε' ⊙ₘ U_f)` then `l_{U_B}`, as squares
`f̌ → U_B` over `(𝟙 B, f)`: `l_{f̌'}` then `ε'' = (U_{1_B} ⊙ₘ ε'')` then `l_{U_B}` (the naturality of `l` for
`ε''`), and `(ε' ⊙ₘ η'')` then `(U_{1_B} ⊙ₘ ε'') = (ε'` then `U_{1_B}) ⊙ₘ (η''` then `ε'') = ε' ⊙ₘ U_f` by the
interchange law, (C1') for `c'` and `U_{1_B} = 1_{U_B}`. -/
theorem thetaHom_vcomp_ε' (c c' : Conjoint f) :
    vcomp (thetaHom c c') c'.ε' (Category.id_comp (𝟙 B)) (Category.id_comp f) =
      vcomp (vcomp (rightUnitor c.check).inv (hcompSq c.ε' (unitSq f))
        (Category.id_comp (𝟙 B)) (Category.id_comp f)) (leftUnitor (unit B)).hom
        (Category.comp_id (𝟙 B)) (Category.comp_id f) := by
  have hl := leftUnitor_naturality c'.ε'
  unfold thetaHom
  simp only [gcomp]
  rw [vcomp_assoc (vcomp (rightUnitor c.check).inv (hcompSq c.ε' c'.η') (Category.id_comp _)
      (Category.id_comp _)) (leftUnitor c'.check).hom c'.ε' (Category.id_comp (𝟙 B))
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 B))
      (Category.id_comp f) (Category.id_comp (𝟙 B)) (Category.id_comp f),
    ← hl,
    ← vcomp_assoc (vcomp (rightUnitor c.check).inv (hcompSq c.ε' c'.η') (Category.id_comp _)
      (Category.id_comp _)) (hcompSq (unitSq (𝟙 B)) c'.ε') (leftUnitor (unit B)).hom
      (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.comp_id (𝟙 B)) (Category.comp_id f)
      (Category.comp_id (𝟙 B)) (Category.comp_id f) (Category.id_comp (𝟙 B)) (Category.id_comp f),
    vcomp_assoc (rightUnitor c.check).inv (hcompSq c.ε' c'.η') (hcompSq (unitSq (𝟙 B)) c'.ε')
      (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp f)
      (Category.id_comp (𝟙 B)) (Category.id_comp f) (Category.id_comp (𝟙 B)) (Category.id_comp f),
    ← hcompSq_vcomp c.ε' c'.η' (unitSq (𝟙 B)) c'.ε' (Category.id_comp (𝟙 B)) (Category.comp_id f)
      (Category.id_comp f),
    c'.vcomp_eq, unitSq_id, vcomp_id]

/-- The key identity (the mirror of `Companion.η_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε`): for three
conjoints `c`, `c'`, `c''` of `f`, `η'` then `(θ'_{f̌,f̌'}` then `θ'_{f̌',f̌''})` then `ε''' = U_f`. By the two
rearrangements, `η'` then `θ'_{f̌,f̌'} = r_{U_A}⁻¹` then `(U_f ⊙ₘ η'')` then `l_{f̌'} = r_{U_A}⁻¹` then `l_{U_A}` then
`η''` (naturality of `l` for `η''`) `= η''` (`l_{U_A} = r_{U_A}`), and `θ'_{f̌',f̌''}` then `ε''' = r_{f̌'}⁻¹` then
`(ε'' ⊙ₘ U_f)` then `l_{U_B} = ε''` then `r_{U_B}⁻¹` then `l_{U_B}` (the mate of the naturality of `r` for
`ε''`) `= ε''`; and `η''` then `ε'' = U_f` is (C1') for `c'`. -/
theorem η'_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε' (c c' c'' : Conjoint f) :
    vcomp (vcomp c.η' (gcomp (thetaHom c c') (thetaHom c' c'')) (Category.comp_id f)
      (Category.id_comp (𝟙 A))) c''.ε' (Category.comp_id f) (Category.id_comp f) = unitSq f := by
  have hr' := (rightUnitor c'.check).inv_vcomp_eq_vcomp_inv (rightUnitor (unit B))
    (x := hcompSq c'.ε' (unitSq f)) (y := c'.ε') (rightUnitor_naturality c'.ε')
  simp only [gcomp]
  rw [← vcomp_assoc c.η' (thetaHom c c') (thetaHom c' c'') (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B)) (Category.id_comp (𝟙 A)) (Category.comp_id f)
      (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.id_comp (𝟙 A)),
    vcomp_assoc (vcomp c.η' (thetaHom c c') (Category.comp_id f) (Category.id_comp (𝟙 A)))
      (thetaHom c' c'') c''.ε' (Category.comp_id f) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
      (Category.id_comp f) (Category.comp_id f) (Category.id_comp f) (Category.comp_id f)
      (Category.id_comp f),
    η'_vcomp_thetaHom, thetaHom_vcomp_ε',
    vcomp_assoc (rightUnitor (unit A)).inv (hcompSq (unitSq f) c'.η') (leftUnitor c'.check).hom
      (Category.id_comp f) (Category.id_comp (𝟙 A)) (Category.comp_id f) (Category.comp_id (𝟙 A))
      (Category.comp_id f) (Category.comp_id (𝟙 A)) (Category.id_comp f) (Category.id_comp (𝟙 A)),
    leftUnitor_naturality c'.η', leftUnitor_unit_eq_rightUnitor_unit A,
    (rightUnitor (unit A)).inv_vcomp_hom_vcomp, hr', leftUnitor_unit_eq_rightUnitor_unit B,
    (rightUnitor (unit B)).vcomp_inv_vcomp_hom, c'.vcomp_eq]

/-- (3.9') (node `lem_theta_conjoint` (1)): `η'` then `θ'_{f̌,f̌'}` then `ε'' = U_f`, as squares `U_A → U_B`
over `(f, f)`: the case `c'' = c'` of the key identity with `θ'_{f̌',f̌'} = 1`. -/
theorem thetaHom_spec (c c' : Conjoint f) :
    vcomp (vcomp c.η' (thetaHom c c') (Category.comp_id f) (Category.id_comp (𝟙 A))) c'.ε'
      (Category.comp_id f) (Category.id_comp f) = unitSq f := by
  have h := η'_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε' c c' c'
  simp only [gcomp] at h
  rwa [thetaHom_self, vcomp_id] at h

/-- Uniqueness (node `lem_theta_conjoint` (1)): a globular square `θ : f̌ → f̌'` with (3.9'), `η'` then
`θ` then `ε'' = U_f`, is `θ'_{f̌,f̌'}`. The proof is the mirror of `Companion.thetaHom_unique`: (i) by
(C2') for `c` and the naturality of `l` for `θ`, `θ = r_{f̌}⁻¹` then `(ε' ⊙ₘ (η'` then `θ))` then `l_{f̌'}`;
(ii) by (C2') for `c'`, the mate of the naturality of `r` for `η'` then `θ`, the interchange law and
(3.9'), `η'` then `θ = r_{U_A}⁻¹` then `(U_f ⊙ₘ η'')` then `l_{f̌'}`; (iii) the threefold interchange with
`ε' = 1_{f̌}` then `ε'` then `1_{U_B}`; (iv) the associator moves `ε' ⊙ₘ (U_f ⊙ₘ η'')` to `(ε' ⊙ₘ U_f) ⊙ₘ η''`,
and `ε' ⊙ₘ U_f = r_{f̌}` then `ε'` then `r_{U_B}⁻¹` by the naturality of `r` for `ε'`; (v) the two unitor
blocks (`rightUnitor_block`, `leftUnitor_block` of `Theta`, after `r_{U}⁻¹ = l_{U}⁻¹`) collapse, leaving
`r_{f̌}⁻¹` then `(ε' ⊙ₘ η'')` then `l_{f̌'} = θ'_{f̌,f̌'}`. -/
theorem thetaHom_unique (c c' : Conjoint f) (θ : Sq (𝟙 B) (𝟙 A) c.check c'.check)
    (hθ : vcomp (vcomp c.η' θ (Category.comp_id f) (Category.id_comp (𝟙 A))) c'.ε'
      (Category.comp_id f) (Category.id_comp f) = unitSq f) :
    θ = thetaHom c c' := by
  set φ : Sq f (𝟙 A) (unit A) c'.check := vcomp c.η' θ (Category.comp_id f) (Category.id_comp (𝟙 A))
    with hφ_def
  have h2 : φ = vcomp (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c'.η')
      (Category.id_comp f) (Category.id_comp (𝟙 A))) (leftUnitor c'.check).hom
      (Category.comp_id f) (Category.comp_id (𝟙 A)) := by
    have h := vcomp_gcomp_of_vcomp_eq_unitSq φ c'.ε' hθ c'
    rw [show gcomp (gcomp (rightUnitor c'.check).inv (hcompSq c'.ε' c'.η')) (leftUnitor c'.check).hom =
      idSq c'.check from thetaHom_self c', vcomp_id] at h
    exact h
  have h1 : θ = gcomp (gcomp (rightUnitor c.check).inv (hcompSq c.ε' φ)) (leftUnitor c'.check).hom := by
    calc θ = gcomp (thetaHom c c) θ := by rw [thetaHom_self, id_gcomp]
      _ = gcomp (gcomp (rightUnitor c.check).inv (hcompSq c.ε' c.η'))
            (gcomp (leftUnitor c.check).hom θ) := by
          simp only [thetaHom, gcomp_assoc]
      _ = gcomp (gcomp (rightUnitor c.check).inv (hcompSq c.ε' c.η'))
            (gcomp (hcompSq (unitSq (𝟙 B)) θ) (leftUnitor c'.check).hom) := by
          rw [leftUnitor_naturality_g θ]
      _ = gcomp (rightUnitor c.check).inv (gcomp (gcomp (hcompSq c.ε' c.η')
            (hcompSq (unitSq (𝟙 B)) θ)) (leftUnitor c'.check).hom) := by
          simp only [gcomp_assoc]
      _ = gcomp (gcomp (rightUnitor c.check).inv (hcompSq c.ε' φ)) (leftUnitor c'.check).hom := by
          rw [hφ_def, ← hcompSq_vcomp_gcomp c.ε' c.η' (unitSq (𝟙 B)) θ (Category.comp_id f),
            unitSq_id, vcomp_id, gcomp_assoc]
  have h4 : hcompSq c.ε' (vcomp (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c'.η')
      (Category.id_comp f) (Category.id_comp (𝟙 A))) (leftUnitor c'.check).hom
      (Category.comp_id f) (Category.comp_id (𝟙 A))) =
      gcomp (gcomp (hcompSq (idSq c.check) (rightUnitor (unit A)).inv)
        (hcompSq c.ε' (hcompSq (unitSq f) c'.η'))) (hcompSq (idSq (unit B)) (leftUnitor c'.check).hom) := by
    rw [← hcompSq_vcomp_gcomp (idSq c.check) (rightUnitor (unit A)).inv c.ε' (hcompSq (unitSq f) c'.η')
        (Category.id_comp f),
      ← hcompSq_vcomp_gcomp (vcomp (idSq c.check) c.ε' (Category.id_comp (𝟙 B)) (Category.id_comp f))
        (vcomp (rightUnitor (unit A)).inv (hcompSq (unitSq f) c'.η') (Category.id_comp f)
          (Category.id_comp (𝟙 A)))
        (idSq (unit B)) (leftUnitor c'.check).hom (Category.comp_id f),
      id_vcomp, vcomp_id]
  have h5 : hcompSq c.ε' (hcompSq (unitSq f) c'.η') =
      gcomp (associator c.check (unit A) (unit A)).inv
        (gcomp (hcompSq (hcompSq c.ε' (unitSq f)) c'.η') (associator (unit B) (unit B) c'.check).hom) :=
    ((associator c.check (unit A) (unit A)).gcomp_inv_eq_of_eq_gcomp_hom
      (associator_naturality c.ε' (unitSq f) c'.η')).symm
  have h6 : hcompSq c.ε' (unitSq f) = vcomp (vcomp (rightUnitor c.check).hom c.ε'
      (Category.id_comp (𝟙 B)) (Category.id_comp f)) (rightUnitor (unit B)).inv
      (Category.comp_id (𝟙 B)) (Category.comp_id f) := by
    rw [← rightUnitor_naturality c.ε', (rightUnitor (unit B)).vcomp_hom_vcomp_inv]
  have h7 : hcompSq (hcompSq c.ε' (unitSq f)) c'.η' =
      gcomp (gcomp (hcompSq (rightUnitor c.check).hom (idSq (unit A))) (hcompSq c.ε' c'.η'))
        (hcompSq (rightUnitor (unit B)).inv (idSq c'.check)) := by
    rw [h6, ← hcompSq_vcomp_gcomp (rightUnitor c.check).hom (idSq (unit A)) c.ε' c'.η'
        (Category.id_comp f),
      ← hcompSq_vcomp_gcomp (vcomp (rightUnitor c.check).hom c.ε' (Category.id_comp (𝟙 B))
          (Category.id_comp f))
        (vcomp (idSq (unit A)) c'.η' (Category.id_comp f) (Category.id_comp (𝟙 A)))
        (rightUnitor (unit B)).inv (idSq c'.check) (Category.comp_id f),
      id_vcomp, vcomp_id]
  rw [h2, h4, h5, h7] at h1
  simp only [gcomp_assoc] at h1
  rw [← leftUnitor_unit_inv_eq_rightUnitor_unit_inv A, ← leftUnitor_unit_inv_eq_rightUnitor_unit_inv B,
    rightUnitor_block, leftUnitor_block] at h1
  rw [h1]
  simp only [thetaHom, gcomp_assoc]

/-- `θ'_{f̌,f̌'}` then `θ'_{f̌',f̌} = 1_{f̌}`: the composite satisfies (3.9') for `(f̌, f̌)` by the key identity,
so by uniqueness it is `θ'_{f̌,f̌} = 1`. -/
theorem thetaHom_hom_inv_id (c c' : Conjoint f) :
    gcomp (thetaHom c c') (thetaHom c' c) = idSq c.check := by
  rw [thetaHom_unique c c _ (η'_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε' c c' c), thetaHom_self]

/-- The dual of Shulman's Lemma 3.11 (node `lem_theta_conjoint` (2)): `θ'_{f̌,f̌''} = θ'_{f̌,f̌'}` then
`θ'_{f̌',f̌''}`, by the key identity and uniqueness. -/
theorem thetaHom_trans (c c' c'' : Conjoint f) :
    gcomp (thetaHom c c') (thetaHom c' c'') = thetaHom c c'' :=
  thetaHom_unique c c'' _ (η'_vcomp_thetaHom_gcomp_thetaHom_vcomp_ε' c c' c'')

/-- Node `lem_theta_conjoint` (1): the canonical globular isomorphism `θ'_{f̌,f̌'} : f̌ ≅ f̌'` between two
conjoints of `f`, Shulman's Lemma 3.8 in `D^{h·op}`: `hom = θ'_{f̌,f̌'}` (`thetaHom c c'`), `inv = θ'_{f̌',f̌}`;
the unique globular isomorphism with (3.9') (`theta_spec`, `theta_unique`). -/
def theta (c c' : Conjoint f) : GlobularIso c.check c'.check where
  hom := thetaHom c c'
  inv := thetaHom c' c
  hom_inv_id := thetaHom_hom_inv_id c c'
  inv_hom_id := thetaHom_hom_inv_id c' c

/-- (3.9') for `theta`. -/
theorem theta_spec (c c' : Conjoint f) :
    vcomp (vcomp c.η' (theta c c').hom (Category.comp_id f) (Category.id_comp (𝟙 A))) c'.ε'
      (Category.comp_id f) (Category.id_comp f) = unitSq f :=
  thetaHom_spec c c'

/-- Uniqueness for `theta`: a globular isomorphism whose `hom` satisfies (3.9') is `theta c c'`. -/
theorem theta_unique (c c' : Conjoint f) (i : GlobularIso c.check c'.check)
    (hi : vcomp (vcomp c.η' i.hom (Category.comp_id f) (Category.id_comp (𝟙 A))) c'.ε'
      (Category.comp_id f) (Category.id_comp f) = unitSq f) :
    i = theta c c' :=
  GlobularIso.ext (thetaHom_unique c c' i.hom hi)

/-- `theta c c` is the identity isomorphism (the dual of Lemma 3.10). -/
theorem theta_self_hom (c : Conjoint f) : (theta c c).hom = idSq c.check :=
  thetaHom_self c

/-- Node `lem_theta_conjoint` (3): for a vertical isomorphism `e : A ≅ B`, a conjoint of `e.hom` is a
companion of `e.inv` (`Conjoint.companionOfIso`, the dual of Shulman's Lemma 3.20, with squares
`U_{e⁻¹}` then `η'` and `ε'` then `U_{e⁻¹}`), and the conjoint `θ'` between two conjoints of `e.hom` is the
companion `θ` between the companion structures of `e.inv` they induce. Proof (the node's step 3): by
the uniqueness of the companion `θ` it suffices that `θ'` satisfies (3.9) for those structures,
`(U_{e⁻¹}` then `η')` then `θ'` then `(ε''` then `U_{e⁻¹}) = U_{e⁻¹}`; reassociating, the middle is `η'` then
`θ'` then `ε'' = U_{e.hom}` by (3.9'), and `U_{e⁻¹}` then `U_{e.hom}` then `U_{e⁻¹} = U_{e⁻¹ ≫ e ≫ e⁻¹} = U_{e⁻¹}`
by the functoriality of `U` (`unitSq_comp`) and `e.hom_inv_id`. -/
theorem thetaHom_eq_companion_thetaHom {A B : D₀} (e : A ≅ B) (c c' : Conjoint e.hom) :
    thetaHom c c' = Companion.thetaHom (c.companionOfIso e) (c'.companionOfIso e) := by
  refine Companion.thetaHom_unique (c.companionOfIso e) (c'.companionOfIso e) (thetaHom c c') ?_
  show vcomp (vcomp (vcomp (unitSq e.inv) c.η' e.inv_hom_id (Category.comp_id e.inv)) (thetaHom c c')
      (Category.id_comp (𝟙 B)) (Category.comp_id e.inv))
      (vcomp c'.ε' (unitSq e.inv) (Category.id_comp e.inv) e.hom_inv_id)
      (Category.id_comp e.inv) (Category.comp_id e.inv) = unitSq e.inv
  rw [vcomp_assoc (unitSq e.inv) c.η' (thetaHom c c') e.inv_hom_id (Category.comp_id e.inv)
      (Category.comp_id e.hom) (Category.id_comp (𝟙 A)) (Category.id_comp (𝟙 B))
      (Category.comp_id e.inv) e.inv_hom_id (Category.comp_id e.inv),
    vcomp_assoc (unitSq e.inv) (vcomp c.η' (thetaHom c c') (Category.comp_id e.hom)
        (Category.id_comp (𝟙 A)))
      (vcomp c'.ε' (unitSq e.inv) (Category.id_comp e.inv) e.hom_inv_id) e.inv_hom_id
      (Category.comp_id e.inv) e.hom_inv_id (Category.id_comp (𝟙 A)) (Category.id_comp e.inv)
      (Category.comp_id e.inv) (Category.comp_id e.inv) (Category.comp_id e.inv),
    ← vcomp_assoc (vcomp c.η' (thetaHom c c') (Category.comp_id e.hom) (Category.id_comp (𝟙 A))) c'.ε'
      (unitSq e.inv) (Category.comp_id e.hom) (Category.id_comp e.hom) (Category.id_comp e.inv)
      e.hom_inv_id e.hom_inv_id e.hom_inv_id e.hom_inv_id (Category.id_comp (𝟙 A)),
    thetaHom_spec, ← unitSq_comp e.hom_inv_id, ← unitSq_comp (Category.comp_id e.inv)]

/-- Node `lem_theta_conjoint` (3), for the bundled isomorphisms. -/
theorem theta_eq_companion_theta {A B : D₀} (e : A ≅ B) (c c' : Conjoint e.hom) :
    theta c c' = Companion.theta (c.companionOfIso e) (c'.companionOfIso e) :=
  GlobularIso.ext (thetaHom_eq_companion_thetaHom e c c')

end Conjoint

end Cattrace.DoubleCategory
