import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.ShadowIsomorphism
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.DualizableWeak
import Cattrace.Bicategory.Shadow
import Cattrace.Bicategory.ShadowUnitOfHexagon
import Cattrace.Paper.ShadowEitherSideNatural
import Cattrace.Bicategory.Monoidal.Weak.ShadowEitherSideAssoc

/-!
# The second unit triangle of the lower shadow over a WEAK symmetric monoidal bicategory: `θ_{U,M} ; Sh(r°_M) = Sh(l°_M)`

DAG node `lem_shadow_either_side_unit_left_lower_weak`: the weak twin (`dag/README.md`, the `_weak` rule for the two targets of
2026-11-11; the human's decision in `SETUP.md`) of `lem_shadow_either_side_unit_left_lower`
(`Cattrace.Paper.ShadowEitherSideUnitLeft`, `ShadowDatum.thetaLower_rightUnitor`): the same statement over a symmetric monoidal
bicategory in the FULLY WEAK sense of Definitions 6.3 and 6.10 (`Cattrace.SymmetricMonoidalBicategoryWeak`,
`Cattrace.Bicategory.Monoidal.Weak.Symmetric`; Stay's definitions as the paper recalls them,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, no strictness), every constraint of the structure a genuine cell.

Source: Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(`literature/iterated_traces-src/iterated_traces.tex`), line 1110 ("See [Figure 6.15] for one of the unit conditions"; the
other is not drawn) and Definition 2.12 (ii), the right triangle of the unit diagram, lines 324-331. The proof is the agents'
(the derivation from the hexagon, 2026-11-12; the pattern of Joyal–Street, *Braided tensor categories*, Proposition 1,
`literature/joyal-street-braided-monoidal-categories-1986/JS1.txt` line 521, as Mathlib proves `braiding_rightUnitor` from the
hexagon and naturality), made the abstract node `lem_shadow_unit_left_of_hexagon` (`Cattrace.Bicategory.ShadowUnitOfHexagon`),
of which this node is the instance at the lower datum.

## The statement

For a lower one-sided dualizability datum `d : ShadowDatum .lower A` (`Cattrace.Paper.ShadowEitherSide`; `T = d.T`,
`△ = d.triangle`), the lower shadow functor `Sh = shadowFunctor d : B(A, A) ⥤ B(I, I)` and the shadow isomorphism
`θ_{U,M} = thetaLower d d (𝟙 A) M` (`Cattrace.Bicategory.Monoidal.ShadowIsomorphism`; both bound over the weak classes by the
in-place generalization set S14), for `M : A ⟶ A`:

`θ_{U_A,M} ; Sh(r°_M) = Sh(l°_M)` as 2-cells `Sh(U_A ⊙ M) ⇒ Sh(M)`,

in exactly the shape of the field `θ_rightUnitor` of `Cattrace.ShadowStructure`, so that the lower weak shadow
`ShadowDatum.shadowStructure_weak` (`Cattrace.Paper.ShadowEitherSideShadowWeak`, which imports this module) takes it as that
field. Byte for byte the quasistrict statement with the class binder changed; for a quasistrict `B` it specializes to
`thetaLower_rightUnitor` (design (P) of `coord/changes/weak_classes.md`). The first unit triangle, `θ_{M,U} ; Sh(l°_M) = Sh(r°_M)`
(the field `θ_leftUnitor`, Figure 6.15 itself), is the node `lem_shadow_either_side_unit_lower_weak`
(`Cattrace.Paper.ShadowEitherSideUnitWeak`); it does NOT follow this way (the `ℤ/2` counterexample there).

## Proof (the node's three steps)

Write `Sh := shadowFunctor d`, `U := 𝟙 A`, `θ_{X,Y} := thetaLower d d X Y` for `X, Y : A ⟶ A`, `⟨α⟩ := Sh.map α`.

1. *The route.* The claim follows from the hexagon (H) and the naturality (N) of `θ` alone, with no cusp, no rearrangement
   identity and no symmetry input: it is `lem_shadow_unit_left_of_hexagon` (`ShadowPreStructure.θ_rightUnitor_of_hexagon`) at the
   pre-structure of the datum `d`. The former route through `γ''_M` and the contraction `(ZZ')`
   (`lem_shadow_rearrangement_unit_contraction_left_lower_weak`, the triangle rotation and below) is bypassed.
2. *The instance.* `Sh` with `θ` is a shadow pre-structure (`Cattrace.ShadowPreStructure`: `θ`, (N), (H), the unit triangles
   forgotten): (N) is `thetaLower_naturality_left/right d d` (`Cattrace.Paper.ShadowEitherSideNatural`,
   `lem_shadow_either_side_natural_lower`, cast-free, generalized in place to the weak class) and (H) is
   `thetaLower_hexagon_weak d d d` (`Cattrace.Bicategory.Monoidal.Weak.ShadowEitherSideAssoc`, G2's
   `lem_shadow_either_side_assoc_lower_weak`). `θ_rightUnitor_of_hexagon` at it gives `θ_{U,X} ; ⟨r°_X⟩ = ⟨l°_X⟩` for every
   `X : A ⟶ A`: the claim at `X := M`.
3. *The derivation itself* (steps 1-4 of `lem_shadow_unit_left_of_hexagon`, all at the single 0-cell `A`). (a) The hexagon at
   `(X, U, P)` for `X, P : A ⟶ A`: `θ_{X ⊙ U, P} ; ⟨a⁻¹_{P,X,U}⟩ = ⟨a_{X,U,P}⟩ ; θ_{X, U ⊙ P} ; ⟨a_{U,P,X}⟩ ; θ_{U, P ⊙ X}`.
   (b) Naturality rewrites both `θ`'s with a unit through `θ_{X,P}`: in the first variable at `r°_X`,
   `θ_{X ⊙ U, P} = ⟨r°_X ▷ P⟩ ; θ_{X,P} ; ⟨P ◁ r°_X⟩⁻¹`; in the second at `l°_P`,
   `θ_{X, U ⊙ P} = ⟨X ◁ l°_P⟩ ; θ_{X,P} ; ⟨l°_P ▷ X⟩⁻¹`. (c) The triangle axiom `a_{X,U,P} ; (X ◁ l°_P) = r°_X ▷ P`
   (`Bicategory.triangle`) makes both sides begin with the isomorphism `⟨r°_X ▷ P⟩ ; θ_{X,P}`; cancelling it (`cancel_epi`)
   leaves `θ_{U, P ⊙ X} = ⟨a⁻¹_{U,P,X} ; (l°_P ▷ X) ; (P ◁ r°_X)⁻¹ ; a⁻¹_{P,X,U}⟩ = ⟨l°_{P ⊙ X} ; r°_{P ⊙ X}⁻¹⟩` by the coherence
   of `B` (`leftUnitor_comp`, `rightUnitor_comp_inv`; the `bicategory` tactic) — `ShadowPreStructure.θ_id_comp_eq`. (d) For
   `M` take `(X, P) := (U, M)` and use naturality in the second variable at `r°_M : M ⊙ U ⇒ M`:
   `θ_{U,M} = ⟨(U ◁ r°_M)⁻¹ ; l°_{M ⊙ U} ; r°_{M ⊙ U}⁻¹ ; (r°_M ▷ U)⟩ = ⟨l°_M ; r°_M⁻¹⟩` by coherence
   (`ShadowPreStructure.θ_id_eq`); composing with `⟨r°_M⟩` gives `θ_{U,M} ; ⟨r°_M⟩ = ⟨l°_M⟩`. ∎

## The Lean proof, once its two inputs are in the library (stage 3)

The abstract lemma is stated for `ShadowPreStructure (sh : ∀ R : B, (R ⟶ R) ⥤ T)` over a whole bicategory, this theorem for one
datum at one 0-cell. Either (i) the pre-structure of `d` on the one-object full sub-bicategory
`InducedBicategory B (fun _ : PUnit => A)` (`Mathlib.CategoryTheory.Bicategory.InducedBicategory`; hom-categories, associators
and unitors are `B`'s definitionally): `sh _ := Sh`, `θ := θ`, `θ_naturality_left/right := thetaLower_naturality_left/right d d`,
`θ_hexagon := thetaLower_hexagon_weak d d d`, then `exact S.θ_rightUnitor_of_hexagon M`; or (ii) replay `θ_id_comp_eq`
and `θ_id_eq` at `d` (about 30 lines: the hexagon at `(X, 𝟙 A, P)`, the two naturality rewrites, `Bicategory.triangle`,
`cancel_epi`, `bicategory`). For a family `δ` (the use in `ShadowEitherSideShadowWeak`) route (i) is the pre-structure
`{θ := thetaLower (δ _) (δ _), …}` on `B` itself and the proof is `S.θ_rightUnitor_of_hexagon M`, one line.

Conventions as in `Cattrace.Bicategory.Monoidal.ShadowIsomorphism`: composition diagrammatic (`f ≫ g` is the paper's
`f ⊙ g`, `α ≫ β` its `α ; β`); `λ_`, `ρ_`, `α_` the unitors and associator of `B` for `⊙`; `◁`, `▷` the whiskerings.

Imports: the modules of the node's statement dependencies (`ShadowEitherSide`, `ShadowRearrangement`, `ShadowIsomorphism`,
`Weak.Symmetric`, `DualizableWeak`, `Shadow`) and of its stated proof dependencies (`ShadowUnitOfHexagon`,
`ShadowEitherSideNatural`); the hexagon twin adds its import line when it is stated (`stages/2-statements.md` §3.7).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {A : B}
  (d : ShadowDatum .lower A) (M : A ⟶ A)

/-- Private, step 3(c) of the module docstring (`ShadowPreStructure.θ_id_comp_eq` replayed at the datum `d`):
`θ_{U, P ⊙ X} = ⟨l°_{P ⊙ X} ; r°_{P ⊙ X}⁻¹⟩` from the hexagon at `(X, U, P)`, the two naturality rewrites, the triangle,
`cancel_epi` and coherence. -/
private theorem ds_id_comp_eq (X P : A ⟶ A) :
    (thetaLower d d (𝟙 A) (P ≫ X)).hom =
      (shadowFunctor d).map ((λ_ (P ≫ X)).hom ≫ (ρ_ (P ≫ X)).inv) := by
  have hL : (thetaLower d d (X ≫ 𝟙 A) P).hom =
      (shadowFunctor d).map ((ρ_ X).hom ▷ P) ≫ (thetaLower d d X P).hom ≫
        (shadowFunctor d).map (P ◁ (ρ_ X).inv) := by
    rw [reassoc_of% (thetaLower_naturality_left d d (ρ_ X).hom P), ← Functor.map_comp, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Functor.map_id, Category.comp_id]
  have hR : (thetaLower d d X (𝟙 A ≫ P)).hom =
      (shadowFunctor d).map (X ◁ (λ_ P).hom) ≫ (thetaLower d d X P).hom ≫
        (shadowFunctor d).map ((λ_ P).inv ▷ X) := by
    rw [reassoc_of% (thetaLower_naturality_right d d X (λ_ P).hom), ← Functor.map_comp, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Functor.map_id, Category.comp_id]
  have h := thetaLower_hexagon_weak d d d X (𝟙 A) P
  rw [hL, hR] at h
  simp only [Category.assoc] at h
  rw [← Functor.map_comp_assoc (shadowFunctor d) (α_ X (𝟙 A) P).hom (X ◁ (λ_ P).hom), Bicategory.triangle] at h
  rw [cancel_epi, cancel_epi] at h
  rw [← cancel_epi ((shadowFunctor d).map (α_ (𝟙 A) P X).hom),
    ← cancel_epi ((shadowFunctor d).map ((λ_ P).inv ▷ X)), ← h]
  simp only [← Functor.map_comp]
  congr 1
  bicategory

/-- Private, step 3(d) (`ShadowPreStructure.θ_id_eq` replayed at `d`): `θ_{U,X} = ⟨l°_X ; r°_X⁻¹⟩`, from `ds_id_comp_eq`
at `(U, X)` and the naturality of `θ` in the second variable at `r°_X`, by coherence. -/
private theorem ds_id_eq (X : A ⟶ A) :
    (thetaLower d d (𝟙 A) X).hom = (shadowFunctor d).map ((λ_ X).hom ≫ (ρ_ X).inv) := by
  rw [← cancel_epi ((shadowFunctor d).map (𝟙 A ◁ (ρ_ X).hom)), thetaLower_naturality_right, ds_id_comp_eq]
  simp only [← Functor.map_comp]
  congr 1
  bicategory

/-- **The second unit triangle of the lower shadow over a weak symmetric monoidal bicategory** (DAG node
`lem_shadow_either_side_unit_left_lower_weak`; Definition 2.12 (ii), right triangle, `iterated_traces.tex` lines 328-331;
the unit condition the paper does not draw, line 1110): `θ_{U_A,M} ; Sh_A(r°_M) = Sh_A(l°_M)` as 2-cells
`Sh_A(U_A ⊙ M) ⇒ Sh_A(M)`, in the shape of the field `ShadowStructure.θ_rightUnitor`; `Sh_A = shadowFunctor d`,
`θ_{U,M} = thetaLower d d (𝟙 A) M`. The weak twin of `thetaLower_rightUnitor`: the same text over
`SymmetricMonoidalBicategoryWeak B`, every structure cell genuine.

**Proof** (the module docstring, steps 1-3): the instance of `lem_shadow_unit_left_of_hexagon`
(`ShadowPreStructure.θ_rightUnitor_of_hexagon`) at the shadow pre-structure of the datum `d` — `θ := thetaLower d d`,
(N) `thetaLower_naturality_left/right d d` (`Cattrace.Paper.ShadowEitherSideNatural`, generalized in place), (H)
`thetaLower_hexagon_weak d d d` (`Cattrace.Bicategory.Monoidal.Weak.ShadowEitherSideAssoc`, G2's twin). The derivation:
the hexagon at `(X, U, P)`, the naturality rewrites of `θ_{X ⊙ U, P}` and `θ_{X, U ⊙ P}` through `θ_{X,P}`, the triangle
`a ; (X ◁ l°_P) = r°_X ▷ P`, cancellation of the isomorphism `⟨r°_X ▷ P⟩ ; θ_{X,P}`, coherence for the residual structural
2-cell (`θ_{U, P ⊙ X} = ⟨l° ; r°⁻¹⟩`), then `(X, P) := (U, M)` and naturality at `r°_M`. No cusp, no symmetry input. Lean,
once both inputs exist: `S.θ_rightUnitor_of_hexagon M` with `S` the pre-structure of `d` on
`InducedBicategory B (fun _ : PUnit => A)`, or a 30-line replay of `θ_id_comp_eq`/`θ_id_eq` at `d`. -/
@[reassoc]
theorem thetaLower_rightUnitor_weak :
    (thetaLower d d (𝟙 A) M).hom ≫ (shadowFunctor d).map (ρ_ M).hom =
      (shadowFunctor d).map (λ_ M).hom := by
  rw [ds_id_eq, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ShadowDatum

end Cattrace
