import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.BraidingLeftUnitor
import Cattrace.Bicategory.EquivalenceCancelSection

/-!
# The bricks of `lem_syllepsis_unit_left_weak`'s direct route: regions B0, B1, B1b, B2 (re-cut from `SyllepsisUnitLeftWeak`, 2026-11-17)

RE-CUT (G1 hand SU2, 2026-11-17, change record `coord/changes/syllepsis_unit_left_bricks.md`): the public lemmas that stood beside the named
sorry in `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeftWeak` (S15's region B0, SU2's region B1) live here, together with the regions B1b
(`braidUnitOmega_inv_tail`, `braidUnitUPhi_eq_omega`: `Φ_Z` through `Ω_Z⁻¹`) and B2 (`hexSSyllepticForm`, `hexS_eq_syllepticForm`,
`braidUnitUPhiHead_eq_sylleptic`: the sylleptic axiom (3) in `Φ_Z`), so that the part modules of regions B3–B6 can import them without
importing the statement module (dag/README.md, layout rule 1). The statement module imports this one; its theorem is unchanged. Binder of the
B2 section: `[SyllepticMonoidalBicategoryWeak B]` (the axiom). The original module docstring follows.

# The syllepsis at the unit, general strand: `ν_{I,Z}` against the unit cells `ζ_Z`, `u_Z` — WEAK TWIN (statement module's docstring, kept)

DAG node `lem_syllepsis_unit_left_weak` (the `_weak` rule of `dag/README.md`; the lead's ruling of 2026-11-12: a node whose
quasistrict proof is a cast erasure gets a twin): the statement of `Cattrace.Bicategory.Monoidal.SyllepsisUnitLeft`
(`syllepsis_unit_left`, DAG node `lem_syllepsis_unit_left`, G2's module, landing 20261030T214706-G2-3122487) over a symmetric
monoidal bicategory in the FULLY WEAK sense of Campbell–Ponto, Definitions 6.3 and 6.10
(`literature/iterated_traces-src/iterated_traces.tex` lines 961-983 and 1052-1083; Stay's definitions as the paper recalls them,
`literature/stay-compact-closed-bicategories/src/ccb.tex`, no strictness): `Cattrace.SymmetricMonoidalBicategoryWeak`
(`Cattrace.Bicategory.Monoidal.Weak.Symmetric`, node `def_symmetric_monoidal_bicategory_weak`; `coord/changes/weak_classes.md`).

Only the sylleptic structure enters the statement: the braiding `b` (`braid`, `Cattrace.Bicategory.Monoidal.Weak.Braided`,
node `def_braided_monoidal_bicategory_weak`) and its syllepsis `ν_{X,Y} : b_{X,Y} ⊙ b_{Y,X} ≅ U_{X⊗Y}` (`syllepsis X Y`,
`Cattrace.Bicategory.Monoidal.Weak.Sylleptic`, node `def_sylleptic_monoidal_bicategory_weak` (1)), together with the two unit
cells of the braiding at a 0-cell `Z`: `ζ_Z = braidUnitZeta Z : b_{Z,I} ⊙ L_Z ⇒ R_Z` (node `lem_braiding_unit_modifications`
(D1), `Cattrace.Bicategory.Monoidal.BraidingLeftUnitor`) and `u_Z = braidUnitU Z : b_{I,Z} ⊙ R_Z ⇒ L_Z` (node
`lem_braiding_unit` (1), `Cattrace.Bicategory.Monoidal.BraidingUnit`), both bound over the weak braided data
`[BraidedMonoidalBicategoryHexStructWeak B]` since S14's in-place generalization (`coord/changes/weak_generalization.md`). So
every cell named below — `b`, `ν`, `a`, `L`, `R`, the hexagon modifications `R`, `S` and the 2-unitors `λ`, `μ`, `ρ` inside `ζ_Z`
and `u_Z`, the tensorator `χ`, the unit cells `u`, `ζ`, `υ_I` — is a genuine cell of Stay's definition, none a cast.

The statement is the original's with the binder `[SymmetricMonoidalBicategory B]` replaced by
`[SymmetricMonoidalBicategoryWeak B]` and the coherence isomorphisms of `B` for `⊙` written by name
(`Bicategory.associator`, `Bicategory.leftUnitor`: the leads' convention); the argument `Z`, the two sides and their
orientation are the original's (the elaborated 2-cells are the same terms at a quasistrict instance). The sibling instance
`Z = I` is `lem_syllepsis_unit_unit_weak` (`Cattrace.Bicategory.Monoidal.SyllepsisUnitUnitWeak`, `syllepsis_unit_unit_weak`,
G4, the same binder and shape; its quasistrict original `SyllepsisUnitUnit` is parked).

## The claim

For every 0-cell `Z`, with `b := b_{I,Z} = braid I Z : I ⊗ Z → Z ⊗ I`, `b' := b_{Z,I} = braid Z I : Z ⊗ I → I ⊗ Z`,
`L_Z = lunit Z : I ⊗ Z → Z`, `R_Z = runit Z : Z ⊗ I → Z`,

  `a°_{b,b',L_Z} ; (b ◁ ζ_Z) ; u_Z = (ν_{I,Z} ▷ L_Z) ; l°_{L_Z}`

as 2-cells `(b ⊙ b') ⊙ L_Z ⇒ L_Z` of `B(I ⊗ Z, Z)`. TYPING: `a°_{b,b',L_Z} : (b ⊙ b') ⊙ L_Z ⇒ b ⊙ (b' ⊙ L_Z)`;
`b ◁ ζ_Z : b ⊙ (b' ⊙ L_Z) ⇒ b ⊙ R_Z`; `u_Z : b ⊙ R_Z ⇒ L_Z`; `ν_{I,Z} ▷ L_Z : (b ⊙ b') ⊙ L_Z ⇒ U_{I⊗Z} ⊙ L_Z`;
`l°_{L_Z} : U_{I⊗Z} ⊙ L_Z ⇒ L_Z`. Both sides are invertible. In words: the syllepsis of the unit with a 0-cell `Z`, whiskered
by `L_Z`, is the composite of the two unit cells of the braiding at `Z`, `ζ_Z` then `u_Z`.

## Why this is a twin and not the quasistrict theorem

In the quasistrict class `ν_{I,Z}`, `ζ_Z` and `u_Z` are casts (the σ block's `syllepsis_eqToIso`, `isCast_syllepsis`,
`isCast_braidUnitZetaIso`, `isCast_braidUnitUIso`) and `syllepsis_unit_left` is one `IsCast.ext`. Here they are genuine cells,
and the claim is a coherence statement that no axiom of Stay's definition states: his sylleptic axioms (`ccb.tex` l. 1956-2085,
`syllepsis_hexR`, `syllepsis_hexS`) and symmetry axiom (l. 2088-2126, `syllepsis_symmetry`) have no unit axiom for `ν`, and
`braidUnitZeta_agree_weak`, `braidUnitU_naturality`, `braidUnitZeta_naturality` do not mention `ν`. It does NOT follow from the
instance `Z = I` for an arbitrary `Z` (the theorem's docstring, step 2). Under the parent design (P) of
`coord/changes/weak_classes.md` the statement specializes to the landed `syllepsis_unit_left` at a quasistrict `B` through
`SymmetricMonoidalBicategory.toSymmetricMonoidalBicategoryWeak`; in a strict symmetric monoidal 2-category both sides are
identities.

## Conventions

As in `Cattrace.Bicategory.Monoidal.BraidingUnit` and `BraidingLeftUnitor`: composition is diagrammatic (`f ≫ g` is the
node's `f ⊙ g`, `α ≫ β` is "`α` then `β`"), `X ⊗ Y`, `f ⊗ₘ g` (`Cattrace.Bicategory.Monoidal.Struct`), `I = unitObj B`,
`b_{X,Y} = braid X Y`, `b^•_{X,Y} = braidInv X Y`, `η^b = braidUnit`, `ε^b = braidCounit`, `R_{X,Y,Z} = hexR X Y Z`,
`S_{X,Y,Z} = hexS X Y Z`, `R^• = hexRRev`, `S^• = hexSRev`, Stay's `v_{X,Y} = syllepsisMate X Y : b_{X,Y} ≅ b^•_{Y,X}`
(the mate of `ν_{X,Y}` along `b_{Y,X}`), `υ_I = unitorsAgreeIso : L_I ≅ R_I` (`lem_unit_equivalences_agree`); the coherence
isomorphisms of `B` for `⊙` by name. Nothing identifies `b ⊙ b'` with `U_{I⊗Z}`: in the weak class they are distinct 1-cells,
related only by `ν_{I,Z}`.

## The bricks of the direct route, region B0 (stage 3, hand S15, 2026-11-14)

The proof is open; the lemmas before the theorem are region B0 of its direct route (the node's steps 4-9, (B1)-(B6), as
`STATUS.md` of the sandbox records them), all generic in `Z` and over the weakest class that states them, so that the sibling
`syllepsis_unit_unit_weak` can cite them: `L_f`, `R_f` are natural in the 2-cell (`lunitNat_natural₂`, `runitNat_natural₂`);
`I ⊗ −` and `− ⊗ I` are injective on 2-cells (`eq_of_tensorLeftHom₁₁_eq`, `eq_of_tensorRightHom₁₁_eq`, since `L`, `R` are
pseudonatural equivalences and `lem_whisker_cancel_equivalence_section` makes the cancellation a retraction of whiskering);
`L_{I⊗Z} ◁ u_Z = Ψ_Z` and `R_{Z⊗I} ◁ ζ_Z = Ψ'_Z` (`lunit_whiskerLeft_braidUnitU`, `runit_whiskerLeft_braidUnitZeta`); hence the two
unit cells are given on the nose through the tensor with `I`: `I ⊗ u_Z = χ^{I,left}_{b,R_Z} ; Φ_Z` and `ζ_Z ⊗ I = χ^I_{b',L_Z} ; Φ'_Z`
(`tensorLeftHom₁₁_braidUnitU`, `tensorRightHom₁₁_braidUnitZeta`), with `Φ_Z`, `Φ'_Z` the eleven- and ten-cell composites of
`BraidingUnit` and `BraidingLeftUnitor`. Finally the claim follows from its image under `I ⊗ −`
(`syllepsis_unit_left_weak_of_tensorLeft`): `(χ_{b,b'} ▷ (I ⊗ L_Z)) ; a° ; ((I ⊗ b) ◁ (χ⁻¹_{b',L_Z} ; (I ⊗ ζ_Z))) ; Φ_Z =
((I ⊗ ν_{I,Z}) ; ι) ▷ (I ⊗ L_Z) ; l°`, an equation of `B(I ⊗ (I ⊗ Z), I ⊗ Z)` in which `u_Z` no longer occurs; this reduction uses
no symmetry axiom. The pseudofunctor laws of `I ⊗ −` are restated with their types through `⊗ₘ` (`tensorLeftHom₁₁`,
`tensorLeftChi`, `tensorLeftIota`, `tensorLeftHom₁₁_comp`, …): Mathlib's `(tensorLeft I).map₂` forms carry the hom-category of
`(tensorLeft I).obj X`, which `simp` and `rw` do not identify with that of `I ⊗ X`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

section TensorWithUnitBricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `X ⊗ θ`: the image of the 2-cell `θ : s ⟶ t` under `X ⊗ −`, with its type written through `⊗ₘ` (the `hom` of
`tensorLeftIso₁₁` for a 2-cell that need not be invertible; the same term as `(tensorLeft X).map₂ θ`). -/
abbrev tensorLeftHom₁₁ (X : B) {Y Z : B} {s t : Y ⟶ Z} (θ : s ⟶ t) : (𝟙 X ⊗ₘ s) ⟶ (𝟙 X ⊗ₘ t) :=
  (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ θ : (𝟙 X ×ₘ s) ⟶ (𝟙 X ×ₘ t))

/-- `θ ⊗ W`: the image of the 2-cell `θ : s ⟶ t` under `− ⊗ W` (the same term as `(tensorRight W).map₂ θ`). -/
abbrev tensorRightHom₁₁ {X Y : B} {s t : X ⟶ Y} (θ : s ⟶ t) (W : B) : (s ⊗ₘ 𝟙 W) ⟶ (t ⊗ₘ 𝟙 W) :=
  (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 W) : (s ×ₘ 𝟙 W) ⟶ (t ×ₘ 𝟙 W))

/-- `χ^{X,left}_{f,g} : X ⊗ (f ⊙ g) ≅ (X ⊗ f) ⊙ (X ⊗ g)`, the composition constraint of `X ⊗ −`, typed through `⊗ₘ`
(at `X = I`, `f = b_{I,Z}`, `g = R_Z` it is `braidUnitUChi Z`). -/
abbrev tensorLeftChi (X : B) {Y Z W : B} (f : Y ⟶ Z) (g : Z ⟶ W) :
    (𝟙 X ⊗ₘ (f ≫ g)) ≅ (𝟙 X ⊗ₘ f) ≫ (𝟙 X ⊗ₘ g) :=
  (tensorLeft X).mapComp f g

/-- `ι^{X,left}_Y : X ⊗ U_Y ≅ U_{X⊗Y}`, the unit constraint of `X ⊗ −`, typed through `⊗ₘ`. -/
abbrev tensorLeftIota (X Y : B) : (𝟙 X ⊗ₘ 𝟙 Y) ≅ 𝟙 (X ⊗ Y) :=
  (tensorLeft X).mapId Y

/-- `X ⊗ −` on a vertical composite. -/
theorem tensorLeftHom₁₁_comp (X : B) {Y Z : B} {f g h : Y ⟶ Z} (θ : f ⟶ g) (θ' : g ⟶ h) :
    tensorLeftHom₁₁ X (θ ≫ θ') = tensorLeftHom₁₁ X θ ≫ tensorLeftHom₁₁ X θ' :=
  (tensorLeft X).map₂_comp θ θ'

/-- `X ⊗ −` on a left whiskering (Mathlib's `map₂_whisker_left`, typed through `⊗ₘ`). -/
theorem tensorLeftHom₁₁_whiskerLeft (X : B) {Y Z W : B} (f : Y ⟶ Z) {g h : Z ⟶ W} (θ : g ⟶ h) :
    tensorLeftHom₁₁ X (f ◁ θ) =
      (tensorLeftChi X f g).hom ≫ (𝟙 X ⊗ₘ f) ◁ tensorLeftHom₁₁ X θ ≫ (tensorLeftChi X f h).inv :=
  Pseudofunctor.map₂_whisker_left (tensorLeft X) f θ

/-- `X ⊗ −` on a right whiskering (Mathlib's `map₂_whisker_right`, typed through `⊗ₘ`). -/
theorem tensorLeftHom₁₁_whiskerRight (X : B) {Y Z W : B} {f g : Y ⟶ Z} (θ : f ⟶ g) (h : Z ⟶ W) :
    tensorLeftHom₁₁ X (θ ▷ h) =
      (tensorLeftChi X f h).hom ≫ tensorLeftHom₁₁ X θ ▷ (𝟙 X ⊗ₘ h) ≫ (tensorLeftChi X g h).inv :=
  Pseudofunctor.map₂_whisker_right (tensorLeft X) θ h

/-- `X ⊗ −` on the associator of `B` (Mathlib's `map₂_associator`, typed through `⊗ₘ`). -/
theorem tensorLeftHom₁₁_associator (X : B) {Y Z W V : B} (f : Y ⟶ Z) (g : Z ⟶ W) (h : W ⟶ V) :
    tensorLeftHom₁₁ X (α_ f g h).hom =
      (tensorLeftChi X (f ≫ g) h).hom ≫ (tensorLeftChi X f g).hom ▷ (𝟙 X ⊗ₘ h) ≫ (α_ _ _ _).hom ≫
        (𝟙 X ⊗ₘ f) ◁ (tensorLeftChi X g h).inv ≫ (tensorLeftChi X f (g ≫ h)).inv :=
  Pseudofunctor.map₂_associator (tensorLeft X) f g h

/-- `X ⊗ −` on the left unitor of `B` (Mathlib's `map₂_left_unitor`, typed through `⊗ₘ`). -/
theorem tensorLeftHom₁₁_leftUnitor (X : B) {Y Z : B} (f : Y ⟶ Z) :
    tensorLeftHom₁₁ X (λ_ f).hom =
      (tensorLeftChi X (𝟙 Y) f).hom ≫ (tensorLeftIota X Y).hom ▷ (𝟙 X ⊗ₘ f) ≫ (λ_ _).hom :=
  Pseudofunctor.map₂_left_unitor (tensorLeft X) f

/-- The pseudonaturality 2-cell `L_f` of the left unitor is natural in the 2-cell `θ : f ⟶ g`
(`naturality_naturality` of `L`; the statement of `lunitNat_natural` of `DualPairHomEquiv`, there over the quasistrict class,
written through `tensorLeftHom₁₁`). -/
theorem lunitNat_natural₂ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    tensorLeftHom₁₁ (unitObj B) θ ▷ lunit Y ≫ (lunitNat g).hom = (lunitNat f).hom ≫ lunit X ◁ θ :=
  (lunitEquiv B).hom.naturality_naturality θ

/-- The pseudonaturality 2-cell `R_f` of the right unitor is natural in the 2-cell `θ : f ⟶ g`
(`naturality_naturality` of `R`; the statement of `runitNat_natural` of `TensoratorCellsNatural`, written through
`tensorRightHom₁₁`; not imported, its module reaching into `Cattrace.Paper`). -/
theorem runitNat_natural₂ {X Y : B} {f g : X ⟶ Y} (θ : f ⟶ g) :
    tensorRightHom₁₁ θ (unitObj B) ▷ runit Y ≫ (runitNat g).hom = (runitNat f).hom ≫ runit X ◁ θ :=
  (runitEquiv B).hom.naturality_naturality θ

/-- **`I ⊗ −` is injective on 2-cells** (region B0 of DAG node `lem_syllepsis_unit_left_weak`): `L` is a pseudonatural
equivalence, so `I ⊗ θ = I ⊗ θ'` gives `L_X ◁ θ = L_X ◁ θ'` by `lunitNat_natural₂` and `θ = θ'` by the left cancellation
along `L_X` (`Bicategory.leftCancel_whiskerLeft`, `lem_whisker_cancel_equivalence_section`). -/
theorem eq_of_tensorLeftHom₁₁_eq {X Y : B} {f g : X ⟶ Y} {θ θ' : f ⟶ g}
    (h : tensorLeftHom₁₁ (unitObj B) θ = tensorLeftHom₁₁ (unitObj B) θ') : θ = θ' := by
  have h1 := lunitNat_natural₂ θ
  rw [h, lunitNat_natural₂ θ'] at h1
  have h2 : lunit X ◁ θ = lunit X ◁ θ' := ((cancel_epi (lunitNat f).hom).mp h1).symm
  have h3 := congrArg
    (fun t => Bicategory.leftCancel (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X) t) h2
  exact (Bicategory.leftCancel_whiskerLeft _ θ).symm.trans
    (h3.trans (Bicategory.leftCancel_whiskerLeft _ θ'))

/-- **`− ⊗ I` is injective on 2-cells**: the mirror of `eq_of_tensorLeftHom₁₁_eq`, along `R_X`. -/
theorem eq_of_tensorRightHom₁₁_eq {X Y : B} {f g : X ⟶ Y} {θ θ' : f ⟶ g}
    (h : tensorRightHom₁₁ θ (unitObj B) = tensorRightHom₁₁ θ' (unitObj B)) : θ = θ' := by
  have h1 := runitNat_natural₂ θ
  rw [h, runitNat_natural₂ θ'] at h1
  have h2 : runit X ◁ θ = runit X ◁ θ' := ((cancel_epi (runitNat f).hom).mp h1).symm
  have h3 := congrArg
    (fun t => Bicategory.leftCancel (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X) t) h2
  exact (Bicategory.leftCancel_whiskerLeft _ θ).symm.trans
    (h3.trans (Bicategory.leftCancel_whiskerLeft _ θ'))

end TensorWithUnitBricks

section UnitCellsThroughTensor

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `Ψ_Z` of `lem_braiding_unit` (1b) as a plain composite: `L⁻¹_{b ⊙ R_Z} ; (χ^{I,left} ▷ L_Z) ; (Φ_Z ▷ L_Z) ; L_{L_Z}` (the
`≪⊗≫` of `braidUnitUPsiIso` insert identities). -/
theorem braidUnitUPsi_eq (Z : B) :
    braidUnitUPsi Z = (lunitNat (braid (unitObj B) Z ≫ runit Z)).inv ≫
      (braidUnitUChi Z).hom ▷ lunit Z ≫ braidUnitUPhi Z ▷ lunit Z ≫ (lunitNat (lunit Z)).hom := by
  simp [braidUnitUPsi, braidUnitUPsiIso, bicategoricalIsoComp]

/-- `Ψ'_Z` of `lem_braiding_unit_modifications` (b) as a plain composite:
`R⁻¹_{b' ⊙ L_Z} ; (χ^I ▷ R_Z) ; (Φ'_Z ▷ R_Z) ; R_{R_Z}`. -/
theorem braidUnitZetaPsi_eq (Z : B) :
    braidUnitZetaPsi Z = (runitNat (braid Z (unitObj B) ≫ lunit Z)).inv ≫
      (braidUnitZetaChi Z).hom ▷ runit Z ≫ braidUnitZetaPhi Z ▷ runit Z ≫ (runitNat (runit Z)).hom := by
  simp [braidUnitZetaPsi, braidUnitZetaPsiIso, bicategoricalIsoComp]

/-- `L_{I⊗Z} ◁ u_Z = Ψ_Z`: the cancellation `u_Z = L_{I⊗Z} \ Ψ_Z` is a retraction of whiskering by `L_{I⊗Z}`
(`Bicategory.whiskerLeft_leftCancel` with the triangle identity of the adjoint equivalence `L_{I⊗Z}`,
`lem_whisker_cancel_equivalence_section`). -/
theorem lunit_whiskerLeft_braidUnitU (Z : B) :
    lunit (unitObj B ⊗ Z) ◁ braidUnitU Z = braidUnitUPsi Z :=
  Bicategory.whiskerLeft_leftCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) (unitObj B ⊗ Z))
    (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ Z))
    ((lunitEquiv B).app (unitObj B ⊗ Z)).left_triangle_hom (braidUnitUPsi Z)

/-- `R_{Z⊗I} ◁ ζ_Z = Ψ'_Z`: the mirror of `lunit_whiskerLeft_braidUnitU`. -/
theorem runit_whiskerLeft_braidUnitZeta (Z : B) :
    runit (Z ⊗ unitObj B) ◁ braidUnitZeta Z = braidUnitZetaPsi Z :=
  Bicategory.whiskerLeft_leftCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (Z ⊗ unitObj B))
    (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) (Z ⊗ unitObj B))
    ((runitEquiv B).app (Z ⊗ unitObj B)).left_triangle_hom (braidUnitZetaPsi Z)

/-- **`I ⊗ u_Z = χ^{I,left}_{b,R_Z} ; Φ_Z`** (region B0 of DAG node `lem_syllepsis_unit_left_weak`): through `I ⊗ −` the unit
cell `u_Z` of `lem_braiding_unit` is the eleven-cell composite `Φ_Z` it was built from, after the composition constraint. From
`L_{I⊗Z} ◁ u_Z = Ψ_Z`, the naturality of `L` in the 2-cell `u_Z` (`lunitNat_natural₂`) and the right cancellation along `L_Z`
(`Bicategory.rightCancel_whiskerRight`). -/
theorem tensorLeftHom₁₁_braidUnitU (Z : B) :
    tensorLeftHom₁₁ (unitObj B) (braidUnitU Z) = (braidUnitUChi Z).hom ≫ braidUnitUPhi Z := by
  have h1 := lunitNat_natural₂ (braidUnitU Z)
  rw [lunit_whiskerLeft_braidUnitU, braidUnitUPsi_eq, Iso.hom_inv_id_assoc] at h1
  have h2 : tensorLeftHom₁₁ (unitObj B) (braidUnitU Z) ▷ lunit Z =
      ((braidUnitUChi Z).hom ≫ braidUnitUPhi Z) ▷ lunit Z :=
    (cancel_mono (lunitNat (lunit Z)).hom).mp (by rw [h1, comp_whiskerRight, Category.assoc])
  have h3 := congrArg
    (fun t => Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Z) t) h2
  exact (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (h3.trans (Bicategory.rightCancel_whiskerRight _ _))

/-- **`ζ_Z ⊗ I = χ^I_{b',L_Z} ; Φ'_Z`**: the mirror of `tensorLeftHom₁₁_braidUnitU` for the unit cell `ζ_Z` of
`lem_braiding_unit_modifications` (D1), through `− ⊗ I`. -/
theorem tensorRightHom₁₁_braidUnitZeta (Z : B) :
    tensorRightHom₁₁ (braidUnitZeta Z) (unitObj B) = (braidUnitZetaChi Z).hom ≫ braidUnitZetaPhi Z := by
  have h1 := runitNat_natural₂ (braidUnitZeta Z)
  rw [runit_whiskerLeft_braidUnitZeta, braidUnitZetaPsi_eq, Iso.hom_inv_id_assoc] at h1
  have h2 : tensorRightHom₁₁ (braidUnitZeta Z) (unitObj B) ▷ runit Z =
      ((braidUnitZetaChi Z).hom ≫ braidUnitZetaPhi Z) ▷ runit Z :=
    (cancel_mono (runitNat (runit Z)).hom).mp (by rw [h1, comp_whiskerRight, Category.assoc])
  have h3 := congrArg
    (fun t => Bicategory.rightCancel (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) Z) t) h2
  exact (Bicategory.rightCancel_whiskerRight _ _).symm.trans
    (h3.trans (Bicategory.rightCancel_whiskerRight _ _))

end UnitCellsThroughTensor

section ClaimThroughTensor

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The claim of `lem_syllepsis_unit_left_weak` follows from its image under `I ⊗ −`** (region B0, the reduction (★)):
if `(χ_{b,b'} ▷ (I ⊗ L_Z)) ; a° ; ((I ⊗ b) ◁ (χ⁻¹_{b',L_Z} ; (I ⊗ ζ_Z))) ; Φ_Z = ((I ⊗ ν_{I,Z}) ; ι_{I⊗Z}) ▷ (I ⊗ L_Z) ; l°` in
`B(I ⊗ (I ⊗ Z), I ⊗ Z)`, then `a° ; (b ◁ ζ_Z) ; u_Z = (ν_{I,Z} ▷ L_Z) ; l°`. By `eq_of_tensorLeftHom₁₁_eq`, the pseudofunctor laws
of `I ⊗ −` (`tensorLeftHom₁₁_comp`, `_associator`, `_whiskerLeft`, `_whiskerRight`, `_leftUnitor`) and
`tensorLeftHom₁₁_braidUnitU`; `u_Z` no longer occurs in the hypothesis, and no symmetry axiom is used. Bound over the
sylleptic structure (the syllepsis is all it needs). -/
theorem syllepsis_unit_left_weak_of_tensorLeft (Z : B)
    (h : (tensorLeftChi (unitObj B) (braid (unitObj B) Z) (braid Z (unitObj B))).hom ▷
          (𝟙 (unitObj B) ⊗ₘ lunit Z) ≫
        (α_ _ _ _).hom ≫
        (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ◁
          ((tensorLeftChi (unitObj B) (braid Z (unitObj B)) (lunit Z)).inv ≫
            tensorLeftHom₁₁ (unitObj B) (braidUnitZeta Z)) ≫
        braidUnitUPhi Z =
      (tensorLeftHom₁₁ (unitObj B) (syllepsis (unitObj B) Z).hom ≫
          (tensorLeftIota (unitObj B) (unitObj B ⊗ Z)).hom) ▷ (𝟙 (unitObj B) ⊗ₘ lunit Z) ≫
        (λ_ (𝟙 (unitObj B) ⊗ₘ lunit Z)).hom) :
    (Bicategory.associator (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        braid (unitObj B) Z ◁ braidUnitZeta Z ≫ braidUnitU Z =
      (syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (Bicategory.leftUnitor (lunit Z)).hom := by
  apply eq_of_tensorLeftHom₁₁_eq
  rw [tensorLeftHom₁₁_comp, tensorLeftHom₁₁_comp, tensorLeftHom₁₁_comp, tensorLeftHom₁₁_associator,
    tensorLeftHom₁₁_whiskerLeft, tensorLeftHom₁₁_whiskerRight, tensorLeftHom₁₁_leftUnitor,
    tensorLeftHom₁₁_braidUnitU]
  have hχ : braidUnitUChi Z = tensorLeftChi (unitObj B) (braid (unitObj B) Z) (runit Z) := rfl
  rw [hχ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp, comp_whiskerRight] at h ⊢
  rw [h]

end ClaimThroughTensor

section BridgeOmega

/-! ### Region B1 of the direct route (hand SU2, 2026-11-17): the bridge between the two cancellation worlds

`u_Z` is characterized by `L_{I⊗Z} ◁ u_Z = Ψ_Z` (domain `I ⊗ (I ⊗ Z)`), `ζ_Z` by `R_{Z⊗I} ◁ ζ_Z = Ψ'_Z` (domain `(Z ⊗ I) ⊗ I`). The claim, whiskered on
the left by `L_{I⊗Z}`, contains `(L_{I⊗Z} ⊙ b_{I,Z}) ◁ ζ_Z`; the invertible 2-cell `Ω_Z : L_{I⊗Z} ⊙ b_{I,Z} ≅ Q ⊙ R_{Z⊗I}`, with `Q = hexSSrc I I Z =
a^•_{I,I,Z} ⊙ b_{I⊗I,Z} ⊙ a^•_{Z,I,I}` the hexagon path, turns it into `Q ◁ (R_{Z⊗I} ◁ ζ_Z) = Q ◁ Ψ'_Z` by the interchange law. `Ω_Z` is `u_Z`'s own dressing
tail read backwards (`Φ6`, `Φ7`, `Φ8`, `Φ10`, `Φ11` of `braidUnitUPhiIso` and the cancellation `θ₁^Z = L_{L_Z} / L_Z`): no braiding beyond the hexagon
middle `b_{I⊗I,Z}` occurs, so the bridge needs neither `braidNat (𝟙 I) ζ_Z` (`b_{I,Z⊗I}`) nor the Breen axiom. With it the claim follows from one
equation (W) of `B(I ⊗ (I ⊗ Z), Z)` in which `u_Z`, `ζ_Z` no longer occur (`syllepsis_unit_left_weak_of_whiskered`). -/

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `θ₁^Z : U_I ⊗ L_Z ≅ L_{I⊗Z}`, the right cancellation along the adjoint equivalence `L_Z` of the pseudonaturality 2-cell `L_{L_Z}`
(the cell of `lem_unit_identity_lambda_mu_upsilon`'s statement; `unitorsAgreeStep₁` at `Z = I`). -/
abbrev lunitRightCancel (Z : B) : (𝟙 (unitObj B) ⊗ₘ lunit Z) ≅ lunit (unitObj B ⊗ Z) :=
  Bicategory.rightCancelIso (e := lunit Z) (e' := lunitInv Z)
    (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) Z) (lunitNat (lunit Z))

/-- **`Ω_Z : L_{I⊗Z} ⊙ b_{I,Z} ≅ Q ⊙ R_{Z⊗I}`** (region B1), `Q = hexSSrc I I Z`: `θ₁^Z⁻¹ ▷ b` (to `(U_I ⊗ L_Z) ⊙ b`), `(ε^a_{I,I,Z})⁻¹` (to
`a^• ⊙ a ⊙ (U_I ⊗ L_Z) ⊙ b`), `a^• ◁ μ_{I,Z}⁻¹ ▷ b` (to `a^• ⊙ (R_I ⊗ U_Z) ⊙ b`), `a^• ◁ b_{(R_I,U_Z)}` (to `a^• ⊙ b_{I⊗I,Z} ⊙ (U_Z ⊗ R_I)`),
`(ε^a_{Z,I,I})⁻¹` (to `a^• ⊙ b_{I⊗I,Z} ⊙ a^• ⊙ a ⊙ (U_Z ⊗ R_I)`), `Q ◁ ρ_{Z,I}⁻¹` (to `Q ⊙ R_{Z⊗I}`); the associators of `B` by `≪⊗≫`. -/
def braidUnitOmegaIso (Z : B) :
    lunit (unitObj B ⊗ Z) ≫ braid (unitObj B) Z ≅
      hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B) :=
  whiskerRightIso (lunitRightCancel Z).symm (braid (unitObj B) Z) ≪⊗≫
  whiskerRightIso (assocCounit (unitObj B) (unitObj B) Z).symm
    ((𝟙 (unitObj B) ⊗ₘ lunit Z) ≫ braid (unitObj B) Z) ≪⊗≫
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) Z)
    (whiskerRightIso (middleTwoUnitor (unitObj B) Z).symm (braid (unitObj B) Z)) ≪⊗≫
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) Z) (braidNat (runit (unitObj B)) (𝟙 Z)) ≪⊗≫
  whiskerLeftIso (assocInv (unitObj B) (unitObj B) Z ≫ braid (unitObj B ⊗ unitObj B) Z)
    (whiskerRightIso (assocCounit Z (unitObj B) (unitObj B)).symm (𝟙 Z ⊗ₘ runit (unitObj B))) ≪⊗≫
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z) (rightTwoUnitor Z (unitObj B)).symm ≪⊗≫
  Iso.refl _

/-- `(L_{I⊗Z} ⊙ b) ◁ ζ_Z = Ω_Z ; (Q ◁ Ψ'_Z) ; Ω_Z⁻¹` (with the associators of `B`): the interchange law with `Ω_Z`, then
`R_{Z⊗I} ◁ ζ_Z = Ψ'_Z` (`runit_whiskerLeft_braidUnitZeta`). -/
theorem lunit_braid_whiskerLeft_braidUnitZeta (Z : B) :
    (lunit (unitObj B ⊗ Z) ≫ braid (unitObj B) Z) ◁ braidUnitZeta Z =
      (braidUnitOmegaIso Z).hom ▷ (braid Z (unitObj B) ≫ lunit Z) ≫
        (α_ (hexSSrc (unitObj B) (unitObj B) Z) (runit (Z ⊗ unitObj B)) (braid Z (unitObj B) ≫ lunit Z)).hom ≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ braidUnitZetaPsi Z ≫
        (α_ (hexSSrc (unitObj B) (unitObj B) Z) (runit (Z ⊗ unitObj B)) (runit Z)).inv ≫
        (braidUnitOmegaIso Z).inv ▷ runit Z := by
  rw [← runit_whiskerLeft_braidUnitZeta, ← cancel_mono ((braidUnitOmegaIso Z).hom ▷ runit Z)]
  simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [whisker_exchange, comp_whiskerLeft]

end BridgeOmega

section PhiThroughOmega

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- `Φ1 ; … ; Φ5` of `braidUnitUPhiIso Z`: `(I ⊗ b) ⊙ (I ⊗ R_Z) ⇒ Q ⊙ R_{Z⊗I} ⊙ b^•_{I,Z}` — the insertion of `a^• ⊙ a` and `(b ⊗ I) ⊙ (b^• ⊗ I)`,
the hexagon `S⁻¹_{I,I,Z}`, `ρ_{I,Z}⁻¹` and `R_{b^•_{I,Z}}` (the cells before the dressing tail that `braidUnitOmegaIso` reads backwards). -/
def braidUnitUPhiHead (Z : B) :
    (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z) ≅
      hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B) ≫ braidInv (unitObj B) Z :=
  Iso.refl _ ≪⊗≫
  whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z)
    (assocCounit (unitObj B) Z (unitObj B)).symm) (𝟙 (unitObj B) ⊗ₘ runit Z) ≪⊗≫
  whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z)
    (whiskerLeftIso (assocInv (unitObj B) Z (unitObj B))
      (whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B))))
    (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≪⊗≫
  whiskerRightIso (hexS (unitObj B) (unitObj B) Z).symm
    ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
      (𝟙 (unitObj B) ⊗ₘ runit Z)) ≪⊗≫
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z)
    (whiskerLeftIso (braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) Z).symm) ≪⊗≫
  whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z) (runitNat (braidInv (unitObj B) Z)) ≪⊗≫
  Iso.refl _

/-! `braidUnitUPhi_eq_omega` (Φ_Z = (Φ1 ; … ; Φ5) ; (Ω_Z⁻¹ ▷ b^•) ; (L_{I⊗Z} ◁ (η^b)⁻¹) ; r° ; θ₁^Z⁻¹): IN PROGRESS (hand SU2, 19:41Z): statement
typechecks; the four-step proof (unfold + `bicategory`; insert θ₁θ₁⁻¹; one `whisker_exchange`; unfold Ω_Z + `bicategory`) failed on the bracketing of the
explicit chain `X = Φ10 ; Φ11 ; θ₁` (needs `α⁻¹` and `λ°` between `ε^a ▷ _` and `θ₁`) and on the unfolding of `(≪⊗≫).inv` in the last step; kept out of
the module until it compiles (needed from region B3 on, not by (W)). -/

end PhiThroughOmega

section ClaimThroughWhiskering

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **The claim of `lem_syllepsis_unit_left_weak` follows from one equation (W) of `B(I ⊗ (I ⊗ Z), Z)` with no `u_Z` and no `ζ_Z`** (region B1):
if `L_{I⊗Z} ◁ a° ; a°⁻¹ ; (Ω_Z ▷ (b' ⊙ L_Z)) ; a° ; (Q ◁ Ψ'_Z) ; a°⁻¹ ; (Ω_Z⁻¹ ▷ R_Z) ; a° ; Ψ_Z = L_{I⊗Z} ◁ ((ν_{I,Z} ▷ L_Z) ; l°)`, then
`a° ; (b ◁ ζ_Z) ; u_Z = (ν_{I,Z} ▷ L_Z) ; l°`. By the injectivity of `L_{I⊗Z} ◁ −` (`Bicategory.leftCancel_whiskerLeft`,
`lem_whisker_cancel_equivalence_section`), `L_{I⊗Z} ◁ u_Z = Ψ_Z` (`lunit_whiskerLeft_braidUnitU`) and `lunit_braid_whiskerLeft_braidUnitZeta`. No
symmetry axiom; bound over the sylleptic structure. -/
theorem syllepsis_unit_left_weak_of_whiskered (Z : B)
    (h : lunit (unitObj B ⊗ Z) ◁ (α_ (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        (α_ (lunit (unitObj B ⊗ Z)) (braid (unitObj B) Z) (braid Z (unitObj B) ≫ lunit Z)).inv ≫
        (braidUnitOmegaIso Z).hom ▷ (braid Z (unitObj B) ≫ lunit Z) ≫
        (α_ (hexSSrc (unitObj B) (unitObj B) Z) (runit (Z ⊗ unitObj B)) (braid Z (unitObj B) ≫ lunit Z)).hom ≫
        hexSSrc (unitObj B) (unitObj B) Z ◁ braidUnitZetaPsi Z ≫
        (α_ (hexSSrc (unitObj B) (unitObj B) Z) (runit (Z ⊗ unitObj B)) (runit Z)).inv ≫
        (braidUnitOmegaIso Z).inv ▷ runit Z ≫
        (α_ (lunit (unitObj B ⊗ Z)) (braid (unitObj B) Z) (runit Z)).hom ≫
        braidUnitUPsi Z =
      lunit (unitObj B ⊗ Z) ◁ ((syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (λ_ (lunit Z)).hom)) :
    (Bicategory.associator (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        braid (unitObj B) Z ◁ braidUnitZeta Z ≫ braidUnitU Z =
      (syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (Bicategory.leftUnitor (lunit Z)).hom := by
  have key : lunit (unitObj B ⊗ Z) ◁
      ((α_ (braid (unitObj B) Z) (braid Z (unitObj B)) (lunit Z)).hom ≫
        braid (unitObj B) Z ◁ braidUnitZeta Z ≫ braidUnitU Z) =
      lunit (unitObj B ⊗ Z) ◁ ((syllepsis (unitObj B) Z).hom ▷ lunit Z ≫ (λ_ (lunit Z)).hom) := by
    have hζ : lunit (unitObj B ⊗ Z) ◁ braid (unitObj B) Z ◁ braidUnitZeta Z =
        (α_ (lunit (unitObj B ⊗ Z)) (braid (unitObj B) Z) (braid Z (unitObj B) ≫ lunit Z)).inv ≫
          (lunit (unitObj B ⊗ Z) ≫ braid (unitObj B) Z) ◁ braidUnitZeta Z ≫
          (α_ (lunit (unitObj B ⊗ Z)) (braid (unitObj B) Z) (runit Z)).hom := by
      rw [comp_whiskerLeft]; simp
    rw [← h, whiskerLeft_comp, whiskerLeft_comp, lunit_whiskerLeft_braidUnitU, hζ,
      lunit_braid_whiskerLeft_braidUnitZeta]
    simp only [Category.assoc]
  exact (Bicategory.leftCancel_whiskerLeft
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ Z)) _).symm.trans
    ((congrArg (fun t => Bicategory.leftCancel
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B ⊗ Z)) t) key).trans
    (Bicategory.leftCancel_whiskerLeft _ _))

end ClaimThroughWhiskering

section PhiThroughOmegaProofs

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The dressing tail `Φ6 ; … ; Φ11` through `Ω_Z⁻¹`: `(Ω_Z⁻¹ ▷ b^•) ; (L_{I⊗Z} ◁ (η^b)⁻¹) ; r° ; θ₁^Z⁻¹ = Φ6 ; Φ7 ; Φ8 ; Φ9 ; Φ10 ; Φ11`. -/
theorem braidUnitOmega_inv_tail (Z : B) :
    (braidUnitOmegaIso Z).inv ▷ braidInv (unitObj B) Z ⊗≫
        lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv ⊗≫ (lunitRightCancel Z).inv =
      𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B)) ≫ braidInv (unitObj B) Z) ⊗≫
      hexSSrc (unitObj B) (unitObj B) Z ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ braidInv (unitObj B) Z) ⊗≫
      (assocInv (unitObj B) (unitObj B) Z ≫ braid (unitObj B ⊗ unitObj B) Z) ◁
        ((assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) Z)) ⊗≫
      assocInv (unitObj B) (unitObj B) Z ◁ ((braidNat (runit (unitObj B)) (𝟙 Z)).inv ▷ braidInv (unitObj B) Z) ⊗≫
      (assocInv (unitObj B) (unitObj B) Z ≫ (runit (unitObj B) ⊗ₘ 𝟙 Z)) ◁ (braidUnit (unitObj B) Z).inv ⊗≫
      assocInv (unitObj B) (unitObj B) Z ◁ (middleTwoUnitor (unitObj B) Z).hom ⊗≫
      (assocCounit (unitObj B) (unitObj B) Z).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit Z) ⊗≫ 𝟙 (𝟙 (unitObj B) ⊗ₘ lunit Z) := by
  -- X := Φ10 ; Φ11 ; θ₁ : a^• ⊙ (R_I ⊗ Z) ⟶ L_{I⊗Z}
  calc _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B)) ≫ braidInv (unitObj B) Z) ⊗≫
      hexSSrc (unitObj B) (unitObj B) Z ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ braidInv (unitObj B) Z) ⊗≫
          (assocInv (unitObj B) (unitObj B) Z ≫ braid (unitObj B ⊗ unitObj B) Z) ◁
            ((assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) Z)) ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁ ((braidNat (runit (unitObj B)) (𝟙 Z)).inv ▷ braidInv (unitObj B) Z) ⊗≫
          ((assocInv (unitObj B) (unitObj B) Z ◁ (middleTwoUnitor (unitObj B) Z).hom ≫
              (α_ (assocInv (unitObj B) (unitObj B) Z) (assoc (unitObj B) (unitObj B) Z) (𝟙 (unitObj B) ⊗ₘ lunit Z)).inv ≫
              (assocCounit (unitObj B) (unitObj B) Z).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit Z) ≫
              (λ_ (𝟙 (unitObj B) ⊗ₘ lunit Z)).hom ≫ (lunitRightCancel Z).hom) ▷
                (braid (unitObj B) Z ≫ braidInv (unitObj B) Z) ≫
            lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv) ⊗≫
          (lunitRightCancel Z).inv := by
        simp only [braidUnitOmegaIso, bicategoricalIsoComp, Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv,
          whiskerRightIso_inv, Iso.symm_inv, Category.assoc]
        bicategory
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B)) ≫ braidInv (unitObj B) Z) ⊗≫
      hexSSrc (unitObj B) (unitObj B) Z ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ braidInv (unitObj B) Z) ⊗≫
          (assocInv (unitObj B) (unitObj B) Z ≫ braid (unitObj B ⊗ unitObj B) Z) ◁
            ((assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) Z)) ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁ ((braidNat (runit (unitObj B)) (𝟙 Z)).inv ▷ braidInv (unitObj B) Z) ⊗≫
          ((assocInv (unitObj B) (unitObj B) Z ≫ (runit (unitObj B) ⊗ₘ 𝟙 Z)) ◁ (braidUnit (unitObj B) Z).inv ≫
            (assocInv (unitObj B) (unitObj B) Z ◁ (middleTwoUnitor (unitObj B) Z).hom ≫
              (α_ (assocInv (unitObj B) (unitObj B) Z) (assoc (unitObj B) (unitObj B) Z) (𝟙 (unitObj B) ⊗ₘ lunit Z)).inv ≫
              (assocCounit (unitObj B) (unitObj B) Z).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit Z) ≫
              (λ_ (𝟙 (unitObj B) ⊗ₘ lunit Z)).hom ≫ (lunitRightCancel Z).hom) ▷ 𝟙 (unitObj B ⊗ Z)) ⊗≫
          (lunitRightCancel Z).inv := by
        rw [← whisker_exchange]
    _ = 𝟙 ((hexSSrc (unitObj B) (unitObj B) Z ≫ runit (Z ⊗ unitObj B)) ≫ braidInv (unitObj B) Z) ⊗≫
      hexSSrc (unitObj B) (unitObj B) Z ◁ ((rightTwoUnitor Z (unitObj B)).hom ▷ braidInv (unitObj B) Z) ⊗≫
          (assocInv (unitObj B) (unitObj B) Z ≫ braid (unitObj B ⊗ unitObj B) Z) ◁
            ((assocCounit Z (unitObj B) (unitObj B)).hom ▷ ((𝟙 Z ⊗ₘ runit (unitObj B)) ≫ braidInv (unitObj B) Z)) ⊗≫
          assocInv (unitObj B) (unitObj B) Z ◁ ((braidNat (runit (unitObj B)) (𝟙 Z)).inv ▷ braidInv (unitObj B) Z) ⊗≫
          ((assocInv (unitObj B) (unitObj B) Z ≫ (runit (unitObj B) ⊗ₘ 𝟙 Z)) ◁ (braidUnit (unitObj B) Z).inv ≫
            (assocInv (unitObj B) (unitObj B) Z ◁ (middleTwoUnitor (unitObj B) Z).hom ≫
              (α_ (assocInv (unitObj B) (unitObj B) Z) (assoc (unitObj B) (unitObj B) Z) (𝟙 (unitObj B) ⊗ₘ lunit Z)).inv ≫
              (assocCounit (unitObj B) (unitObj B) Z).hom ▷ (𝟙 (unitObj B) ⊗ₘ lunit Z) ≫
              (λ_ (𝟙 (unitObj B) ⊗ₘ lunit Z)).hom ≫ (lunitRightCancel Z).hom) ▷ 𝟙 (unitObj B ⊗ Z) ≫
            (ρ_ (lunit (unitObj B ⊗ Z))).hom ≫ (lunitRightCancel Z).inv) ⊗≫
          𝟙 (𝟙 (unitObj B) ⊗ₘ lunit Z) := by
        bicategory
    _ = _ := by
        simp only [whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc]
        bicategory
        all_goals simp

/-- **`Φ_Z` through `Ω_Z`**: `Φ_Z = (Φ1 ; … ; Φ5) ; (Ω_Z⁻¹ ▷ b^•_{I,Z}) ; (L_{I⊗Z} ◁ (η^b_{I,Z})⁻¹) ; r° ; θ₁^Z⁻¹` — the dressing tail
`Φ6 ; … ; Φ11` of `braidUnitUPhiIso` is `Ω_Z⁻¹` followed by the cancellation `(η^b)⁻¹` of `Φ9` (`braidUnitOmega_inv_tail`). -/
theorem braidUnitUPhi_eq_omega (Z : B) :
    braidUnitUPhi Z =
      (braidUnitUPhiHead Z).hom ⊗≫ (braidUnitOmegaIso Z).inv ▷ braidInv (unitObj B) Z ⊗≫
        lunit (unitObj B ⊗ Z) ◁ (braidUnit (unitObj B) Z).inv ⊗≫ (lunitRightCancel Z).inv := by
  rw [braidUnitOmega_inv_tail]
  simp only [braidUnitUPhi, braidUnitUPhiIso, braidUnitUPhiHead, bicategoricalIsoComp, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  bicategory

end PhiThroughOmegaProofs

section B2

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryWeak B]

/-- The right-hand side of Stay's sylleptic axiom (3) at `(X, Y, Z)` as an invertible 2-cell `hexSSrc X Y Z ≅ hexSTgt X Y Z`:
`(a^• ◁ v_{X⊗Y,Z} ▷ a^•) ; R^•_{Z,X,Y} ; ((X ⊗ v⁻¹_{Y,Z}) ▷ (a^• ⊙ (b^• ⊗ Y))) ; ((X ⊗ b) ◁ a^• ◁ (v⁻¹_{X,Z} ⊗ Y))` (`syllepsis_hexS`, `Weak/Sylleptic.lean`). -/
def hexSSyllepticForm (X Y Z : B) : hexSSrc X Y Z ≅ hexSTgt X Y Z :=
  whiskerLeftIso (assocInv X Y Z) (whiskerRightIso (syllepsisMate (X ⊗ Y) Z) (assocInv Z X Y)) ≪≫
    hexRRev Z X Y ≪≫
    whiskerRightIso (tensorLeftIso₁₁ X (syllepsisMate Y Z).symm) (assocInv X Z Y ≫ (braidInv Z X ⊗ₘ 𝟙 Y)) ≪≫
    whiskerLeftIso (𝟙 X ⊗ₘ braid Y Z) (whiskerLeftIso (assocInv X Z Y) (tensorRightIso₁₁ (syllepsisMate X Z).symm Y))

/-- **(B2) the sylleptic axiom (3) as an equation of isomorphisms**: `hexS X Y Z = hexSSyllepticForm X Y Z` (`Iso.ext` of `syllepsis_hexS`). -/
theorem hexS_eq_syllepticForm (X Y Z : B) : hexS X Y Z = hexSSyllepticForm X Y Z := by
  ext
  simp only [hexSSyllepticForm, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  exact SyllepticMonoidalBicategoryWeak.syllepsis_hexS X Y Z

/-- **(B2) in `Φ_Z`**: the head `Φ1 ; … ; Φ5` with the hexagon `S⁻¹_{I,I,Z}` of `Φ3` replaced by the inverse of the sylleptic form. -/
theorem braidUnitUPhiHead_eq_sylleptic (Z : B) :
    braidUnitUPhiHead Z =
      Iso.refl _ ≪⊗≫
      whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z)
        (assocCounit (unitObj B) Z (unitObj B)).symm) (𝟙 (unitObj B) ⊗ₘ runit Z) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ braid (unitObj B) Z)
        (whiskerLeftIso (assocInv (unitObj B) Z (unitObj B))
          (whiskerRightEquivUnit (braidUnit (unitObj B) Z) (unitObj B))))
        (assoc (unitObj B) Z (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ runit Z)) ≪⊗≫
      whiskerRightIso (hexSSyllepticForm (unitObj B) (unitObj B) Z).symm
        ((braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) ≫ assoc (unitObj B) Z (unitObj B) ≫
          (𝟙 (unitObj B) ⊗ₘ runit Z)) ≪⊗≫
      whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z)
        (whiskerLeftIso (braidInv (unitObj B) Z ⊗ₘ 𝟙 (unitObj B)) (rightTwoUnitor (unitObj B) Z).symm) ≪⊗≫
      whiskerLeftIso (hexSSrc (unitObj B) (unitObj B) Z) (runitNat (braidInv (unitObj B) Z)) ≪⊗≫
      Iso.refl _ := by
  rw [braidUnitUPhiHead, hexS_eq_syllepticForm]

end B2

end BraidedMonoidalBicategory
end Cattrace
