import Cattrace.Bicategory.Monoidal.ShadowRearrangement

/-!
# The shadow isomorphism `θ` of Proposition 6.11 (lower side)

DAG node `def_shadow_isomorphism_either_side` (to be split by its owner into `def_shadow_isomorphism_lower`,
stated here, and an upper node). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
proof of Proposition 6.11, `literature/iterated_traces-src/iterated_traces.tex` line 1107 ("The shadow
isomorphism is defined in Figure `fig:shadow_isomorphism`") and Figure `fig:shadow_isomorphism`
(`II-shadow_isomorphism.tex`; PDF Figure 6.13, p. 21): the left column `Z2 →△ Z3 ↔γ Y3 →△⁻¹ X5`, with
`Z2 = C' ⊙ ((M ⊙ N) ⊗ U) ⊙ b ⊙ E' = Sh_R(M ⊙ N)`, `Z3` the same circuit with the triangle `T_S` of `S`
inserted after `M`, `Y3` the circuit of `S` with the triangle `T_R` of `R` inserted after `N`, and
`X5 = Sh_S(N ⊙ M)`.

## The definition

For one-sided dualizability data of the lower side `dR : ShadowDatum .lower R`, `dS : ShadowDatum .lower S`
(`Cattrace.Paper.ShadowEitherSide`: duals `R'`, `S'`, coevaluations `C'`, evaluations `E'`, triangle
1-cells `T_R = dR.T`, `T_S = dS.T`, triangle 2-cells `△_R = dR.triangle : U_R ≅ T_R`,
`△_S = dS.triangle`, shadow functors `Sh_R = shadowFunctor dR`, `Sh_S`) and 1-cells `M : R → S`,
`N : S → R`, the shadow isomorphism `θ_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)` is the composite of three
invertible 2-cells of `B(I, I)`:

* (θ1) `Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) : Sh_R(M ⊙ N) ⇒ Sh_R(M ⊙ (U_S ⊙ N)) ⇒ Sh_R(M ⊙ (T_S ⊙ N))`, the
  insertion of the triangle of `S` between `M` and `N` (`Z2 → Z3`): `thetaInsert dR dS M N`, the image
  under `Sh_R` of the 2-cell `insertTriangle dS M N : M ≫ N ≅ M ≫ (dS.T ≫ N)` of `B(R, R)`;
* (θ2) the rearrangement `γ_{M,N} : Sh_R(M ⊙ (T_S ⊙ N)) ⇒ Sh_S(N ⊙ (T_R ⊙ M))` of
  `def_shadow_rearrangement_either_side` (`Z3 ↔ Y3`): `gammaLower dR dS M N` of
  `Cattrace.Bicategory.Monoidal.ShadowRearrangement`;
* (θ3) `Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) : Sh_S(N ⊙ (T_R ⊙ M)) ⇒ Sh_S(N ⊙ (U_R ⊙ M)) ⇒ Sh_S(N ⊙ M)`, the
  removal of the triangle of `R` (`Y3 → X5`): `thetaRemove dR dS M N`, the image under `Sh_S` of
  `removeTriangle dR N M : N ≫ (dR.T ≫ M) ≅ N ≫ M` of `B(S, S)`.

`thetaLower dR dS M N := thetaInsert ≪≫ gammaLower ≪≫ thetaRemove`. It is invertible because each factor
is (`△` by the datum, `γ` by its definition as a composite of isomorphisms, `Sh` of an isomorphism by
functoriality), which is why it is an `Iso`; `thetaLower_hom` and `thetaLower_inv` give its two
directions as composites of the factors, and `insertTriangle_hom`, `removeTriangle_hom` and their `inv`
versions give the factors as the paper's whiskered 2-cells. All lemmas of this module are `rfl` except
`thetaLower_inv` (one reassociation).

Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`; `α ≫ β` is `α ; β`); `λ_` is the left
unitor `l°` of `B` for `⊙`; `M ◁ α`, `α ▷ N` are the whiskerings of `B`. Only the triangle 2-cell `△` on
`U_A` of each datum is used, inserted on the strand of `S` and removed on the strand of `R` (the node's
note); the second triangle 2-cell `△'` plays no part.

## Sides

The two factors `insertTriangle`, `removeTriangle` and their images `thetaInsert`, `thetaRemove` are
written for a datum of either side (they use only `△`, `T` and `Sh`); `thetaLower` is the lower side,
because its middle factor `γ` is available for the lower side only (`ShadowRearrangement`: the upper
side waits for the mirror image of `cyclicShiftBraid`). The upper `θ` will be
`thetaInsert ≪≫ gammaUpper ≪≫ thetaRemove` once `gammaUpper` exists.

## Bracketing

`Sh_R(M ⊙ N)` is `(shadowFunctor dR).obj (M ≫ N)` and `Sh_R(M ⊙ (T_S ⊙ N))` is
`(shadowFunctor dR).obj (M ≫ (dS.T ≫ N))`, right-bracketed, as `ShadowRearrangement` states `γ`. The
figure's `Z3` has the boxes `M`, `T_S`, `N` separate on the strand, i.e. after the tensorator step (k1)
of `γ`; the paper's description of `θ` as "interchange ; △ ; rearrangement ; △⁻¹ ; interchange"
(`lem_dual_shadow`, step 4) is this same composite with (k1) and its inverse displayed (the node's
remark on the bracketing).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace

namespace ShadowDatum

section Factors

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B] {s : ShadowSide} {A X : B}

/-- The insertion of the triangle of `A` between `M` and `N` (DAG node `def_shadow_isomorphism_either_side`,
(θ1), the 2-cell inside `Sh_R`; Figure 6.13, arrow `△ : Z2 → Z3`):
`M ◁ (l°_N⁻¹ ; (△_A ▷ N)) : M ⊙ N ⇒ M ⊙ (U_A ⊙ N) ⇒ M ⊙ (T_A ⊙ N)`, for a datum `d` of either side for `A`,
`M : X → A`, `N : A → X`. -/
def insertTriangle (d : ShadowDatum s A) (M : X ⟶ A) (N : A ⟶ X) : M ≫ N ≅ M ≫ (d.T ≫ N) :=
  whiskerLeftIso M ((λ_ N).symm ≪≫ whiskerRightIso d.triangle N)

/-- The removal of the triangle of `A` between `N` and `M` (DAG node `def_shadow_isomorphism_either_side`,
(θ3), the 2-cell inside `Sh_S`; Figure 6.13, arrow `△⁻¹ : Y3 → X5`):
`N ◁ ((△_A⁻¹ ▷ M) ; l°_M) : N ⊙ (T_A ⊙ M) ⇒ N ⊙ (U_A ⊙ M) ⇒ N ⊙ M`, for a datum `d` of either side for `A`,
`N : X → A`, `M : A → X`. It is the inverse isomorphism of `insertTriangle d N M` (`removeTriangle_eq`). -/
def removeTriangle (d : ShadowDatum s A) (N : X ⟶ A) (M : A ⟶ X) : N ≫ (d.T ≫ M) ≅ N ≫ M :=
  whiskerLeftIso N (whiskerRightIso d.triangle.symm M ≪≫ λ_ M)

variable (d : ShadowDatum s A) (M : X ⟶ A) (N : A ⟶ X)

/-- (θ1) as the paper writes it: `M ◁ (l°_N⁻¹ ; (△_A ▷ N))`. -/
@[simp] theorem insertTriangle_hom :
    (insertTriangle d M N).hom = M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N) := rfl

/-- The inverse of (θ1): `M ◁ ((△_A⁻¹ ▷ N) ; l°_N)`. -/
@[simp] theorem insertTriangle_inv :
    (insertTriangle d M N).inv = M ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom) := rfl

/-- (θ3) as the paper writes it: `N ◁ ((△_A⁻¹ ▷ M) ; l°_M)` (here with `N : X → A`, `M : A → X`). -/
@[simp] theorem removeTriangle_hom :
    (removeTriangle d M N).hom = M ◁ (d.triangle.inv ▷ N ≫ (λ_ N).hom) := rfl

/-- The inverse of (θ3): `N ◁ (l°_M⁻¹ ; (△_A ▷ M))`. -/
@[simp] theorem removeTriangle_inv :
    (removeTriangle d M N).inv = M ◁ ((λ_ N).inv ≫ d.triangle.hom ▷ N) := rfl

/-- The removal of a triangle is the inverse isomorphism of its insertion. -/
theorem removeTriangle_eq : removeTriangle d M N = (insertTriangle d M N).symm := rfl

end Factors

section ShadowFactors

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {s : ShadowSide} {R S : B}
  (dR : ShadowDatum s R) (dS : ShadowDatum s S) (M : R ⟶ S) (N : S ⟶ R)

/-- (θ1) of the shadow isomorphism (DAG node `def_shadow_isomorphism_either_side`; Figure 6.13, `Z2 → Z3`):
`Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) : Sh_R(M ⊙ N) ≅ Sh_R(M ⊙ (T_S ⊙ N))`, the triangle of `S` inserted between
`M` and `N` inside the shadow of `R`. -/
def thetaInsert : (shadowFunctor dR).obj (M ≫ N) ≅ (shadowFunctor dR).obj (M ≫ (dS.T ≫ N)) :=
  (shadowFunctor dR).mapIso (insertTriangle dS M N)

/-- (θ3) of the shadow isomorphism (DAG node `def_shadow_isomorphism_either_side`; Figure 6.13, `Y3 → X5`):
`Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M)) : Sh_S(N ⊙ (T_R ⊙ M)) ≅ Sh_S(N ⊙ M)`, the triangle of `R` removed from
between `N` and `M` inside the shadow of `S`. -/
def thetaRemove : (shadowFunctor dS).obj (N ≫ (dR.T ≫ M)) ≅ (shadowFunctor dS).obj (N ≫ M) :=
  (shadowFunctor dS).mapIso (removeTriangle dR N M)

@[simp] theorem thetaInsert_hom :
    (thetaInsert dR dS M N).hom = (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) := rfl

@[simp] theorem thetaInsert_inv :
    (thetaInsert dR dS M N).inv = (shadowFunctor dR).map (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom)) := rfl

@[simp] theorem thetaRemove_hom :
    (thetaRemove dR dS M N).hom = (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := rfl

@[simp] theorem thetaRemove_inv :
    (thetaRemove dR dS M N).inv = (shadowFunctor dS).map (N ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)) := rfl

/-- (θ3) for the pair `(R, S)` is the inverse of (θ1) for the pair `(S, R)`. -/
theorem thetaRemove_eq : thetaRemove dR dS M N = (thetaInsert dS dR N M).symm := rfl

end ShadowFactors

section Theta

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (M : R ⟶ S) (N : S ⟶ R)

/-- The shadow isomorphism `θ_{M,N} : Sh_R(M ⊙ N) ≅ Sh_S(N ⊙ M)` of Proposition 6.11, lower side (DAG node
`def_shadow_isomorphism_either_side`, DEFINITION; proof of Proposition 6.11, line 1107, and Figure 6.13,
left column `Z2 →△ Z3 ↔γ Y3 →△⁻¹ X5`):
`θ_{M,N} = Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`, the composite of
(θ1) `thetaInsert dR dS M N`, (θ2) the rearrangement `gammaLower dR dS M N` and (θ3) `thetaRemove dR dS M N`.
-/
def thetaLower : (shadowFunctor dR).obj (M ≫ N) ≅ (shadowFunctor dS).obj (N ≫ M) :=
  thetaInsert dR dS M N ≪≫ gammaLower dR dS M N ≪≫ thetaRemove dR dS M N

/-- `θ` is the composite `(θ1) ; γ ; (θ3)`, by definition. -/
theorem thetaLower_eq :
    thetaLower dR dS M N = thetaInsert dR dS M N ≪≫ gammaLower dR dS M N ≪≫ thetaRemove dR dS M N := rfl

/-- The 2-cell `θ_{M,N} : Sh_R(M ⊙ N) ⇒ Sh_S(N ⊙ M)` as the paper's composite
`Sh_R(M ◁ (l°_N⁻¹ ; (△_S ▷ N))) ; γ_{M,N} ; Sh_S(N ◁ ((△_R⁻¹ ▷ M) ; l°_M))`. -/
@[simp] theorem thetaLower_hom :
    (thetaLower dR dS M N).hom =
      (shadowFunctor dR).map (M ◁ ((λ_ N).inv ≫ dS.triangle.hom ▷ N)) ≫ (gammaLower dR dS M N).hom ≫
        (shadowFunctor dS).map (N ◁ (dR.triangle.inv ▷ M ≫ (λ_ M).hom)) := rfl

/-- The inverse 2-cell `θ_{M,N}⁻¹ : Sh_S(N ⊙ M) ⇒ Sh_R(M ⊙ N)`:
`Sh_S(N ◁ (l°_M⁻¹ ; (△_R ▷ M))) ; γ_{M,N}⁻¹ ; Sh_R(M ◁ ((△_S⁻¹ ▷ N) ; l°_N))`. -/
@[simp] theorem thetaLower_inv :
    (thetaLower dR dS M N).inv =
      (shadowFunctor dS).map (N ◁ ((λ_ M).inv ≫ dR.triangle.hom ▷ M)) ≫ (gammaLower dR dS M N).inv ≫
        (shadowFunctor dR).map (M ◁ (dS.triangle.inv ▷ N ≫ (λ_ N).hom)) := by
  simp only [thetaLower, Iso.trans_inv, thetaRemove_inv, thetaInsert_inv, Category.assoc]

end Theta

end ShadowDatum

end Cattrace
