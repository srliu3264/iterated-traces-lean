import Cattrace.Bicategory.Monoidal.DualPair
import Cattrace.Bicategory.Monoidal.TensorWith
import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural

/-!
# Equivalences of hom-categories induced by a dual pair (Pstrągowski's Lemma on equivalences of
Hom-categories)

DAG node `pstragowski_lem_hom_equivalences`. Source: P. Pstrągowski, *On dualizable objects in
monoidal bicategories, framed surfaces and the Cobordism Hypothesis* (arXiv:1411.6691;
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Lemma `lem:hom_equivalences` (lines 685-696): for a dual pair `⟨L, R⟩_d = (L, R, e, c, α, β)`
(`Cattrace.MonoidalBicategory.DualPair`, DAG node `pstragowski_defn_dual_pair`) in a monoidal
bicategory and 0-cells `X`, `Y`, the functor `M(X ⊗ R, Y) → M(X, Y ⊗ L)`, `f ↦ (f ⊗ L) ∘ (X ⊗ c)`,
is an equivalence of categories with explicit pseudoinverse `g ↦ (Y ⊗ e) ∘ (g ⊗ R)`, and likewise
`M(L ⊗ X, Y) → M(X, R ⊗ Y)`, `f ↦ (R ⊗ f) ∘ (c ⊗ X)`, with pseudoinverse `g ↦ (e ⊗ Y) ∘ (L ⊗ g)`.
His proof is one sentence, "the needed natural isomorphisms between the relevant composites and
identities are induced by cusp isomorphisms", and his remark (lines 697-699) says the suppressed
associators and unitors may be inserted in any way, by coherence. The node writes the functors with
every associator and unitor present and the two natural isomorphisms as explicit composites of
named coherence cells (its steps 1-15); this module states exactly those.

## Conventions

Composition is diagrammatic: `f ≫ g` is "`f` then `g`" (the node's `f ⊙ g`, Pstrągowski's `g ∘ f`);
`≫` on 2-cells is "then"; `◁`, `▷` are the whiskerings. The data of the monoidal bicategory are those
of `Cattrace.Bicategory.Monoidal.Basic`: `assoc`, `lunit`, `runit` (Pstrągowski's `a`, `l`, `r`) with
adjoint inverses `assocInv`, `lunitInv`, `runitInv` (his `a•`, `l•`, `r•`), `tensorFun B` the tensor
pseudofunctor with its tensorator `mapComp` and unit constraint `mapId`, `f ⊗ₘ g` the tensor of
1-cells, and `(tensorFun B).map₂ (α ×ₘ β)` the tensor of 2-cells; `𝟙 X ⊗ₘ f` is the node's `U_X ⊗ f`.
The pseudofunctors `− ⊗ Y`, `Y ⊗ −` are `tensorRight Y`, `tensorLeft Y`
(`Cattrace.Bicategory.Monoidal.TensorWith`, DAG node `def_tensor_with_0_cell`). The coherence cells
`tensorLeftComp`, `tensorRightComp`, `whiskerLeftEquivUnit`, `assocUnit`, `assocInvNat`, the
"variations" `varSrcFirst`, `varTgtFirst`, `varSrcLast`, `varTgtLast`, `fullMate` and the composite
units `compUnit₂`, `compCounit₂` are those of `Cattrace.Bicategory.Monoidal.Basic` and
`Cattrace.Bicategory.Monoidal.Braided` (the latter is imported only for these general cells of a
monoidal bicategory, which live there). Rebracketings by the associators and unitors of `B` for `≫`
are inserted by Mathlib's coherent composition of isomorphisms `≪⊗≫` (`bicategoricalIsoComp`),
which the node's remark on coherence licenses.

## Main declarations

For `p : DualPair L R` and 0-cells `X Y : B`, in the namespace `Cattrace.MonoidalBicategory.DualPair`:

* `p.coevLegRight X : X ⟶ (X ⊗ R) ⊗ L` and `p.evLegRight Y : (Y ⊗ L) ⊗ R ⟶ Y`, the node's `K_X` and
  `K'_Y`; `p.tensorRightHomFunctor X Y : (X ⊗ R ⟶ Y) ⥤ (X ⟶ Y ⊗ L)` (the node's `Φ`,
  `f ↦ K_X ≫ (f ⊗ₘ 𝟙 L)`) and `p.tensorRightHomInv X Y : (X ⟶ Y ⊗ L) ⥤ (X ⊗ R ⟶ Y)` (`Ψ`,
  `g ↦ (g ⊗ₘ 𝟙 R) ≫ K'_Y`);
* `p.coevLegLeft X : X ⟶ R ⊗ (L ⊗ X)`, `p.evLegLeft Y : L ⊗ (R ⊗ Y) ⟶ Y`,
  `p.tensorLeftHomFunctor X Y : (L ⊗ X ⟶ Y) ⥤ (X ⟶ R ⊗ Y)` (`Φ'`) and
  `p.tensorLeftHomInv X Y : (X ⟶ R ⊗ Y) ⥤ (L ⊗ X ⟶ Y)` (`Ψ'`), part (2);
* the round-trip isomorphisms `p.tensorRightRoundTrip f : Ψ (Φ f) ≅ f` (the node's `ε_f`),
  `p.tensorRightRoundTrip' g : Φ (Ψ g) ≅ g` (`η_g`), and their mirrors
  `p.tensorLeftRoundTrip f`, `p.tensorLeftRoundTrip' g`, built from the cusp isomorphisms
  `p.cuspR`, `p.cuspL` and the coherence cells, as data;
* the naturality theorems `tensorRightRoundTrip_naturality`, `tensorRightRoundTrip'_naturality`,
  `tensorLeftRoundTrip_naturality`, `tensorLeftRoundTrip'_naturality` (node step 13), proved cell by
  cell from the naturality lemmas of the section `NaturalityCells`;
* the equivalences `p.tensorRightHomEquiv X Y : (X ⊗ R ⟶ Y) ≌ (X ⟶ Y ⊗ L)` and
  `p.tensorLeftHomEquiv X Y : (L ⊗ X ⟶ Y) ≌ (X ⟶ R ⊗ Y)` (`CategoryTheory.Equivalence.mk`, node
  step 14), named after Mathlib's 1-categorical `tensorRightHomEquiv`, `tensorLeftHomEquiv`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Cattrace.MonoidalBicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B]

section Functors

variable [MonoidalBicategoryStruct B] {L R : B} (p : DualPair L R) (X Y : B)

/-- The 1-cell `K_X := R•_X ⊙ (U_X ⊗ c) ⊙ a•_{X,R,L} : X → X ⊗ I → X ⊗ (R ⊗ L) → (X ⊗ R) ⊗ L`
(node step 2), the fixed first part of `Φ(f) = K_X ⊙ (f ⊗ U_L)`. -/
abbrev coevLegRight : X ⟶ (X ⊗ R) ⊗ L :=
  runitInv X ≫ (𝟙 X ⊗ₘ p.coev) ≫ assocInv X R L

/-- The 1-cell `K'_Y := a_{Y,L,R} ⊙ (U_Y ⊗ e) ⊙ R_Y : (Y ⊗ L) ⊗ R → Y ⊗ (L ⊗ R) → Y ⊗ I → Y` (node
step 2), the fixed last part of `Ψ(g) = (g ⊗ U_R) ⊙ K'_Y`. -/
abbrev evLegRight : (Y ⊗ L) ⊗ R ⟶ Y :=
  assoc Y L R ≫ (𝟙 Y ⊗ₘ p.ev) ≫ runit Y

/-- Pstrągowski's functor `Φ : M(X ⊗ R, Y) → M(X, Y ⊗ L)`, `f ↦ (f ⊗ L) ∘ (X ⊗ c)` (Lemma
`lem:hom_equivalences`, first part), with the suppressed associator and unitor inserted as the node
fixes them (statement (1), step 2): `Φ(f) = K_X ⊙ (f ⊗ U_L)` and `Φ(θ) = K_X ◁ (θ ⊗ 1_{U_L})`, the
action of the pseudofunctor `− ⊗ L` on the hom-category (`PrelaxFunctor.mapFunctor`) followed by
precomposition with `K_X` (`Bicategory.precomp`). -/
def tensorRightHomFunctor : (X ⊗ R ⟶ Y) ⥤ (X ⟶ Y ⊗ L) :=
  (tensorRight L).mapFunctor (X ⊗ R) Y ⋙ Bicategory.precomp (Y ⊗ L) (p.coevLegRight X)

@[simp] theorem tensorRightHomFunctor_obj (f : X ⊗ R ⟶ Y) :
    (p.tensorRightHomFunctor X Y).obj f = p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L) := rfl

@[simp] theorem tensorRightHomFunctor_map {f f' : X ⊗ R ⟶ Y} (θ : f ⟶ f') :
    (p.tensorRightHomFunctor X Y).map θ =
      p.coevLegRight X ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L)) := rfl

/-- Pstrągowski's pseudoinverse `Ψ : M(X, Y ⊗ L) → M(X ⊗ R, Y)`, `g ↦ (Y ⊗ e) ∘ (g ⊗ R)`, with the
associator and unitor inserted (statement (1), step 2): `Ψ(g) = (g ⊗ U_R) ⊙ K'_Y` and
`Ψ(φ) = (φ ⊗ 1_{U_R}) ▷ K'_Y`, the action of `− ⊗ R` followed by postcomposition with `K'_Y`
(`Bicategory.postcomp`). -/
def tensorRightHomInv : (X ⟶ Y ⊗ L) ⥤ (X ⊗ R ⟶ Y) :=
  (tensorRight R).mapFunctor X (Y ⊗ L) ⋙ Bicategory.postcomp (X ⊗ R) (p.evLegRight Y)

@[simp] theorem tensorRightHomInv_obj (g : X ⟶ Y ⊗ L) :
    (p.tensorRightHomInv X Y).obj g = (g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y := rfl

@[simp] theorem tensorRightHomInv_map {g g' : X ⟶ Y ⊗ L} (φ : g ⟶ g') :
    (p.tensorRightHomInv X Y).map φ =
      (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ▷ p.evLegRight Y := rfl

/-- The 1-cell `K''_X := L•_X ⊙ (c ⊗ U_X) ⊙ a_{R,L,X} : X → I ⊗ X → (R ⊗ L) ⊗ X → R ⊗ (L ⊗ X)` (node
step 15), the fixed first part of `Φ'(f) = K''_X ⊙ (U_R ⊗ f)`. -/
abbrev coevLegLeft : X ⟶ R ⊗ (L ⊗ X) :=
  lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X) ≫ assoc R L X

/-- The 1-cell `K'''_Y := a•_{L,R,Y} ⊙ (e ⊗ U_Y) ⊙ L_Y : L ⊗ (R ⊗ Y) → (L ⊗ R) ⊗ Y → I ⊗ Y → Y` (node
step 15), the fixed last part of `Ψ'(g) = (U_L ⊗ g) ⊙ K'''_Y`. -/
abbrev evLegLeft : L ⊗ (R ⊗ Y) ⟶ Y :=
  assocInv L R Y ≫ (p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y

/-- Pstrągowski's functor `Φ' : M(L ⊗ X, Y) → M(X, R ⊗ Y)`, `f ↦ (R ⊗ f) ∘ (c ⊗ X)` (Lemma
`lem:hom_equivalences`, second part; node statement (2), step 15): `Φ'(f) = K''_X ⊙ (U_R ⊗ f)`,
`Φ'(θ) = K''_X ◁ (1_{U_R} ⊗ θ)`: the action of `R ⊗ −` followed by precomposition with `K''_X`. -/
def tensorLeftHomFunctor : (L ⊗ X ⟶ Y) ⥤ (X ⟶ R ⊗ Y) :=
  (tensorLeft R).mapFunctor (L ⊗ X) Y ⋙ Bicategory.precomp (R ⊗ Y) (p.coevLegLeft X)

@[simp] theorem tensorLeftHomFunctor_obj (f : L ⊗ X ⟶ Y) :
    (p.tensorLeftHomFunctor X Y).obj f = p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f) := rfl

@[simp] theorem tensorLeftHomFunctor_map {f f' : L ⊗ X ⟶ Y} (θ : f ⟶ f') :
    (p.tensorLeftHomFunctor X Y).map θ =
      p.coevLegLeft X ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ) := rfl

/-- Pstrągowski's pseudoinverse `Ψ' : M(X, R ⊗ Y) → M(L ⊗ X, Y)`, `g ↦ (e ⊗ Y) ∘ (L ⊗ g)` (node
statement (2), step 15): `Ψ'(g) = (U_L ⊗ g) ⊙ K'''_Y`, `Ψ'(φ) = (1_{U_L} ⊗ φ) ▷ K'''_Y`: the action of
`L ⊗ −` followed by postcomposition with `K'''_Y`. -/
def tensorLeftHomInv : (X ⟶ R ⊗ Y) ⥤ (L ⊗ X ⟶ Y) :=
  (tensorLeft L).mapFunctor X (R ⊗ Y) ⋙ Bicategory.postcomp (L ⊗ X) (p.evLegLeft Y)

@[simp] theorem tensorLeftHomInv_obj (g : X ⟶ R ⊗ Y) :
    (p.tensorLeftHomInv X Y).obj g = (𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y := rfl

@[simp] theorem tensorLeftHomInv_map {g g' : X ⟶ R ⊗ Y} (φ : g ⟶ g') :
    (p.tensorLeftHomInv X Y).map φ =
      (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ) ▷ p.evLegLeft Y := rfl

end Functors

section Cells

variable [MonoidalBicategoryWeak B]

variable {L R : B} (p : DualPair L R) (X Y : B)

/-- The interchanger of `f` with `e` (node step 5): `(f ⊗ (U_L ⊗ U_R)) ⊙ (U_Y ⊗ e) ≅ (U_{XR} ⊗ e) ⊙
(f ⊗ U_I)`, the inverse tensorator at `(f, U_L ⊗ U_R), (U_Y, e)`, then `⊗` applied to the pair of
2-cells `(r_f ; l•_f, (ι_{L,R} ▷ e) ; l_e ; r•_e)`, then the tensorator at `(U_{XR}, e), (f, U_I)`. -/
def interchangeEv (f : X ⊗ R ⟶ Y) :
    (f ⊗ₘ (𝟙 L ⊗ₘ 𝟙 R)) ≫ (𝟙 Y ⊗ₘ p.ev) ≅ (𝟙 (X ⊗ R) ⊗ₘ p.ev) ≫ (f ⊗ₘ 𝟙 (unitObj B)) :=
  ((tensorFun B).mapComp (f ×ₘ (𝟙 L ⊗ₘ 𝟙 R)) (𝟙 Y ×ₘ p.ev)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm)
      (whiskerRightIso ((tensorFun B).mapId (L, R)) p.ev ≪≫ λ_ p.ev ≪≫ (ρ_ p.ev).symm)) ≪≫
    (tensorFun B).mapComp (𝟙 (X ⊗ R) ×ₘ p.ev) (f ×ₘ 𝟙 (unitObj B))

/-- The endo-1-cell `P` of `X ⊗ R` left after `f` is moved to the end of `Ψ(Φ(f))` (node step 6):
`(R•_X ⊗ U_R) ⊙ ((U_X ⊗ c) ⊗ U_R) ⊙ (a•_{X,R,L} ⊗ U_R) ⊙ a_{XR,L,R} ⊙ (U_{XR} ⊗ e) ⊙ R_{XR}`. -/
abbrev wrapRight : X ⊗ R ⟶ X ⊗ R :=
  (runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
    assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev) ≫ runit (X ⊗ R)

/-- `Θ_X : P ≅ U_X ⊗ T_β` (node step 7): (i) `μ•_{X,R}` on the first factor, (ii) the naturality of
`a•` at `(U_X, c, U_R)`, (iii) the pentagonator cell `Π`, (iv) `ι_{X,R}⁻¹ ⊗ 1_e` and the naturality
of `a•` at `(U_X, U_R, e)`, (v) `ρ_{X,R}` with the counit of `a_{X,R,I}`, then the tensorators of
`U_X ⊗ −` merge the five factors into `U_X ⊗ T_β`. -/
def wrapRightIso :
    p.wrapRight X ≅
      𝟙 X ⊗ₘ (lunitInv R ≫ (p.coev ⊗ₘ 𝟙 R) ≫ assoc R L R ≫ (𝟙 R ⊗ₘ p.ev) ≫ runit R) :=
  whiskerRightIso (runitInvTensorIso X R)
      (((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫ assoc (X ⊗ R) L R ≫
        (𝟙 (X ⊗ R) ⊗ₘ p.ev) ≫ runit (X ⊗ R)) ≪⊗≫
    whiskerLeftIso (𝟙 X ⊗ₘ lunitInv R)
      (whiskerRightIso (assocInvNat (𝟙 X) p.coev (𝟙 R)).symm
        ((assocInv X R L ⊗ₘ 𝟙 R) ≫ assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev) ≫
          runit (X ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ lunitInv R) ≫ (𝟙 X ⊗ₘ (p.coev ⊗ₘ 𝟙 R)))
      (whiskerRightIso (pentagonCell X R L R) ((𝟙 (X ⊗ R) ⊗ₘ p.ev) ≫ runit (X ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ lunitInv R) ≫ (𝟙 X ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 X ⊗ₘ assoc R L R))
      (whiskerRightIso
        (whiskerLeftIso (assocInv X R (L ⊗ R)) (tensorIdLeft X R p.ev).symm ≪≫
          (assocInvNat (𝟙 X) (𝟙 R) p.ev).symm) (runit (X ⊗ R))) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ lunitInv R) ≫ (𝟙 X ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 X ⊗ₘ assoc R L R) ≫
        (𝟙 X ⊗ₘ (𝟙 R ⊗ₘ p.ev)))
      (varTgtFirst (assocCounit X R (unitObj B)) (rightTwoUnitor X R)) ≪⊗≫
    whiskerLeftIso ((𝟙 X ⊗ₘ lunitInv R) ≫ (𝟙 X ⊗ₘ (p.coev ⊗ₘ 𝟙 R)))
      (tensorLeftComp₃ X (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R)) ≪⊗≫
    tensorLeftComp₃ X (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R ≫ (𝟙 R ⊗ₘ p.ev) ≫ runit R)

/-- `Σ_X : P ≅ U_{X ⊗ R}` (node step 8): `Θ_X`, then the inverse cusp `1_{U_X} ⊗ β⁻¹`, then the unit
constraint `ι_{X,R}`. -/
def wrapRightTriv : p.wrapRight X ≅ 𝟙 (X ⊗ R) :=
  p.wrapRightIso X ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) p.cuspR.symm) ≪≫
    (tensorFun B).mapId (X, R)

/-- The round trip `ε_f : Ψ(Φ(f)) ≅ f` (node steps 3-8): E1 distributes `⊗ U_R` over the factors of
`Φ(f)` (`tensorRightComp`), E2 moves `f` past the associator (`assocNat f (𝟙 L) (𝟙 R)`), E3 past `e`
(`interchangeEv`), E4 past the unitor (`runitNat f`), leaving `P ⊙ f`; then `Σ_X ▷ f` and the unitor. -/
def tensorRightRoundTrip (f : X ⊗ R ⟶ Y) :
    (p.tensorRightHomInv X Y).obj ((p.tensorRightHomFunctor X Y).obj f) ≅ f :=
  whiskerRightIso ((tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).symm ≪≫
      whiskerRightIso (tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).symm
        ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) (p.evLegRight Y) ≪⊗≫
    whiskerLeftIso ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R))
      (whiskerRightIso (assocNat f (𝟙 L) (𝟙 R)) ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ≪⊗≫
    whiskerLeftIso ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
        assoc (X ⊗ R) L R)
      (whiskerRightIso (p.interchangeEv X Y f) (runit Y)) ≪⊗≫
    whiskerLeftIso ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
        assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev))
      (runitNat f) ≪⊗≫
    whiskerRightIso (p.wrapRightTriv X) f ≪≫ λ_ f


/-- The interchanger of `g` with `c` (node step 10): `(U_X ⊗ c) ⊙ (g ⊗ (U_R ⊗ U_L)) ≅ (g ⊗ U_I) ⊙
(U_{YL} ⊗ c)`, the inverse tensorator at `(U_X, c), (g, U_R ⊗ U_L)`, then `⊗` applied to the pair
`(l_g ; r•_g, (c ◁ ι_{R,L}) ; r_c ; l•_c)`, then the tensorator at `(g, U_I), (U_{YL}, c)`. -/
def interchangeCoev (g : X ⟶ Y ⊗ L) :
    (𝟙 X ⊗ₘ p.coev) ≫ (g ⊗ₘ (𝟙 R ⊗ₘ 𝟙 L)) ≅ (g ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (Y ⊗ L) ⊗ₘ p.coev) :=
  ((tensorFun B).mapComp (𝟙 X ×ₘ p.coev) (g ×ₘ (𝟙 R ⊗ₘ 𝟙 L))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ g ≪≫ (ρ_ g).symm)
      (whiskerLeftIso p.coev ((tensorFun B).mapId (R, L)) ≪≫ ρ_ p.coev ≪≫ (λ_ p.coev).symm)) ≪≫
    (tensorFun B).mapComp (g ×ₘ 𝟙 (unitObj B)) (𝟙 (Y ⊗ L) ×ₘ p.coev)

/-- The endo-1-cell `Q` of `Y ⊗ L` left after `g` is moved to the front of `Φ(Ψ(g))` (node step 10):
`R•_{YL} ⊙ (U_{YL} ⊗ c) ⊙ a•_{YL,R,L} ⊙ (a_{Y,L,R} ⊗ U_L) ⊙ ((U_Y ⊗ e) ⊗ U_L) ⊙ (R_Y ⊗ U_L)`. -/
abbrev coWrapRight : Y ⊗ L ⟶ Y ⊗ L :=
  runitInv (Y ⊗ L) ≫ (𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫
    ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)

/-- `Θ'_Y : Q ≅ U_Y ⊗ T_α` (node step 11): (i) `ρ•_{Y,L}` on the first factor, (ii) `ι_{Y,L}⁻¹ ⊗ 1_c`
and the naturality of `a•` at `(U_Y, U_L, c)`, (iii) the pentagonator cell `Π'`, (iv) the
naturality of `a•` at `(U_Y, e, U_L)`, (v) `μ_{Y,L}` with the counit of `a_{Y,I,L}`, then the
tensorators of `U_Y ⊗ −` merge the five factors into `U_Y ⊗ T_α`. -/
def coWrapRightIso :
    p.coWrapRight Y ≅
      𝟙 Y ⊗ₘ (runitInv L ≫ (𝟙 L ⊗ₘ p.coev) ≫ assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L) :=
  whiskerRightIso (runitInvOfTensor Y L)
      ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ≪⊗≫
    whiskerLeftIso (𝟙 Y ⊗ₘ runitInv L)
      (whiskerRightIso
        (whiskerLeftIso (assocInv Y L (unitObj B)) (tensorIdLeft Y L p.coev).symm ≪≫
          (assocInvNat (𝟙 Y) (𝟙 L) p.coev).symm)
        (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫
          (runit Y ⊗ₘ 𝟙 L))) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ runitInv L) ≫ (𝟙 Y ⊗ₘ (𝟙 L ⊗ₘ p.coev)))
      (whiskerRightIso (pentagonCell' Y L R L) (((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ runitInv L) ≫ (𝟙 Y ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 Y ⊗ₘ assocInv L R L))
      (whiskerRightIso (assocInvNat (𝟙 Y) p.ev (𝟙 L)).symm (runit Y ⊗ₘ 𝟙 L)) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ runitInv L) ≫ (𝟙 Y ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 Y ⊗ₘ assocInv L R L) ≫
        (𝟙 Y ⊗ₘ (p.ev ⊗ₘ 𝟙 L)))
      (varTgtFirst (assocCounit Y (unitObj B) L) (middleTwoUnitor Y L)) ≪⊗≫
    whiskerLeftIso ((𝟙 Y ⊗ₘ runitInv L) ≫ (𝟙 Y ⊗ₘ (𝟙 L ⊗ₘ p.coev)))
      (tensorLeftComp₃ Y (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L)) ≪⊗≫
    tensorLeftComp₃ Y (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L)

/-- `Σ'_Y : Q ≅ U_{Y ⊗ L}` (node step 12): `Θ'_Y`, then the inverse cusp `1_{U_Y} ⊗ α⁻¹`, then the
unit constraint `ι_{Y,L}`. -/
def coWrapRightTriv : p.coWrapRight Y ≅ 𝟙 (Y ⊗ L) :=
  p.coWrapRightIso Y ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 Y)) p.cuspL.symm) ≪≫
    (tensorFun B).mapId (Y, L)

/-- The round trip `η_g : Φ(Ψ(g)) ≅ g` (node steps 9-12): H1 distributes `⊗ U_L` over the factors of
`Ψ(g)` (`tensorRightComp`), H2 moves `g` to the front past the associator (the naturality of `a•` at
`(g, U_R, U_L)`), past `c` (`interchangeCoev`) and past `R•_X` (the naturality of `R•`), leaving
`g ⊙ Q`; then `g ◁ Σ'_Y` and the unitor. -/
def tensorRightRoundTrip' (g : X ⟶ Y ⊗ L) :
    (p.tensorRightHomFunctor X Y).obj ((p.tensorRightHomInv X Y).obj g) ≅ g :=
  whiskerLeftIso (p.coevLegRight X)
      ((tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).symm ≪≫
        whiskerLeftIso ((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L)
          (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).symm) ≪⊗≫
    whiskerLeftIso (runitInv X ≫ (𝟙 X ⊗ₘ p.coev))
      (whiskerRightIso (assocInvNat g (𝟙 R) (𝟙 L)).symm
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ≪⊗≫
    whiskerLeftIso (runitInv X)
      (whiskerRightIso (p.interchangeCoev X Y g)
        (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫
          (runit Y ⊗ₘ 𝟙 L))) ≪⊗≫
    whiskerRightIso
      (show runitInv X ≫ (g ⊗ₘ 𝟙 (unitObj B)) ≅ g ≫ runitInv (Y ⊗ L) from
        ((runitEquiv B).inv.naturality g).symm)
      ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫
        ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ≪⊗≫
    whiskerLeftIso g (p.coWrapRightTriv Y) ≪≫ ρ_ g

end Cells

section CellsLeft

variable [MonoidalBicategoryWeak B]

variable {L R : B} (p : DualPair L R) (X Y : B)

/-- The interchanger of `f` with `e`, mirrored (node step 15, E3'): `((U_L ⊗ U_R) ⊗ f) ⊙ (e ⊗ U_Y) ≅
(e ⊗ U_{LX}) ⊙ (U_I ⊗ f)`. -/
def interchangeEv' (f : L ⊗ X ⟶ Y) :
    ((𝟙 L ⊗ₘ 𝟙 R) ⊗ₘ f) ≫ (p.ev ⊗ₘ 𝟙 Y) ≅ (p.ev ⊗ₘ 𝟙 (L ⊗ X)) ≫ (𝟙 (unitObj B) ⊗ₘ f) :=
  ((tensorFun B).mapComp ((𝟙 L ⊗ₘ 𝟙 R) ×ₘ f) (p.ev ×ₘ 𝟙 Y)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod
      (whiskerRightIso ((tensorFun B).mapId (L, R)) p.ev ≪≫ λ_ p.ev ≪≫ (ρ_ p.ev).symm)
      (ρ_ f ≪≫ (λ_ f).symm)) ≪≫
    (tensorFun B).mapComp (p.ev ×ₘ 𝟙 (L ⊗ X)) (𝟙 (unitObj B) ×ₘ f)

/-- The interchanger of `g` with `c`, mirrored (node step 15, H2'): `(c ⊗ U_X) ⊙ ((U_R ⊗ U_L) ⊗ g) ≅
(U_I ⊗ g) ⊙ (c ⊗ U_{RY})`. -/
def interchangeCoev' (g : X ⟶ R ⊗ Y) :
    (p.coev ⊗ₘ 𝟙 X) ≫ ((𝟙 R ⊗ₘ 𝟙 L) ⊗ₘ g) ≅ (𝟙 (unitObj B) ⊗ₘ g) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ Y)) :=
  ((tensorFun B).mapComp (p.coev ×ₘ 𝟙 X) ((𝟙 R ⊗ₘ 𝟙 L) ×ₘ g)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod
      (whiskerLeftIso p.coev ((tensorFun B).mapId (R, L)) ≪≫ ρ_ p.coev ≪≫ (λ_ p.coev).symm)
      (λ_ g ≪≫ (ρ_ g).symm)) ≪≫
    (tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ g) (p.coev ×ₘ 𝟙 (R ⊗ Y))

/-- The endo-1-cell `P₂` of `L ⊗ X` left after `f` is moved to the end of `Ψ'(Φ'(f))` (node step 15):
`(U_L ⊗ L•_X) ⊙ (U_L ⊗ (c ⊗ U_X)) ⊙ (U_L ⊗ a_{R,L,X}) ⊙ a•_{L,R,LX} ⊙ (e ⊗ U_{LX}) ⊙ L_{LX}`. -/
abbrev wrapLeft : L ⊗ X ⟶ L ⊗ X :=
  (𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
    assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X)) ≫ lunit (L ⊗ X)

/-- `P₂ ≅ T_α ⊗ U_X` (node step 15, E5'): (i') `μ'_{L,X}`, (ii') the naturality of `a` at
`(U_L, c, U_X)`, (iii') the pentagonator cell `Π₂`, (iv') `1_e ⊗ ι_{L,X}⁻¹` and the naturality of `a`
at `(e, U_L, U_X)`, (v') `λ_{L,X}⁻¹`, then the tensorators of `− ⊗ U_X` merge the five factors. -/
def wrapLeftIso :
    p.wrapLeft X ≅
      (runitInv L ≫ (𝟙 L ⊗ₘ p.coev) ≫ assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L) ⊗ₘ 𝟙 X :=
  whiskerRightIso (lunitInvTensorIso L X)
      ((𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫ assocInv L R (L ⊗ X) ≫
        (p.ev ⊗ₘ 𝟙 (L ⊗ X)) ≫ lunit (L ⊗ X)) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 X)
      (whiskerRightIso (assocNat (𝟙 L) p.coev (𝟙 X)).symm
        ((𝟙 L ⊗ₘ assoc R L X) ≫ assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X)) ≫
          lunit (L ⊗ X))) ≪⊗≫
    whiskerLeftIso ((runitInv L ⊗ₘ 𝟙 X) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 X))
      (whiskerRightIso (pentagonCellMirror L R L X) ((p.ev ⊗ₘ 𝟙 (L ⊗ X)) ≫ lunit (L ⊗ X))) ≪⊗≫
    whiskerLeftIso ((runitInv L ⊗ₘ 𝟙 X) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 X) ≫ (assocInv L R L ⊗ₘ 𝟙 X))
      (whiskerRightIso
        (whiskerLeftIso (assoc (L ⊗ R) L X) (tensorIdRight p.ev L X).symm ≪≫
          (assocNat p.ev (𝟙 L) (𝟙 X)).symm) (lunit (L ⊗ X))) ≪⊗≫
    whiskerLeftIso ((runitInv L ⊗ₘ 𝟙 X) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 X) ≫ (assocInv L R L ⊗ₘ 𝟙 X) ≫
        ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 X))
      (leftTwoUnitor L X).symm ≪⊗≫
    whiskerLeftIso ((runitInv L ⊗ₘ 𝟙 X) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 X))
      (tensorRightComp₃ (assocInv L R L) (p.ev ⊗ₘ 𝟙 L) (lunit L) X) ≪⊗≫
    tensorRightComp₃ (runitInv L) (𝟙 L ⊗ₘ p.coev) (assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L) X

/-- `P₂ ≅ U_{L ⊗ X}` (node step 15): the recognition, the inverse cusp `α⁻¹ ⊗ 1_{U_X}`, the unit
constraint `ι_{L,X}`. -/
def wrapLeftTriv : p.wrapLeft X ≅ 𝟙 (L ⊗ X) :=
  p.wrapLeftIso X ≪≫ (tensorFun B).map₂Iso (Iso.prod p.cuspL.symm (Iso.refl (𝟙 X))) ≪≫
    (tensorFun B).mapId (L, X)

/-- The round trip `ε'_f : Ψ'(Φ'(f)) ≅ f` of part (2) (node step 15): E1' distributes `U_L ⊗ −`
(`tensorLeftComp`), E2' moves `f` past the associator (naturality of `a•` at `(U_L, U_R, f)`), E3'
past `e` (`interchangeEv'`), E4' past the unitor (`lunitNat f`); then the trivialization of `P₂`. -/
def tensorLeftRoundTrip (f : L ⊗ X ⟶ Y) :
    (p.tensorLeftHomInv X Y).obj ((p.tensorLeftHomFunctor X Y).obj f) ≅ f :=
  whiskerRightIso ((tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).symm ≪≫
      whiskerRightIso (tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).symm
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) (p.evLegLeft Y) ≪⊗≫
    whiskerLeftIso ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X))
      (whiskerRightIso (assocInvNat (𝟙 L) (𝟙 R) f) ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
        assocInv L R (L ⊗ X))
      (whiskerRightIso (p.interchangeEv' X Y f) (lunit Y)) ≪⊗≫
    whiskerLeftIso ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
        assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X)))
      (lunitNat f) ≪⊗≫
    whiskerRightIso (p.wrapLeftTriv X) f ≪≫ λ_ f

/-- The endo-1-cell `Q₂` of `R ⊗ Y` left after `g` is moved to the front of `Φ'(Ψ'(g))` (node step
15): `L•_{RY} ⊙ (c ⊗ U_{RY}) ⊙ a_{R,L,RY} ⊙ (U_R ⊗ a•_{L,R,Y}) ⊙ (U_R ⊗ (e ⊗ U_Y)) ⊙ (U_R ⊗ L_Y)`. -/
abbrev coWrapLeft : R ⊗ Y ⟶ R ⊗ Y :=
  lunitInv (R ⊗ Y) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫
    (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)

/-- `Q₂ ≅ T_β ⊗ U_Y` (node step 15, H3'): (i'') `λ•_{R,Y}`, (ii'') `1_c ⊗ ι_{R,Y}⁻¹` and the
naturality of `a` at `(c, U_R, U_Y)`, (iii'') the pentagonator cell `Π₂'`, (iv'') the naturality of
`a` at `(U_R, e, U_Y)`, (v'') `μ_{R,Y}⁻¹`, then the tensorators of `− ⊗ U_Y` merge the five
factors. -/
def coWrapLeftIso :
    p.coWrapLeft Y ≅
      (lunitInv R ≫ (p.coev ⊗ₘ 𝟙 R) ≫ assoc R L R ≫ (𝟙 R ⊗ₘ p.ev) ≫ runit R) ⊗ₘ 𝟙 Y :=
  whiskerRightIso (lunitInvOfTensor R Y)
      ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ≪⊗≫
    whiskerLeftIso (lunitInv R ⊗ₘ 𝟙 Y)
      (whiskerRightIso
        (whiskerLeftIso (assoc (unitObj B) R Y) (tensorIdRight p.coev R Y).symm ≪≫
          (assocNat p.coev (𝟙 R) (𝟙 Y)).symm)
        (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫
          (𝟙 R ⊗ₘ lunit Y))) ≪⊗≫
    whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 Y) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 Y))
      (whiskerRightIso (pentagonCellMirror' R L R Y)
        ((𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ≪⊗≫
    whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 Y) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 Y) ≫ (assoc R L R ⊗ₘ 𝟙 Y))
      (whiskerRightIso (assocNat (𝟙 R) p.ev (𝟙 Y)).symm (𝟙 R ⊗ₘ lunit Y)) ≪⊗≫
    whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 Y) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 Y) ≫ (assoc R L R ⊗ₘ 𝟙 Y) ≫
        ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 Y))
      (middleTwoUnitor R Y).symm ≪⊗≫
    whiskerLeftIso ((lunitInv R ⊗ₘ 𝟙 Y) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 Y))
      (tensorRightComp₃ (assoc R L R) (𝟙 R ⊗ₘ p.ev) (runit R) Y) ≪⊗≫
    tensorRightComp₃ (lunitInv R) (p.coev ⊗ₘ 𝟙 R) (assoc R L R ≫ (𝟙 R ⊗ₘ p.ev) ≫ runit R) Y

/-- `Q₂ ≅ U_{R ⊗ Y}` (node step 15): the recognition, the inverse cusp `β⁻¹ ⊗ 1_{U_Y}`, the unit
constraint `ι_{R,Y}`. -/
def coWrapLeftTriv : p.coWrapLeft Y ≅ 𝟙 (R ⊗ Y) :=
  p.coWrapLeftIso Y ≪≫ (tensorFun B).map₂Iso (Iso.prod p.cuspR.symm (Iso.refl (𝟙 Y))) ≪≫
    (tensorFun B).mapId (R, Y)

/-- The round trip `η'_g : Φ'(Ψ'(g)) ≅ g` of part (2) (node step 15): H1' distributes `U_R ⊗ −`
(`tensorLeftComp`), H2' moves `g` to the front past the associator (naturality of `a` at
`(U_R, U_L, g)`), past `c` (`interchangeCoev'`) and past `L•_X` (naturality of `L•`), leaving
`g ⊙ Q₂`; then the trivialization of `Q₂` and the unitor. -/
def tensorLeftRoundTrip' (g : X ⟶ R ⊗ Y) :
    (p.tensorLeftHomFunctor X Y).obj ((p.tensorLeftHomInv X Y).obj g) ≅ g :=
  whiskerLeftIso (p.coevLegLeft X)
      ((tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).symm ≪≫
        whiskerLeftIso (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g))
          (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).symm) ≪⊗≫
    whiskerLeftIso (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X))
      (whiskerRightIso (assocNat (𝟙 R) (𝟙 L) g).symm
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ≪⊗≫
    whiskerLeftIso (lunitInv X)
      (whiskerRightIso (p.interchangeCoev' X Y g)
        (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫
          (𝟙 R ⊗ₘ lunit Y))) ≪⊗≫
    whiskerRightIso
      (show lunitInv X ≫ (𝟙 (unitObj B) ⊗ₘ g) ≅ g ≫ lunitInv (R ⊗ Y) from
        ((lunitEquiv B).inv.naturality g).symm)
      ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ≪⊗≫
    whiskerLeftIso g (p.coWrapLeftTriv Y) ≪≫ ρ_ g

end CellsLeft

section NaturalityCells

variable [MonoidalBicategoryWeak B] {L R : B} (p : DualPair L R) (X Y : B)

/-- The tensorator is natural in its second 1-cell, written with the constraint on the left:
`χ_{x,y} ; (⊗x ◁ ⊗η) = ⊗(x ◁ η) ; χ_{x,z}` (Mathlib's `map₂_whisker_left` solved for the `hom`s). -/
theorem mapComp_hom_whiskerLeft_map₂ {a b c : B × B} (x : a ⟶ b) {y z : b ⟶ c} (η : y ⟶ z) :
    ((tensorFun B).mapComp x y).hom ≫ (tensorFun B).map x ◁ (tensorFun B).map₂ η =
      (tensorFun B).map₂ (x ◁ η) ≫ ((tensorFun B).mapComp x z).hom := by
  rw [(tensorFun B).map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The naturality 2-cell `assocNat f (𝟙 L) (𝟙 R)` of the associator is natural in `f`
(`StrongTrans.naturality_naturality` of `a` at the 2-cell `(θ, 1, 1)` of `B × B × B`, the unit
constraint `⊗(1, 1) = 1` removed by `map₂_id`): the cell E2 of `tensorRightRoundTrip` commutes with `θ`. -/
theorem assocNat_natural_fst {f f' : X ⊗ R ⟶ Y} (θ : f ⟶ f') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L)) ×ₘ 𝟙 (𝟙 R)) ▷ assoc Y L R ≫
        (assocNat f' (𝟙 L) (𝟙 R)).hom =
      (assocNat f (𝟙 L) (𝟙 R)).hom ≫ assoc (X ⊗ R) L R ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L ⊗ₘ 𝟙 R)) := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ 𝟙 (𝟙 R)) = 𝟙 (𝟙 L ⊗ₘ 𝟙 R) :=
    (tensorFun B).map₂_id (𝟙 L ×ₘ 𝟙 R)
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L)) ×ₘ 𝟙 (𝟙 R)) ▷ assoc Y L R ≫
        (assocNat f' (𝟙 L) (𝟙 R)).hom =
      (assocNat f (𝟙 L) (𝟙 R)).hom ≫
        assoc (X ⊗ R) L R ◁ (tensorFun B).map₂ (θ ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ 𝟙 (𝟙 R))) :=
    (assocEquiv B).hom.naturality_naturality (a := (X ⊗ R, L, R)) (b := (Y, L, R))
      (f := f ×ₘ (𝟙 L ×ₘ 𝟙 R)) (g := f' ×ₘ (𝟙 L ×ₘ 𝟙 R)) (θ ×ₘ (𝟙 (𝟙 L) ×ₘ 𝟙 (𝟙 R)))
  rw [e] at h
  exact h

/-- The interchanger `interchangeEv f` (cell E3 of `tensorRightRoundTrip`) is natural in `f`: the
tensorator is natural in its 1-cells and the unitors `ρ_`, `λ_` of `B` are natural in `θ`. -/
theorem interchangeEv_natural {f f' : X ⊗ R ⟶ Y} (θ : f ⟶ f') :
    (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L ⊗ₘ 𝟙 R)) ▷ (𝟙 Y ⊗ₘ p.ev) ≫ (p.interchangeEv X Y f').hom =
      (p.interchangeEv X Y f).hom ≫
        (𝟙 (X ⊗ R) ⊗ₘ p.ev) ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) := by
  simp only [interchangeEv, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, mapComp_hom_whiskerLeft_map₂,
    ← (tensorFun B).map₂_comp_assoc, ← (tensorFun B).map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- The tensorator is natural in its first 1-cell, written with the constraint on the left:
`χ_{x,z} ; (⊗η ▷ ⊗z) = ⊗(η ▷ z) ; χ_{y,z}` (Mathlib's `map₂_whisker_right` solved for the `hom`s). -/
theorem mapComp_hom_map₂_whiskerRight {a b c : B × B} {x y : a ⟶ b} (η : x ⟶ y) (z : b ⟶ c) :
    ((tensorFun B).mapComp x z).hom ≫ (tensorFun B).map₂ η ▷ (tensorFun B).map z =
      (tensorFun B).map₂ (η ▷ z) ≫ ((tensorFun B).mapComp y z).hom := by
  rw [(tensorFun B).map₂_whisker_right]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The interchanger `interchangeCoev g` (cell H2 of `tensorRightRoundTrip'`) is natural in `g`. -/
theorem interchangeCoev_natural {g g' : X ⟶ Y ⊗ L} (φ : g ⟶ g') :
    (𝟙 X ⊗ₘ p.coev) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R ⊗ₘ 𝟙 L)) ≫ (p.interchangeCoev X Y g').hom =
      (p.interchangeCoev X Y g).hom ≫
        (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ (𝟙 (Y ⊗ L) ⊗ₘ p.coev) := by
  simp only [interchangeCoev, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, mapComp_hom_map₂_whiskerRight,
    ← (tensorFun B).map₂_comp_assoc, ← (tensorFun B).map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- The inverse naturality 2-cell `(assocInvNat g (𝟙 R) (𝟙 L)).inv` of `a•` is natural in `g`
(`naturality_naturality` of `a•` at `(φ, 1, 1)`, inverted). -/
theorem assocInvNat_inv_natural_fst {g g' : X ⟶ Y ⊗ L} (φ : g ⟶ g') :
    assocInv X R L ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 L)) ≫
        (assocInvNat g' (𝟙 R) (𝟙 L)).inv =
      (assocInvNat g (𝟙 R) (𝟙 L)).inv ≫
        (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R ⊗ₘ 𝟙 L)) ▷ assocInv (Y ⊗ L) R L := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ 𝟙 (𝟙 L)) = 𝟙 (𝟙 R ⊗ₘ 𝟙 L) :=
    (tensorFun B).map₂_id (𝟙 R ×ₘ 𝟙 L)
  have h : (tensorFun B).map₂ (φ ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ 𝟙 (𝟙 L))) ▷ assocInv (Y ⊗ L) R L ≫
        (assocInvNat g' (𝟙 R) (𝟙 L)).hom =
      (assocInvNat g (𝟙 R) (𝟙 L)).hom ≫
        assocInv X R L ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 L)) :=
    (assocEquiv B).inv.naturality_naturality (a := (X, R, L)) (b := (Y ⊗ L, R, L))
      (f := g ×ₘ (𝟙 R ×ₘ 𝟙 L)) (g := g' ×ₘ (𝟙 R ×ₘ 𝟙 L)) (φ ×ₘ (𝟙 (𝟙 R) ×ₘ 𝟙 (𝟙 L)))
  rw [e] at h
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

end NaturalityCells

section NaturalityCellsStruct

variable [MonoidalBicategoryStruct B] {L R : B} (p : DualPair L R) (X Y : B)

/-- The naturality 2-cell of `R•` at `g`, `runitInv X ≫ (g ⊗ₘ 𝟙 I) ≅ g ≫ runitInv X'` (the inverse of
Mathlib's `naturality`, as `tensorRightRoundTrip'` writes it with a `show`; a `def`, not an `abbrev`, so
that the `bicategory` tactic treats its `hom` as an atom). -/
def runitInvNat {X X' : B} (g : X ⟶ X') :
    runitInv X ≫ (g ⊗ₘ 𝟙 (unitObj B)) ≅ g ≫ runitInv X' :=
  ((runitEquiv B).inv.naturality g).symm

/-- The naturality 2-cell of `R•` is natural in the 1-cell (`naturality_naturality` of `R•`, inverted). -/
theorem runitInvNat_natural {g g' : X ⟶ Y ⊗ L} (φ : g ⟶ g') :
    runitInv X ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ≫ (runitInvNat g').hom =
      (runitInvNat g).hom ≫ φ ▷ runitInv (Y ⊗ L) := by
  have h : φ ▷ runitInv (Y ⊗ L) ≫ ((runitEquiv B).inv.naturality g').hom =
      ((runitEquiv B).inv.naturality g).hom ≫
        runitInv X ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) :=
    (runitEquiv B).inv.naturality_naturality (a := X) (b := Y ⊗ L) (f := g) (g := g') φ
  rw [← cancel_mono (runitInvNat g').inv, ← cancel_epi (runitInvNat g).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact h.symm

end NaturalityCellsStruct

section NaturalityCells

variable [MonoidalBicategoryWeak B] {L R : B} (p : DualPair L R) (X Y : B)

/-- `Φ` on 2-cells, with the implicit 1-cells of the result written out (the `simp` lemma
`tensorRightHomFunctor_map` carries them in the unreduced functor form, which blocks later rewriting). -/
theorem tensorRightHomFunctor_map' {f f' : X ⊗ R ⟶ Y} (θ : f ⟶ f') :
    (p.tensorRightHomFunctor X Y).map θ =
      (p.coevLegRight X ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L)) :
        p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L) ⟶ p.coevLegRight X ≫ (f' ⊗ₘ 𝟙 L)) := rfl

/-- `Ψ` on 2-cells, with the implicit 1-cells of the result written out. -/
theorem tensorRightHomInv_map' {g g' : X ⟶ Y ⊗ L} (φ : g ⟶ g') :
    (p.tensorRightHomInv X Y).map φ =
      ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ▷ p.evLegRight Y :
        (g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y ⟶ (g' ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) := rfl

/-- The round trip `η_h` as an explicit `⊗≫`-chain of its cells (by `rfl`); the `bicategory` tactic
needs the cells' 1-cells in this reduced form. -/
theorem tensorRightRoundTrip'_hom_eq (h : X ⟶ Y ⊗ L) :
    (p.tensorRightRoundTrip' X Y h).hom =
      p.coevLegRight X ◁ ((tensorRightComp (h ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ≫
          ((h ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat h (𝟙 R) (𝟙 L)).inv ▷ ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y h).hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat h).hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      (h ◁ (p.coWrapRightTriv Y).hom ≫ (ρ_ h).hom) :=
  rfl

end NaturalityCells

section NaturalityCellsStruct

variable [MonoidalBicategoryStruct B] {L R : B} (p : DualPair L R) (X Y : B)

/-- `tensorLeftComp W x y` is natural in `y` (the mirror of G4's `tensorRightComp_natural_right`). -/
theorem tensorLeftComp_natural_right (W : B) {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z} (η : y ⟶ y') :
    (𝟙 W ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ≫ (tensorLeftComp W x y').hom =
      (tensorLeftComp W x y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (x ◁ η)) := by
  simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorLeftComp W x y).inv` is natural in `y`. -/
theorem tensorLeftComp_inv_natural_right (W : B) {X' Y' Z : B} (x : X' ⟶ Y') {y y' : Y' ⟶ Z}
    (η : y ⟶ y') :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (x ◁ η)) ≫ (tensorLeftComp W x y').inv =
      (tensorLeftComp W x y).inv ≫ (𝟙 W ⊗ₘ x) ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorLeftComp_natural_right, Iso.inv_hom_id_assoc]

end NaturalityCellsStruct

section NaturalityCells

variable [MonoidalBicategoryWeak B] {L R : B} (p : DualPair L R) (X Y : B)

/-- The naturality 2-cell `assocInvNat (𝟙 L) (𝟙 R) f` of `a•` is natural in `f` (cell E2' of
`tensorLeftRoundTrip`). -/
theorem assocInvNat_natural_snd {f f' : L ⊗ X ⟶ Y} (θ : f ⟶ f') :
    (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ)) ▷ assocInv L R Y ≫
        (assocInvNat (𝟙 L) (𝟙 R) f').hom =
      (assocInvNat (𝟙 L) (𝟙 R) f).hom ≫
        assocInv L R (L ⊗ X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 L ⊗ₘ 𝟙 R) ×ₘ θ) := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ 𝟙 (𝟙 R)) = 𝟙 (𝟙 L ⊗ₘ 𝟙 R) :=
    (tensorFun B).map₂_id (𝟙 L ×ₘ 𝟙 R)
  have h : (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ)) ▷ assocInv L R Y ≫
        (assocInvNat (𝟙 L) (𝟙 R) f').hom =
      (assocInvNat (𝟙 L) (𝟙 R) f).hom ≫
        assocInv L R (L ⊗ X) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ 𝟙 (𝟙 R)) ×ₘ θ) :=
    (assocEquiv B).inv.naturality_naturality (a := (L, R, L ⊗ X)) (b := (L, R, Y))
      (f := 𝟙 L ×ₘ (𝟙 R ×ₘ f)) (g := 𝟙 L ×ₘ (𝟙 R ×ₘ f')) (𝟙 (𝟙 L) ×ₘ (𝟙 (𝟙 R) ×ₘ θ))
  rw [e] at h
  exact h

/-- The interchanger `interchangeEv' f` (cell E3' of `tensorLeftRoundTrip`) is natural in `f`. -/
theorem interchangeEv'_natural {f f' : L ⊗ X ⟶ Y} (θ : f ⟶ f') :
    (tensorFun B).map₂ (𝟙 (𝟙 L ⊗ₘ 𝟙 R) ×ₘ θ) ▷ (p.ev ⊗ₘ 𝟙 Y) ≫ (p.interchangeEv' X Y f').hom =
      (p.interchangeEv' X Y f).hom ≫
        (p.ev ⊗ₘ 𝟙 (L ⊗ X)) ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) := by
  simp only [interchangeEv', Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, mapComp_hom_whiskerLeft_map₂,
    ← (tensorFun B).map₂_comp_assoc, ← (tensorFun B).map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

end NaturalityCells

section NaturalityCellsStruct

variable [MonoidalBicategoryStruct B] {L R : B} (p : DualPair L R) (X Y : B)

/-- The pseudonaturality 2-cell of `L` is natural in the 1-cell (the mirror of G4's `runitNat_natural`). -/
theorem lunitNat_natural {X' Y' : B} {M M' : X' ⟶ Y'} (α : M ⟶ M') :
    (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) ▷ lunit Y' ≫ (lunitNat M').hom =
      (lunitNat M).hom ≫ lunit X' ◁ α :=
  (lunitEquiv B).hom.naturality_naturality (a := X') (b := Y') (f := M) (g := M') α

end NaturalityCellsStruct

section NaturalityCells

variable [MonoidalBicategoryWeak B] {L R : B} (p : DualPair L R) (X Y : B)

/-- `Φ'` on 2-cells, with the implicit 1-cells of the result written out. -/
theorem tensorLeftHomFunctor_map' {f f' : L ⊗ X ⟶ Y} (θ : f ⟶ f') :
    (p.tensorLeftHomFunctor X Y).map θ =
      (p.coevLegLeft X ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ) :
        p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f) ⟶ p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f')) := rfl

/-- `Ψ'` on 2-cells, with the implicit 1-cells of the result written out. -/
theorem tensorLeftHomInv_map' {g g' : X ⟶ R ⊗ Y} (φ : g ⟶ g') :
    (p.tensorLeftHomInv X Y).map φ =
      ((tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ) ▷ p.evLegLeft Y :
        (𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y ⟶ (𝟙 L ⊗ₘ g') ≫ p.evLegLeft Y) := rfl

/-- The round trip `ε'_f` as an explicit `⊗≫`-chain of its cells (by `rfl`). -/
theorem tensorLeftRoundTrip_hom_eq (f : L ⊗ X ⟶ Y) :
    (p.tensorLeftRoundTrip X Y f).hom =
      ((tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ≫
          (tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
            (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f).hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f).hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f).hom ⊗≫
      ((p.wrapLeftTriv X).hom ▷ f ≫ (λ_ f).hom) := rfl

end NaturalityCells

section NaturalityCellsStruct

variable [MonoidalBicategoryStruct B] {L R : B} (p : DualPair L R) (X Y : B)

/-- `tensorLeftComp W x y` is natural in `x` (the mirror of G4's `tensorRightComp_natural_left`). -/
theorem tensorLeftComp_natural_left (W : B) {X' Y' Z : B} {x x' : X' ⟶ Y'} (η : x ⟶ x') (y : Y' ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ y) ≫ (tensorLeftComp W x' y).hom =
      (tensorLeftComp W x y).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (η ▷ y)) := by
  simp only [tensorLeftComp, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).map₂_whiskerRight_comp_mapComp_inv_assoc, ← (tensorFun B).map₂_comp,
    ← (tensorFun B).map₂_comp]
  congr 2
  exact Prod.ext (by simp) (by simp)

/-- `(tensorLeftComp W x y).inv` is natural in `x`. -/
theorem tensorLeftComp_inv_natural_left (W : B) {X' Y' Z : B} {x x' : X' ⟶ Y'} (η : x ⟶ x')
    (y : Y' ⟶ Z) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ (η ▷ y)) ≫ (tensorLeftComp W x' y).inv =
      (tensorLeftComp W x y).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ η) ▷ (𝟙 W ⊗ₘ y) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensorLeftComp_natural_left, Iso.inv_hom_id_assoc]

end NaturalityCellsStruct

section NaturalityCells

variable [MonoidalBicategoryWeak B] {L R : B} (p : DualPair L R) (X Y : B)

/-- The inverse naturality 2-cell `(assocNat (𝟙 R) (𝟙 L) g).inv` of `a` is natural in `g` (cell H2' of
`tensorLeftRoundTrip'`). -/
theorem assocNat_inv_natural_snd {g g' : X ⟶ R ⊗ Y} (φ : g ⟶ g') :
    assoc R L X ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ)) ≫
        (assocNat (𝟙 R) (𝟙 L) g').inv =
      (assocNat (𝟙 R) (𝟙 L) g).inv ≫
        (tensorFun B).map₂ (𝟙 (𝟙 R ⊗ₘ 𝟙 L) ×ₘ φ) ▷ assoc R L (R ⊗ Y) := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ 𝟙 (𝟙 L)) = 𝟙 (𝟙 R ⊗ₘ 𝟙 L) :=
    (tensorFun B).map₂_id (𝟙 R ×ₘ 𝟙 L)
  have h : (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ 𝟙 (𝟙 L)) ×ₘ φ) ▷ assoc R L (R ⊗ Y) ≫
        (assocNat (𝟙 R) (𝟙 L) g').hom =
      (assocNat (𝟙 R) (𝟙 L) g).hom ≫
        assoc R L X ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ)) :=
    (assocEquiv B).hom.naturality_naturality (a := (R, L, X)) (b := (R, L, R ⊗ Y))
      (f := 𝟙 R ×ₘ (𝟙 L ×ₘ g)) (g := 𝟙 R ×ₘ (𝟙 L ×ₘ g')) (𝟙 (𝟙 R) ×ₘ (𝟙 (𝟙 L) ×ₘ φ))
  rw [e] at h
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The interchanger `interchangeCoev' g` (cell H2' of `tensorLeftRoundTrip'`) is natural in `g`. -/
theorem interchangeCoev'_natural {g g' : X ⟶ R ⊗ Y} (φ : g ⟶ g') :
    (p.coev ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R ⊗ₘ 𝟙 L) ×ₘ φ) ≫ (p.interchangeCoev' X Y g').hom =
      (p.interchangeCoev' X Y g).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ) ▷ (p.coev ⊗ₘ 𝟙 (R ⊗ Y)) := by
  simp only [interchangeCoev', Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  rw [(tensorFun B).whiskerLeft_map₂_comp_mapComp_inv_assoc, mapComp_hom_map₂_whiskerRight,
    ← (tensorFun B).map₂_comp_assoc, ← (tensorFun B).map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- The naturality 2-cell of `L•` at `g`, `lunitInv X ≫ (𝟙 I ⊗ₘ g) ≅ g ≫ lunitInv X'` (as
`tensorLeftRoundTrip'` writes it with a `show`; a `def`, so that `bicategory` treats its `hom` as an atom). -/
def lunitInvNat {X' Y' : B} (g : X' ⟶ Y') :
    lunitInv X' ≫ (𝟙 (unitObj B) ⊗ₘ g) ≅ g ≫ lunitInv Y' :=
  ((lunitEquiv B).inv.naturality g).symm

/-- The naturality 2-cell of `L•` is natural in the 1-cell (G4's `lunitInvNat_natural`, inverted). -/
theorem lunitInvNat_natural' {g g' : X ⟶ R ⊗ Y} (φ : g ⟶ g') :
    lunitInv X ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ) ≫ (lunitInvNat g').hom =
      (lunitInvNat g).hom ≫ φ ▷ lunitInv (R ⊗ Y) := by
  have h := lunitInvNat_natural (B := B) φ
  rw [← cancel_mono (lunitInvNat g').inv, ← cancel_epi (lunitInvNat g).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact h.symm

/-- The round trip `η'_h` as an explicit `⊗≫`-chain of its cells (by `rfl`). -/
theorem tensorLeftRoundTrip'_hom_eq (h : X ⟶ R ⊗ Y) :
    (p.tensorLeftRoundTrip' X Y h).hom =
      p.coevLegLeft X ◁ ((tensorLeftComp R (𝟙 L ⊗ₘ h) (p.evLegLeft Y)).inv ≫
          (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ h)) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) h).inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y h).hom ▷
        (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat h).hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫
        (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      (h ◁ (p.coWrapLeftTriv Y).hom ≫ (ρ_ h).hom) := rfl

end NaturalityCells

section Equivalences

variable [MonoidalBicategoryWeak B] {L R : B} (p : DualPair L R) (X Y : B)

set_option maxHeartbeats 1000000 in
/-- Naturality of the round trip `ε` in `f` (node step 13): for `θ : f ⇒ f'`,
`Ψ(Φ(θ)) ; ε_{f'} = ε_f ; θ`.

**Proof** (node step 13). Every factor of `ε_f` is natural in `f`: E1, the composition constraints
`χ^R` of `− ⊗ R` and the tensorators (`tensorRightComp`), by the naturality of the tensorator in its
1-cell arguments (`Pseudofunctor.map₂_whisker_left/right`, DAG node `lem_tensorator_natural`); E2,
`assocNat f (𝟙 L) (𝟙 R)`, by the naturality of the naturality 2-cells of `a` in 2-cells
(`StrongTrans.naturality_naturality` at the 2-cell `(θ, 1, 1)` of `B × B × B`); E3,
`interchangeEv`, by the naturality of the tensorator and of the unitors `l`, `r`
(`lem_tensorator_natural`, `mathlib_associator_unitor_naturality`), `ι_{L,R}` not involving `f`; E4,
`runitNat f`, by `naturality_naturality` of `R`; and `Σ_X ▷ f` by the interchange law
(`mathlib_whisker_exchange`), `Σ_X` not involving `f`; `λ_ f` by the naturality of the unitor. The
rebracketings inserted by `≪⊗≫` are natural by the naturality of the associators and unitors of `B`. ∎ -/
theorem tensorRightRoundTrip_naturality {f f' : X ⊗ R ⟶ Y} (θ : f ⟶ f') :
    (p.tensorRightHomInv X Y).map ((p.tensorRightHomFunctor X Y).map θ) ≫
        (p.tensorRightRoundTrip X Y f').hom =
      (p.tensorRightRoundTrip X Y f).hom ≫ θ := by
  rw [tensorRightHomInv_map, tensorRightHomFunctor_map]
  simp only [tensorRightRoundTrip, bicategoricalIsoComp]
  dsimp only [tensorRightHomInv_obj, tensorRightHomFunctor_obj]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  calc _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      ((tensorFun B).map₂ ((p.coevLegRight X ◁ (tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L))) ×ₘ 𝟙 (𝟙 R)) ≫
        (tensorRightComp (p.coevLegRight X) (f' ⊗ₘ 𝟙 L) R).inv) ▷ p.evLegRight Y ⊗≫
      ((tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷
        ((f' ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        ((assocNat f' (𝟙 L) (𝟙 R)).hom ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁ ((p.interchangeEv X Y f').hom ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁ (runitNat f').hom ⊗≫
      (p.wrapRightTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by bicategory
    _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      (tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).inv ▷ p.evLegRight Y ⊗≫
      ((p.coevLegRight X ⊗ₘ 𝟙 R) ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L)) ×ₘ 𝟙 (𝟙 R)) ≫
        (tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷ ((f' ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        ((assocNat f' (𝟙 L) (𝟙 R)).hom ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁ ((p.interchangeEv X Y f').hom ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁ (runitNat f').hom ⊗≫
      (p.wrapRightTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [tensorRightComp_inv_natural_right]; bicategory
    _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      (tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).inv ▷ p.evLegRight Y ⊗≫
      ((tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷
        ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        (((tensorFun B).map₂ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L)) ×ₘ 𝟙 (𝟙 R)) ▷ assoc Y L R ≫
          (assocNat f' (𝟙 L) (𝟙 R)).hom) ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁ ((p.interchangeEv X Y f').hom ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁ (runitNat f').hom ⊗≫
      (p.wrapRightTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [whisker_exchange]; bicategory
    _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      (tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).inv ▷ p.evLegRight Y ⊗≫
      ((tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷
        ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        ((assocNat f (𝟙 L) (𝟙 R)).hom ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁
        (((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 L ⊗ₘ 𝟙 R)) ▷ (𝟙 Y ⊗ₘ p.ev) ≫ (p.interchangeEv X Y f').hom) ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁ (runitNat f').hom ⊗≫
      (p.wrapRightTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [assocNat_natural_fst]; bicategory
    _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      (tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).inv ▷ p.evLegRight Y ⊗≫
      ((tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷
        ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        ((assocNat f (𝟙 L) (𝟙 R)).hom ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁ ((p.interchangeEv X Y f).hom ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁
        ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ runit Y ≫ (runitNat f').hom) ⊗≫
      (p.wrapRightTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [interchangeEv_natural]; bicategory
    _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      (tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).inv ▷ p.evLegRight Y ⊗≫
      ((tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷
        ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        ((assocNat f (𝟙 L) (𝟙 R)).hom ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁ ((p.interchangeEv X Y f).hom ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁ (runitNat f).hom ⊗≫
      (p.wrapRight X ◁ θ ≫ (p.wrapRightTriv X).hom ▷ f') ⊗≫ 𝟙 f' := by rw [runitNat_natural]; bicategory
    _ = 𝟙 (((p.coevLegRight X ≫ (f ⊗ₘ 𝟙 L)) ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗≫
      (tensorRightComp (p.coevLegRight X) (f ⊗ₘ 𝟙 L) R).inv ▷ p.evLegRight Y ⊗≫
      ((tensorRightComp₃ (runitInv X) (𝟙 X ⊗ₘ p.coev) (assocInv X R L) R).inv ▷
        ((f ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)) ▷ p.evLegRight Y ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R)) ◁
        ((assocNat f (𝟙 L) (𝟙 R)).hom ▷ ((𝟙 Y ⊗ₘ p.ev) ≫ runit Y)) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R) ◁ ((p.interchangeEv X Y f).hom ▷ runit Y) ⊗≫
      ((runitInv X ⊗ₘ 𝟙 R) ≫ ((𝟙 X ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv X R L ⊗ₘ 𝟙 R) ≫
          assoc (X ⊗ R) L R ≫ (𝟙 (X ⊗ R) ⊗ₘ p.ev)) ◁ (runitNat f).hom ⊗≫
      ((p.wrapRightTriv X).hom ▷ f ≫ 𝟙 (X ⊗ R) ◁ θ) ⊗≫ 𝟙 f' := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- Naturality of the round trip `η` in `g` (node step 13): for `φ : g ⇒ g'`,
`Φ(Ψ(φ)) ; η_{g'} = η_g ; φ`.

**Proof** (node step 13, "the same for `η`"): H1 by the naturality of the tensorators in their 1-cell
arguments (`lem_tensorator_natural`); H2 by `naturality_naturality` of `a•` at `(φ, 1, 1)`, the
naturality of the tensorator and of the unitors in `interchangeCoev`, and `naturality_naturality` of
`R•` at `φ`; `g ◁ Σ'_Y` by the interchange law, `Σ'_Y` not involving `g`; `ρ_ g` by the naturality of
the unitor. ∎ -/
theorem tensorRightRoundTrip'_naturality {g g' : X ⟶ Y ⊗ L} (φ : g ⟶ g') :
    (p.tensorRightHomFunctor X Y).map ((p.tensorRightHomInv X Y).map φ) ≫
        (p.tensorRightRoundTrip' X Y g').hom =
      (p.tensorRightRoundTrip' X Y g).hom ≫ φ := by
  rw [tensorRightHomFunctor_map', tensorRightHomInv_map', tensorRightRoundTrip'_hom_eq,
    tensorRightRoundTrip'_hom_eq]
  dsimp only [tensorRightHomInv_obj, tensorRightHomFunctor_obj]
  calc _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ ((tensorFun B).map₂ (((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ▷ p.evLegRight Y) ×ₘ 𝟙 (𝟙 L)) ≫ (tensorRightComp (g' ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv) ⊗≫
      p.coevLegRight X ◁ (((g' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat g' (𝟙 R) (𝟙 L)).inv ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y g').hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat g').hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      g' ◁ (p.coWrapRightTriv Y).hom ⊗≫ 𝟙 g' := by bicategory
    _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ (tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ⊗≫
      p.coevLegRight X ◁ ((tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 L)) ▷ (p.evLegRight Y ⊗ₘ 𝟙 L) ≫ ((g' ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat g' (𝟙 R) (𝟙 L)).inv ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y g').hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat g').hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      g' ◁ (p.coWrapRightTriv Y).hom ⊗≫ 𝟙 g' := by rw [tensorRightComp_inv_natural_left]; bicategory
    _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ (tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ⊗≫
      p.coevLegRight X ◁ (((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInv X R L ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R)) ×ₘ 𝟙 (𝟙 L)) ≫ (assocInvNat g' (𝟙 R) (𝟙 L)).inv) ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y g').hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat g').hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      g' ◁ (p.coWrapRightTriv Y).hom ⊗≫ 𝟙 g' := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ (tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ⊗≫
      p.coevLegRight X ◁ (((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat g (𝟙 R) (𝟙 L)).inv ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ (((𝟙 X ⊗ₘ p.coev) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 R ⊗ₘ 𝟙 L)) ≫ (p.interchangeCoev X Y g').hom) ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat g').hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      g' ◁ (p.coWrapRightTriv Y).hom ⊗≫ 𝟙 g' := by rw [assocInvNat_inv_natural_fst]; bicategory
    _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ (tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ⊗≫
      p.coevLegRight X ◁ (((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat g (𝟙 R) (𝟙 L)).inv ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y g).hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInv X ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 (unitObj B))) ≫ (runitInvNat g').hom) ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      g' ◁ (p.coWrapRightTriv Y).hom ⊗≫ 𝟙 g' := by rw [interchangeCoev_natural]; bicategory
    _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ (tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ⊗≫
      p.coevLegRight X ◁ (((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat g (𝟙 R) (𝟙 L)).inv ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y g).hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat g).hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      (φ ▷ p.coWrapRight Y ≫ g' ◁ (p.coWrapRightTriv Y).hom) ⊗≫ 𝟙 g' := by rw [runitInvNat_natural]; bicategory
    _ = 𝟙 (p.coevLegRight X ≫ (((g ⊗ₘ 𝟙 R) ≫ p.evLegRight Y) ⊗ₘ 𝟙 L)) ⊗≫
      p.coevLegRight X ◁ (tensorRightComp (g ⊗ₘ 𝟙 R) (p.evLegRight Y) L).inv ⊗≫
      p.coevLegRight X ◁ (((g ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ◁ (tensorRightComp₃ (assoc Y L R) (𝟙 Y ⊗ₘ p.ev) (runit Y) L).inv) ⊗≫
      (runitInv X ≫ (𝟙 X ⊗ₘ p.coev)) ◁ ((assocInvNat g (𝟙 R) (𝟙 L)).inv ▷
        ((assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      runitInv X ◁ ((p.interchangeCoev X Y g).hom ▷ (assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L))) ⊗≫
      (runitInvNat g).hom ▷ ((𝟙 (Y ⊗ L) ⊗ₘ p.coev) ≫ assocInv (Y ⊗ L) R L ≫ (assoc Y L R ⊗ₘ 𝟙 L) ≫ ((𝟙 Y ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit Y ⊗ₘ 𝟙 L)) ⊗≫
      (g ◁ (p.coWrapRightTriv Y).hom ≫ φ ▷ 𝟙 (Y ⊗ L)) ⊗≫ 𝟙 g' := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The unit `ε⁻¹ : 1 ≅ Ψ ∘ Φ` of the equivalence of part (1), with components
`(tensorRightRoundTrip f).symm` (node step 14). -/
def tensorRightUnitIso :
    𝟭 (X ⊗ R ⟶ Y) ≅ p.tensorRightHomFunctor X Y ⋙ p.tensorRightHomInv X Y :=
  NatIso.ofComponents (fun f => (p.tensorRightRoundTrip X Y f).symm) (fun θ => by
    simp only [Functor.id_map, Functor.comp_map, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, ← p.tensorRightRoundTrip_naturality X Y θ,
      Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- The counit `η : Φ ∘ Ψ ≅ 1` of the equivalence of part (1), with components
`tensorRightRoundTrip' g` (node step 14). -/
def tensorRightCounitIso :
    p.tensorRightHomInv X Y ⋙ p.tensorRightHomFunctor X Y ≅ 𝟭 (X ⟶ Y ⊗ L) :=
  NatIso.ofComponents (fun g => p.tensorRightRoundTrip' X Y g) (fun φ => by
    simp only [Functor.id_map, Functor.comp_map]
    exact p.tensorRightRoundTrip'_naturality X Y φ)

/-- Pstrągowski's Lemma `lem:hom_equivalences`, first part (node statement (1), step 14): for a dual
pair `⟨L, R⟩_d` and 0-cells `X`, `Y`, the functor `Φ : M(X ⊗ R, Y) → M(X, Y ⊗ L)`,
`f ↦ (f ⊗ L) ∘ (X ⊗ c)`, is an equivalence of categories with pseudoinverse `Ψ`,
`g ↦ (Y ⊗ e) ∘ (g ⊗ R)`; the natural isomorphisms are induced by the cusp isomorphisms
(`Equivalence.mk Φ Ψ ε⁻¹ η`, which keeps `η` and adjusts the unit so that the triangle identity
holds). The 1-categorical analogue is Mathlib's `CategoryTheory.tensorRightHomEquiv`. -/
def tensorRightHomEquiv : (X ⊗ R ⟶ Y) ≌ (X ⟶ Y ⊗ L) :=
  CategoryTheory.Equivalence.mk (p.tensorRightHomFunctor X Y) (p.tensorRightHomInv X Y)
    (p.tensorRightUnitIso X Y) (p.tensorRightCounitIso X Y)

set_option maxHeartbeats 1000000 in
/-- Naturality of the round trip `ε'` in `f` (node step 15, part (2); the mirror of
`tensorRightRoundTrip_naturality`).

**Proof.** As for `tensorRightRoundTrip_naturality`, with `tensorLeftComp`, `assocInvNat (𝟙 L) (𝟙 R) f`
(`naturality_naturality` of `a•` at `(1, 1, θ)`), `interchangeEv'`, `lunitNat f`
(`naturality_naturality` of `L`) and the interchange law for the trivialization of `P₂`. ∎ -/
theorem tensorLeftRoundTrip_naturality {f f' : L ⊗ X ⟶ Y} (θ : f ⟶ f') :
    (p.tensorLeftHomInv X Y).map ((p.tensorLeftHomFunctor X Y).map θ) ≫
        (p.tensorLeftRoundTrip X Y f').hom =
      (p.tensorLeftRoundTrip X Y f).hom ≫ θ := by
  rw [tensorLeftHomInv_map', tensorLeftHomFunctor_map', tensorLeftRoundTrip_hom_eq,
    tensorLeftRoundTrip_hom_eq]
  dsimp only [tensorLeftHomInv_obj, tensorLeftHomFunctor_obj]
  calc _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      ((tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ (p.coevLegLeft X ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ))) ≫
        (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f')).inv) ▷ p.evLegLeft Y ⊗≫
      ((tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f'))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f').hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f').hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f').hom ⊗≫
      (p.wrapLeftTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by bicategory
    _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ p.coevLegLeft X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ)) ≫
        (tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷ (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f'))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f').hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f').hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f').hom ⊗≫
      (p.wrapLeftTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [tensorLeftComp_inv_natural_right]; bicategory
    _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ▷ p.evLegLeft Y ⊗≫
      ((tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        (((tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ θ)) ▷ assocInv L R Y ≫
          (assocInvNat (𝟙 L) (𝟙 R) f').hom) ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f').hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f').hom ⊗≫
      (p.wrapLeftTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [whisker_exchange]; bicategory
    _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ▷ p.evLegLeft Y ⊗≫
      ((tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f).hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁
        (((tensorFun B).map₂ (𝟙 (𝟙 L ⊗ₘ 𝟙 R) ×ₘ θ) ▷ (p.ev ⊗ₘ 𝟙 Y) ≫ (p.interchangeEv' X Y f').hom) ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f').hom ⊗≫
      (p.wrapLeftTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [assocInvNat_natural_snd]; bicategory
    _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ▷ p.evLegLeft Y ⊗≫
      ((tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f).hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f).hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁
        ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ θ) ▷ lunit Y ≫ (lunitNat f').hom) ⊗≫
      (p.wrapLeftTriv X).hom ▷ f' ⊗≫ 𝟙 f' := by rw [interchangeEv'_natural]; bicategory
    _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ▷ p.evLegLeft Y ⊗≫
      ((tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f).hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f).hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f).hom ⊗≫
      (p.wrapLeft X ◁ θ ≫ (p.wrapLeftTriv X).hom ▷ f') ⊗≫ 𝟙 f' := by rw [lunitNat_natural]; bicategory
    _ = 𝟙 ((𝟙 L ⊗ₘ (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ f))) ≫ p.evLegLeft Y) ⊗≫
      (tensorLeftComp L (p.coevLegLeft X) (𝟙 R ⊗ₘ f)).inv ▷ p.evLegLeft Y ⊗≫
      ((tensorLeftComp₃ L (lunitInv X) (p.coev ⊗ₘ 𝟙 X) (assoc R L X)).inv ▷
        (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ f))) ▷ p.evLegLeft Y ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X)) ◁
        ((assocInvNat (𝟙 L) (𝟙 R) f).hom ▷ ((p.ev ⊗ₘ 𝟙 Y) ≫ lunit Y)) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X)) ◁ ((p.interchangeEv' X Y f).hom ▷ lunit Y) ⊗≫
      ((𝟙 L ⊗ₘ lunitInv X) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 X)) ≫ (𝟙 L ⊗ₘ assoc R L X) ≫
          assocInv L R (L ⊗ X) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ X))) ◁ (lunitNat f).hom ⊗≫
      ((p.wrapLeftTriv X).hom ▷ f ≫ 𝟙 (L ⊗ X) ◁ θ) ⊗≫ 𝟙 f' := by rw [whisker_exchange]
    _ = _ := by bicategory

set_option maxHeartbeats 1000000 in
/-- Naturality of the round trip `η'` in `g` (node step 15, part (2); the mirror of
`tensorRightRoundTrip'_naturality`).

**Proof.** As for `tensorRightRoundTrip'_naturality`, with `tensorLeftComp`, `assocNat (𝟙 R) (𝟙 L) g`,
`interchangeCoev'`, the naturality of `L•` at `φ`, and the interchange law for the trivialization of
`Q₂`. ∎ -/
theorem tensorLeftRoundTrip'_naturality {g g' : X ⟶ R ⊗ Y} (φ : g ⟶ g') :
    (p.tensorLeftHomFunctor X Y).map ((p.tensorLeftHomInv X Y).map φ) ≫
        (p.tensorLeftRoundTrip' X Y g').hom =
      (p.tensorLeftRoundTrip' X Y g).hom ≫ φ := by
  rw [tensorLeftHomFunctor_map', tensorLeftHomInv_map', tensorLeftRoundTrip'_hom_eq,
    tensorLeftRoundTrip'_hom_eq]
  dsimp only [tensorLeftHomInv_obj, tensorLeftHomFunctor_obj]
  calc _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ ((tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ) ▷ p.evLegLeft Y)) ≫ (tensorLeftComp R (𝟙 L ⊗ₘ g') (p.evLegLeft Y)).inv) ⊗≫
      p.coevLegLeft X ◁ ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g')) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) g').inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y g').hom ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat g').hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      g' ◁ (p.coWrapLeftTriv Y).hom ⊗≫ 𝟙 g' := by bicategory
    _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ (tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).inv ⊗≫
      p.coevLegLeft X ◁ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ)) ▷ (𝟙 R ⊗ₘ p.evLegLeft Y) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g')) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) g').inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y g').hom ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat g').hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      g' ◁ (p.coWrapLeftTriv Y).hom ⊗≫ 𝟙 g' := by rw [tensorLeftComp_inv_natural_left]; bicategory
    _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ (tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).inv ⊗≫
      p.coevLegLeft X ◁ ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g)) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assoc R L X ◁ (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 L) ×ₘ φ)) ≫ (assocNat (𝟙 R) (𝟙 L) g').inv) ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y g').hom ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat g').hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      g' ◁ (p.coWrapLeftTriv Y).hom ⊗≫ 𝟙 g' := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ (tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).inv ⊗≫
      p.coevLegLeft X ◁ ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g)) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) g).inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ (((p.coev ⊗ₘ 𝟙 X) ◁ (tensorFun B).map₂ (𝟙 (𝟙 R ⊗ₘ 𝟙 L) ×ₘ φ) ≫ (p.interchangeCoev' X Y g').hom) ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat g').hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      g' ◁ (p.coWrapLeftTriv Y).hom ⊗≫ 𝟙 g' := by rw [assocNat_inv_natural_snd]; bicategory
    _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ (tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).inv ⊗≫
      p.coevLegLeft X ◁ ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g)) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) g).inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y g).hom ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInv X ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ φ) ≫ (lunitInvNat g').hom) ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      g' ◁ (p.coWrapLeftTriv Y).hom ⊗≫ 𝟙 g' := by rw [interchangeCoev'_natural]; bicategory
    _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ (tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).inv ⊗≫
      p.coevLegLeft X ◁ ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g)) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) g).inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y g).hom ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat g).hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      (φ ▷ p.coWrapLeft Y ≫ g' ◁ (p.coWrapLeftTriv Y).hom) ⊗≫ 𝟙 g' := by rw [lunitInvNat_natural']; bicategory
    _ = 𝟙 (p.coevLegLeft X ≫ (𝟙 R ⊗ₘ ((𝟙 L ⊗ₘ g) ≫ p.evLegLeft Y))) ⊗≫
      p.coevLegLeft X ◁ (tensorLeftComp R (𝟙 L ⊗ₘ g) (p.evLegLeft Y)).inv ⊗≫
      p.coevLegLeft X ◁ ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ g)) ◁ (tensorLeftComp₃ R (assocInv L R Y) (p.ev ⊗ₘ 𝟙 Y) (lunit Y)).inv) ⊗≫
      (lunitInv X ≫ (p.coev ⊗ₘ 𝟙 X)) ◁ ((assocNat (𝟙 R) (𝟙 L) g).inv ▷
        ((𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      lunitInv X ◁ ((p.interchangeCoev' X Y g).hom ▷ (assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y))) ⊗≫
      (lunitInvNat g).hom ▷ ((p.coev ⊗ₘ 𝟙 (R ⊗ Y)) ≫ assoc R L (R ⊗ Y) ≫ (𝟙 R ⊗ₘ assocInv L R Y) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 Y)) ≫ (𝟙 R ⊗ₘ lunit Y)) ⊗≫
      (g ◁ (p.coWrapLeftTriv Y).hom ≫ φ ▷ 𝟙 (R ⊗ Y)) ⊗≫ 𝟙 g' := by rw [← whisker_exchange]
    _ = _ := by bicategory

/-- The unit `ε'⁻¹ : 1 ≅ Ψ' ∘ Φ'` of the equivalence of part (2). -/
def tensorLeftUnitIso :
    𝟭 (L ⊗ X ⟶ Y) ≅ p.tensorLeftHomFunctor X Y ⋙ p.tensorLeftHomInv X Y :=
  NatIso.ofComponents (fun f => (p.tensorLeftRoundTrip X Y f).symm) (fun θ => by
    simp only [Functor.id_map, Functor.comp_map, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, ← p.tensorLeftRoundTrip_naturality X Y θ,
      Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- The counit `η' : Φ' ∘ Ψ' ≅ 1` of the equivalence of part (2). -/
def tensorLeftCounitIso :
    p.tensorLeftHomInv X Y ⋙ p.tensorLeftHomFunctor X Y ≅ 𝟭 (X ⟶ R ⊗ Y) :=
  NatIso.ofComponents (fun g => p.tensorLeftRoundTrip' X Y g) (fun φ => by
    simp only [Functor.id_map, Functor.comp_map]
    exact p.tensorLeftRoundTrip'_naturality X Y φ)

/-- Pstrągowski's Lemma `lem:hom_equivalences`, second part (node statement (2), step 15): the functor
`Φ' : M(L ⊗ X, Y) → M(X, R ⊗ Y)`, `f ↦ (R ⊗ f) ∘ (c ⊗ X)`, is an equivalence with pseudoinverse
`Ψ'`, `g ↦ (e ⊗ Y) ∘ (L ⊗ g)`. The 1-categorical analogue is Mathlib's
`CategoryTheory.tensorLeftHomEquiv`. -/
def tensorLeftHomEquiv : (L ⊗ X ⟶ Y) ≌ (X ⟶ R ⊗ Y) :=
  CategoryTheory.Equivalence.mk (p.tensorLeftHomFunctor X Y) (p.tensorLeftHomInv X Y)
    (p.tensorLeftUnitIso X Y) (p.tensorLeftCounitIso X Y)

end Equivalences

end Cattrace.MonoidalBicategory.DualPair
