import Cattrace.Paper.ShadowEitherSide
import Cattrace.Bicategory.Monoidal.BraidingNaturality

/-!
# The mirror shadow functor of the upper side and its transport to the upper shadow functor

DAG node `def_shadow_functor_upper_transport` (G1's split by side of `def_shadow_functor_either_side`).
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*, proof of Theorem 6.18
(`literature/iterated_traces-src/iterated_traces.tex` lines 1244-1257; PDF Figure 6.26(B)): the second
shadow `⟨⟨M⟩⟩ = E* ⊙ b ⊙ (M ⊗ U_{A*}) ⊙ C*`, the braiding *before* `M`, which is the upper shadow functor
`Cattrace.ShadowDatum.shadowFunctor` at `s = upper` of `Cattrace.Paper.ShadowEitherSide`; against it the
exact mirror of Proposition 6.11's composite, the braiding *after* `M`. The transport between the two is
the agent's (`lem_shadow_either_side` step 7, agreed with G4's lead 2026-10-25).

## The definitions

`B` a braided monoidal bicategory (the paper's is symmetric; only the braiding and its pseudonaturality
enter), `d : ShadowDatum .upper A` an upper one-sided dualizability datum for `A` with dual `A' = d.dual`,
coevaluation `C' = d.coev : I → A' ⊗ A`, evaluation `E' = d.ev : A ⊗ A' → I`
(`Cattrace.Paper.ShadowEitherSide`).

1. **The mirror functor** `Sh°_A : B(A, A) → B(I, I)`, `mirrorShadowFunctor d`:
   `Sh°_A(M) := C' ⊙ ((U_{A'} ⊗ M) ⊙ (b_{A',A} ⊙ E'))`, `M` on the upper strand and the braiding after it,
   the exact mirror (through the node's mirror dictionary, all tensor factors reversed) of the lower functor
   `C' ⊙ ((M ⊗ U_{A'}) ⊙ (b_{A,A'} ⊙ E'))`; on a 2-cell `α : M ⇒ M'` the whiskering
   `C' ◁ ((1_{U_{A'}} ⊗ α) ▷ (b_{A',A} ⊙ E'))`. Built as `ShadowEitherSide` builds the shadow functors: the
   functor `M ↦ (U_{A'}, M)` into the hom-category of `B × B` (Mathlib `CategoryTheory.Prod.sectR`), the
   hom-functor of the pseudofunctor `⊗` (`PrelaxFunctor.mapFunctor`), and post- and precomposition by the
   fixed 1-cells (`Bicategory.postcomp`, `Bicategory.precomp`); so its values are the composites above by
   `rfl` (`mirrorShadowFunctor_obj`, `mirrorShadowFunctor_map`) and its functoriality is Mathlib's.
2. **The transport** `β : Sh°_A ≅ Sh_A`, `shadowTransport d`, a natural isomorphism of functors
   `B(A, A) → B(I, I)` whose component at `M` is
   `β_M := C' ◁ (a°⁻¹ ; (b_{(U_{A'},M)} ▷ E') ; a°) : Sh°_A(M) ⇒ Sh_A(M)` (`shadowTransportIso d M`), where
   `b_{(U_{A'},M)} = braidNat (𝟙 A') M : (U_{A'} ⊗ M) ⊙ b_{A',A} ≅ b_{A',A} ⊙ (M ⊗ U_{A'})` is the
   pseudonaturality 2-cell of the braiding at the 1-cell `(U_{A'}, M)` of `B × B` in Mathlib's direction
   (`Cattrace.Bicategory.Monoidal.Braided`), and `a°` the associator of `B` for `⊙`, which carries the
   right-bracketed `C' ⊙ ((U_{A'} ⊗ M) ⊙ (b ⊙ E'))` to `C' ⊙ (((U_{A'} ⊗ M) ⊙ b) ⊙ E')` and
   `C' ⊙ ((b ⊙ (M ⊗ U_{A'})) ⊙ E')` back to `C' ⊙ (b ⊙ ((M ⊗ U_{A'}) ⊙ E'))`. `β_M` is invertible (an `Iso`)
   and natural in `M` (`shadowTransportIso_naturality`): for `α : M ⇒ M'`,
   `Sh°_A(α) ; β_{M'} = β_M ; Sh_A(α)`.

**Proof of the naturality.** Both sides are `C' ◁ (−)`; inside, move `(1 ⊗ α) ▷ (b ⊙ E')` past `a°⁻¹`
(naturality of the associator in its first factor, `associator_inv_naturality_left`), so that
`((1 ⊗ α) ▷ b) ▷ E'` meets `b_{(U,M')} ▷ E'`; by the naturality of the pseudonaturality 2-cell of the
braiding in the 2-cell (`lem_braiding_naturality_2cell_natural`, `braidNat_natural` at `(1_{U_{A'}}, α)`),
`((1 ⊗ α) ▷ b) ; b_{(U,M')} = b_{(U,M)} ; (b ◁ (α ⊗ 1))`; then move `(b ◁ (α ⊗ 1)) ▷ E'` past `a°`
(naturality of the associator in its middle factor, `associator_naturality_middle`), which leaves
`b ◁ ((α ⊗ 1) ▷ E') = Sh_A(α)` after `β_M`.

## Use

The upper halves of `def_shadow_rearrangement_either_side` and `def_shadow_isomorphism_either_side` and the
upper lemmas are the mirrors of the lower ones, built for `Sh°` by the dictionary and conjugated by `β`:
`γ^{up}_{M,N} := β_{M ⊙ (T_S ⊙ N)}⁻¹ ; γ°_{M,N} ; β_{N ⊙ (T_R ⊙ M)}`,
`θ^{up}_{M,N} := β_{M ⊙ N}⁻¹ ; θ°_{M,N} ; β_{N ⊙ M}` (`lem_shadow_either_side` step 7,
`lem_shadow_transport_nat_iso`). Composition is diagrammatic (`f ≫ g` is the paper's `f ⊙ g`, `α ≫ β`
is `α ; β`), `X ⊗ Y`, `f ⊗ₘ g` as in `Cattrace.Bicategory.Monoidal.Basic`, `braid X Y = b_{X,Y}`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {A : B}
  (d : ShadowDatum .upper A)

/-- The mirror shadow functor `Sh°_A : B(A, A) → B(I, I)` of an upper one-sided dualizability datum (DAG
node `def_shadow_functor_upper_transport`, DEFINITION (1)): `Sh°_A(M) = C' ⊙ ((U_{A'} ⊗ M) ⊙ (b_{A',A} ⊙ E'))`,
`M` on the upper strand and the braiding after it, the exact mirror of Proposition 6.11's lower shadow
`C' ⊙ ((M ⊗ U_{A'}) ⊙ (b_{A,A'} ⊙ E'))`; on a 2-cell `α : M ⇒ M'` the whiskering
`C' ◁ ((1_{U_{A'}} ⊗ α) ▷ (b_{A',A} ⊙ E'))`. Built as the composite of `M ↦ (U_{A'}, M)`
(`CategoryTheory.Prod.sectR`), the hom-functor of `⊗` (`PrelaxFunctor.mapFunctor`) and the whiskering
functors `Bicategory.postcomp`, `Bicategory.precomp` by the fixed 1-cells, so its values are the node's
composites by `rfl` and its functoriality is Mathlib's. -/
def mirrorShadowFunctor : (A ⟶ A) ⥤ (unitObj B ⟶ unitObj B) :=
  CategoryTheory.Prod.sectR (𝟙 d.dual) (A ⟶ A) ⋙ (tensorFun B).mapFunctor (d.dual, A) (d.dual, A) ⋙
    Bicategory.postcomp (d.dual ⊗ A) (braid d.dual A ≫ d.ev) ⋙ Bicategory.precomp (unitObj B) d.coev

/-- The mirror functor on objects: `Sh°_A(M) = C' ⊙ ((U_{A'} ⊗ M) ⊙ (b_{A',A} ⊙ E'))`. -/
@[simp] theorem mirrorShadowFunctor_obj (M : A ⟶ A) :
    (mirrorShadowFunctor d).obj M = d.coev ≫ ((𝟙 d.dual ⊗ₘ M) ≫ (braid d.dual A ≫ d.ev)) := rfl

/-- The mirror functor on 2-cells: `Sh°_A(α) = C' ◁ ((1_{U_{A'}} ⊗ α) ▷ (b_{A',A} ⊙ E'))`. -/
@[simp] theorem mirrorShadowFunctor_map {M M' : A ⟶ A} (α : M ⟶ M') :
    (mirrorShadowFunctor d).map α =
      d.coev ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ α) ▷ (braid d.dual A ≫ d.ev)) := rfl

/-- The component `β_M : Sh°_A(M) ≅ Sh_A(M)` of the transport (DAG node `def_shadow_functor_upper_transport`,
DEFINITION (2)): `β_M = C' ◁ (a°⁻¹ ; (b_{(U_{A'},M)} ▷ E') ; a°)`, the pseudonaturality 2-cell
`b_{(U_{A'},M)} = braidNat (𝟙 A') M : (U_{A'} ⊗ M) ⊙ b_{A',A} ≅ b_{A',A} ⊙ (M ⊗ U_{A'})` of the braiding
whiskered by `C'` and `E'`, with the associators of `⊙` that rebracket
`C' ⊙ ((U_{A'} ⊗ M) ⊙ (b ⊙ E'))` to `C' ⊙ (((U_{A'} ⊗ M) ⊙ b) ⊙ E')` and `C' ⊙ ((b ⊙ (M ⊗ U_{A'})) ⊙ E')` to
`C' ⊙ (b ⊙ ((M ⊗ U_{A'}) ⊙ E'))`. -/
def shadowTransportIso (M : A ⟶ A) : (mirrorShadowFunctor d).obj M ≅ (shadowFunctor d).obj M :=
  whiskerLeftIso d.coev
    ((α_ (𝟙 d.dual ⊗ₘ M) (braid d.dual A) d.ev).symm ≪≫
      whiskerRightIso (braidNat (𝟙 d.dual) M) d.ev ≪≫ α_ (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) d.ev)

/-- `β_M` as the paper's 2-cell `C' ◁ (a°⁻¹ ; (b_{(U_{A'},M)} ▷ E') ; a°)`. -/
@[simp] theorem shadowTransportIso_hom (M : A ⟶ A) :
    (shadowTransportIso d M).hom =
      d.coev ◁ ((α_ (𝟙 d.dual ⊗ₘ M) (braid d.dual A) d.ev).inv ≫
        (braidNat (𝟙 d.dual) M).hom ▷ d.ev ≫ (α_ (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) d.ev).hom) := rfl

/-- `β_M⁻¹ = C' ◁ (a°⁻¹ ; (b_{(U_{A'},M)}⁻¹ ▷ E') ; a°)`. -/
theorem shadowTransportIso_inv (M : A ⟶ A) :
    (shadowTransportIso d M).inv =
      d.coev ◁ ((α_ (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) d.ev).inv ≫
        (braidNat (𝟙 d.dual) M).inv ▷ d.ev ≫ (α_ (𝟙 d.dual ⊗ₘ M) (braid d.dual A) d.ev).hom) := by
  change d.coev ◁ (((α_ (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) d.ev).inv ≫
        (braidNat (𝟙 d.dual) M).inv ▷ d.ev) ≫ (α_ (𝟙 d.dual ⊗ₘ M) (braid d.dual A) d.ev).hom) = _
  rw [Category.assoc]

attribute [simp] shadowTransportIso_inv

/-- Naturality of the transport in `M` (DAG node `def_shadow_functor_upper_transport`): for `α : M ⇒ M'`,
`Sh°_A(α) ; β_{M'} = β_M ; Sh_A(α)`.

**Proof.** Both sides are `C' ◁ (−)`. Inside: `(1 ⊗ α) ▷ (b ⊙ E')` passes `a°⁻¹` by the naturality of the
associator in its first factor (`associator_inv_naturality_left`); then `((1 ⊗ α) ▷ b) ; b_{(U,M')} =
b_{(U,M)} ; (b ◁ (α ⊗ 1))` by the naturality of the braiding's pseudonaturality 2-cell in the 2-cell
(`lem_braiding_naturality_2cell_natural`, `braidNat_natural` at `(1_{U_{A'}}, α)`), whiskered by `E'`;
then `(b ◁ (α ⊗ 1)) ▷ E'` passes `a°` by the naturality of the associator in its middle factor
(`associator_naturality_middle`), and what remains after `β_M` is `b ◁ ((α ⊗ 1) ▷ E') = Sh_A(α)`. -/
theorem shadowTransportIso_naturality {M M' : A ⟶ A} (α : M ⟶ M') :
    (mirrorShadowFunctor d).map α ≫ (shadowTransportIso d M').hom =
      (shadowTransportIso d M).hom ≫ (shadowFunctor d).map α := by
  change d.coev ◁ ((tensorFun B).map₂ (𝟙 (𝟙 d.dual) ×ₘ α) ▷ (braid d.dual A ≫ d.ev)) ≫
      d.coev ◁ ((α_ (𝟙 d.dual ⊗ₘ M') (braid d.dual A) d.ev).inv ≫
        (braidNat (𝟙 d.dual) M').hom ▷ d.ev ≫ (α_ (braid d.dual A) (M' ⊗ₘ 𝟙 d.dual) d.ev).hom) =
    d.coev ◁ ((α_ (𝟙 d.dual ⊗ₘ M) (braid d.dual A) d.ev).inv ≫
        (braidNat (𝟙 d.dual) M).hom ▷ d.ev ≫ (α_ (braid d.dual A) (M ⊗ₘ 𝟙 d.dual) d.ev).hom) ≫
      d.coev ◁ (braid d.dual A ◁ ((tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 d.dual)) ▷ d.ev))
  rw [← whiskerLeft_comp, ← whiskerLeft_comp]
  congr 1
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braidNat_natural,
    comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The transport `β : Sh°_A ≅ Sh_A` (DAG node `def_shadow_functor_upper_transport`, DEFINITION (2)): the
natural isomorphism of functors `B(A, A) → B(I, I)` from the mirror functor (braiding after `M`) to the
upper shadow functor of `Cattrace.Paper.ShadowEitherSide` (braiding before `M`, Theorem 6.18's `⟨⟨M⟩⟩`),
with components `β_M = shadowTransportIso d M` and naturality `shadowTransportIso_naturality`. -/
def shadowTransport : mirrorShadowFunctor d ≅ shadowFunctor d :=
  NatIso.ofComponents (shadowTransportIso d) (fun α => shadowTransportIso_naturality d α)

@[simp] theorem shadowTransport_hom_app (M : A ⟶ A) :
    (shadowTransport d).hom.app M = (shadowTransportIso d M).hom := rfl

@[simp] theorem shadowTransport_inv_app (M : A ⟶ A) :
    (shadowTransport d).inv.app M = (shadowTransportIso d M).inv := rfl

/-- The component of `β` at `M` is `β_M` (as isomorphisms). -/
theorem shadowTransport_app (M : A ⟶ A) : (shadowTransport d).app M = shadowTransportIso d M := rfl

end ShadowDatum

end Cattrace
