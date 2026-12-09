import Cattrace.Bicategory.Monoidal.BraidingNaturality
import Cattrace.Bicategory.Monoidal.BraidingUnit
import Cattrace.Bicategory.Monoidal.UnitEndomorphismSymmetric
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.NecklaceSlotMoves
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv
import Cattrace.Bicategory.Monoidal.TensoratorCellsNatural
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Slots, slot-generic composites, and the decomposition of the slot-generic cells at a composite

DAG node `lem_slot_generic_cells_decompose` (not in the paper: the identity (†) behind the region
Z4-Z5-Y5-Y4 of Figure 7.2, `II-comparing_sided_trace_to_symmetric.tex`, which the proof of Theorem 6.18
covers by "the small regions commute by naturality", line 1278; stated for the parent
`lem_left_composite_eq_3_fold_twisting` step 11 and used by `lem_compare_3_shadows_pentagon` step 8 and
by the mirror instances). `B` is a monoidal bicategory (`Cattrace.MonoidalBicategory`), braided or
symmetric where a braiding enters; conventions of `Cattrace.Bicategory.Monoidal.Basic`: diagrammatic
composition (`f ≫ g` is the paper's `f ⊙ g`), `χ = (tensorFun B).mapComp` the tensorator,
`ι = (tensorFun B).mapId`, `L_X = lunit X`, `R_X = runit X` with adjoint inverses `lunitInv`, `runitInv`
and pseudonaturality cells `lunitNat`, `runitNat`, `b = braid`, `braidNat f g : (f ⊗ₘ g) ≫ b ≅ b ≫ (g ⊗ₘ f)`.

## Slots

A *slot* is a variable 1-cell `Z : X ⟶ Y` inside a word; the word around it is a *slot context*
(`SlotContext P Y Q`): a family `ctx Z : P.obj X ⟶ Q` of 1-cells, one for every source `X` and every
`Z : X ⟶ Y`, whose source depends on `X` through a pseudofunctor `P` (`P = Pseudofunctor.id B` for a
slot at the top level of the word, `P = tensorRight W` for a slot under the strands of a fixed 1-cell
`K : W ⟶ W'`, `Z ↦ Z ⊗ₘ K`, as in the node's frame `𝔚`), together with the *assembly* isomorphisms
`P.map Z₁ ≫ ctx Z₂ ≅ ctx (Z₁ ≫ Z₂)` that say how the context at a composite slot `Z₁ ≫ Z₂` is the
context at `Z₂` preceded by `Z₁` carried through `P`. The node's "original frame" `𝔚^{(2)}(Z₂)`, in
which `Z₁` is a passive factor of the prefix and `Z₂` sits in the slot, is the context at `Z₂` preceded
by `Z₁`, and the node's assembly cell `u_{Z₁,Z₂}` is the assembly isomorphism of the frame `𝔚`
(`slotAssembly`; `slotAssemblyL` with the node's `L_I⁻¹` in the original frame).

Contexts are built from the hole (`SlotContext.hole`), the image of the slot under a pseudofunctor
(`mapCtx`), the slot under or over a fixed strand (`tensorRightCtx`, `tensorLeftCtx`), a fixed suffix
(`postcompose`), a pseudonatural prefix (`precompose`, with a `SlotPrefix`: the components and
pseudonaturality cells of a pseudonatural transformation, e.g. `R⁻¹`, `L⁻¹`, `b_{W,−}`), and the image
of a context under a pseudofunctor (`mapThrough`).

## Slot-generic cells and composites

A *slot-generic cell* `SlotCell F G` between two contexts is a family of 2-cells `app Z : F.ctx Z ⟶ G.ctx Z`,
one for every slot content `Z`, *compatible with the assemblies*: `F.assembly Z₁ Z₂ ≫ app (Z₁ ≫ Z₂) =
P.map Z₁ ◁ app Z₂ ≫ G.assembly Z₁ Z₂` (`SlotCell.compat`). This compatibility is the node's claim for one
cell: the cell at the composite slot is the cell at `Z₂` conjugated by the assembly cells (the node's
"cells at `Z₁`"). Compatibility is closed under composition (`SlotCell.comp`, the node's step 1) and under
whiskering by prefixes and suffixes (`SlotCell.precompose`, `SlotCell.postcompose`), so a slot-generic
composite is a composite of slot-generic cells. The node's kinds of cells are slot-generic:

* (α) a 2-cell on a block disjoint from the slot: `SlotCell.const` (after the slot), and a modification
  between prefixes (`SlotCell.ofModification`, step 5; the instance `braidUnitUSlotCell` is the cell
  `u_X : b_{I,X} ≫ R_X ⇒ L_X` of `lem_braiding_unit`, whose compatibility is the modification axiom
  `braidUnitU_naturality`);
* (β) a pseudonaturality 2-cell of a pseudonatural transformation at the slot: `SlotCell.ofStrongTrans`
  (steps 2-3: `L`, `R`, `a`, `b` through `Pseudofunctor.StrongTrans.naturality_comp`), and the braiding at
  `(K, Z)` or `(Z, K)` with a fixed strand `K`: `braidSlotCell`, `braidSlotCell'` (step 2);
* (γ) a tensorator or composition constraint at composable 1-cells one of which involves the slot:
  `SlotCell.mapComp` (slot in the first factor), `SlotCell.mapCompPre` (slot in the second factor), step 4
  (`Pseudofunctor.map₂_associator`);
* (δ) an associator of `≫` on a block containing the slot: `SlotCell.assoc` (step 6);
* (ε) a component of the symmetry `γ` of `B(I, I)` (`unitEndSymmetry`) at a closed word containing the
  slot: `symmetrySlotCell`, on *closed frames* (`ClosedSlotFrame`: words `I ⟶ I` with a prefix
  `Λ : I ⟶ X` and the slot `Z : X ⟶ Y`, assembly `word (Λ ≫ Z₁) Z₂ ≅ word Λ (Z₁ ≫ Z₂)`; `ClosedSlotCell`,
  `ClosedSlotCell.ofSlotCell`).

The compatibility of each kind is a theorem of its own: `strongTrans_slot_compat` (the composition axiom
`StrongTrans.naturality_comp`), `mapComp_slot_compat` and `mapCompPre_slot_compat` (the hexagon axiom
`Pseudofunctor.mapComp_assoc_right_hom` and the whiskering axioms `map₂_whisker_left/right`),
`assoc_slot_compat` (coherence) and `unitEndSymmetry_slot_compat` (`unitEndSymmetry_naturality_left`) are
proved here, as are `braidNat_slot_compat`, `braidNat_slot_compat'` (node step 2: the braiding at a strand `K`
that is not an identity, from the composition axiom `braidNat_comp_hom'` and the naturality in 2-cells
`braidNat_natural` of `b`, `Cattrace.Bicategory.Monoidal.BraidingNaturality`). The cells `SlotCell.const`, `SlotCell.ofModification`,
`SlotCell.comp`, `SlotCell.invOfIso`, `SlotCell.precompose`, `SlotCell.postcompose`, `ClosedSlotCell.ofSlotCell`,
`ClosedSlotCell.invOfIso` are compatible by the interchange law alone and are proved here.

## Closed frames over any source action, prefix maps, change of action

`ClosedSlotFrame P obj map Y` indexes closed words by a variable prefix `Λ : P ⟶ obj X` (base `P`, source
action `obj`); the assembly at a composite slot has prefix `Λ ≫ map Z₁`. `TopClosedFrame Y` (base `I`, action
the identity) is the frame of the node. `ClosedSlotFrame.ofContext` takes any context (a B-frame carried by
`− ⊗ R` has the constant prefix `Λ_B : I ⟶ X ⊗ R` creating the slot's inputs together with the strands over
the slot); `ofContextPrefixed Λ₀ F` has a fixed initial prefix `Λ₀ : I ⟶ P` before the variable one, on
which cells act (`ClosedSlotCell.constPrefix`; `ofSlotCellPrefixed`). A `PrefixMap` (`app`, `nat`) carries
the prefixes of one action to those of another (`PrefixMap.id`, `ofPrefix η` = `Λ ↦ Λ ≫ η.app X`,
`compPrefix`); `ofContextAlong t G`, `ofContextPrefixedAlong t Λ₀ G` are the frames of `G` indexed through
`t`, with `ofSlotCellAlong`, `ofSlotCellPrefixedAlong`, `constPrefixAlong`; the change of source action is
`ClosedSlotCell.absorbPrefixAlong t η G` (`absorbPrefix η G` at `t = id`): the associator absorbing a
pseudonatural prefix `η` into the frame's prefix, compatible by coherence.

## Product contexts and the tensorator bricks

`SlotContext.prodCtx K Y` (`Z ↦ Z ×ₘ K` in `B × B`) has `tensorRightCtx K Y` as its image under `⊗`
(`tensorRightCtx_eq_prodCtx_mapThrough`, `rfl`); `SlotCell.mapThrough` carries slot-generic cells through a
pseudofunctor. `prodInterchangePrefix g`, `interchangePrefix g` (the prefix `𝟙 X ⊗ₘ g` from `− ⊗ W` to
`− ⊗ W'`, with `blockInterchange` as pseudonaturality, `interchangePrefix_nat_hom`), the unitor cells
`prodRightUnitorCell`, `prodLeftUnitorCell`, and the bricks `blockUnitMergeSlotCell`,
`unitBlockMergeSlotCell`, `blockInterchangeSlotCell` (whose `app` are `blockUnitMerge Z g`,
`unitBlockMerge Z g`, `blockInterchange Z g`: `*_app`, `rfl`) are slot-generic with proved compatibilities.

## The claim

`slotGenericCells_decompose`: for the node's frames `𝔚(Z) = R_X⁻¹ ≫ ((Z ⊗ₘ K) ≫ Pi)` (`slotFrameW K Pi`) and
`𝔙(Z) = Z ≫ Pi'` (`slotFrameV Pi'`), every slot-generic composite `Ψ : slotGenericComposite K Pi Pi'` and
every `Λ : I ⟶ X`, `Z₁ : X ⟶ I`, `Z₂ : I ⟶ Y` satisfy `(Λ ◁ u_{Z₁,Z₂}) ≫ Ψ_{Z₁ ≫ Z₂} = Ψ^{(2)}_{Z₂}`,
with `u_{Z₁,Z₂} = slotAssemblyL K Pi Z₁ Z₂` (the node's four cells: `υ_I` transported to the adjoint
inverses, `lunitInvIsoRunitInv`; the pseudonaturality cell of `R⁻¹` at `Z₁`; the tensorator
`χ⁻¹_{(Z₁,U_I),(Z₂,K)}`; `1_{Z₁ ≫ Z₂} ⊗ l°_K`) and `Ψ^{(2)}_{Z₂} = slotOriginalReading Ψ Λ Z₁ Z₂` the
cells of `Ψ` read at `Z₂` with `Z₁` a passive factor of the prefix. Its proof (given here) is the
compatibility `Ψ.compat` (the node's steps 1 and 6) rearranged. Naturality of the cells in the slot content `Z`
(the node's "it is natural in `Z`") is not part of these data; the consumers prove it for their composites.
-/

universe w v u w' v' u' w'' v'' u''

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Contexts

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
  {D : Type u''} [Bicategory.{w'', v''} D]

/-- A slot context (DAG node `lem_slot_generic_cells_decompose`, SLOTS AND SLOT-GENERIC COMPOSITES): a
word with a slot for a variable 1-cell `Z : X ⟶ Y`, whose source `P.obj X` depends on the source `X` of the
slot through the pseudofunctor `P`, and its assembly isomorphisms `P.map Z₁ ≫ ctx Z₂ ≅ ctx (Z₁ ≫ Z₂)`:
the context at a composite slot `Z₁ ≫ Z₂` is the context at `Z₂` preceded by `Z₁` carried through `P`
(the node's original frame `𝔚^{(2)}(Z₂)` against its frame `𝔚(Z₁ ⊙ Z₂)`, the assembly being the node's
cell `u_{Z₁,Z₂}`). -/
structure SlotContext (obj : B → C) (map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')) (Y : B)
    (Q : C) where
  /-- The word with `Z` in the slot. -/
  ctx : ∀ {X : B}, (X ⟶ Y) → (obj X ⟶ Q)
  /-- The assembly at a composite slot. -/
  assembly : ∀ {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y), map Z₁ ≫ ctx Z₂ ≅ ctx (Z₁ ≫ Z₂)

/-- A context whose slot sits at the top level of the word (source `X` itself). -/
abbrev TopContext (Y Q : B) : Type _ := SlotContext (fun X : B => X) (fun f => f) Y Q

/-- A context whose slot is carried by a pseudofunctor `P` (source `P.obj X`). -/
abbrev FunctorContext (P : B ⥤ᵖ C) (Y : B) (Q : C) : Type _ := SlotContext P.obj P.map Y Q

/-- A pseudonatural prefix between the source pseudofunctors of two contexts: the components
`app X : P'.obj X ⟶ P.obj X` and pseudonaturality cells `P'.map f ≫ app X' ≅ app X ≫ P.map f` of a
pseudonatural transformation `P' ⟶ P` (the axioms are not recorded; `SlotPrefix.ofStrongTrans` takes them
from a `StrongTrans`). The node's `R_X⁻¹`, `L_X⁻¹` (`runitInvPrefix`, `lunitInvPrefix`), `b_{W,X}`
(`braidLeftPrefix`), `b_{I,X} ≫ R_X` (`braidRunitPrefix`) are prefixes. -/
structure SlotPrefix (obj' : B → C) (map' : ∀ {X X' : B}, (X ⟶ X') → (obj' X ⟶ obj' X'))
    (obj : B → C) (map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')) where
  /-- The component at `X`. -/
  app : ∀ X : B, obj' X ⟶ obj X
  /-- The pseudonaturality cell at `f`. -/
  nat : ∀ {X X' : B} (f : X ⟶ X'), map' f ≫ app X' ≅ app X ≫ map f

/-- The components and pseudonaturality cells of a pseudonatural transformation, as a prefix. -/
abbrev SlotPrefix.ofStrongTrans {P' P : B ⥤ᵖ C} (η : P' ⟶ P) : SlotPrefix P'.obj P'.map P.obj P.map where
  app X := η.app X
  nat f := η.naturality f

variable {obj : B → C} {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')}
  {obj' : B → C} {map' : ∀ {X X' : B}, (X ⟶ X') → (obj' X ⟶ obj' X')}

/-- The image of a prefix under a pseudofunctor `G`: components `G.map (app X)`, pseudonaturality cells
through the composition constraints of `G`. -/
abbrev SlotPrefix.mapThrough (η : SlotPrefix obj' map' obj map) (G : C ⥤ᵖ D) :
    SlotPrefix (fun X => G.obj (obj' X)) (fun f => G.map (map' f)) (fun X => G.obj (obj X))
      (fun f => G.map (map f)) where
  app X := G.map (η.app X)
  nat f := (G.mapComp (map' f) (η.app _)).symm ≪≫ G.map₂Iso (η.nat f) ≪≫ G.mapComp (η.app _) (map f)

namespace SlotContext

variable {Y : B} {Q Q' : C}

/-- The bare slot: `Z` itself, at the top level of the word (the node's frame `𝔙(Z) = Λ' ⊙ Z ⊙ Pi'` has
this context, followed by `Pi'`). -/
abbrev hole (Y : B) : TopContext Y Y where
  ctx Z := Z
  assembly _ _ := Iso.refl _

/-- The slot carried by a pseudofunctor: `Z ↦ P.map Z`, with the composition constraint `P.mapComp⁻¹` as
assembly (e.g. `P = tensorRight W`: the slot under the strand of `U_W`, `Z ↦ Z ⊗ₘ 𝟙 W`). -/
abbrev mapCtx (P : B ⥤ᵖ C) (Y : B) : FunctorContext P Y (P.obj Y) where
  ctx Z := P.map Z
  assembly Z₁ Z₂ := (P.mapComp Z₁ Z₂).symm

/-- The slot under the strands of a fixed 1-cell `K : W ⟶ W'`: `Z ↦ Z ⊗ₘ K`, with source `X ⊗ W`
(`tensorRight W`). Assembly: `(Z₁ ⊗ₘ 𝟙 W) ≫ (Z₂ ⊗ₘ K) ≅ (Z₁ ≫ Z₂) ⊗ₘ (𝟙 W ≫ K) ≅ (Z₁ ≫ Z₂) ⊗ₘ K`, the
tensorator `χ⁻¹_{(Z₁,U_W),(Z₂,K)}` and `1 ⊗ l°_K` (the node's last two cells of `u_{Z₁,Z₂}`). -/
abbrev tensorRightCtx [MonoidalBicategoryStruct B] {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotContext (fun X : B => X ⊗ W) (fun f => f ⊗ₘ 𝟙 W) Y (Y ⊗ W') where
  ctx Z := Z ⊗ₘ K
  assembly Z₁ Z₂ :=
    ((tensorFun B).mapComp (Z₁ ×ₘ 𝟙 W) (Z₂ ×ₘ K)).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (Z₁ ≫ Z₂)) (λ_ K))

/-- The slot over the strands of a fixed 1-cell `K : W ⟶ W'`: `Z ↦ K ⊗ₘ Z`, with source `W ⊗ X`
(`tensorLeft W`); the mirror of `tensorRightCtx`. -/
abbrev tensorLeftCtx [MonoidalBicategoryStruct B] {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotContext (fun X : B => W ⊗ X) (fun f => 𝟙 W ⊗ₘ f) Y (W' ⊗ Y) where
  ctx Z := K ⊗ₘ Z
  assembly Z₁ Z₂ :=
    ((tensorFun B).mapComp (𝟙 W ×ₘ Z₁) (K ×ₘ Z₂)).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (λ_ K) (Iso.refl (Z₁ ≫ Z₂)))

/-- A fixed suffix after the slot: `Z ↦ ctx Z ≫ g`. -/
abbrev postcompose (F : SlotContext obj map Y Q) (g : Q ⟶ Q') : SlotContext obj map Y Q' where
  ctx Z := F.ctx Z ≫ g
  assembly Z₁ Z₂ := (α_ _ _ _).symm ≪≫ whiskerRightIso (F.assembly Z₁ Z₂) g

/-- A pseudonatural prefix before the slot: `Z ↦ η.app X ≫ ctx Z`, the assembly being the pseudonaturality
cell of the prefix at `Z₁` followed by the assembly of `F` (the node's `R_{(Z₁)}` solved along the
equivalences, for the prefix `R⁻¹`). -/
abbrev precompose (η : SlotPrefix obj' map' obj map) (F : SlotContext obj map Y Q) :
    SlotContext obj' map' Y Q where
  ctx Z := η.app _ ≫ F.ctx Z
  assembly Z₁ Z₂ :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (η.nat Z₁) (F.ctx Z₂) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (η.app _) (F.assembly Z₁ Z₂)

/-- The image of a context under a pseudofunctor `G`: `Z ↦ G.map (ctx Z)`, the assembly through the
composition constraint of `G`. -/
abbrev mapThrough (F : SlotContext obj map Y Q) (G : C ⥤ᵖ D) :
    SlotContext (fun X => G.obj (obj X)) (fun f => G.map (map f)) Y (G.obj Q) where
  ctx Z := G.map (F.ctx Z)
  assembly Z₁ Z₂ := (G.mapComp (map Z₁) (F.ctx Z₂)).symm ≪≫ G.map₂Iso (F.assembly Z₁ Z₂)

end SlotContext

/-- A slot-generic cell between two contexts: a family of 2-cells, one for every slot content `Z`,
compatible with the assemblies (DAG node `lem_slot_generic_cells_decompose`, CLAIM for one cell: the cell
at the composite slot `Z₁ ≫ Z₂` equals the cell at `Z₂`, whiskered by `Z₁` carried through `P`, conjugated
by the assembly cells). -/
structure SlotCell {Y : B} {Q : C} (F G : SlotContext obj map Y Q) where
  /-- The cell at the slot content `Z`. -/
  app : ∀ {X : B} (Z : X ⟶ Y), F.ctx Z ⟶ G.ctx Z
  /-- Compatibility with the assemblies. -/
  compat : ∀ {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y),
    (F.assembly Z₁ Z₂).hom ≫ app (Z₁ ≫ Z₂) = map Z₁ ◁ app Z₂ ≫ (G.assembly Z₁ Z₂).hom

namespace SlotCell

variable {Y : B} {Q Q' : C}

/-- The identity cell. -/
@[simps]
def id (F : SlotContext obj map Y Q) : SlotCell F F where
  app _ := 𝟙 _
  compat _ _ := by simp

/-- The composite of two slot-generic cells is slot-generic (node step 1: the claim is proved cell by cell
and the cells at `Z₁` pass to the front). -/
@[simps]
def comp {F G H : SlotContext obj map Y Q} (ψ : SlotCell F G) (φ : SlotCell G H) :
    SlotCell F H where
  app Z := ψ.app Z ≫ φ.app Z
  compat Z₁ Z₂ := by
    rw [← Category.assoc, ψ.compat, Category.assoc, φ.compat, whiskerLeft_comp, Category.assoc]

/-- The inverse of a slot-generic cell whose components are the `hom`s of a family of isomorphisms `e Z`
(every constraint cell is invertible): `Z ↦ (e Z).inv`, slot-generic by the compatibility of `ψ`
(the node's inverse cells `b_{(K,Z)}⁻¹`, `L_{(Z)}⁻¹`, `κ⁻¹`). -/
@[simps]
def invOfIso {F G : SlotContext obj map Y Q} (ψ : SlotCell F G)
    (e : ∀ {X : B} (Z : X ⟶ Y), F.ctx Z ≅ G.ctx Z) (he : ∀ {X : B} (Z : X ⟶ Y), ψ.app Z = (e Z).hom) :
    SlotCell G F where
  app Z := (e Z).inv
  compat Z₁ Z₂ := by
    have h := ψ.compat Z₁ Z₂
    simp only [he] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]

/-- Kind (α): a 2-cell `θ : f ⟶ g` on a block after the slot, disjoint from it. -/
@[simps]
def const (F : SlotContext obj map Y Q) {f g : Q ⟶ Q'} (θ : f ⟶ g) :
    SlotCell (F.postcompose f) (F.postcompose g) where
  app Z := F.ctx Z ◁ θ
  compat Z₁ Z₂ := by
    simp only [SlotContext.postcompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← whisker_exchange, associator_inv_naturality_right_assoc]

/-- A slot-generic cell whiskered by a fixed suffix stays slot-generic. -/
@[simps]
def postcompose {F G : SlotContext obj map Y Q} (ψ : SlotCell F G) (g : Q ⟶ Q') :
    SlotCell (F.postcompose g) (G.postcompose g) where
  app Z := ψ.app Z ▷ g
  compat Z₁ Z₂ := by
    simp only [SlotContext.postcompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [← comp_whiskerRight, ψ.compat, comp_whiskerRight, associator_inv_naturality_middle_assoc]

/-- A slot-generic cell whiskered by a pseudonatural prefix stays slot-generic. -/
@[simps]
def precompose (η : SlotPrefix obj' map' obj map) {F G : SlotContext obj map Y Q}
    (ψ : SlotCell F G) :
    SlotCell (F.precompose η) (G.precompose η) where
  app Z := η.app _ ◁ ψ.app Z
  compat Z₁ Z₂ := by
    simp only [SlotContext.precompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc]
    rw [← whiskerLeft_comp, ψ.compat, whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- The image of a slot-generic cell under a pseudofunctor `G₀`: `Z ↦ G₀.map₂ (ψ.app Z)`, compatible with the
assemblies of the image contexts by the whiskering axiom `map₂_whisker_left` of `G₀`. -/
@[simps]
def mapThrough {F G : SlotContext obj map Y Q} (ψ : SlotCell F G) (G₀ : C ⥤ᵖ D) :
    SlotCell (F.mapThrough G₀) (G.mapThrough G₀) where
  app Z := G₀.map₂ (ψ.app Z)
  compat Z₁ Z₂ := by
    simp only [SlotContext.mapThrough, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Category.assoc]
    rw [← PrelaxFunctor.map₂_comp, ψ.compat, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left]
    simp

/-- Kind (α), prefixes: a modification `m` between two pseudonatural prefixes `η`, `η'` (components
`m X : η.app X ⟶ η'.app X` with the modification axiom `hm`) gives the slot-generic cell `m X ▷ ctx Z`
(node step 5: the cells of `lem_braiding_unit`'s modification `u` at `X`, whose compatibility is the
modification axiom at `Z₁`). -/
@[simps]
def ofModification (η η' : SlotPrefix obj' map' obj map) (m : ∀ X, η.app X ⟶ η'.app X)
    (hm : ∀ {X X' : B} (f : X ⟶ X'),
      map' f ◁ m X' ≫ (η'.nat f).hom = (η.nat f).hom ≫ m X ▷ map f)
    (F : SlotContext obj map Y Q) : SlotCell (F.precompose η) (F.precompose η') where
  app Z := m _ ▷ F.ctx Z
  compat Z₁ Z₂ := by
    simp only [SlotContext.precompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hm,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange]

end SlotCell

section Kinds

variable {Y : B} {Q Q' : C}

/-- Kind (β) (node steps 2-3): the pseudonaturality 2-cell `η.naturality Z : P.map Z ≫ η.app Y ⟶ η.app X ≫
P'.map Z` of a pseudonatural transformation `η : P ⟶ P'` at the slot is compatible with the assemblies:
`(P.mapComp Z₁ Z₂)⁻¹ ▷ η.app Y ≫ η.naturality (Z₁ ≫ Z₂) = P.map Z₁ ◁ η.naturality Z₂ ≫ a° ≫ η.naturality Z₁
▷ P'.map Z₂ ≫ a° ≫ η.app X ◁ (P'.mapComp Z₁ Z₂)⁻¹` (with the associators of `B`). PROOF: this is the
composition axiom `Pseudofunctor.StrongTrans.naturality_comp` of `η` (Mathlib
`CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp`: `η.naturality (f ≫ g) = (F.mapComp f g ▷ _) ≪≫
α_ ≪≫ (_ ◁ η.naturality g) ≪≫ α_⁻¹ ≪≫ (η.naturality f ▷ _) ≪≫ α_ ≪≫ (_ ◁ (G.mapComp f g).symm)`), read
with `mapComp⁻¹` on the left; for `η = b` restricted to a strand (node step 2), `L`, `R`, `a` (step 3), and
their inverses (the same axiom for the inverse transformation). -/
theorem strongTrans_slot_compat {P P' : B ⥤ᵖ C} (η : P ⟶ P') {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((SlotContext.mapCtx P Y).postcompose (η.app Y)).assembly Z₁ Z₂).hom ≫
        (η.naturality (Z₁ ≫ Z₂)).hom =
      P.map Z₁ ◁ (η.naturality Z₂).hom ≫
        (((SlotContext.mapCtx P' Y).precompose (SlotPrefix.ofStrongTrans η)).assembly Z₁ Z₂).hom := by
  simp [SlotContext.mapCtx, SlotContext.postcompose, SlotContext.precompose, SlotPrefix.ofStrongTrans,
    Pseudofunctor.StrongTrans.naturality_comp_hom]

/-- Kind (β): the pseudonaturality cells of `η : P ⟶ P'` at the slot, as a slot-generic cell from the
context `P.map Z ≫ η.app Y` to the context `η.app X ≫ P'.map Z`. -/
@[simps]
def SlotCell.ofStrongTrans {P P' : B ⥤ᵖ C} (η : P ⟶ P') (Y : B) :
    SlotCell ((SlotContext.mapCtx P Y).postcompose (η.app Y))
      ((SlotContext.mapCtx P' Y).precompose (SlotPrefix.ofStrongTrans η)) where
  app Z := (η.naturality Z).hom
  compat Z₁ Z₂ := strongTrans_slot_compat η Z₁ Z₂

/-- Kind (γ) (node step 4), slot in the first factor: the composition constraint `G.mapComp (ctx Z) g :
G.map (ctx Z ≫ g) ⟶ G.map (ctx Z) ≫ G.map g` of a pseudofunctor `G` at the composable pair `(ctx Z, g)` is
compatible with the assemblies. PROOF: the hexagon axiom of `G` (Mathlib `Pseudofunctor.map₂_associator`,
`mapComp_assoc_right_hom`) at the three composable 1-cells `P.map Z₁`, `ctx Z₂`, `g`, and the naturality
of `G.mapComp` in its first argument (`Pseudofunctor.mapComp_naturality_left`) at the assembly of `F`;
for `G = ⊗` the tensorator `χ⁻¹` at `((U_I, Z₁ ≫ Z₂), (K, U))` against `χ⁻¹` at `((U_I, Z₂), (K, U))` and
`χ` at `((U_I, Z₁), (U_I ≫ K, Z₂ ≫ U))`, the node's example. -/
theorem mapComp_slot_compat (F : SlotContext obj map Y Q) (G : C ⥤ᵖ D) (g : Q ⟶ Q') {X M : B}
    (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((F.postcompose g).mapThrough G).assembly Z₁ Z₂).hom ≫ (G.mapComp (F.ctx (Z₁ ≫ Z₂)) g).hom =
      G.map (map Z₁) ◁ (G.mapComp (F.ctx Z₂) g).hom ≫
        (((F.mapThrough G).postcompose (G.map g)).assembly Z₁ Z₂).hom := by
  simp only [SlotContext.mapThrough, SlotContext.postcompose, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [Iso.inv_comp_eq, Pseudofunctor.mapComp_assoc_right_hom_assoc]
  simp

/-- Kind (γ), slot in the first factor: `G.mapComp (ctx Z) g` as a slot-generic cell. -/
@[simps]
def SlotCell.mapComp (F : SlotContext obj map Y Q) (G : C ⥤ᵖ D) (g : Q ⟶ Q') :
    SlotCell ((F.postcompose g).mapThrough G) ((F.mapThrough G).postcompose (G.map g)) where
  app Z := (G.mapComp (F.ctx Z) g).hom
  compat Z₁ Z₂ := mapComp_slot_compat F G g Z₁ Z₂

/-- Kind (γ) (node step 4), slot in the second factor: the composition constraint `G.mapComp (η.app X)
(ctx Z) : G.map (η.app X ≫ ctx Z) ⟶ G.map (η.app X) ≫ G.map (ctx Z)` at a pseudonatural prefix `η` and the
context is compatible with the assemblies. PROOF: the hexagon axiom of `G` at `P'.map Z₁`, `η.app M`,
`ctx Z₂` and at `η.app X`, `P.map Z₁`, `ctx Z₂`, and the naturality of `G.mapComp` in both arguments at
the pseudonaturality cell `η.nat Z₁` and the assembly of `F` (Mathlib `mapComp_assoc_right_hom`,
`mapComp_naturality_left`, `mapComp_naturality_right`). -/
theorem mapCompPre_slot_compat (η : SlotPrefix obj' map' obj map) (F : SlotContext obj map Y Q)
    (G : C ⥤ᵖ D) {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((F.precompose η).mapThrough G).assembly Z₁ Z₂).hom ≫
        (G.mapComp (η.app X) (F.ctx (Z₁ ≫ Z₂))).hom =
      G.map (map' Z₁) ◁ (G.mapComp (η.app M) (F.ctx Z₂)).hom ≫
        (((F.mapThrough G).precompose (η.mapThrough G)).assembly Z₁ Z₂).hom := by
  simp only [SlotContext.mapThrough, SlotContext.precompose, SlotPrefix.mapThrough, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [Iso.inv_comp_eq, Pseudofunctor.mapComp_assoc_right_hom_assoc]
  simp

/-- Kind (γ), slot in the second factor: `G.mapComp (η.app X) (ctx Z)` as a slot-generic cell. -/
@[simps]
def SlotCell.mapCompPre (η : SlotPrefix obj' map' obj map) (F : SlotContext obj map Y Q) (G : C ⥤ᵖ D) :
    SlotCell ((F.precompose η).mapThrough G) ((F.mapThrough G).precompose (η.mapThrough G)) where
  app Z := (G.mapComp (η.app _) (F.ctx Z)).hom
  compat Z₁ Z₂ := mapCompPre_slot_compat η F G Z₁ Z₂

/-- Kind (δ) (node step 6): the associator `a°_{η.app X, ctx Z, g}` of `≫` on the block
`η.app X ≫ ctx Z ≫ g` containing the slot is compatible with the assemblies. PROOF: both sides are
composites of associators of `B`, of `η.nat Z₁` and of `F.assembly Z₁ Z₂` whiskered into the same places;
they agree by the naturality of the associator in each argument (`associator_naturality_left`,
`associator_naturality_middle`, `associator_naturality_right`) and the pentagon identity of `B`
(`mathlib_bicategory_coherence`). -/
theorem assoc_slot_compat (η : SlotPrefix obj' map' obj map) (F : SlotContext obj map Y Q) (g : Q ⟶ Q')
    {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((F.precompose η).postcompose g).assembly Z₁ Z₂).hom ≫
        (α_ (η.app X) (F.ctx (Z₁ ≫ Z₂)) g).hom =
      map' Z₁ ◁ (α_ (η.app M) (F.ctx Z₂) g).hom ≫
        (((F.postcompose g).precompose η).assembly Z₁ Z₂).hom := by
  simp [SlotContext.precompose, SlotContext.postcompose]

/-- Kind (δ): the associator on a block containing the slot, as a slot-generic cell between the two
bracketings of `η.app X ≫ ctx Z ≫ g`. -/
@[simps]
def SlotCell.assoc (η : SlotPrefix obj' map' obj map) (F : SlotContext obj map Y Q) (g : Q ⟶ Q') :
    SlotCell ((F.precompose η).postcompose g) ((F.postcompose g).precompose η) where
  app Z := (α_ (η.app _) (F.ctx Z) g).hom
  compat Z₁ Z₂ := assoc_slot_compat η F g Z₁ Z₂

end Kinds

end Contexts

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The pseudonaturality cell of the adjoint inverse `R⁻¹` of the right unitor at `f`,
`f ≫ R_{X'}⁻¹ ≅ R_X⁻¹ ≫ (f ⊗ₘ 𝟙 I)` (`(runitEquiv B).inv.naturality f`, with its type written out). -/
def runitInvNatIso {X X' : B} (f : X ⟶ X') :
    f ≫ runitInv X' ≅ runitInv X ≫ (f ⊗ₘ 𝟙 (unitObj B)) :=
  (runitEquiv B).inv.naturality f

/-- The pseudonaturality cell of the adjoint inverse `L⁻¹` of the left unitor at `f`,
`f ≫ L_{X'}⁻¹ ≅ L_X⁻¹ ≫ (𝟙 I ⊗ₘ f)`. -/
def lunitInvNatIso {X X' : B} (f : X ⟶ X') :
    f ≫ lunitInv X' ≅ lunitInv X ≫ (𝟙 (unitObj B) ⊗ₘ f) :=
  (lunitEquiv B).inv.naturality f

/-- The prefix `R_X⁻¹ : X ⟶ X ⊗ I` (`runitInv`), with the pseudonaturality cells of the adjoint inverse `R⁻¹`
of the right unitor (the node's `R_{(Z₁)}` solved along the equivalences `R_I`, `R_X`,
`lem_whisker_cancel_equivalence`, is `(runitEquiv B).inv.naturality Z₁`). -/
abbrev runitInvPrefix :
    SlotPrefix (fun X : B => X) (fun f => f) (fun X => X ⊗ unitObj B) (fun f => f ⊗ₘ 𝟙 (unitObj B)) where
  app X := runitInv X
  nat f := runitInvNatIso f

/-- The prefix `L_X⁻¹ : X ⟶ I ⊗ X` (`lunitInv`), with the pseudonaturality cells of `L⁻¹`. -/
abbrev lunitInvPrefix :
    SlotPrefix (fun X : B => X) (fun f => f) (fun X => unitObj B ⊗ X) (fun f => 𝟙 (unitObj B) ⊗ₘ f) where
  app X := lunitInv X
  nat f := lunitInvNatIso f

/-- The node's frame `𝔚(Z) = R_X⁻¹ ⊙ (Z ⊗ K) ⊙ Pi` (without the fixed prefix `Λ`, which `ClosedSlotFrame.ofContext`
adds): the slot under the strands of `K : I ⟶ W`, preceded by `R_X⁻¹` and followed by `Pi`. Its assembly is
the node's cell `u_{Z₁,Z₂}` in the `R_I⁻¹`-form (`slotAssembly`). -/
abbrev slotFrameW {W : B} (K : unitObj B ⟶ W) {Y : B} (Pi : Y ⊗ W ⟶ unitObj B) : TopContext Y (unitObj B) :=
  ((SlotContext.tensorRightCtx K Y).postcompose Pi).precompose runitInvPrefix

/-- The node's frame `𝔙(Z) = Z ⊙ Pi'` (without `Λ'`): the bare slot followed by `Pi'`. -/
abbrev slotFrameV {Y : B} (Pi' : Y ⟶ unitObj B) : TopContext Y (unitObj B) :=
  (SlotContext.hole Y).postcompose Pi'

/-- The assembly cell of the frame `𝔚` in the `R_I⁻¹`-form: `Z₁ ⊙ R_I⁻¹ ⊙ (Z₂ ⊗ K) ⊙ Pi ≅ R_X⁻¹ ⊙ ((Z₁ ⊙ Z₂) ⊗ K) ⊙ Pi`,
the pseudonaturality cell of `R⁻¹` at `Z₁`, the tensorator `χ⁻¹_{(Z₁,U_I),(Z₂,K)}` and `1 ⊗ l°_K`, with the
associators of `B` (the node's `u_{Z₁,Z₂}` without its first cell `υ_I`; `slotAssemblyL` is the node's cell). -/
abbrev slotAssembly {W : B} (K : unitObj B ⟶ W) {Y : B} (Pi : Y ⊗ W ⟶ unitObj B) {X M : B}
    (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    Z₁ ≫ (runitInv M ≫ ((Z₂ ⊗ₘ K) ≫ Pi)) ≅ runitInv X ≫ (((Z₁ ≫ Z₂) ⊗ₘ K) ≫ Pi) :=
  (slotFrameW K Pi).assembly Z₁ Z₂

end Monoidal

section Prod

variable {B : Type u} [Bicategory.{w, v} B]

/-- The slot paired with a fixed 1-cell `K : W ⟶ W'` in `B × B`: `Z ↦ Z ×ₘ K`, source action `X ↦ (X, W)`,
assembly `(Z₁ ×ₘ 𝟙 W) ≫ (Z₂ ×ₘ K) = (Z₁ ≫ Z₂) ×ₘ (𝟙 W ≫ K) ≅ (Z₁ ≫ Z₂) ×ₘ K` by `l°_K`. Its image under `⊗`
(`SlotContext.mapThrough`) is `tensorRightCtx K Y`, definitionally (`tensorRightCtx_eq_prodCtx_mapThrough`). -/
abbrev SlotContext.prodCtx {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotContext (fun X : B => ((X, W) : B × B)) (fun f => f ×ₘ 𝟙 W) Y (Y, W') where
  ctx Z := Z ×ₘ K
  assembly Z₁ Z₂ := Iso.prod (Iso.refl (Z₁ ≫ Z₂)) (λ_ K)

/-- The prefix `𝟙 X ×ₘ g` in `B × B`, from the action `X ↦ (X, W)` to `X ↦ (X, W')`, with the interchange
`(f ×ₘ 𝟙 W) ≫ (𝟙 X' ×ₘ g) ≅ (𝟙 X ×ₘ g) ≫ (f ×ₘ 𝟙 W')` (the unitors `r°_f ; l°_f⁻¹`, `l°_g ; r°_g⁻¹`) as its
pseudonaturality; its image under `⊗` is `interchangePrefix g`, whose pseudonaturality is `blockInterchange`. -/
abbrev prodInterchangePrefix {W W' : B} (g : W ⟶ W') :
    SlotPrefix (fun X : B => ((X, W) : B × B)) (fun f => f ×ₘ 𝟙 W) (fun X : B => ((X, W') : B × B))
      (fun f => f ×ₘ 𝟙 W') where
  app X := 𝟙 X ×ₘ g
  nat f := Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm)

/-- `(r°_Z, l°_g) : (Z ×ₘ 𝟙 W) ≫ (𝟙 Y ×ₘ g) ⟶ Z ×ₘ g` in `B × B` (kind (δ), the unitors on the block holding
the slot), slot-generic: its compatibility is the unitor coherence of `B` in each component. Its image under
`⊗` is the second cell of `blockUnitMerge Z g`. -/
@[simps]
def prodRightUnitorCell {W W' : B} (g : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.prodCtx (𝟙 W) Y).postcompose (𝟙 Y ×ₘ g)) (SlotContext.prodCtx g Y) where
  app Z := (ρ_ Z).hom ×ₘ (λ_ g).hom
  compat Z₁ Z₂ := by
    apply Prod.ext <;> simp [SlotContext.postcompose, SlotContext.prodCtx]

/-- `(l°_Z, r°_g) : (𝟙 X ×ₘ g) ≫ (Z ×ₘ 𝟙 W') ⟶ Z ×ₘ g` in `B × B`, slot-generic; its image under `⊗` is the
second cell of `unitBlockMerge Z g`. -/
@[simps]
def prodLeftUnitorCell {W W' : B} (g : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.prodCtx (𝟙 W') Y).precompose (prodInterchangePrefix g))
      (SlotContext.prodCtx g Y) where
  app Z := (λ_ Z).hom ×ₘ (ρ_ g).hom
  compat Z₁ Z₂ := by
    apply Prod.ext <;> simp [SlotContext.precompose, SlotContext.prodCtx]

variable [MonoidalBicategoryStruct B]

/-- `tensorRightCtx K Y` is the image of `prodCtx K Y` under `⊗`, as the same term. -/
theorem tensorRightCtx_eq_prodCtx_mapThrough {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotContext.tensorRightCtx K Y = (SlotContext.prodCtx K Y).mapThrough (tensorFun B) := rfl

/-- The prefix `𝟙 X ⊗ₘ g : X ⊗ W ⟶ X ⊗ W'` from the action `− ⊗ W` to `− ⊗ W'` (the image of
`prodInterchangePrefix g` under `⊗`); its pseudonaturality cell at `f` is `(blockInterchange f g).symm`
(`interchangePrefix_nat_hom`): moving a fixed block `g` on the second strand past the slot. -/
abbrev interchangePrefix {W W' : B} (g : W ⟶ W') :
    SlotPrefix (fun X : B => X ⊗ W) (fun f => f ⊗ₘ 𝟙 W) (fun X : B => X ⊗ W') (fun f => f ⊗ₘ 𝟙 W') :=
  (prodInterchangePrefix g).mapThrough (tensorFun B)

/-- `blockUnitMerge Z g : (Z ⊗ₘ 𝟙 W) ≫ (𝟙 Y ⊗ₘ g) ⟶ Z ⊗ₘ g` as a slot-generic cell (kinds (γ) and (δ): the
inverse tensorator `SlotCell.mapComp` and the unitors `prodRightUnitorCell` through `⊗`);
`blockUnitMergeSlotCell_app`. -/
def blockUnitMergeSlotCell {W W' : B} (g : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.tensorRightCtx (𝟙 W) Y).postcompose (𝟙 Y ⊗ₘ g))
      (SlotContext.tensorRightCtx g Y) :=
  ((SlotCell.mapComp (SlotContext.prodCtx (𝟙 W) Y) (tensorFun B) (𝟙 Y ×ₘ g)).invOfIso
      (fun Z => (tensorFun B).mapComp (Z ×ₘ 𝟙 W) (𝟙 Y ×ₘ g)) (fun _ => rfl)).comp
    ((prodRightUnitorCell g Y).mapThrough (tensorFun B))

/-- `unitBlockMerge Z g : (𝟙 X ⊗ₘ g) ≫ (Z ⊗ₘ 𝟙 W') ⟶ Z ⊗ₘ g` as a slot-generic cell, from the context with
the prefix `interchangePrefix g`; `unitBlockMergeSlotCell_app`. -/
def unitBlockMergeSlotCell {W W' : B} (g : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.tensorRightCtx (𝟙 W') Y).precompose (interchangePrefix g))
      (SlotContext.tensorRightCtx g Y) :=
  ((SlotCell.mapCompPre (prodInterchangePrefix g) (SlotContext.prodCtx (𝟙 W') Y) (tensorFun B)).invOfIso
      (fun Z => (tensorFun B).mapComp (𝟙 _ ×ₘ g) (Z ×ₘ 𝟙 W')) (fun _ => rfl)).comp
    ((prodLeftUnitorCell g Y).mapThrough (tensorFun B))

/-- `blockInterchange Z g : (𝟙 X ⊗ₘ g) ≫ (Z ⊗ₘ 𝟙 W') ⟶ (Z ⊗ₘ 𝟙 W) ≫ (𝟙 Y ⊗ₘ g)` as a slot-generic cell: the
fixed block `g` on the second strand passes the slot (`unitBlockMerge` then `blockUnitMerge⁻¹`);
`blockInterchangeSlotCell_app`. -/
def blockInterchangeSlotCell {W W' : B} (g : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.tensorRightCtx (𝟙 W') Y).precompose (interchangePrefix g))
      ((SlotContext.tensorRightCtx (𝟙 W) Y).postcompose (𝟙 Y ⊗ₘ g)) :=
  (unitBlockMergeSlotCell g Y).comp
    ((blockUnitMergeSlotCell g Y).invOfIso
      (fun Z => ((tensorFun B).mapComp (Z ×ₘ 𝟙 W) (𝟙 Y ×ₘ g)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (ρ_ Z) (λ_ g))) (fun _ => rfl))

end Prod

section ProdBricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

theorem blockUnitMergeSlotCell_app {W W' : B} (g : W ⟶ W') {Y X : B} (Z : X ⟶ Y) :
    (blockUnitMergeSlotCell g Y).app Z = (blockUnitMerge Z g).hom := rfl

theorem unitBlockMergeSlotCell_app {W W' : B} (g : W ⟶ W') {Y X : B} (Z : X ⟶ Y) :
    (unitBlockMergeSlotCell g Y).app Z = (unitBlockMerge Z g).hom := rfl

theorem blockInterchangeSlotCell_app {W W' : B} (g : W ⟶ W') {Y X : B} (Z : X ⟶ Y) :
    (blockInterchangeSlotCell g Y).app Z = (blockInterchange Z g).hom := rfl

/-- The pseudonaturality cell of `interchangePrefix g` at `f` is `(blockInterchange f g).symm`. -/
theorem interchangePrefix_nat_hom {W W' : B} (g : W ⟶ W') {X X' : B} (f : X ⟶ X') :
    ((interchangePrefix g).nat f).hom = (blockInterchange f g).inv := by
  simp [blockInterchange, blockUnitMerge, unitBlockMerge]
  rw [← Category.assoc, ← PrelaxFunctor.map₂_comp]
  rfl

end ProdBricks

section MonoidalFull

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `υ_I : L_I ≅ R_I` (`unitorsAgreeIso`, DAG node `lem_unit_equivalences_agree`) transported to the adjoint
inverses, `L_I⁻¹ ≅ R_I⁻¹`: the full mate of `υ_I` along the counit of `L_I` and the unit of `R_I`
(`Cattrace.fullMate`); the first cell of the node's assembly `u_{Z₁,Z₂}`. -/
def lunitInvIsoRunitInv : lunitInv (unitObj B) ≅ runitInv (unitObj B) :=
  fullMate (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) (unitObj B))
    (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) (unitObj B)) unitorsAgreeIso

/-- The node's assembly cell `u_{Z₁,Z₂} : Z₁ ⊙ L_I⁻¹ ⊙ (Z₂ ⊗ K) ⊙ Pi ⇒ R_X⁻¹ ⊙ ((Z₁ ⊙ Z₂) ⊗ K) ⊙ Pi` (DAG node
`lem_slot_generic_cells_decompose`, THE COMPOSITE SLOT; `lem_compare_3_shadows_pentagon` step 3, `u`), whiskered
by `Pi`: `υ_I` transported to the adjoint inverses (`lunitInvIsoRunitInv`), then `slotAssembly` (the
pseudonaturality cell `R_{(Z₁)}` solved along the equivalences, the tensorator `χ⁻¹_{(Z₁,U_I),(Z₂,K)}`,
`1_{Z₁ ⊙ Z₂} ⊗ l°_K`). -/
def slotAssemblyL {W : B} (K : unitObj B ⟶ W) {Y : B} (Pi : Y ⊗ W ⟶ unitObj B) {X : B}
    (Z₁ : X ⟶ unitObj B) (Z₂ : unitObj B ⟶ Y) :
    Z₁ ≫ (lunitInv (unitObj B) ≫ ((Z₂ ⊗ₘ K) ≫ Pi)) ≅ runitInv X ≫ (((Z₁ ≫ Z₂) ⊗ₘ K) ≫ Pi) :=
  whiskerLeftIso Z₁ (whiskerRightIso lunitInvIsoRunitInv ((Z₂ ⊗ₘ K) ≫ Pi)) ≪≫ slotAssembly K Pi Z₁ Z₂

end MonoidalFull

section Closed

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A closed slot frame: a family of 1-cells `I ⟶ I` with a fixed prefix `Λ : I ⟶ X` and a slot `Z : X ⟶ Y`,
with assembly isomorphisms `word (Λ ≫ Z₁) Z₂ ≅ word Λ (Z₁ ≫ Z₂)` (the node's frame `𝔚^{(2)}(Z₂)`, in which
`Z₁` is a factor of the prefix, against `𝔚(Z₁ ⊙ Z₂)`). The kind (ε) acts on closed frames. -/
structure ClosedSlotFrame (P : B) (obj : B → B) (map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X'))
    (Y : B) where
  /-- The closed word with variable prefix `Λ : P ⟶ obj X` and `Z` in the slot. -/
  word : ∀ {X : B}, (P ⟶ obj X) → (X ⟶ Y) → (unitObj B ⟶ unitObj B)
  /-- The assembly at a composite slot: the prefix at `Z₂` is `Λ ≫ map Z₁`. -/
  assembly : ∀ {X M : B} (Λ : P ⟶ obj X) (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y),
    word (Λ ≫ map Z₁) Z₂ ≅ word Λ (Z₁ ≫ Z₂)

/-- The closed frames of the node: prefix from `I`, slot at the top level of the word. -/
abbrev TopClosedFrame (Y : B) : Type _ := ClosedSlotFrame (unitObj B) (fun X : B => X) (fun f => f) Y

namespace ClosedSlotFrame

variable {P : B} {obj : B → B} {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')} {Y : B}

/-- The closed frame `Λ ≫ ctx Z` of a context (the node's `Λ ⊙ 𝔚(Z)`, `Λ' ⊙ 𝔙(Z)`; for a context carried
by a source action `obj`, e.g. `tensorRightCtx`, the prefix `Λ : I ⟶ obj X` is the word creating the slot's
inputs together with the strands over the slot, and the prefix at `Z₂` is `Λ ≫ map Z₁`), with assembly
`a° ; (Λ ◁ assembly)`. -/
abbrev ofContext (F : SlotContext obj map Y (unitObj B)) : ClosedSlotFrame (unitObj B) obj map Y where
  word Λ Z := Λ ≫ F.ctx Z
  assembly Λ Z₁ Z₂ := α_ Λ (map Z₁) (F.ctx Z₂) ≪≫ whiskerLeftIso Λ (F.assembly Z₁ Z₂)

/-- The closed frame `Λ₀ ≫ (Λ ≫ ctx Z)` with a FIXED initial prefix `Λ₀ : I ⟶ P` before the variable prefix
`Λ : P ⟶ obj X`: cells acting on blocks before the slot act on `Λ₀` (`ClosedSlotCell.constPrefix`). -/
abbrev ofContextPrefixed (Λ₀ : unitObj B ⟶ P) (F : SlotContext obj map Y (unitObj B)) :
    ClosedSlotFrame P obj map Y where
  word Λ Z := Λ₀ ≫ (Λ ≫ F.ctx Z)
  assembly Λ Z₁ Z₂ :=
    whiskerLeftIso Λ₀ (α_ Λ (map Z₁) (F.ctx Z₂) ≪≫ whiskerLeftIso Λ (F.assembly Z₁ Z₂))

/-- A closed frame multiplied on the left in `B(I, I)` by a fixed `V`. -/
abbrev mulLeft (F : ClosedSlotFrame P obj map Y) (V : unitObj B ⟶ unitObj B) :
    ClosedSlotFrame P obj map Y where
  word Λ Z := V ≫ F.word Λ Z
  assembly Λ Z₁ Z₂ := whiskerLeftIso V (F.assembly Λ Z₁ Z₂)

/-- A closed frame multiplied on the right in `B(I, I)` by a fixed `V`. -/
abbrev mulRight (F : ClosedSlotFrame P obj map Y) (V : unitObj B ⟶ unitObj B) :
    ClosedSlotFrame P obj map Y where
  word Λ Z := F.word Λ Z ≫ V
  assembly Λ Z₁ Z₂ := whiskerRightIso (F.assembly Λ Z₁ Z₂) V

end ClosedSlotFrame

/-- A map of prefixes from the frames of the source action `obj₁` (prefix base `P₁`) to those of `obj₂` (base
`P₂`), compatible with the actions up to the isos `nat`: the change of source action along which a
slot-generic composite passes from an `obj₁`-frame to an `obj₂`-frame. -/
structure PrefixMap (P₁ : B) (obj₁ : B → B) (map₁ : ∀ {X X' : B}, (X ⟶ X') → (obj₁ X ⟶ obj₁ X'))
    (P₂ : B) (obj₂ : B → B) (map₂ : ∀ {X X' : B}, (X ⟶ X') → (obj₂ X ⟶ obj₂ X')) where
  /-- The prefix of the `obj₂`-frame at a prefix of the `obj₁`-frame. -/
  app : ∀ {X : B}, (P₁ ⟶ obj₁ X) → (P₂ ⟶ obj₂ X)
  /-- Compatibility with the actions along a 1-cell `Z₁`. -/
  nat : ∀ {X M : B} (Λ : P₁ ⟶ obj₁ X) (Z₁ : X ⟶ M), app (Λ ≫ map₁ Z₁) ≅ app Λ ≫ map₂ Z₁

namespace PrefixMap

variable {P : B} {obj : B → B} {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')}
  {obj' : B → B} {map' : ∀ {X X' : B}, (X ⟶ X') → (obj' X ⟶ obj' X')}
  {obj'' : B → B} {map'' : ∀ {X X' : B}, (X ⟶ X') → (obj'' X ⟶ obj'' X')}

/-- The identity prefix map. -/
abbrev id : PrefixMap P obj map P obj map where
  app Λ := Λ
  nat _ _ := Iso.refl _

/-- Absorbing a pseudonatural prefix `η` into the frame's prefix: `Λ ↦ Λ ≫ η.app X`, compatible with the
actions by the pseudonaturality of `η`. -/
abbrev ofPrefix (η : SlotPrefix obj map obj' map') : PrefixMap P obj map P obj' map' where
  app Λ := Λ ≫ η.app _
  nat Λ Z₁ := α_ _ _ _ ≪≫ whiskerLeftIso Λ (η.nat Z₁) ≪≫ (α_ _ _ _).symm

/-- A prefix map followed by a pseudonatural prefix. -/
abbrev compPrefix {P₁ P₂ : B} (t : PrefixMap P₁ obj map P₂ obj' map') (η : SlotPrefix obj' map' obj'' map'') :
    PrefixMap P₁ obj map P₂ obj'' map'' where
  app Λ := t.app Λ ≫ η.app _
  nat Λ Z₁ :=
    whiskerRightIso (t.nat Λ Z₁) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (t.app Λ) (η.nat Z₁) ≪≫ (α_ _ _ _).symm

end PrefixMap

namespace ClosedSlotFrame

variable {P₁ P₂ : B} {obj₁ : B → B} {map₁ : ∀ {X X' : B}, (X ⟶ X') → (obj₁ X ⟶ obj₁ X')}
  {obj₂ : B → B} {map₂ : ∀ {X X' : B}, (X ⟶ X') → (obj₂ X ⟶ obj₂ X')} {Y : B}

/-- The closed frame of a context `G` over the action `obj₂`, indexed by the prefixes of the action `obj₁`
through the prefix map `t` (prefix base `I`): `word Λ Z = t.app Λ ≫ G.ctx Z`. For `t = PrefixMap.id` this is
`ofContext G`; for `t = PrefixMap.ofPrefix η` it is the frame reached from `ofContext (G.precompose η)` by
absorbing the pseudonatural prefix `η` into the prefix (`ClosedSlotCell.absorbPrefix`). -/
abbrev ofContextAlong (t : PrefixMap (unitObj B) obj₁ map₁ (unitObj B) obj₂ map₂)
    (G : SlotContext obj₂ map₂ Y (unitObj B)) : ClosedSlotFrame (unitObj B) obj₁ map₁ Y where
  word Λ Z := t.app Λ ≫ G.ctx Z
  assembly Λ Z₁ Z₂ :=
    whiskerRightIso (t.nat Λ Z₁) (G.ctx Z₂) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (t.app Λ) (G.assembly Z₁ Z₂)

/-- `ofContextAlong` with a fixed initial prefix `Λ₀ : I ⟶ P₂` before the variable prefix. -/
abbrev ofContextPrefixedAlong (t : PrefixMap P₁ obj₁ map₁ P₂ obj₂ map₂) (Λ₀ : unitObj B ⟶ P₂)
    (G : SlotContext obj₂ map₂ Y (unitObj B)) : ClosedSlotFrame P₁ obj₁ map₁ Y where
  word Λ Z := Λ₀ ≫ (t.app Λ ≫ G.ctx Z)
  assembly Λ Z₁ Z₂ :=
    whiskerLeftIso Λ₀ (whiskerRightIso (t.nat Λ Z₁) (G.ctx Z₂) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (t.app Λ) (G.assembly Z₁ Z₂))

end ClosedSlotFrame

/-- A slot-generic cell between closed frames: a family `app Λ Z : F.word Λ Z ⟶ G.word Λ Z` compatible with
the assemblies, `F.assembly Λ Z₁ Z₂ ≫ app Λ (Z₁ ≫ Z₂) = app (Λ ≫ Z₁) Z₂ ≫ G.assembly Λ Z₁ Z₂` (the node's
CLAIM for one cell, in the closed form: the cell at the composite slot, preceded by the assembly, is the
cell read at `Z₂` with `Z₁` in the prefix, followed by the assembly of the target). -/
structure ClosedSlotCell {P : B} {obj : B → B} {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')} {Y : B}
    (F G : ClosedSlotFrame P obj map Y) where
  /-- The cell at prefix `Λ` and slot content `Z`. -/
  app : ∀ {X : B} (Λ : P ⟶ obj X) (Z : X ⟶ Y), F.word Λ Z ⟶ G.word Λ Z
  /-- Compatibility with the assemblies. -/
  compat : ∀ {X M : B} (Λ : P ⟶ obj X) (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y),
    (F.assembly Λ Z₁ Z₂).hom ≫ app Λ (Z₁ ≫ Z₂) = app (Λ ≫ map Z₁) Z₂ ≫ (G.assembly Λ Z₁ Z₂).hom

namespace ClosedSlotCell

variable {P : B} {obj : B → B} {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')} {Y : B}

/-- The identity cell. -/
@[simps]
def id (F : ClosedSlotFrame P obj map Y) : ClosedSlotCell F F where
  app _ _ := 𝟙 _
  compat _ _ _ := by simp

/-- The composite of two slot-generic cells on closed frames (node step 1). -/
@[simps]
def comp {F G H : ClosedSlotFrame P obj map Y} (ψ : ClosedSlotCell F G) (φ : ClosedSlotCell G H) :
    ClosedSlotCell F H where
  app Λ Z := ψ.app Λ Z ≫ φ.app Λ Z
  compat Λ Z₁ Z₂ := by rw [← Category.assoc, ψ.compat, Category.assoc, φ.compat, Category.assoc]

/-- The inverse of a slot-generic cell on closed frames whose components are the `hom`s of a family of
isomorphisms. -/
@[simps]
def invOfIso {F G : ClosedSlotFrame P obj map Y} (ψ : ClosedSlotCell F G)
    (e : ∀ {X : B} (Λ : P ⟶ obj X) (Z : X ⟶ Y), F.word Λ Z ≅ G.word Λ Z)
    (he : ∀ {X : B} (Λ : P ⟶ obj X) (Z : X ⟶ Y), ψ.app Λ Z = (e Λ Z).hom) : ClosedSlotCell G F where
  app Λ Z := (e Λ Z).inv
  compat Λ Z₁ Z₂ := by
    have h := ψ.compat Λ Z₁ Z₂
    simp only [he] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- A slot-generic cell at the top level of the word, whiskered by the prefix `Λ`: slot-generic on the
closed frames (the node's `Λ ◁ − ▷ Pi`). -/
@[simps]
def ofSlotCell {F G : SlotContext obj map Y (unitObj B)} (ψ : SlotCell F G) :
    ClosedSlotCell (.ofContext F) (.ofContext G) where
  app Λ Z := Λ ◁ ψ.app Z
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.ofContext, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← whiskerLeft_comp, ψ.compat, whiskerLeft_comp, associator_naturality_right_assoc]

/-- A slot-generic cell whiskered by a fixed initial prefix `Λ₀` and the variable prefix `Λ`. -/
@[simps]
def ofSlotCellPrefixed (Λ₀ : unitObj B ⟶ P) {F G : SlotContext obj map Y (unitObj B)} (ψ : SlotCell F G) :
    ClosedSlotCell (.ofContextPrefixed Λ₀ F) (.ofContextPrefixed Λ₀ G) where
  app Λ Z := Λ₀ ◁ Λ ◁ ψ.app Z
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.ofContextPrefixed, Iso.trans_hom, whiskerLeftIso_hom]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    congr 1
    rw [Category.assoc, ← whiskerLeft_comp, ψ.compat, whiskerLeft_comp,
      associator_naturality_right_assoc]

/-- A 2-cell `θ : Λ₀ ⟶ Λ₀'` on the fixed initial prefix, before the slot (the node's kind (α) for a block
before the slot). -/
@[simps]
def constPrefix {Λ₀ Λ₀' : unitObj B ⟶ P} (θ : Λ₀ ⟶ Λ₀') (F : SlotContext obj map Y (unitObj B)) :
    ClosedSlotCell (.ofContextPrefixed Λ₀ F) (.ofContextPrefixed Λ₀' F) where
  app Λ Z := θ ▷ (Λ ≫ F.ctx Z)
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.ofContextPrefixed, Iso.trans_hom, whiskerLeftIso_hom]
    rw [whisker_exchange]

/-- Multiplication on the left by a fixed `V`. -/
@[simps]
def mulLeft {F G : ClosedSlotFrame P obj map Y} (ψ : ClosedSlotCell F G) (V : unitObj B ⟶ unitObj B) :
    ClosedSlotCell (F.mulLeft V) (G.mulLeft V) where
  app Λ Z := V ◁ ψ.app Λ Z
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.mulLeft, whiskerLeftIso_hom, ← whiskerLeft_comp, ψ.compat]

/-- Multiplication on the right by a fixed `V`. -/
@[simps]
def mulRight {F G : ClosedSlotFrame P obj map Y} (ψ : ClosedSlotCell F G) (V : unitObj B ⟶ unitObj B) :
    ClosedSlotCell (F.mulRight V) (G.mulRight V) where
  app Λ Z := ψ.app Λ Z ▷ V
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.mulRight, whiskerRightIso_hom, ← comp_whiskerRight, ψ.compat]

section Along

variable {P₁ P₂ : B} {obj₁ : B → B} {map₁ : ∀ {X X' : B}, (X ⟶ X') → (obj₁ X ⟶ obj₁ X')}
  {obj₂ : B → B} {map₂ : ∀ {X X' : B}, (X ⟶ X') → (obj₂ X ⟶ obj₂ X')}
  {obj₃ : B → B} {map₃ : ∀ {X X' : B}, (X ⟶ X') → (obj₃ X ⟶ obj₃ X')}

/-- A slot-generic cell on the `obj₂`-contexts, whiskered by the prefix `t.app Λ` of the frames reached along
`t`. -/
@[simps]
def ofSlotCellAlong (t : PrefixMap (unitObj B) obj₁ map₁ (unitObj B) obj₂ map₂)
    {G G' : SlotContext obj₂ map₂ Y (unitObj B)} (ψ : SlotCell G G') :
    ClosedSlotCell (.ofContextAlong t G) (.ofContextAlong t G') where
  app Λ Z := t.app Λ ◁ ψ.app Z
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.ofContextAlong, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [← whiskerLeft_comp, ψ.compat, whiskerLeft_comp, whisker_exchange_assoc,
      associator_naturality_right_assoc]

/-- `ofSlotCellAlong` with a fixed initial prefix `Λ₀`. -/
@[simps]
def ofSlotCellPrefixedAlong (t : PrefixMap P₁ obj₁ map₁ P₂ obj₂ map₂) (Λ₀ : unitObj B ⟶ P₂)
    {G G' : SlotContext obj₂ map₂ Y (unitObj B)} (ψ : SlotCell G G') :
    ClosedSlotCell (.ofContextPrefixedAlong t Λ₀ G) (.ofContextPrefixedAlong t Λ₀ G') where
  app Λ Z := Λ₀ ◁ t.app Λ ◁ ψ.app Z
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.ofContextPrefixedAlong, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    congr 1
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, ψ.compat, whiskerLeft_comp,
      whisker_exchange_assoc, associator_naturality_right_assoc]

/-- A 2-cell on the fixed initial prefix of frames reached along `t`. -/
@[simps]
def constPrefixAlong (t : PrefixMap P₁ obj₁ map₁ P₂ obj₂ map₂) {Λ₀ Λ₀' : unitObj B ⟶ P₂} (θ : Λ₀ ⟶ Λ₀')
    (G : SlotContext obj₂ map₂ Y (unitObj B)) :
    ClosedSlotCell (.ofContextPrefixedAlong t Λ₀ G) (.ofContextPrefixedAlong t Λ₀' G) where
  app Λ Z := θ ▷ (t.app Λ ≫ G.ctx Z)
  compat Λ Z₁ Z₂ := by
    simp only [ClosedSlotFrame.ofContextPrefixedAlong, Iso.trans_hom, whiskerLeftIso_hom]
    rw [whisker_exchange]

/-- The change of source action: absorbing the pseudonatural prefix `η` of the context `G.precompose η`
(frames along `t`, action `obj₂`) into the frame's prefix (frames along `t.compPrefix η`, action `obj₃`), the
cell being the associator `t.app Λ ≫ (η.app X ≫ G.ctx Z) ⟶ (t.app Λ ≫ η.app X) ≫ G.ctx Z`. Its compatibility
is the coherence of the associators with the pseudonaturality of `η` and of `t`. -/
@[simps]
def absorbPrefixAlong (t : PrefixMap (unitObj B) obj₁ map₁ (unitObj B) obj₂ map₂)
    (η : SlotPrefix obj₂ map₂ obj₃ map₃) (G : SlotContext obj₃ map₃ Y (unitObj B)) :
    ClosedSlotCell (.ofContextAlong t (G.precompose η)) (.ofContextAlong (t.compPrefix η) G) where
  app Λ Z := (α_ (t.app Λ) (η.app _) (G.ctx Z)).inv
  compat Λ Z₁ Z₂ := by
    simp [ClosedSlotFrame.ofContextAlong, SlotContext.precompose, PrefixMap.compPrefix]

/-- The change of source action from a frame of `ofContext` type: `absorbPrefixAlong` at `t = PrefixMap.id`. -/
abbrev absorbPrefix (η : SlotPrefix obj₁ map₁ obj₂ map₂) (G : SlotContext obj₂ map₂ Y (unitObj B)) :
    ClosedSlotCell (.ofContextAlong PrefixMap.id (G.precompose η))
      (.ofContextAlong (PrefixMap.id.compPrefix η) G) :=
  absorbPrefixAlong PrefixMap.id η G

end Along

end ClosedSlotCell

end Closed

section Symmetry

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {P : B} {obj : B → B}
  {map : ∀ {X X' : B}, (X ⟶ X') → (obj X ⟶ obj X')} {Y : B}

/-- Kind (ε) (node step 6): the component `γ_{F.word Λ Z, V}` of the symmetry of `B(I, I)`
(`unitEndSymmetry`, DAG node `def_unit_endomorphism_symmetry`) at a closed word containing the slot is
compatible with the assemblies: `(assembly ▷ V) ≫ γ_{word Λ (Z₁ ≫ Z₂), V} = γ_{word (Λ ≫ Z₁) Z₂, V} ≫ (V ◁
assembly)`: the naturality of `γ_{−,V}` in its first argument (`unitEndSymmetry_naturality_left`, (N) of
`lem_unit_endomorphism_symmetric_monoidal`) at the invertible 2-cell `F.assembly Λ Z₁ Z₂` (the node: "the same
component as with `Z₁` a separate factor of the same closed 1-cell, since the 1-cell is the same up to
bracketing"). -/
theorem unitEndSymmetry_slot_compat (F : ClosedSlotFrame P obj map Y) (V : unitObj B ⟶ unitObj B) {X M : B}
    (Λ : P ⟶ obj X) (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    ((F.mulRight V).assembly Λ Z₁ Z₂).hom ≫ unitEndSymmetry (F.word Λ (Z₁ ≫ Z₂)) V =
      unitEndSymmetry (F.word (Λ ≫ map Z₁) Z₂) V ≫ ((F.mulLeft V).assembly Λ Z₁ Z₂).hom :=
  unitEndSymmetry_naturality_left (F.assembly Λ Z₁ Z₂).hom V

/-- Kind (ε): the symmetry `γ_{word Λ Z, V} : word Λ Z ≫ V ⟶ V ≫ word Λ Z` of `B(I, I)` as a slot-generic
cell on closed frames. -/
@[simps]
def symmetrySlotCell (F : ClosedSlotFrame P obj map Y) (V : unitObj B ⟶ unitObj B) :
    ClosedSlotCell (F.mulRight V) (F.mulLeft V) where
  app Λ Z := unitEndSymmetry (F.word Λ Z) V
  compat Λ Z₁ Z₂ := unitEndSymmetry_slot_compat F V Λ Z₁ Z₂

end Symmetry

section Claim

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- A slot-generic composite `Ψ_Z : Λ ⊙ 𝔚(Z) ⇒ Λ ⊙ 𝔙(Z)` of the node (SLOTS AND SLOT-GENERIC COMPOSITES): a
slot-generic cell on the closed frames of `𝔚 = slotFrameW K Pi` and `𝔙 = slotFrameV Pi'`, built from the
cells of kinds (α)-(ε) by `ClosedSlotCell.comp`, `ClosedSlotCell.ofSlotCell`, `SlotCell.comp`,
`SlotCell.precompose`, `SlotCell.postcompose`. -/
abbrev slotGenericComposite {W : B} (K : unitObj B ⟶ W) {Y : B} (Pi : Y ⊗ W ⟶ unitObj B)
    (Pi' : Y ⟶ unitObj B) : Type _ :=
  ClosedSlotCell (ClosedSlotFrame.ofContext (slotFrameW K Pi)) (ClosedSlotFrame.ofContext (slotFrameV Pi'))

/-- The node's original composite `Ψ^{(2)}_{Z₂} : 𝔚^{(2)}(Z₂) = Λ ⊙ Z₁ ⊙ L_I⁻¹ ⊙ (Z₂ ⊗ K) ⊙ Pi ⇒ 𝔙(Z₁ ⊙ Z₂) =
Λ ⊙ (Z₁ ⊙ Z₂) ⊙ Pi'`: the cells of `Ψ` read at the slot content `Z₂` with `Z₁` a passive factor of the prefix
(`Ψ.app (Λ ≫ Z₁) Z₂`), in the frame with `L_I⁻¹` (`lunitInvIsoRunitInv`) and the bracketings of the node
(the associators of `B`). -/
def slotOriginalReading {W : B} {K : unitObj B ⟶ W} {Y : B} {Pi : Y ⊗ W ⟶ unitObj B}
    {Pi' : Y ⟶ unitObj B} (Ψ : slotGenericComposite K Pi Pi') {X : B} (Λ : unitObj B ⟶ X)
    (Z₁ : X ⟶ unitObj B) (Z₂ : unitObj B ⟶ Y) :
    Λ ≫ (Z₁ ≫ (lunitInv (unitObj B) ≫ ((Z₂ ⊗ₘ K) ≫ Pi))) ⟶ Λ ≫ ((Z₁ ≫ Z₂) ≫ Pi') :=
  Λ ◁ Z₁ ◁ lunitInvIsoRunitInv.hom ▷ ((Z₂ ⊗ₘ K) ≫ Pi) ≫ (α_ Λ Z₁ _).inv ≫ Ψ.app (Λ ≫ Z₁) Z₂ ≫
    (α_ Λ Z₁ (Z₂ ≫ Pi')).hom ≫ Λ ◁ (α_ Z₁ Z₂ Pi').inv

/-- DAG node `lem_slot_generic_cells_decompose`, CLAIM (the slot-generic cells at a composite decompose): for
every slot-generic composite `Ψ : Λ ⊙ 𝔚(Z) ⇒ Λ ⊙ 𝔙(Z)` built from cells of kinds (α)-(ε) and every
`Z₁ : X ⟶ I`, `Z₂ : I ⟶ Y`, `(Λ ◁ u_{Z₁,Z₂} ▷ Pi) ; Ψ_{Z₁ ⊙ Z₂} = Ψ^{(2)}_{Z₂}` as 2-cells
`𝔚^{(2)}(Z₂) ⇒ 𝔙(Z₁ ⊙ Z₂)` of `B(I, I)`: the slot-generic cells taken at the composite `Z₁ ⊙ Z₂` equal the
original cells at `Z₂` preceded by the cells at `Z₁`, which are exactly those of the assembly `u_{Z₁,Z₂}`.

**Proof** (node steps 1-6). *Step 1*: `Ψ` is a composite of cells of kinds (α)-(ε), each slot-generic
(`SlotCell`, `ClosedSlotCell`), and compatibility passes to composites (`SlotCell.comp`,
`ClosedSlotCell.comp`) and to whiskerings (`SlotCell.precompose`, `SlotCell.postcompose`,
`ClosedSlotCell.ofSlotCell`). *Steps 2-3* (kind (β)): `strongTrans_slot_compat`, `braidNat_slot_compat`,
`braidNat_slot_compat'`, the composition axiom of the pseudonatural transformations `b`, `L`, `R`, `a`.
*Step 4* (kind (γ)): `mapComp_slot_compat`, `mapCompPre_slot_compat`, the hexagon axiom of `⊗`. *Step 5*:
the cells at `Z₁` of the prefix `R_X⁻¹` and of `lem_braiding_unit`'s `u_X` assemble to `u_{Z₁,Z₂}`: the
assembly of `slotFrameW` is by definition `R_{(Z₁)}` solved along the equivalences, `χ⁻¹` and `1 ⊗ l°`, and
`u_X` is compatible by its modification axiom (`braidUnitUSlotCell`, `SlotCell.ofModification`). *Step 6*
(kinds (δ), (ε)): `assoc_slot_compat`, `unitEndSymmetry_slot_compat`; then the compatibility of `Ψ` itself,
`Ψ.compat Λ Z₁ Z₂ : (a° ; Λ ◁ slotAssembly) ; Ψ_{Z₁ ≫ Z₂} = Ψ^{(2)}' ; (a° ; Λ ◁ a°⁻¹)`, is the claim once
`u_{Z₁,Z₂} = υ_I-cell ; slotAssembly` (`slotAssemblyL`) and the bracketing cells of `slotOriginalReading`
are put in. ∎ -/
theorem slotGenericCells_decompose {W : B} {K : unitObj B ⟶ W} {Y : B} {Pi : Y ⊗ W ⟶ unitObj B}
    {Pi' : Y ⟶ unitObj B} (Ψ : slotGenericComposite K Pi Pi') {X : B} (Λ : unitObj B ⟶ X)
    (Z₁ : X ⟶ unitObj B) (Z₂ : unitObj B ⟶ Y) :
    Λ ◁ (slotAssemblyL K Pi Z₁ Z₂).hom ≫ Ψ.app Λ (Z₁ ≫ Z₂) = slotOriginalReading Ψ Λ Z₁ Z₂ := by
  have h := Ψ.compat Λ Z₁ Z₂
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp,
    Category.assoc] at h
  rw [← Iso.eq_inv_comp] at h
  simp only [slotOriginalReading, slotAssemblyL, slotAssembly, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  rw [h]
  simp

end Claim

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

/-- The composition constraint of `⊗ ∘ swap` is that of `⊗` with the pairs swapped: `swap` is strict, so its
`mapComp` is the identity and `⊗.map₂ (𝟙 _) = 𝟙`. This is `braidTarget_mapComp_inv` of
`Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison` under the WEAKER hypothesis
`BraidedMonoidalBicategoryStruct B` (that lemma assumes `BraidedMonoidalBicategory B`, which the braided
section of this module does not have; the binders are written out so that the two statements differ). -/
theorem braidTarget_mapComp_inv' {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
    {X X' Y Y' Z Z' : B} (f : X ⟶ X') (f' : X' ⟶ Z) (g : Y ⟶ Y') (g' : Y' ⟶ Z') :
    ((braidTarget B (tensorFun B)).mapComp (f ×ₘ g) (f' ×ₘ g')).inv =
      ((tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).inv := by
  show ((tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).inv ≫ (tensorFun B).map₂ (𝟙 ((g ×ₘ f) ≫ (g' ×ₘ f'))) = _
  rw [PrelaxFunctor.map₂_id, Category.comp_id]

section Braid

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The prefix `b_{W,X} : W ⊗ X ⟶ X ⊗ W` with the pseudonaturality cells `braidNat (𝟙 W) f`. -/
abbrev braidLeftPrefix (W : B) :
    SlotPrefix (fun X : B => W ⊗ X) (fun f => 𝟙 W ⊗ₘ f) (fun X => X ⊗ W) (fun f => f ⊗ₘ 𝟙 W) where
  app X := braid W X
  nat f := braidNat (𝟙 W) f

/-- The prefix `b_{X,W} : X ⊗ W ⟶ W ⊗ X` with the pseudonaturality cells `braidNat f (𝟙 W)`. -/
abbrev braidRightPrefix (W : B) :
    SlotPrefix (fun X : B => X ⊗ W) (fun f => f ⊗ₘ 𝟙 W) (fun X => W ⊗ X) (fun f => 𝟙 W ⊗ₘ f) where
  app X := braid X W
  nat f := braidNat f (𝟙 W)

/-- The composition axiom of the braiding at arbitrary composable pairs (the form of
`braidNat_comp_hom` of `Cattrace.Bicategory.Monoidal.UnitEndomorphismComparison` for 1-cells between any 0-cells):
`b_{(f ⊙ f', g ⊙ g')} = (χ ▷ b) ; a° ; ((f ⊗ g) ◁ b_{(f',g')}) ; a°⁻¹ ; (b_{(f,g)} ▷ (g' ⊗ f')) ; a° ; (b ◁ χ⁻¹)`
(`Pseudofunctor.StrongTrans.naturality_comp_hom` of `b`, with `braidTarget_mapComp_inv`). -/
theorem braidNat_comp_hom' {X X' X'' Y Y' Y'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    (braidNat (f ≫ f') (g ≫ g')).hom =
      ((tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')).hom ▷ braid X'' Y'' ≫ (α_ _ _ _).hom ≫
        (f ⊗ₘ g) ◁ (braidNat f' g').hom ≫ (α_ _ _ _).inv ≫
        (braidNat f g).hom ▷ (g' ⊗ₘ f') ≫ (α_ _ _ _).hom ≫
        braid X Y ◁ ((tensorFun B).mapComp (g ×ₘ f) (g' ×ₘ f')).inv := by
  have h := (braidEquiv B).hom.naturality_comp_hom (f ×ₘ g) (f' ×ₘ g')
  rw [braidTarget_mapComp_inv'] at h
  exact h

/-- Kind (β), the braiding (node step 2): the pseudonaturality cell `b_{(K,Z)} : (K ⊗ₘ Z) ≫ b_{W',Y} ⟶ b_{W,X} ≫
(Z ⊗ₘ K)` at the slot in the second component, with a fixed strand `K : W ⟶ W'`, is compatible with the
assemblies. PROOF: write `(K, Z₁ ≫ Z₂) = (𝟙 W, Z₁) ≫ (K, Z₂)` in `B × B` up to `l°_K`; the composition axiom
of `b` (`StrongTrans.naturality_comp` at `(𝟙 W, Z₁)`, `(K, Z₂)`) writes `b_{(K,Z₁ ≫ Z₂)}` as the pasting of
`b_{(𝟙 W,Z₁)} = braidNat (𝟙 W) Z₁` (the cell at `Z₁`, the pseudonaturality of the prefix `braidLeftPrefix`)
and `b_{(K,Z₂)}` through the tensorators `χ_{(𝟙 W,Z₁),(K,Z₂)}`, `χ_{(Z₁,𝟙 W),(Z₂,K)}` (the assemblies of
`tensorLeftCtx`, `tensorRightCtx`) and the associators of `B`; the unitor `l°_K` enters through the
naturality of `b` in 2-cells (`StrongTrans.naturality_naturality`) at `Iso.prod (λ_ K) (Iso.refl _)`. -/
theorem braidNat_slot_compat {W W' : B} (K : W ⟶ W') {Y : B} {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((SlotContext.tensorLeftCtx K Y).postcompose (braid W' Y)).assembly Z₁ Z₂).hom ≫
        (braidNat K (Z₁ ≫ Z₂)).hom =
      (𝟙 W ⊗ₘ Z₁) ◁ (braidNat K Z₂).hom ≫
        (((SlotContext.tensorRightCtx K Y).precompose (braidLeftPrefix W)).assembly Z₁ Z₂).hom := by
  simp only [SlotContext.tensorLeftCtx, SlotContext.tensorRightCtx, SlotContext.postcompose,
    SlotContext.precompose, braidLeftPrefix, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [braidNat_natural, braidNat_comp_hom']
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- Kind (β), the braiding at `(K, Z)` as a slot-generic cell: from `(K ⊗ₘ Z) ≫ b_{W',Y}` to
`b_{W,X} ≫ (Z ⊗ₘ K)`. -/
@[simps]
def braidSlotCell {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.tensorLeftCtx K Y).postcompose (braid W' Y))
      ((SlotContext.tensorRightCtx K Y).precompose (braidLeftPrefix W)) where
  app Z := (braidNat K Z).hom
  compat Z₁ Z₂ := braidNat_slot_compat K Z₁ Z₂

/-- Kind (β), the braiding at `(Z, K)` (node step 2, "the other placements of `Z` ... with the roles of the
two components exchanged"): `b_{(Z,K)} : (Z ⊗ₘ K) ≫ b_{Y,W'} ⟶ b_{X,W} ≫ (K ⊗ₘ Z)` is compatible with the
assemblies. PROOF: as `braidNat_slot_compat` with `(Z₁ ≫ Z₂, K) = (Z₁, 𝟙 W) ≫ (Z₂, K)` and the prefix
`braidRightPrefix`. -/
theorem braidNat_slot_compat' {W W' : B} (K : W ⟶ W') {Y : B} {X M : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((SlotContext.tensorRightCtx K Y).postcompose (braid Y W')).assembly Z₁ Z₂).hom ≫
        (braidNat (Z₁ ≫ Z₂) K).hom =
      (Z₁ ⊗ₘ 𝟙 W) ◁ (braidNat Z₂ K).hom ≫
        (((SlotContext.tensorLeftCtx K Y).precompose (braidRightPrefix W)).assembly Z₁ Z₂).hom := by
  simp only [SlotContext.tensorLeftCtx, SlotContext.tensorRightCtx, SlotContext.postcompose,
    SlotContext.precompose, braidRightPrefix, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [braidNat_natural, braidNat_comp_hom']
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

/-- Kind (β), the braiding at `(Z, K)` as a slot-generic cell. -/
@[simps]
def braidSlotCell' {W W' : B} (K : W ⟶ W') (Y : B) :
    SlotCell ((SlotContext.tensorRightCtx K Y).postcompose (braid Y W'))
      ((SlotContext.tensorLeftCtx K Y).precompose (braidRightPrefix W)) where
  app Z := (braidNat Z K).hom
  compat Z₁ Z₂ := braidNat_slot_compat' K Z₁ Z₂

end Braid

section Unit

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

/-- The prefix `b_{I,X} ≫ R_X : I ⊗ X ⟶ X`, with the pseudonaturality cells `compNat (braidNat (𝟙 I) f) (runitNat f)`
(the source of `lem_braiding_unit`'s modification `u`). -/
abbrev braidRunitPrefix :
    SlotPrefix (fun X : B => unitObj B ⊗ X) (fun f => 𝟙 (unitObj B) ⊗ₘ f) (fun X => X) (fun f => f) where
  app X := braid (unitObj B) X ≫ runit X
  nat f := compNat (braidNat (𝟙 (unitObj B)) f) (runitNat f)

/-- The prefix `L_X : I ⊗ X ⟶ X` with the pseudonaturality cells `lunitNat f` (the target of `u`). -/
abbrev lunitPrefix :
    SlotPrefix (fun X : B => unitObj B ⊗ X) (fun f => 𝟙 (unitObj B) ⊗ₘ f) (fun X => X) (fun f => f) where
  app X := lunit X
  nat f := lunitNat f

/-- Node step 5, the cells of `lem_braiding_unit` at `X`: `u_X : b_{I,X} ≫ R_X ⟶ L_X` (`braidUnitU`) on the prefix
of a context is slot-generic, its compatibility being the modification axiom `braidUnitU_naturality` at `Z₁`
(`u` is a modification `b_{I,−} ⊙ R ⇛ L`). -/
def braidUnitUSlotCell {Y : B} {Q : B} (F : TopContext Y Q) :
    SlotCell (F.precompose braidRunitPrefix) (F.precompose lunitPrefix) :=
  SlotCell.ofModification braidRunitPrefix lunitPrefix braidUnitU (fun f => braidUnitU_naturality f) F

end Unit

end Cattrace.BraidedMonoidalBicategory

/-! ## Natural isomorphisms of the slot functors

The words of the pentagon's normalizations are functors of the slot `Z : X ⟶ Y` built from `constF X Y u` (a constant
factor), `𝟭 _` (the bare slot), `compPairF F G` (`Z ↦ F Z ≫ G Z`), `F ⋙ tensorLF K _ _` (`Z ↦ K ⊗ₘ F Z`) and
`F ⋙ tensorRF K _ _` (`Z ↦ F Z ⊗ₘ K`); `slotBlockF y₁ y₂ R` is the slot block `a• ≫ (Z ⊗ₘ 𝟙 R) ≫ a`. A generated
step, a 2-cell iso between two words, is mirrored by a natural iso between the two trees, constructor by constructor
(`whiskerLeftIso` ↦ `compPairNatIsoRight`, `whiskerRightIso` ↦ `compPairNatIsoLeft`, `α_` ↦ `assocNatIso`, `tlComp₂₂`
↦ `tlComp₂₂NatLR`, `≪⊗≫` ↦ `bicatCompNat` with `slot_glue`, constant bricks ↦ `constNatIso` and its shapes, the slot
bricks ↦ `slotPastNat`, `slotTopInsertNat`, `srcBottomPastNat`, `slotAcrossCrossWNat`), so that the component of the natural
iso at `Z` is the generated step by `rfl`; the naturality of the whole in `Z` is then `NatTrans.naturality`. -/

namespace Cattrace.MonoidalBicategory

section Toolkit
variable {B : Type u} [Bicategory.{w, v} B] {X Y : B}

/-- The constant functor of the slot, `Z ↦ u` (a literal, so that `.obj` and `.map` reduce at reducible
transparency). -/
@[simps]
abbrev constF (X Y : B) {a b : B} (u : a ⟶ b) : (X ⟶ Y) ⥤ (a ⟶ b) where
  obj _ := u
  map _ := 𝟙 u

/-- `Z ↦ F Z ≫ G Z`, the horizontal composite of two functors of the slot. -/
@[simps]
abbrev compPairF {a b c : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) (G : (X ⟶ Y) ⥤ (b ⟶ c)) : (X ⟶ Y) ⥤ (a ⟶ c) where
  obj Z := F.obj Z ≫ G.obj Z
  map π := F.map π ▷ G.obj _ ≫ F.obj _ ◁ G.map π
  map_id Z := by simp
  map_comp f g := by
    simp only [Functor.map_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc]

/-- A natural iso of the first factor. -/
def compPairNatIsoLeft {a b c : B} {F F' : (X ⟶ Y) ⥤ (a ⟶ b)} (η : F ≅ F') (G : (X ⟶ Y) ⥤ (b ⟶ c)) :
    compPairF F G ≅ compPairF F' G :=
  NatIso.ofComponents (fun Z => whiskerRightIso (η.app Z) (G.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, whiskerRightIso_hom, Iso.app_hom, Category.assoc]
    rw [whisker_exchange, ← comp_whiskerRight_assoc, η.hom.naturality, comp_whiskerRight_assoc])

/-- A natural iso of the second factor. -/
def compPairNatIsoRight {a b c : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) {G G' : (X ⟶ Y) ⥤ (b ⟶ c)} (θ : G ≅ G') :
    compPairF F G ≅ compPairF F G' :=
  NatIso.ofComponents (fun Z => whiskerLeftIso (F.obj Z) (θ.app Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, whiskerLeftIso_hom, Iso.app_hom, Category.assoc]
    rw [← whiskerLeft_comp, θ.hom.naturality, whiskerLeft_comp, whisker_exchange_assoc])

/-- The associator of `≫` as a natural iso of the slot. -/
def assocNatIso {a b c d : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) (G : (X ⟶ Y) ⥤ (b ⟶ c)) (H : (X ⟶ Y) ⥤ (c ⟶ d)) :
    compPairF (compPairF F G) H ≅ compPairF F (compPairF G H) :=
  NatIso.ofComponents (fun Z => α_ (F.obj Z) (G.obj Z) (H.obj Z)) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right, associator_naturality_middle_assoc, associator_naturality_left_assoc])

/-- A constant iso as a natural iso of the slot. -/
def constNatIso {a b : B} {u u' : a ⟶ b} (e : u ≅ u') : constF X Y u ≅ constF X Y u' :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso between two-factor composites (a brick acting on two adjacent constant factors), as a
natural iso of the slot. -/
def constPairNatIso {a b b' c : B} {u : a ⟶ b} {v : b ⟶ c} {u' : a ⟶ b'} {v' : b' ⟶ c} (e : u ≫ v ≅ u' ≫ v') :
    compPairF (constF X Y u) (constF X Y v) ≅ compPairF (constF X Y u') (constF X Y v') :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso merging two constant factors into one, as a natural iso of the slot. -/
def constMergeNatIso {a b c : B} {u : a ⟶ b} {v : b ⟶ c} {w : a ⟶ c} (e : u ≫ v ≅ w) :
    compPairF (constF X Y u) (constF X Y v) ≅ constF X Y w :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso splitting one constant factor into two, as a natural iso of the slot. -/
def constSplitNatIso {a b c : B} {u : a ⟶ c} {u' : a ⟶ b} {v' : b ⟶ c} (e : u ≅ u' ≫ v') :
    constF X Y u ≅ compPairF (constF X Y u') (constF X Y v') :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso between three-factor composites, as a natural iso of the slot. -/
def constTripleNatIso {a b c d b' c' : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d} {u' : a ⟶ b'} {v' : b' ⟶ c'}
    {w' : c' ⟶ d} (e : u ≫ v ≫ w ≅ u' ≫ v' ≫ w') :
    compPairF (constF X Y u) (compPairF (constF X Y v) (constF X Y w)) ≅
      compPairF (constF X Y u') (compPairF (constF X Y v') (constF X Y w')) :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso from three constant factors to two. -/
def constTripleToPairNatIso {a b c d b' : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d} {u' : a ⟶ b'} {v' : b' ⟶ d}
    (e : u ≫ v ≫ w ≅ u' ≫ v') :
    compPairF (constF X Y u) (compPairF (constF X Y v) (constF X Y w)) ≅ compPairF (constF X Y u') (constF X Y v') :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso from two constant factors to three. -/
def constPairToTripleNatIso {a b d b' c' : B} {u : a ⟶ b} {v : b ⟶ d} {u' : a ⟶ b'} {v' : b' ⟶ c'} {w' : c' ⟶ d}
    (e : u ≫ v ≅ u' ≫ v' ≫ w') :
    compPairF (constF X Y u) (constF X Y v) ≅ compPairF (constF X Y u') (compPairF (constF X Y v') (constF X Y w')) :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso merging three constant factors into one. -/
def constMerge₃NatIso {a b c d : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d} {t : a ⟶ d} (e : u ≫ v ≫ w ≅ t) :
    compPairF (constF X Y u) (compPairF (constF X Y v) (constF X Y w)) ≅ constF X Y t :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- A constant iso splitting one constant factor into three. -/
def constSplit₃NatIso {a b c d : B} {t : a ⟶ d} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d} (e : t ≅ u ≫ v ≫ w) :
    constF X Y t ≅ compPairF (constF X Y u) (compPairF (constF X Y v) (constF X Y w)) :=
  NatIso.ofComponents (fun _ => e) (by intros; simp)

/-- The identity natural iso with `Iso.refl` components (an `Iso.refl _` end of a `≪⊗≫` chain). -/
def reflNat {a b : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) : F ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)

/-- A coherence glue `⊗𝟙` between two slot words (the same factors, bracketed differently), natural in the slot;
the naturality `h` is proved by `slot_glue`. -/
def glueNat {a b : B} (F G : (X ⟶ Y) ⥤ (a ⟶ b)) [∀ Z, BicategoricalCoherence (F.obj Z) (G.obj Z)]
    (h : ∀ {Z Z' : X ⟶ Y} (π : Z ⟶ Z'), F.map π ≫ (⊗𝟙 : F.obj Z' ≅ G.obj Z').hom =
      (⊗𝟙 : F.obj Z ≅ G.obj Z).hom ≫ G.map π) : F ≅ G :=
  NatIso.ofComponents (fun _ => ⊗𝟙) h

/-- `η ≪⊗≫ θ` as natural isos: the component at `Z` is `η.app Z ≪⊗≫ θ.app Z` by definition. -/
def bicatCompNat {a b : B} {F G H K : (X ⟶ Y) ⥤ (a ⟶ b)} [∀ Z, BicategoricalCoherence (G.obj Z) (H.obj Z)]
    (η : F ≅ G) (θ : H ≅ K)
    (h : ∀ {Z Z' : X ⟶ Y} (π : Z ⟶ Z'), G.map π ≫ (⊗𝟙 : G.obj Z' ≅ H.obj Z').hom =
      (⊗𝟙 : G.obj Z ≅ H.obj Z).hom ≫ H.map π) : F ≅ K :=
  η ≪≫ glueNat G H h ≪≫ θ

end Toolkit

section Tensor
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- `Z ↦ K ⊗ₘ Z`, the slot over a fixed strand `K`, as a functor of the slot. -/
@[simps]
abbrev tensorLF {W W' : B} (K : W ⟶ W') (a b : B) : (a ⟶ b) ⥤ (W ⊗ a ⟶ W' ⊗ b) where
  obj Z := K ⊗ₘ Z
  map π := (tensorFun B).map₂ (𝟙 K ×ₘ π)
  map_id Z := by
    rw [show (𝟙 K ×ₘ 𝟙 Z : (K, Z) ⟶ (K, Z)) = 𝟙 (K, Z) from rfl, PrelaxFunctor.map₂_id]
  map_comp f g := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (by simp) rfl

/-- `Z ↦ Z ⊗ₘ K`, the slot under a fixed strand `K`, as a functor of the slot. -/
@[simps]
abbrev tensorRF {W W' : B} (K : W ⟶ W') (a b : B) : (a ⟶ b) ⥤ (a ⊗ W ⟶ b ⊗ W') where
  obj Z := Z ⊗ₘ K
  map π := (tensorFun B).map₂ (π ×ₘ 𝟙 K)
  map_id Z := by
    rw [show (𝟙 Z ×ₘ 𝟙 K : (Z, K) ⟶ (Z, K)) = 𝟙 (Z, K) from rfl, PrelaxFunctor.map₂_id]
  map_comp f g := by
    rw [← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext rfl (by simp)

/-- The slot block `a• ⊙ (Z ⊗ U_R) ⊙ a` on the pair `(y₁, y₂)` under the rest `R`, as a functor of the slot
`Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂` (the slot event's canonical text in the pentagon words). -/
abbrev slotBlockF (y₁ y₂ R : B) : (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) ⥤ (y₁ ⊗ (y₂ ⊗ R) ⟶ y₁ ⊗ (y₂ ⊗ R)) :=
  compPairF (constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) (assocInv y₁ y₂ R))
    (compPairF (tensorRF (𝟙 R) _ _) (constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) (assoc y₁ y₂ R)))

example (y₁ y₂ R : B) (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    (slotBlockF y₁ y₂ R).obj Z = (assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R) := rfl

end Tensor

/-- The naturality of a coherence glue between two slot words: unfold the functors of the slot to the whiskered
2-cells they are, then `bicategory`. -/
macro "slot_glue" : tactic => `(tactic| (
  intro Z Z' π
  simp only [Cattrace.MonoidalBicategory.compPairF_obj, Cattrace.MonoidalBicategory.compPairF_map,
    Cattrace.MonoidalBicategory.constF_obj, Cattrace.MonoidalBicategory.constF_map,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_obj,
    CategoryTheory.Functor.id_map, Cattrace.MonoidalBicategory.tensorLF_obj, Cattrace.MonoidalBicategory.tensorLF_map,
    Cattrace.MonoidalBicategory.tensorRF_obj, Cattrace.MonoidalBicategory.tensorRF_map,
    CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.whiskerLeft_id,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  bicategory))

section Wrappers
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- `⊗` on a pair of identity 2-cells is the identity. -/
theorem map₂_mkHom_id_id {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorFun B).map₂ (a := (a, c)) (b := (b, d)) (𝟙 f ×ₘ 𝟙 g) = 𝟙 (f ⊗ₘ g) := by
  rw [show (𝟙 f ×ₘ 𝟙 g : (f, g) ⟶ (f, g)) = 𝟙 (f, g) from rfl, PrelaxFunctor.map₂_id]

/-- `tlComp₂₂ W` is natural in the two-factor rewriting: given 2-cells of the four factors and a rewriting `e`, `e'`
at both ends compatible with them, the whiskered 2-cells pass `tlComp₂₂ W`. -/
theorem tlComp₂₂_natural (W : B) {a b b' c : B} {x x' : a ⟶ b} {y y' : b ⟶ c} {x₁ x₁' : a ⟶ b'} {y₁ y₁' : b' ⟶ c}
    (hx : x ⟶ x') (hy : y ⟶ y') (hx₁ : x₁ ⟶ x₁') (hy₁ : y₁ ⟶ y₁') (e : x ≫ y ≅ x₁ ≫ y₁) (e' : x' ≫ y' ≅ x₁' ≫ y₁')
    (nat : hx ▷ y ≫ x' ◁ hy ≫ e'.hom = e.hom ≫ hx₁ ▷ y₁ ≫ x₁' ◁ hy₁) :
    (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ hx) ▷ (𝟙 W ⊗ₘ y) ≫ (𝟙 W ⊗ₘ x') ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ hy) ≫
        (tlComp₂₂ W e').hom =
      (tlComp₂₂ W e).hom ≫ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ hx₁) ▷ (𝟙 W ⊗ₘ y₁) ≫
        (𝟙 W ⊗ₘ x₁') ◁ (tensorFun B).map₂ (𝟙 (𝟙 W) ×ₘ hy₁) := by
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  rw [reassoc_of% DualPair.tensorLeftComp_natural_right W x' hy, reassoc_of% DualPair.tensorLeftComp_natural_left W hx y,
    map₂_id_mkHom_comp_assoc, map₂_id_mkHom_comp_assoc]
  simp only [Category.assoc]
  rw [nat, ← map₂_id_mkHom_comp_assoc, ← map₂_id_mkHom_comp_assoc, DualPair.tensorLeftComp_inv_natural_right,
    reassoc_of% DualPair.tensorLeftComp_inv_natural_left W hx₁ y₁]

/-- `trComp₂₂ − W` is natural in the two-factor rewriting (the mirror of `tlComp₂₂_natural`). -/
theorem trComp₂₂_natural {a b b' c : B} {x x' : a ⟶ b} {y y' : b ⟶ c} {x₁ x₁' : a ⟶ b'} {y₁ y₁' : b' ⟶ c}
    (hx : x ⟶ x') (hy : y ⟶ y') (hx₁ : x₁ ⟶ x₁') (hy₁ : y₁ ⟶ y₁') (e : x ≫ y ≅ x₁ ≫ y₁) (e' : x' ≫ y' ≅ x₁' ≫ y₁')
    (nat : hx ▷ y ≫ x' ◁ hy ≫ e'.hom = e.hom ≫ hx₁ ▷ y₁ ≫ x₁' ◁ hy₁) (W : B) :
    (tensorFun B).map₂ (hx ×ₘ 𝟙 (𝟙 W)) ▷ (y ⊗ₘ 𝟙 W) ≫ (x' ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (hy ×ₘ 𝟙 (𝟙 W)) ≫
        (trComp₂₂ e' W).hom =
      (trComp₂₂ e W).hom ≫ (tensorFun B).map₂ (hx₁ ×ₘ 𝟙 (𝟙 W)) ▷ (y₁ ⊗ₘ 𝟙 W) ≫
        (x₁' ⊗ₘ 𝟙 W) ◁ (tensorFun B).map₂ (hy₁ ×ₘ 𝟙 (𝟙 W)) := by
  simp only [trComp₂₂, trWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Category.assoc]
  rw [tensorRightComp_natural_right_assoc, tensorRightComp_natural_left_assoc, map₂_mkHom_comp_id_assoc,
    map₂_mkHom_comp_id_assoc]
  simp only [Category.assoc]
  rw [nat, ← map₂_mkHom_comp_id_assoc, ← map₂_mkHom_comp_id_assoc, tensorRightComp_inv_natural_right,
    tensorRightComp_inv_natural_left_assoc]

/-! `tlComp₂₂ W` and `trComp₂₂ − W` on natural isos of pairs. A constant factor of the words is `constF X Y (𝟙 W ⊗ₘ v)`,
the constant of its whole text, so the wrapping is given by the side pattern of the slot: `LR` when the slot moves from
the first factor to the second, `RL` the other way, `LL`, `RR` when it stays; the generic form has four functors. -/

/-- `tlComp₂₂ W` on a natural iso of pairs, all four factors functors of the slot. -/
def tlComp₂₂Nat (W : B) {a b b' c : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {Fb : (X ⟶ Y) ⥤ (b ⟶ c)}
    {Fa' : (X ⟶ Y) ⥤ (a ⟶ b')} {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c)} (h : compPairF Fa Fb ≅ compPairF Fa' Fb') :
    compPairF (Fa ⋙ tensorLF (𝟙 W) a b) (Fb ⋙ tensorLF (𝟙 W) b c) ≅
      compPairF (Fa' ⋙ tensorLF (𝟙 W) a b') (Fb' ⋙ tensorLF (𝟙 W) b' c) :=
  NatIso.ofComponents (fun Z => tlComp₂₂ W (h.app Z)) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, Functor.comp_obj, Functor.comp_map, tensorLF_obj, tensorLF_map,
      Category.assoc]
    exact tlComp₂₂_natural W (Fa.map π) (Fb.map π) (Fa'.map π) (Fb'.map π) (h.app Z) (h.app Z') e)

/-- `tlComp₂₂ W` on a natural iso of pairs, the slot moving from the first factor to the second. -/
def tlComp₂₂NatLR (W : B) {a b b' c : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ c} {u' : a ⟶ b'}
    {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c)} (h : compPairF Fa (constF X Y v) ≅ compPairF (constF X Y u') Fb') :
    compPairF (Fa ⋙ tensorLF (𝟙 W) a b) (constF X Y (𝟙 W ⊗ₘ v)) ≅
      compPairF (constF X Y (𝟙 W ⊗ₘ u')) (Fb' ⋙ tensorLF (𝟙 W) b' c) :=
  NatIso.ofComponents (fun Z => tlComp₂₂ W (h.app Z)) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map, tensorLF_obj,
      tensorLF_map, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    have := tlComp₂₂_natural W (Fa.map π) (𝟙 v) (𝟙 u') (Fb'.map π) (h.app Z) (h.app Z')
      (by simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.app_hom] using e)
    rw [map₂_mkHom_id_id, map₂_mkHom_id_id] at this
    simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] using this)

/-- `tlComp₂₂ W` on a natural iso of pairs, the slot moving from the second factor to the first. -/
def tlComp₂₂NatRL (W : B) {a b b' c : B} {u : a ⟶ b} {Fb : (X ⟶ Y) ⥤ (b ⟶ c)} {Fa' : (X ⟶ Y) ⥤ (a ⟶ b')}
    {v' : b' ⟶ c} (h : compPairF (constF X Y u) Fb ≅ compPairF Fa' (constF X Y v')) :
    compPairF (constF X Y (𝟙 W ⊗ₘ u)) (Fb ⋙ tensorLF (𝟙 W) b c) ≅
      compPairF (Fa' ⋙ tensorLF (𝟙 W) a b') (constF X Y (𝟙 W ⊗ₘ v')) :=
  NatIso.ofComponents (fun Z => tlComp₂₂ W (h.app Z)) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map, tensorLF_obj,
      tensorLF_map, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    have := tlComp₂₂_natural W (𝟙 u) (Fb.map π) (Fa'.map π) (𝟙 v') (h.app Z) (h.app Z')
      (by simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.app_hom] using e)
    rw [map₂_mkHom_id_id, map₂_mkHom_id_id] at this
    simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] using this)

/-- `tlComp₂₂ W` on a natural iso of pairs, the slot staying in the first factor. -/
def tlComp₂₂NatLL (W : B) {a b b' c : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ c} {Fa' : (X ⟶ Y) ⥤ (a ⟶ b')}
    {v' : b' ⟶ c} (h : compPairF Fa (constF X Y v) ≅ compPairF Fa' (constF X Y v')) :
    compPairF (Fa ⋙ tensorLF (𝟙 W) a b) (constF X Y (𝟙 W ⊗ₘ v)) ≅
      compPairF (Fa' ⋙ tensorLF (𝟙 W) a b') (constF X Y (𝟙 W ⊗ₘ v')) :=
  NatIso.ofComponents (fun Z => tlComp₂₂ W (h.app Z)) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map, tensorLF_obj,
      tensorLF_map, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    have := tlComp₂₂_natural W (Fa.map π) (𝟙 v) (Fa'.map π) (𝟙 v') (h.app Z) (h.app Z')
      (by simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.app_hom] using e)
    rw [map₂_mkHom_id_id, map₂_mkHom_id_id] at this
    simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] using this)

/-- `tlComp₂₂ W` on a natural iso of pairs, the slot staying in the second factor. -/
def tlComp₂₂NatRR (W : B) {a b b' c : B} {u : a ⟶ b} {Fb : (X ⟶ Y) ⥤ (b ⟶ c)} {u' : a ⟶ b'}
    {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c)} (h : compPairF (constF X Y u) Fb ≅ compPairF (constF X Y u') Fb') :
    compPairF (constF X Y (𝟙 W ⊗ₘ u)) (Fb ⋙ tensorLF (𝟙 W) b c) ≅
      compPairF (constF X Y (𝟙 W ⊗ₘ u')) (Fb' ⋙ tensorLF (𝟙 W) b' c) :=
  NatIso.ofComponents (fun Z => tlComp₂₂ W (h.app Z)) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map, tensorLF_obj,
      tensorLF_map, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    have := tlComp₂₂_natural W (𝟙 u) (Fb.map π) (𝟙 u') (Fb'.map π) (h.app Z) (h.app Z')
      (by simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.app_hom] using e)
    rw [map₂_mkHom_id_id, map₂_mkHom_id_id] at this
    simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] using this)

/-- `trComp₂₂ − W` on a natural iso of pairs, all four factors functors of the slot. -/
def trComp₂₂Nat {a b b' c : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {Fb : (X ⟶ Y) ⥤ (b ⟶ c)}
    {Fa' : (X ⟶ Y) ⥤ (a ⟶ b')} {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c)} (h : compPairF Fa Fb ≅ compPairF Fa' Fb') (W : B) :
    compPairF (Fa ⋙ tensorRF (𝟙 W) a b) (Fb ⋙ tensorRF (𝟙 W) b c) ≅
      compPairF (Fa' ⋙ tensorRF (𝟙 W) a b') (Fb' ⋙ tensorRF (𝟙 W) b' c) :=
  NatIso.ofComponents (fun Z => trComp₂₂ (h.app Z) W) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, Functor.comp_obj, Functor.comp_map, tensorRF_obj, tensorRF_map,
      Category.assoc]
    exact trComp₂₂_natural (Fa.map π) (Fb.map π) (Fa'.map π) (Fb'.map π) (h.app Z) (h.app Z') e W)

/-- `trComp₂₂ − W` on a natural iso of pairs, the slot moving from the first factor to the second. -/
def trComp₂₂NatLR {a b b' c : B} {Fa : (X ⟶ Y) ⥤ (a ⟶ b)} {v : b ⟶ c} {u' : a ⟶ b'}
    {Fb' : (X ⟶ Y) ⥤ (b' ⟶ c)} (h : compPairF Fa (constF X Y v) ≅ compPairF (constF X Y u') Fb') (W : B) :
    compPairF (Fa ⋙ tensorRF (𝟙 W) a b) (constF X Y (v ⊗ₘ 𝟙 W)) ≅
      compPairF (constF X Y (u' ⊗ₘ 𝟙 W)) (Fb' ⋙ tensorRF (𝟙 W) b' c) :=
  NatIso.ofComponents (fun Z => trComp₂₂ (h.app Z) W) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map, tensorRF_obj,
      tensorRF_map, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    have := trComp₂₂_natural (Fa.map π) (𝟙 v) (𝟙 u') (Fb'.map π) (h.app Z) (h.app Z')
      (by simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.app_hom] using e) W
    rw [map₂_mkHom_id_id, map₂_mkHom_id_id] at this
    simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] using this)

/-- `trComp₂₂ − W` on a natural iso of pairs, the slot moving from the second factor to the first. -/
def trComp₂₂NatRL {a b b' c : B} {u : a ⟶ b} {Fb : (X ⟶ Y) ⥤ (b ⟶ c)} {Fa' : (X ⟶ Y) ⥤ (a ⟶ b')}
    {v' : b' ⟶ c} (h : compPairF (constF X Y u) Fb ≅ compPairF Fa' (constF X Y v')) (W : B) :
    compPairF (constF X Y (u ⊗ₘ 𝟙 W)) (Fb ⋙ tensorRF (𝟙 W) b c) ≅
      compPairF (Fa' ⋙ tensorRF (𝟙 W) a b') (constF X Y (v' ⊗ₘ 𝟙 W)) :=
  NatIso.ofComponents (fun Z => trComp₂₂ (h.app Z) W) (by
    intro Z Z' π
    have e := h.hom.naturality π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Category.comp_id, Category.assoc] at e
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map, tensorRF_obj,
      tensorRF_map, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Category.assoc]
    have := trComp₂₂_natural (𝟙 u) (Fb.map π) (Fa'.map π) (𝟙 v') (h.app Z) (h.app Z')
      (by simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id, Iso.app_hom] using e) W
    rw [map₂_mkHom_id_id, map₂_mkHom_id_id] at this
    simpa only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] using this)

/-- `tensorLeftComp₃ W x (F Z) w`, natural in the middle factor. -/
def tensorLeftComp₃NatMid (W : B) {a b c d : B} (x : a ⟶ b) (F : (X ⟶ Y) ⥤ (b ⟶ c)) (w : c ⟶ d) :
    compPairF (constF X Y (𝟙 W ⊗ₘ x)) (compPairF (F ⋙ tensorLF (𝟙 W) b c) (constF X Y (𝟙 W ⊗ₘ w))) ≅
      compPairF (constF X Y x) (compPairF F (constF X Y w)) ⋙ tensorLF (𝟙 W) a d :=
  NatIso.ofComponents (fun Z => tensorLeftComp₃ W x (F.obj Z) w) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, tensorLeftComp₃, Iso.trans_hom, whiskerLeftIso_hom, id_whiskerRight,
      whiskerLeft_id, Category.id_comp, Category.comp_id, Category.assoc]
    rw [← whiskerLeft_comp_assoc, DualPair.tensorLeftComp_natural_left, whiskerLeft_comp_assoc,
      DualPair.tensorLeftComp_natural_right])

/-- `tensorRightComp (F Z) y W`, natural in the first factor. -/
def tensorRightCompNatLeft {a b c : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) (y : b ⟶ c) (W : B) :
    compPairF (F ⋙ tensorRF (𝟙 W) a b) (constF X Y (y ⊗ₘ 𝟙 W)) ≅
      compPairF F (constF X Y y) ⋙ tensorRF (𝟙 W) a c :=
  NatIso.ofComponents (fun Z => tensorRightComp (F.obj Z) y W) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact tensorRightComp_natural_left (F.map π) y W)

/-- `tensorRightComp x (G Z) W`, natural in the second factor. -/
def tensorRightCompNatRight {a b c : B} (x : a ⟶ b) (G : (X ⟶ Y) ⥤ (b ⟶ c)) (W : B) :
    compPairF (constF X Y (x ⊗ₘ 𝟙 W)) (G ⋙ tensorRF (𝟙 W) b c) ≅
      compPairF (constF X Y x) G ⋙ tensorRF (𝟙 W) a c :=
  NatIso.ofComponents (fun Z => tensorRightComp x (G.obj Z) W) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact tensorRightComp_natural_right x (G.map π) W)

/-- `tensorIdRight Z X' Y'` as a natural iso of the slot. -/
def tensorIdRightNat (a b X' Y' : B) : tensorRF (𝟙 X' ⊗ₘ 𝟙 Y') a b ≅ tensorRF (𝟙 (X' ⊗ Y')) a b :=
  NatIso.ofComponents (fun Z => tensorIdRight Z X' Y') (fun π => tensorIdRight_natural π X' Y')

/-- `(λ_ (F Z)).symm` as a natural iso of the slot. -/
def lunitInvSplitNat {a b : B} (F : (X ⟶ Y) ⥤ (a ⟶ b)) : F ≅ compPairF (constF X Y (𝟙 a)) F :=
  NatIso.ofComponents (fun Z => (λ_ (F.obj Z)).symm) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Iso.symm_hom, id_whiskerRight,
      Category.id_comp, leftUnitor_inv_naturality])

/-- The pseudonaturality cell of `a•` at `(𝟙 z, Z, 𝟙 T)`, natural in `Z`. -/
def assocInvNatMidNat (z T a b : B) :
    compPairF (tensorRF (𝟙 T) a b ⋙ tensorLF (𝟙 z) _ _) (constF a b (assocInv z b T)) ≅
      compPairF (constF a b (assocInv z a T)) (tensorLF (𝟙 z) a b ⋙ tensorRF (𝟙 T) _ _) :=
  NatIso.ofComponents (fun Z => assocInvNat (𝟙 z) Z (𝟙 T)) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorLF_obj, tensorLF_map, tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.comp_id]
    exact (assocEquiv B).inv.naturality_naturality (a := (z, a, T)) (b := (z, b, T))
      (f := 𝟙 z ×ₘ (Z ×ₘ 𝟙 T)) (g := 𝟙 z ×ₘ (Z' ×ₘ 𝟙 T)) (𝟙 (𝟙 z) ×ₘ (π ×ₘ 𝟙 (𝟙 T))))

/-- The pseudonaturality cell of `a` at `(Z, 𝟙 z, 𝟙 T)`, natural in `Z`. -/
def assocNatLeftNat (z T a b : B) :
    compPairF (tensorRF (𝟙 z) a b ⋙ tensorRF (𝟙 T) _ _) (constF a b (assoc b z T)) ≅
      compPairF (constF a b (assoc a z T)) (tensorRF (𝟙 z ⊗ₘ 𝟙 T) a b) :=
  NatIso.ofComponents (fun Z => assocNat Z (𝟙 z) (𝟙 T)) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
      tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    have e := (assocEquiv B).hom.naturality_naturality (a := (a, z, T)) (b := (b, z, T))
      (f := Z ×ₘ (𝟙 z ×ₘ 𝟙 T)) (g := Z' ×ₘ (𝟙 z ×ₘ 𝟙 T)) (π ×ₘ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T)))
    have h : (assocTarget B (tensorFun B)).map₂ (a := (a, z, T)) (b := (b, z, T))
          (π ×ₘ (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T))) = (tensorRF (𝟙 z ⊗ₘ 𝟙 T) a b).map π := by
      show (tensorFun B).map₂ (a := (a, z ⊗ T)) (b := (b, z ⊗ T))
        (π ×ₘ (tensorFun B).map₂ (a := (z, T)) (b := (z, T)) (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T))) = _
      rw [show (𝟙 (𝟙 z) ×ₘ 𝟙 (𝟙 T) : (𝟙 z, 𝟙 T) ⟶ (𝟙 z, 𝟙 T)) = 𝟙 (𝟙 z, 𝟙 T) from rfl,
        PrelaxFunctor.map₂_id]
    rw [h] at e
    exact e)

end Wrappers


section Bricks
variable {B : Type u} [Bicategory.{w, v} B]

section WeakBricks
variable [MonoidalBicategoryWeak B]

abbrev slotBlockMap {y₁ y₂ : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (π : Z ⟶ Z') (R : B) :
    assocInv y₁ y₂ R ≫ (Z ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R ⟶ assocInv y₁ y₂ R ≫ (Z' ⊗ₘ 𝟙 R) ≫ assoc y₁ y₂ R :=
  assocInv y₁ y₂ R ◁ ((tensorFun B).map₂ (π ×ₘ 𝟙 (𝟙 R)) ▷ assoc y₁ y₂ R)


/-- The naturality of `R•`'s pseudonaturality cell in the 1-cell it transports. -/
theorem runitInvNaturality_natural {X Y : B} {M M' : X ⟶ Y} (α : M ⟶ M') :
    α ▷ runitInv Y ≫ (runitInvNaturality M').hom =
      (runitInvNaturality M).hom ≫ runitInv X ◁ (tensorFun B).map₂ (α ×ₘ 𝟙 (𝟙 (unitObj B))) :=
  (runitEquiv B).inv.naturality_naturality α

/-- The naturality of `L•`'s pseudonaturality cell in the 1-cell it transports. -/
theorem lunitInvNaturality_natural {X Y : B} {M M' : X ⟶ Y} (α : M ⟶ M') :
    α ▷ lunitInv Y ≫ (lunitInvNaturality M').hom =
      (lunitInvNaturality M).hom ≫ lunitInv X ◁ (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ α) :=
  (lunitEquiv B).inv.naturality_naturality α

end WeakBricks

variable [MonoidalBicategoryWeak B]

theorem blockInterchange_inv_natural_left {X X' Y Y' : B} {f f' : X ⟶ X'} (φ : f ⟶ f') (g : Y ⟶ Y') :
    (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y)) ▷ (𝟙 X' ⊗ₘ g) ≫ (blockInterchange f' g).inv =
      (blockInterchange f g).inv ≫ (𝟙 X ⊗ₘ g) ◁ (tensorFun B).map₂ (φ ×ₘ 𝟙 (𝟙 Y')) := by
  rw [Iso.comp_inv_eq, Category.assoc, blockInterchange_natural_left, Iso.inv_hom_id_assoc]

theorem tensorIdLeft_inv_natural (X Y : B) {Z W : B} {s s' : Z ⟶ W} (η : s ⟶ s') :
    (tensorFun B).map₂ (𝟙 (𝟙 (X ⊗ Y)) ×ₘ η) ≫ (tensorIdLeft X Y s').inv =
      (tensorIdLeft X Y s).inv ≫ (tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ η) := by
  simp only [tensorIdLeft, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The naturality of `a`'s pseudonaturality cell in its third 1-cell (raw form, `StrongTrans.naturality_naturality`). -/
theorem assocNat_natural₃' {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 g) ×ₘ ψ) ▷ assoc X' Y' Z' ≫ (assocNat f g h').hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) :=
  (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X', Y', Z'))
    (f := f ×ₘ (g ×ₘ h)) (g := f ×ₘ (g ×ₘ h')) (𝟙 f ×ₘ (𝟙 g ×ₘ ψ))

/-- The naturality of `a`'s pseudonaturality cell in its third 1-cell. -/
theorem assocNat_natural₃ {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') {h h' : Z ⟶ Z'} (ψ : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 (f ⊗ₘ g) ×ₘ ψ) ▷ assoc X' Y' Z' ≫ (assocNat f g h').hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (𝟙 f ×ₘ (tensorFun B).map₂ (𝟙 g ×ₘ ψ)) := by
  have e := assocNat_natural₃' f g ψ
  rw [show (𝟙 f ×ₘ 𝟙 g : (f, g) ⟶ (f, g)) = 𝟙 (f, g) from rfl, PrelaxFunctor.map₂_id] at e
  exact e

theorem slotTopInsert_natural {y₁ y₂ z : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (π : Z ⟶ Z') (S : unitObj B ⟶ z) :
    π ▷ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) ≫ (slotTopInsert Z' S).hom =
      (slotTopInsert Z S).hom ≫ (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S))) ◁ slotBlockMap π z := by
  simp only [slotTopInsert, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, id_whiskerRight]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    runitInvNaturality_natural, comp_whiskerRight_assoc, associator_naturality_middle_assoc]
  conv_rhs => rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  simp only [← whiskerLeft_comp_assoc]
  congr 6
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, blockInterchange_inv_natural_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right]

theorem srcBottomPast_natural_right {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E E' : R ⟶ R'} (π : E ⟶ E') :
    π ▷ (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≫ (srcBottomPast S E').hom =
      (srcBottomPast S E).hom ≫
        (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁
          (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ π)) := by
  simp only [srcBottomPast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp, id_whiskerRight]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, lunitInvNaturality_natural,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc]
  conv_rhs => rw [← associator_inv_naturality_right]
  simp only [← whiskerLeft_comp_assoc]
  congr 5
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, blockInterchange_natural_right,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc, tensorIdLeft_inv_natural, comp_whiskerRight_assoc, assocNat_natural₃]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right]


theorem slotPast_natural {y₁ y₂ R R' : B} {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (π : Z ⟶ Z') (G : R ⟶ R') :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) ◁ slotBlockMap π R' ≫ (slotPast Z' G).hom =
      (slotPast Z G).hom ≫ slotBlockMap π R ▷ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G)) := by
  simp only [slotPast, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
    BicategoricalCoherence.right'_iso, Category.id_comp, Category.comp_id, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight, whiskerLeft_id, id_whiskerRight]
  conv_lhs => rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  conv_rhs => rw [← associator_inv_naturality_middle]
  simp only [← whiskerLeft_comp_assoc]
  congr 5
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, blockInterchange_natural_left,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]


/-- `slotPast Z G` as a natural iso of the slot functors: from `(𝟙 ⊗ (𝟙 ⊗ G)) ≫ slot block R'` to
`slot block R ≫ (𝟙 ⊗ (𝟙 ⊗ G))`. -/
def slotPastNat (y₁ y₂ : B) {R R' : B} (G : R ⟶ R') :
    compPairF (constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))) (slotBlockF y₁ y₂ R') ≅
      compPairF (slotBlockF y₁ y₂ R) (constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ G))) :=
  NatIso.ofComponents (fun Z => slotPast Z G) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, tensorRF_obj, tensorRF_map, id_whiskerRight,
      whiskerLeft_id, Category.id_comp, Category.comp_id] using slotPast_natural π G)

/-- `slotTopInsert Z S` as a natural iso: from `Z ≫ (𝟙 ⊗ (R• ≫ (𝟙 ⊗ S)))` to `(𝟙 ⊗ (R• ≫ (𝟙 ⊗ S))) ≫ slot block z`. -/
def slotTopInsertNat (y₁ y₂ : B) {z : B} (S : unitObj B ⟶ z) :
    compPairF (𝟭 (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)) (constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) ≅
      compPairF (constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) (𝟙 y₁ ⊗ₘ (runitInv y₂ ≫ (𝟙 y₂ ⊗ₘ S)))) (slotBlockF y₁ y₂ z) :=
  NatIso.ofComponents (fun Z => slotTopInsert Z S) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.id_obj, Functor.id_map, tensorRF_obj,
      tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      using slotTopInsert_natural π S)

/-- `srcBottomPast S E` as a natural iso in the passed event `E : R ⟶ R'` (the slot of `pentLnAStep7`):
from `E ≫ (L• ≫ (S ⊗ 𝟙) ≫ a)` to `(L• ≫ (S ⊗ 𝟙) ≫ a) ≫ (𝟙 ⊗ (𝟙 ⊗ E))`. -/
def srcBottomPastNat {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) :
    compPairF (𝟭 (R ⟶ R')) (constF R R' (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R')) ≅
      compPairF (constF R R' (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R))
        ((𝟭 (R ⟶ R') ⋙ tensorLF (𝟙 z₂) R R') ⋙ tensorLF (𝟙 z₁) _ _) :=
  NatIso.ofComponents (fun E => srcBottomPast S E) (by
    intro E E' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.id_obj, Functor.id_map,
      Functor.comp_obj, Functor.comp_map, tensorLF_obj, tensorLF_map, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id] using srcBottomPast_natural_right S π)

end Bricks

end Cattrace.MonoidalBicategory


namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory
section BraidedAtoms
variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {X Y : B}

/-- `tensorRightIso₁₁ (e Z) W` for a natural iso `e` (the map `− ⊗ U_W` on a natural 2-cell). -/
def tensorRightIso₁₁Nat {a b : B} {F G : (X ⟶ Y) ⥤ (a ⟶ b)} (e : F ≅ G)
    (W : B) : F ⋙ tensorRF (𝟙 W) a b ≅ G ⋙ tensorRF (𝟙 W) a b :=
  NatIso.ofComponents (fun Z => tensorRightIso₁₁ (e.app Z) W) (by
    intro Z Z' π
    simp only [Functor.comp_obj, Functor.comp_map, tensorRF_obj, tensorRF_map, tensorRightIso₁₁,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.app_hom]
    rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    congr 1
    exact Prod.ext (e.hom.naturality π) rfl)

/-- The pseudonaturality cell of `b` at `(𝟙 z, Z)`, natural in `Z`. -/
def braidNatLeftNat (z a b : B) :
    compPairF (tensorLF (𝟙 z) a b) (constF a b (braid z b)) ≅
      compPairF (constF a b (braid z a)) (tensorRF (𝟙 z) a b) :=
  NatIso.ofComponents (fun Z => braidNat (𝟙 z) Z) (by
    intro Z Z' π
    simp only [compPairF_obj, compPairF_map, constF_obj, constF_map, tensorLF_obj, tensorLF_map, tensorRF_obj,
      tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact braidNat_natural (𝟙 (𝟙 z)) π)

end BraidedAtoms
end Cattrace.BraidedMonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory
open MonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

section AcrossCrossW
variable (y₁ y₂ z T : B)

local notation "aIT" => assocInv y₁ y₂ T
local notation "aT" => assoc y₁ y₂ T
local notation "aIz" => assocInv z (y₁ ⊗ y₂) T
local notation "br₀" => braid z (y₁ ⊗ y₂)
local notation "br" => (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)
local notation "a₁" => assoc (y₁ ⊗ y₂) z T
local notation "a₂" => assoc y₁ y₂ (z ⊗ T)
local notation "aI₂" => assocInv y₁ y₂ (z ⊗ T)
local notation "cc" u => constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) u
local notation "slotF" => (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)
local notation "Hom" => (z ⊗ (y₁ ⊗ (y₂ ⊗ T)) ⟶ y₁ ⊗ (y₂ ⊗ (z ⊗ T)))

/-- The crossing word, constant. -/
abbrev crossW : slotF ⥤ Hom := cc ((((𝟙 z ⊗ₘ aIT) ≫ aIz) ≫ br) ≫ (a₁ ≫ a₂))

abbrev acwW0 : slotF ⥤ Hom := compPairF (slotBlockF y₁ y₂ T ⋙ tensorLF (𝟙 z) _ _) (crossW y₁ y₂ z T)
abbrev acwW1 : slotF ⥤ Hom :=
  compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (compPairF (tensorRF (𝟙 T) _ _ ⋙ tensorLF (𝟙 z) _ _) (cc (𝟙 z ⊗ₘ aT))))
    (crossW y₁ y₂ z T)
abbrev acwW1' : slotF ⥤ Hom :=
  compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (tensorRF (𝟙 T) _ _ ⋙ tensorLF (𝟙 z) _ _))
    (compPairF (compPairF (cc (𝟙 z ⊗ₘ aT)) (cc (𝟙 z ⊗ₘ aIT))) (cc (aIz ≫ (br ≫ (a₁ ≫ a₂)))))
abbrev acwW2 : slotF ⥤ Hom :=
  compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (tensorRF (𝟙 T) _ _ ⋙ tensorLF (𝟙 z) _ _))
    (compPairF (cc (𝟙 (z ⊗ ((y₁ ⊗ y₂) ⊗ T)))) (cc (aIz ≫ (br ≫ (a₁ ≫ a₂)))))
abbrev acwW2' : slotF ⥤ Hom :=
  compPairF (cc (𝟙 z ⊗ₘ aIT))
    (compPairF (compPairF (tensorRF (𝟙 T) _ _ ⋙ tensorLF (𝟙 z) _ _) (cc aIz)) (cc (br ≫ (a₁ ≫ a₂))))
abbrev acwW3 : slotF ⥤ Hom :=
  compPairF (cc (𝟙 z ⊗ₘ aIT))
    (compPairF (compPairF (cc aIz) (tensorLF (𝟙 z) _ _ ⋙ tensorRF (𝟙 T) _ _)) (cc (br ≫ (a₁ ≫ a₂))))
abbrev acwW3' : slotF ⥤ Hom :=
  compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (cc aIz))
    (compPairF (compPairF (tensorLF (𝟙 z) _ _ ⋙ tensorRF (𝟙 T) _ _) (cc br)) (cc (a₁ ≫ a₂)))
abbrev acwW4 : slotF ⥤ Hom :=
  compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (cc aIz))
    (compPairF (compPairF (cc br) (tensorRF (𝟙 z) _ _ ⋙ tensorRF (𝟙 T) _ _)) (cc (a₁ ≫ a₂)))
abbrev acwW4' : slotF ⥤ Hom :=
  compPairF (compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (cc aIz)) (cc br))
    (compPairF (compPairF (tensorRF (𝟙 z) _ _ ⋙ tensorRF (𝟙 T) _ _) (cc a₁)) (cc a₂))
abbrev acwW5 : slotF ⥤ Hom :=
  compPairF (compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (cc aIz)) (cc br))
    (compPairF (compPairF (cc a₁) (tensorRF (𝟙 (z ⊗ T)) _ _)) (cc a₂))
abbrev acwW5' : slotF ⥤ Hom :=
  compPairF (compPairF (compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (cc aIz)) (cc br)) (cc a₁))
    (compPairF (tensorRF (𝟙 (z ⊗ T)) _ _) (cc a₂))
abbrev acwW6 : slotF ⥤ Hom :=
  compPairF (compPairF (compPairF (compPairF (cc (𝟙 z ⊗ₘ aIT)) (cc aIz)) (cc br)) (cc a₁))
    (compPairF (compPairF (compPairF (cc a₂) (cc aI₂)) (tensorRF (𝟙 (z ⊗ T)) _ _)) (cc a₂))
abbrev acwW7 : slotF ⥤ Hom := compPairF (crossW y₁ y₂ z T) (slotBlockF y₁ y₂ (z ⊗ T))

example (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) : (acwW0 y₁ y₂ z T).obj Z =
    (𝟙 z ⊗ₘ (assocInv y₁ y₂ T ≫ (Z ⊗ₘ 𝟙 T) ≫ assoc y₁ y₂ T)) ≫
      ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
        (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) := rfl

noncomputable def acwP1 : acwW0 y₁ y₂ z T ≅ acwW1 y₁ y₂ z T :=
  compPairNatIsoLeft (tensorLeftComp₃NatMid z aIT (tensorRF (𝟙 T) _ _) aT).symm (crossW y₁ y₂ z T)
noncomputable def acwG1 : acwW1 y₁ y₂ z T ≅ acwW1' y₁ y₂ z T := glueNat _ _ (by slot_glue)
noncomputable def acwP2 : acwW1' y₁ y₂ z T ≅ acwW2 y₁ y₂ z T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (constMergeNatIso (whiskerLeftEquivUnit z (assocUnit y₁ y₂ T)).symm) _)
noncomputable def acwG2 : acwW2 y₁ y₂ z T ≅ acwW2' y₁ y₂ z T := glueNat _ _ (by slot_glue)
noncomputable def acwP3 : acwW2' y₁ y₂ z T ≅ acwW3 y₁ y₂ z T :=
  compPairNatIsoRight _ (compPairNatIsoLeft (assocInvNatMidNat z T _ _) _)
noncomputable def acwG3 : acwW3 y₁ y₂ z T ≅ acwW3' y₁ y₂ z T := glueNat _ _ (by slot_glue)
noncomputable def acwP4 : acwW3' y₁ y₂ z T ≅ acwW4 y₁ y₂ z T :=
  compPairNatIsoRight _ (compPairNatIsoLeft
    (tensorRightCompNatLeft (tensorLF (𝟙 z) _ _) br₀ T ≪≫ tensorRightIso₁₁Nat (braidNatLeftNat z _ _) T ≪≫
      (tensorRightCompNatRight br₀ (tensorRF (𝟙 z) _ _) T).symm) _)
noncomputable def acwG4 : acwW4 y₁ y₂ z T ≅ acwW4' y₁ y₂ z T := glueNat _ _ (by slot_glue)
noncomputable def acwP5 : acwW4' y₁ y₂ z T ≅ acwW5 y₁ y₂ z T :=
  compPairNatIsoRight _ (compPairNatIsoLeft
    (assocNatLeftNat z T _ _ ≪≫ compPairNatIsoRight (cc a₁) (tensorIdRightNat _ _ z T)) _)
noncomputable def acwG5 : acwW5 y₁ y₂ z T ≅ acwW5' y₁ y₂ z T := glueNat _ _ (by slot_glue)
noncomputable def acwP6 : acwW5' y₁ y₂ z T ≅ acwW6 y₁ y₂ z T :=
  compPairNatIsoRight _ (compPairNatIsoLeft
    (lunitInvSplitNat (tensorRF (𝟙 (z ⊗ T)) _ _) ≪≫
      compPairNatIsoLeft (constSplitNatIso (assocUnit y₁ y₂ (z ⊗ T))) _) _)
noncomputable def acwG6 : acwW6 y₁ y₂ z T ≅ acwW7 y₁ y₂ z T := glueNat _ _ (by slot_glue)

/-- `slotAcrossCrossW` as a natural iso of the slot functors. -/
noncomputable def slotAcrossCrossWNat : acwW0 y₁ y₂ z T ≅ acwW7 y₁ y₂ z T :=
  acwP1 y₁ y₂ z T ≪≫ acwG1 y₁ y₂ z T ≪≫ acwP2 y₁ y₂ z T ≪≫ acwG2 y₁ y₂ z T ≪≫ acwP3 y₁ y₂ z T ≪≫
    acwG3 y₁ y₂ z T ≪≫ acwP4 y₁ y₂ z T ≪≫ acwG4 y₁ y₂ z T ≪≫ acwP5 y₁ y₂ z T ≪≫ acwG5 y₁ y₂ z T ≪≫
    acwP6 y₁ y₂ z T ≪≫ acwG6 y₁ y₂ z T ≪≫ reflNat _

theorem slotAcrossCrossWNat_app (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    (slotAcrossCrossWNat y₁ y₂ z T).app Z = slotAcrossCrossW z Z T := rfl

theorem slotAcrossCrossWNat_hom_app (Z : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂) :
    (slotAcrossCrossWNat y₁ y₂ z T).hom.app Z = (slotAcrossCrossW z Z T).hom := rfl

/-- The naturality of `slotAcrossCrossW` in the slot content, in the whiskered form. -/
theorem slotAcrossCrossW_natural {Z Z' : y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂} (π : Z ⟶ Z') :
    (tensorFun B).map₂ (𝟙 (𝟙 z) ×ₘ slotBlockMap π T) ▷
        ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
          (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ≫ (slotAcrossCrossW z Z' T).hom =
      (slotAcrossCrossW z Z T).hom ≫
        ((((𝟙 z ⊗ₘ assocInv y₁ y₂ T) ≫ assocInv z (y₁ ⊗ y₂) T) ≫ (braid z (y₁ ⊗ y₂) ⊗ₘ 𝟙 T)) ≫
          (assoc (y₁ ⊗ y₂) z T ≫ assoc y₁ y₂ (z ⊗ T))) ◁ slotBlockMap π (z ⊗ T) := by
  have h := (slotAcrossCrossWNat y₁ y₂ z T).hom.naturality π
  simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.comp_obj, Functor.comp_map,
    tensorLF_obj, tensorLF_map, tensorRF_obj, tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.comp_id, slotAcrossCrossWNat_hom_app] using h

end AcrossCrossW


end Cattrace.BraidedMonoidalBicategory

/-! ### Further bricks on the slot (the right pentagon), and the constant-brick tactic

`slotTopSinkPastNat` (the top pair above the bare slot consumed, then the slot: the slot first), with the atoms `runitNatNat`,
`blockInterchangeNatLeft`; `natIsoSymm_app`; the tactic `slot_const_tree` for the naturality of a constant brick between two
trees of constant factors (`NatIso.ofComponents (fun Z => brick) (by slot_const_tree)`). -/

/-- The naturality of a constant brick between two trees of constant factors: their maps are identities (a hoisted
bookkeeping cell of a generated step takes the slot as a dummy argument, whence the final `rfl`). -/
macro "slot_const_tree" : tactic => `(tactic| (
  intros
  simp only [Cattrace.MonoidalBicategory.compPairF_map, Cattrace.MonoidalBicategory.constF_map,
    CategoryTheory.Bicategory.id_whiskerRight, CategoryTheory.Bicategory.whiskerLeft_id, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id]
  try rfl))

namespace Cattrace.MonoidalBicategory

section More
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {X Y : B}

/-- The component of the inverse of a natural iso is the inverse of the component (by definition). -/
theorem natIsoSymm_app {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ≅ G) (Z : C) :
    α.symm.app Z = (α.app Z).symm := rfl

/-- The pseudonaturality cell of `R` at the slot, natural in it: `(Z ⊗ 𝟙 I) ≫ R ≅ R ≫ Z`. -/
def runitNatNat (a b : B) :
    compPairF (tensorRF (𝟙 (unitObj B)) a b) (constF a b (runit b)) ≅ compPairF (constF a b (runit a)) (𝟭 (a ⟶ b)) :=
  NatIso.ofComponents (fun Z => runitNat Z) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, Functor.id_obj, Functor.id_map, tensorRF_obj,
      tensorRF_map, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] using runitNat_natural π)

/-- `blockInterchange Z g` with the slot as the first block, natural in the slot. -/
def blockInterchangeNatLeft {W W' : B} (g : W ⟶ W') (a b : B) :
    compPairF (constF a b (𝟙 a ⊗ₘ g)) (tensorRF (𝟙 W') a b) ≅ compPairF (tensorRF (𝟙 W) a b) (constF a b (𝟙 b ⊗ₘ g)) :=
  NatIso.ofComponents (fun Z => blockInterchange Z g) (by
    intro Z Z' π
    simpa only [compPairF_obj, compPairF_map, constF_obj, constF_map, tensorRF_obj, tensorRF_map, id_whiskerRight,
      whiskerLeft_id, Category.id_comp, Category.comp_id] using blockInterchange_natural_left π g)

section TopSinkPast
variable (y₁ y₂ W : B) (F : W ⟶ unitObj B)
local notation "cc" u => constF (y₁ ⊗ y₂) (y₁ ⊗ y₂) u
local notation "slotF" => (y₁ ⊗ y₂ ⟶ y₁ ⊗ y₂)
local notation "tp" => (𝟙 y₁ ⊗ₘ ((𝟙 y₂ ⊗ₘ F) ≫ runit y₂))
local notation "aI" => assocInv y₁ y₂ W
local notation "aa" => assoc y₁ y₂ W
local notation "F'" => (𝟙 (y₁ ⊗ y₂) ⊗ₘ F)
local notation "rr" => runit (y₁ ⊗ y₂)
local notation "Hom" => (y₁ ⊗ (y₂ ⊗ W) ⟶ y₁ ⊗ y₂)

abbrev tspW0 : slotF ⥤ Hom := compPairF (cc tp) (𝟭 _)
abbrev tspW1 : slotF ⥤ Hom := compPairF (compPairF (cc aI) (compPairF (cc F') (cc rr))) (𝟭 _)
abbrev tspW1' : slotF ⥤ Hom := compPairF (cc aI) (compPairF (cc F') (compPairF (cc rr) (𝟭 _)))
abbrev tspW2 : slotF ⥤ Hom := compPairF (cc aI) (compPairF (cc F') (compPairF (tensorRF (𝟙 (unitObj B)) _ _) (cc rr)))
abbrev tspW2' : slotF ⥤ Hom := compPairF (cc aI) (compPairF (compPairF (cc F') (tensorRF (𝟙 (unitObj B)) _ _)) (cc rr))
abbrev tspW3 : slotF ⥤ Hom := compPairF (cc aI) (compPairF (compPairF (tensorRF (𝟙 W) _ _) (cc F')) (cc rr))
abbrev tspW3' : slotF ⥤ Hom :=
  compPairF (cc aI) (compPairF (tensorRF (𝟙 W) _ _) (compPairF (cc (𝟙 ((y₁ ⊗ y₂) ⊗ W))) (compPairF (cc F') (cc rr))))
abbrev tspW4 : slotF ⥤ Hom :=
  compPairF (cc aI) (compPairF (tensorRF (𝟙 W) _ _) (compPairF (compPairF (cc aa) (cc aI)) (compPairF (cc F') (cc rr))))
abbrev tspW4' : slotF ⥤ Hom := compPairF (slotBlockF y₁ y₂ W) (compPairF (cc aI) (compPairF (cc F') (cc rr)))
abbrev tspW5 : slotF ⥤ Hom := compPairF (slotBlockF y₁ y₂ W) (cc tp)

example (Z : slotF) : (tspW0 y₁ y₂ W F).obj Z = tp ≫ Z := rfl
example (Z : slotF) : (tspW5 y₁ y₂ W F).obj Z = (aI ≫ (Z ⊗ₘ 𝟙 W) ≫ aa) ≫ tp := rfl

/-- `slotTopSinkPast Z F` as a natural iso of the slot functors: from `(U ⊗ ((U ⊗ F) ⊙ R)) ≫ Z` to the slot block followed by
the top pair's sink (the slot moving from the second factor to the first). -/
noncomputable def slotTopSinkPastNat : tspW0 y₁ y₂ W F ≅ tspW5 y₁ y₂ W F :=
  bicatCompNat (compPairNatIsoLeft (constSplit₃NatIso (topPairUnnest y₁ y₂ F)) (𝟭 _) : tspW0 y₁ y₂ W F ≅ tspW1 y₁ y₂ W F)
    (bicatCompNat (compPairNatIsoRight (cc aI) (compPairNatIsoRight (cc F') (runitNatNat _ _).symm) : tspW1' y₁ y₂ W F ≅ tspW2 y₁ y₂ W F)
      (bicatCompNat (compPairNatIsoRight (cc aI) (compPairNatIsoLeft (blockInterchangeNatLeft F _ _) (cc rr)) : tspW2' y₁ y₂ W F ≅ tspW3 y₁ y₂ W F)
        (bicatCompNat (compPairNatIsoRight (cc aI) (compPairNatIsoRight (tensorRF (𝟙 W) _ _)
            (compPairNatIsoLeft (constSplitNatIso (assocUnit y₁ y₂ W)) (compPairF (cc F') (cc rr)))) : tspW3' y₁ y₂ W F ≅ tspW4 y₁ y₂ W F)
          (bicatCompNat (compPairNatIsoRight (slotBlockF y₁ y₂ W) (constMerge₃NatIso (topPairUnnest y₁ y₂ F).symm) : tspW4' y₁ y₂ W F ≅ tspW5 y₁ y₂ W F)
            (reflNat _) (by slot_glue))
          (by slot_glue))
        (by slot_glue))
      (by slot_glue))
    (by slot_glue)

theorem slotTopSinkPastNat_app (Z : slotF) : (slotTopSinkPastNat y₁ y₂ W F).app Z = slotTopSinkPast Z F := rfl

end TopSinkPast
end More
end Cattrace.MonoidalBicategory
