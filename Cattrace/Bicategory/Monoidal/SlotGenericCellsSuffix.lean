import Cattrace.Bicategory.Monoidal.SlotGenericCells

/-!
# Suffix slots: slot-generic cells with the slot's target varying, and the decomposition at a composite

DAG node `lem_slot_generic_cells_decompose_suffix`, the mirror of `lem_slot_generic_cells_decompose`
(`Cattrace.Bicategory.Monoidal.SlotGenericCells`) with the roles of prefix and suffix exchanged: there the slot
`Z : X ⟶ Y` has a fixed TARGET `Y`, its source `X` varies with the prefix `Λ : I ⟶ obj X` before it, and the
assembly at a composite `Z₁ ⊙ Z₂` moves `Z₁` into the prefix; here the slot has a fixed SOURCE `X`, its target
`Y` varies with the suffix `Λ' : obj Y ⟶ I` after it, and the assembly moves `Z₂` into the suffix. This is the
situation of the right straightening core (`lem_right_composite_core_reduction`): the slot `C*_7 ⊙ C_1` sits at
the END of the dual shadow, the hand cells act on the word BEFORE it, and the original reading has `C*_7` in the
slot with `C_1 ⊙ Pi'` as the suffix.

## Suffix-slot contexts and cells

`SlotContextR obj map X Q`: a word `ctx Z : Q ⟶ obj Y` for every `Z : X ⟶ Y`, whose target depends on the slot's
target through the action `obj`, with the assembly isomorphisms `ctx Z₁ ≫ map Z₂ ≅ ctx (Z₁ ≫ Z₂)`. Contexts:
the bare slot (`hole`), the image under a pseudofunctor (`mapCtx`), the slot under or over a fixed strand
(`tensorRightCtx`, `tensorLeftCtx`), a fixed PREFIX (`precompose`), a pseudonatural SUFFIX (`postcompose`, with
a `SlotSuffix` — the same data as a `SlotPrefix`: components `app Y : obj Y ⟶ obj' Y` and pseudonaturality cells
`map f ≫ app Y' ≅ app Y ≫ map' f` — e.g. `runitSuffix`, `lunitSuffix`, `braidLeftPrefix I` read as a suffix),
and the image under a pseudofunctor (`mapThrough`).

`SlotCellR F G`: a family `app Z : F.ctx Z ⟶ G.ctx Z` compatible with the assemblies,
`(F.assembly Z₁ Z₂).hom ≫ app (Z₁ ≫ Z₂) = app Z₁ ▷ map Z₂ ≫ (G.assembly Z₁ Z₂).hom`. Closed under `comp`,
`invOfIso`, `precompose` (a fixed prefix), `postcompose` (a pseudonatural suffix), `mapThrough`; the kinds:
(α) `const` (a 2-cell on a block BEFORE the slot) and `ofModification` (a modification between suffixes, e.g.
`u : b_{I,−} ⊙ R ⇛ L` of `lem_braiding_unit`, `braidUnitU_naturality`); (β) `ofStrongTrans` (the pseudonaturality
cell of a pseudonatural transformation at the slot, from `P.map Z ≫ η.app Y` to `η.app X ≫ P'.map Z`), the
braiding at `(K, Z)` (`braidSlotCellR`, `braidNat_slot_compatR`); (γ) `mapComp` (a composition constraint at a
prefix and the slot) and the tensorator bricks `unitBlockMergeSlotCellR` (slot in the first factor,
`unitBlockMerge Z K`), `blockUnitMergeSlotCellR` (slot in the second factor, `blockUnitMerge K Z`); (δ) `assoc`,
`preAssoc`, `postAssoc` (the associators of `≫` on blocks containing the slot); the unit conversions
`runitNatCellR`, `lunitNatCellR` (`R_{(Z)}`, `L_{(Z)}` on the explicit contexts, through `idCtxR`, `rightUnitCtxR`,
`leftUnitCtxR`).

## Closed frames and the claim

`ClosedSlotFrameR P obj map X`: closed words `word Z Λ'` with a variable suffix `Λ' : obj Y ⟶ P`, assembly
`word Z₁ (map Z₂ ≫ Λ') ≅ word (Z₁ ≫ Z₂) Λ'`; `ClosedSlotFrameR.ofContext F` is `F.ctx Z ≫ Λ'`;
`ClosedSlotCellR`, `ClosedSlotCellR.ofSlotCell` (`ψ.app Z ▷ Λ'`). The frames of the node: `𝔚'(Z) = Pre ⊙ (Z ⊗ K)
⊙ R_Y ⊙ Λ'` (`slotFrameWR K Pre`: the slot under the strands of `K : W ⟶ I`, after a fixed prefix `Pre : I ⟶ X ⊗ W`,
followed by `R_Y`) and `𝔙'(Z) = Pre' ⊙ Z ⊙ Λ'` (`slotFrameVR Pre'`). `slotGenericCellsR_decompose`: for every
slot-generic composite `Ψ : slotGenericCompositeR K Pre Pre'`, `Z₁ : X ⟶ I`, `Z₂ : I ⟶ Y`, `Λ' : Y ⟶ I`,
`(u'_{Z₁,Z₂} ▷ Λ') ≫ Ψ_{Z₁ ⊙ Z₂} = Ψ^{(2)}_{Z₁}` with `u'_{Z₁,Z₂} = slotAssemblyWR K Pre Z₁ Z₂` (the tensorator
`χ_{(Z₁,K),(Z₂,U_I)}`, `1 ⊗ r°_K` and the pseudonaturality `R_{(Z₂)}`, with the associators) and
`Ψ^{(2)}_{Z₁} = slotOriginalReadingR Ψ Z₁ Z₂ Λ'` the cells of `Ψ` read at `Z₁` with `Z₂` a passive factor of the
suffix. Its proof is the compatibility `Ψ.compat` rearranged, as on the prefix side.
-/

universe w v u w' v' u' w'' v'' u''

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section ContextsR

variable {B : Type u} [Bicategory.{w, v} B] {C : Type u'} [Bicategory.{w', v'} C]
  {D : Type u''} [Bicategory.{w'', v''} D]

/-- A suffix-slot context: a word with a slot for a variable 1-cell `Z : X ⟶ Y` of fixed source `X`, whose target
`obj Y` depends on the slot's target through the action `obj`, and its assembly isomorphisms
`ctx Z₁ ≫ map Z₂ ≅ ctx (Z₁ ≫ Z₂)`: the context at a composite slot is the context at `Z₁` followed by `Z₂` carried
through the action (the mirror of `SlotContext`). -/
structure SlotContextR (obj : B → C) (map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y')) (X : B)
    (Q : C) where
  /-- The word with `Z` in the slot. -/
  ctx : ∀ {Y : B}, (X ⟶ Y) → (Q ⟶ obj Y)
  /-- The assembly at a composite slot. -/
  assembly : ∀ {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y), ctx Z₁ ≫ map Z₂ ≅ ctx (Z₁ ≫ Z₂)

/-- A suffix-slot context whose slot sits at the top level of the word (target `Y` itself). -/
abbrev TopContextR (X Q : B) : Type _ := SlotContextR (fun Y : B => Y) (fun f => f) X Q

/-- A pseudonatural suffix from the target action `obj` to `obj'`: components `app Y : obj Y ⟶ obj' Y` and
pseudonaturality cells `map f ≫ app Y' ≅ app Y ≫ map' f` — the same data as a `SlotPrefix obj map obj' map'`
(a pseudonatural transformation's components and squares), read after the slot instead of before it. -/
abbrev SlotSuffix (obj : B → C) (map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y'))
    (obj' : B → C) (map' : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj' Y ⟶ obj' Y')) : Type _ :=
  SlotPrefix obj map obj' map'

variable {obj : B → C} {map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y')}
  {obj' : B → C} {map' : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj' Y ⟶ obj' Y')}
  {obj'' : B → C} {map'' : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj'' Y ⟶ obj'' Y')}

/-- The composite of two pseudonatural suffixes: components `η.app Y ≫ η'.app Y`, pseudonaturality by `compNat`. -/
abbrev SlotSuffix.comp (η : SlotSuffix obj map obj' map') (η' : SlotSuffix obj' map' obj'' map'') :
    SlotSuffix obj map obj'' map'' where
  app Y := η.app Y ≫ η'.app Y
  nat f := compNat (η.nat f) (η'.nat f)

namespace SlotContextR

variable {X : B} {Q Q' Q'' : C}

/-- The bare slot: `Z` itself, at the top level of the word. -/
abbrev hole (X : B) : TopContextR X X where
  ctx Z := Z
  assembly _ _ := Iso.refl _

/-- The slot carried by a pseudofunctor: `Z ↦ P.map Z`, with `P.mapComp⁻¹` as assembly. -/
abbrev mapCtx (P : B ⥤ᵖ C) (X : B) : SlotContextR P.obj P.map X (P.obj X) where
  ctx Z := P.map Z
  assembly Z₁ Z₂ := (P.mapComp Z₁ Z₂).symm

/-- The slot under the strands of a fixed 1-cell `K : W ⟶ W'`: `Z ↦ Z ⊗ₘ K`, target `Y ⊗ W'` (`tensorRight W'`).
Assembly: `(Z₁ ⊗ₘ K) ≫ (Z₂ ⊗ₘ 𝟙 W') ≅ (Z₁ ≫ Z₂) ⊗ₘ (K ≫ 𝟙 W') ≅ (Z₁ ≫ Z₂) ⊗ₘ K` (the tensorator and `1 ⊗ r°_K`). -/
abbrev tensorRightCtx [MonoidalBicategoryStruct B] {W W' : B} (K : W ⟶ W') (X : B) :
    SlotContextR (fun Y : B => Y ⊗ W') (fun f => f ⊗ₘ 𝟙 W') X (X ⊗ W) where
  ctx Z := Z ⊗ₘ K
  assembly Z₁ Z₂ :=
    ((tensorFun B).mapComp (Z₁ ×ₘ K) (Z₂ ×ₘ 𝟙 W')).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (Iso.refl (Z₁ ≫ Z₂)) (ρ_ K))

/-- The slot over the strands of a fixed 1-cell `K : W ⟶ W'`: `Z ↦ K ⊗ₘ Z`, target `W' ⊗ Y`. -/
abbrev tensorLeftCtx [MonoidalBicategoryStruct B] {W W' : B} (K : W ⟶ W') (X : B) :
    SlotContextR (fun Y : B => W' ⊗ Y) (fun f => 𝟙 W' ⊗ₘ f) X (W ⊗ X) where
  ctx Z := K ⊗ₘ Z
  assembly Z₁ Z₂ :=
    ((tensorFun B).mapComp (K ×ₘ Z₁) (𝟙 W' ×ₘ Z₂)).symm ≪≫
      (tensorFun B).map₂Iso (Iso.prod (ρ_ K) (Iso.refl (Z₁ ≫ Z₂)))

/-- A fixed prefix before the slot: `Z ↦ g ≫ ctx Z`. -/
abbrev precompose (F : SlotContextR obj map X Q) (g : Q' ⟶ Q) : SlotContextR obj map X Q' where
  ctx Z := g ≫ F.ctx Z
  assembly Z₁ Z₂ := α_ _ _ _ ≪≫ whiskerLeftIso g (F.assembly Z₁ Z₂)

/-- A pseudonatural suffix after the slot: `Z ↦ ctx Z ≫ η.app Y`, the assembly being the pseudonaturality cell of
the suffix at `Z₂` (inverted) followed by the assembly of `F`. -/
abbrev postcompose (F : SlotContextR obj map X Q) (η : SlotSuffix obj map obj' map') :
    SlotContextR obj' map' X Q where
  ctx Z := F.ctx Z ≫ η.app _
  assembly Z₁ Z₂ :=
    α_ _ _ _ ≪≫ whiskerLeftIso (F.ctx Z₁) (η.nat Z₂).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (F.assembly Z₁ Z₂) (η.app _)

/-- The image of a context under a pseudofunctor `G`. -/
abbrev mapThrough (F : SlotContextR obj map X Q) (G : C ⥤ᵖ D) :
    SlotContextR (fun Y => G.obj (obj Y)) (fun f => G.map (map f)) X (G.obj Q) where
  ctx Z := G.map (F.ctx Z)
  assembly Z₁ Z₂ := (G.mapComp (F.ctx Z₁) (map Z₂)).symm ≪≫ G.map₂Iso (F.assembly Z₁ Z₂)

end SlotContextR

/-- A slot-generic cell between two suffix-slot contexts: a family of 2-cells compatible with the assemblies,
`(F.assembly Z₁ Z₂).hom ≫ app (Z₁ ≫ Z₂) = app Z₁ ▷ map Z₂ ≫ (G.assembly Z₁ Z₂).hom` (the mirror of `SlotCell`). -/
structure SlotCellR {X : B} {Q : C} (F G : SlotContextR obj map X Q) where
  /-- The cell at the slot content `Z`. -/
  app : ∀ {Y : B} (Z : X ⟶ Y), F.ctx Z ⟶ G.ctx Z
  /-- Compatibility with the assemblies. -/
  compat : ∀ {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y),
    (F.assembly Z₁ Z₂).hom ≫ app (Z₁ ≫ Z₂) = app Z₁ ▷ map Z₂ ≫ (G.assembly Z₁ Z₂).hom

namespace SlotCellR

variable {X : B} {Q Q' Q'' : C}

/-- The identity cell. -/
@[simps]
def id (F : SlotContextR obj map X Q) : SlotCellR F F where
  app _ := 𝟙 _
  compat _ _ := by simp

/-- The composite of two slot-generic cells. -/
@[simps]
def comp {F G H : SlotContextR obj map X Q} (ψ : SlotCellR F G) (φ : SlotCellR G H) : SlotCellR F H where
  app Z := ψ.app Z ≫ φ.app Z
  compat Z₁ Z₂ := by
    rw [← Category.assoc, ψ.compat, Category.assoc, φ.compat, comp_whiskerRight, Category.assoc]

/-- The inverse of a slot-generic cell whose components are the `hom`s of a family of isomorphisms. -/
@[simps]
def invOfIso {F G : SlotContextR obj map X Q} (ψ : SlotCellR F G)
    (e : ∀ {Y : B} (Z : X ⟶ Y), F.ctx Z ≅ G.ctx Z) (he : ∀ {Y : B} (Z : X ⟶ Y), ψ.app Z = (e Z).hom) :
    SlotCellR G F where
  app Z := (e Z).inv
  compat Z₁ Z₂ := by
    have h := ψ.compat Z₁ Z₂
    simp only [he] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]

/-- Kind (α): a 2-cell `θ : f ⟶ g` on a block BEFORE the slot, disjoint from it. -/
@[simps]
def const (F : SlotContextR obj map X Q) {f g : Q' ⟶ Q} (θ : f ⟶ g) :
    SlotCellR (F.precompose f) (F.precompose g) where
  app Z := θ ▷ F.ctx Z
  compat Z₁ Z₂ := by
    simp only [SlotContextR.precompose, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]

/-- A slot-generic cell whiskered by a fixed prefix stays slot-generic. -/
@[simps]
def precompose {F G : SlotContextR obj map X Q} (ψ : SlotCellR F G) (g : Q' ⟶ Q) :
    SlotCellR (F.precompose g) (G.precompose g) where
  app Z := g ◁ ψ.app Z
  compat Z₁ Z₂ := by
    simp only [SlotContextR.precompose, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← whiskerLeft_comp, ψ.compat, whiskerLeft_comp, associator_naturality_middle_assoc]

/-- A slot-generic cell whiskered by a pseudonatural suffix stays slot-generic. -/
@[simps]
def postcompose {F G : SlotContextR obj map X Q} (ψ : SlotCellR F G) (η : SlotSuffix obj map obj' map') :
    SlotCellR (F.postcompose η) (G.postcompose η) where
  app Z := ψ.app Z ▷ η.app _
  compat Z₁ Z₂ := by
    simp only [SlotContextR.postcompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [← comp_whiskerRight, ψ.compat, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
      whisker_exchange_assoc, ← associator_naturality_left_assoc]

/-- The image of a slot-generic cell under a pseudofunctor `G₀`. -/
@[simps]
def mapThrough {F G : SlotContextR obj map X Q} (ψ : SlotCellR F G) (G₀ : C ⥤ᵖ D) :
    SlotCellR (F.mapThrough G₀) (G.mapThrough G₀) where
  app Z := G₀.map₂ (ψ.app Z)
  compat Z₁ Z₂ := by
    simp only [SlotContextR.mapThrough, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]
    rw [← PrelaxFunctor.map₂_comp, ψ.compat, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right]
    simp

/-- Kind (α), suffixes: a modification `m` between two pseudonatural suffixes `η`, `η'` (components
`m Y : η.app Y ⟶ η'.app Y` with the modification axiom `hm`) gives the slot-generic cell `ctx Z ◁ m Y`
(the cells `u_Y : b_{I,Y} ≫ R_Y ⇒ L_Y` of `lem_braiding_unit` after the slot; `braidUnitU_naturality` is `hm`). -/
@[simps]
def ofModification (η η' : SlotSuffix obj map obj' map') (m : ∀ Y, η.app Y ⟶ η'.app Y)
    (hm : ∀ {Y Y' : B} (f : Y ⟶ Y'), map f ◁ m Y' ≫ (η'.nat f).hom = (η.nat f).hom ≫ m Y ▷ map' f)
    (F : SlotContextR obj map X Q) : SlotCellR (F.postcompose η) (F.postcompose η') where
  app Z := F.ctx Z ◁ m _
  compat Z₁ Z₂ := by
    have hm' : ∀ {Y Y' : B} (f : Y ⟶ Y'),
        (η.nat f).inv ≫ map f ◁ m Y' = m Y ▷ map' f ≫ (η'.nat f).inv := by
      intro Y Y' f
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [SlotContextR.postcompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc]
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, hm',
      whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc]

end SlotCellR

section KindsR

variable {X : B} {Q Q' Q'' : C}

/-- Kind (β): the pseudonaturality 2-cell `η.naturality Z : P.map Z ≫ η.app Y ⟶ η.app X ≫ P'.map Z` of a
pseudonatural transformation `η : P ⟶ P'` at the slot is compatible with the suffix assemblies: the composition
axiom `StrongTrans.naturality_comp`. -/
theorem strongTrans_slot_compatR {P P' : B ⥤ᵖ C} (η : P ⟶ P') {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((SlotContextR.mapCtx P X).postcompose (SlotPrefix.ofStrongTrans η)).assembly Z₁ Z₂).hom ≫
        (η.naturality (Z₁ ≫ Z₂)).hom =
      (η.naturality Z₁).hom ▷ P'.map Z₂ ≫
        (((SlotContextR.mapCtx P' X).precompose (η.app X)).assembly Z₁ Z₂).hom := by
  simp [SlotContextR.mapCtx, SlotContextR.postcompose, SlotContextR.precompose, SlotPrefix.ofStrongTrans,
    Pseudofunctor.StrongTrans.naturality_comp_hom]

/-- Kind (β): the pseudonaturality cells of `η : P ⟶ P'` at the slot, as a slot-generic cell from the context
`P.map Z ≫ η.app Y` to the context `η.app X ≫ P'.map Z`. -/
@[simps]
def SlotCellR.ofStrongTrans {P P' : B ⥤ᵖ C} (η : P ⟶ P') (X : B) :
    SlotCellR ((SlotContextR.mapCtx P X).postcompose (SlotPrefix.ofStrongTrans η))
      ((SlotContextR.mapCtx P' X).precompose (η.app X)) where
  app Z := (η.naturality Z).hom
  compat Z₁ Z₂ := strongTrans_slot_compatR η Z₁ Z₂

/-- Kind (γ): the composition constraint `G.mapComp g (ctx Z) : G.map (g ≫ ctx Z) ⟶ G.map g ≫ G.map (ctx Z)` of a
pseudofunctor `G` at a fixed prefix `g` and the slot is compatible with the suffix assemblies (the hexagon axiom
`map₂_associator` and the whiskering axiom `map₂_whisker_left` of `G`). -/
theorem mapComp_slot_compatR (F : SlotContextR obj map X Q) (G : C ⥤ᵖ D) (g : Q' ⟶ Q) {M Y : B}
    (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((F.precompose g).mapThrough G).assembly Z₁ Z₂).hom ≫ (G.mapComp g (F.ctx (Z₁ ≫ Z₂))).hom =
      (G.mapComp g (F.ctx Z₁)).hom ▷ G.map (map Z₂) ≫
        (((F.mapThrough G).precompose (G.map g)).assembly Z₁ Z₂).hom := by
  simp only [SlotContextR.mapThrough, SlotContextR.precompose, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc]
  simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator,
    whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- Kind (γ): `G.mapComp g (ctx Z)` as a slot-generic cell. -/
@[simps]
def SlotCellR.mapComp (F : SlotContextR obj map X Q) (G : C ⥤ᵖ D) (g : Q' ⟶ Q) :
    SlotCellR ((F.precompose g).mapThrough G) ((F.mapThrough G).precompose (G.map g)) where
  app Z := (G.mapComp g (F.ctx Z)).hom
  compat Z₁ Z₂ := mapComp_slot_compatR F G g Z₁ Z₂

/-- Kind (δ): the associator `g ≫ (ctx Z ≫ η.app Y) ⟶ (g ≫ ctx Z) ≫ η.app Y` exchanging a fixed prefix and a
pseudonatural suffix around the slot, as a slot-generic cell (coherence). -/
@[simps]
def SlotCellR.assoc (F : SlotContextR obj map X Q) (g : Q' ⟶ Q) (η : SlotSuffix obj map obj' map') :
    SlotCellR ((F.postcompose η).precompose g) ((F.precompose g).postcompose η) where
  app Z := (α_ g (F.ctx Z) (η.app _)).inv
  compat Z₁ Z₂ := by
    simp only [SlotContextR.precompose, SlotContextR.postcompose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    bicategory

/-- Kind (δ): two fixed prefixes re-associated, `g ≫ (h ≫ ctx Z)` to `(g ≫ h) ≫ ctx Z`. -/
@[simps]
def SlotCellR.preAssoc (F : SlotContextR obj map X Q) (g : Q'' ⟶ Q') (h : Q' ⟶ Q) :
    SlotCellR ((F.precompose h).precompose g) (F.precompose (g ≫ h)) where
  app Z := (α_ g h (F.ctx Z)).inv
  compat Z₁ Z₂ := by
    simp only [SlotContextR.precompose, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
    bicategory

/-- Kind (δ): two pseudonatural suffixes re-associated, `(ctx Z ≫ η.app Y) ≫ η'.app Y` to
`ctx Z ≫ (η.app Y ≫ η'.app Y)` (the composite suffix `SlotSuffix.comp`). -/
@[simps]
def SlotCellR.postAssoc (F : SlotContextR obj map X Q) (η : SlotSuffix obj map obj' map')
    (η' : SlotSuffix obj' map' obj'' map'') :
    SlotCellR ((F.postcompose η).postcompose η') (F.postcompose (η.comp η')) where
  app Z := (α_ (F.ctx Z) (η.app _) (η'.app _)).hom
  compat Z₁ Z₂ := by
    simp only [SlotContextR.postcompose, SlotSuffix.comp, compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
    bicategory

end KindsR

end ContextsR

section ProdR

variable {B : Type u} [Bicategory.{w, v} B]

/-- The slot paired with a fixed 1-cell `K : W ⟶ W'` in `B × B`, first component: `Z ↦ Z ×ₘ K`, target action
`Y ↦ (Y, W')`, assembly `(Z₁ ×ₘ K) ≫ (Z₂ ×ₘ 𝟙 W') = (Z₁ ≫ Z₂) ×ₘ (K ≫ 𝟙 W') ≅ (Z₁ ≫ Z₂) ×ₘ K` by `r°_K`; its image
under `⊗` is `tensorRightCtx K X` definitionally. -/
abbrev SlotContextR.prodCtx {W W' : B} (K : W ⟶ W') (X : B) :
    SlotContextR (fun Y : B => ((Y, W') : B × B)) (fun f => f ×ₘ 𝟙 W') X (X, W) where
  ctx Z := Z ×ₘ K
  assembly Z₁ Z₂ := Iso.prod (Iso.refl (Z₁ ≫ Z₂)) (ρ_ K)

/-- The slot paired with a fixed 1-cell `K : W ⟶ W'` in `B × B`, second component: `Z ↦ K ×ₘ Z`; its image under
`⊗` is `tensorLeftCtx K X` definitionally. -/
abbrev SlotContextR.prodCtx' {W W' : B} (K : W ⟶ W') (X : B) :
    SlotContextR (fun Y : B => ((W', Y) : B × B)) (fun f => 𝟙 W' ×ₘ f) X (W, X) where
  ctx Z := K ×ₘ Z
  assembly Z₁ Z₂ := Iso.prod (ρ_ K) (Iso.refl (Z₁ ≫ Z₂))

/-- `(l°_Z, r°_K) : (𝟙 X ×ₘ K) ≫ (Z ×ₘ 𝟙 W') ⟶ Z ×ₘ K` in `B × B`, slot-generic (kind (δ)); its image under `⊗`
is the second cell of `unitBlockMerge Z K`. -/
@[simps]
def prodUnitorCellR {W W' : B} (K : W ⟶ W') (X : B) :
    SlotCellR ((SlotContextR.prodCtx (𝟙 W') X).precompose (𝟙 X ×ₘ K)) (SlotContextR.prodCtx K X) where
  app Z := (λ_ Z).hom ×ₘ (ρ_ K).hom
  compat Z₁ Z₂ := by
    apply Prod.ext <;> simp [SlotContextR.precompose, SlotContextR.prodCtx]

/-- `(r°_K, l°_Z) : (K ×ₘ 𝟙 X) ≫ (𝟙 W' ×ₘ Z) ⟶ K ×ₘ Z` in `B × B`, slot-generic; its image under `⊗` is the second
cell of `blockUnitMerge K Z`. -/
@[simps]
def prodUnitorCellR' {W W' : B} (K : W ⟶ W') (X : B) :
    SlotCellR ((SlotContextR.prodCtx' (𝟙 W') X).precompose (K ×ₘ 𝟙 X)) (SlotContextR.prodCtx' K X) where
  app Z := (ρ_ K).hom ×ₘ (λ_ Z).hom
  compat Z₁ Z₂ := by
    apply Prod.ext <;> simp [SlotContextR.precompose, SlotContextR.prodCtx']

variable [MonoidalBicategoryStruct B]

/-- `unitBlockMerge Z K : (𝟙 X ⊗ₘ K) ≫ (Z ⊗ₘ 𝟙 W') ⟶ Z ⊗ₘ K` (slot in the FIRST factor) as a slot-generic cell:
the inverse composition constraint `SlotCellR.mapComp` of `⊗` and the unitors `prodUnitorCellR` through `⊗`. -/
def unitBlockMergeSlotCellR {W W' : B} (K : W ⟶ W') (X : B) :
    SlotCellR ((SlotContextR.tensorRightCtx (𝟙 W') X).precompose (𝟙 X ⊗ₘ K)) (SlotContextR.tensorRightCtx K X) :=
  ((SlotCellR.mapComp (SlotContextR.prodCtx (𝟙 W') X) (tensorFun B) (𝟙 X ×ₘ K)).invOfIso
      (fun Z => (tensorFun B).mapComp (𝟙 X ×ₘ K) (Z ×ₘ 𝟙 W')) (fun _ => rfl)).comp
    ((prodUnitorCellR K X).mapThrough (tensorFun B))

/-- `blockUnitMerge K Z : (K ⊗ₘ 𝟙 X) ≫ (𝟙 W' ⊗ₘ Z) ⟶ K ⊗ₘ Z` (slot in the SECOND factor) as a slot-generic cell. -/
def blockUnitMergeSlotCellR {W W' : B} (K : W ⟶ W') (X : B) :
    SlotCellR ((SlotContextR.tensorLeftCtx (𝟙 W') X).precompose (K ⊗ₘ 𝟙 X)) (SlotContextR.tensorLeftCtx K X) :=
  ((SlotCellR.mapComp (SlotContextR.prodCtx' (𝟙 W') X) (tensorFun B) (K ×ₘ 𝟙 X)).invOfIso
      (fun Z => (tensorFun B).mapComp (K ×ₘ 𝟙 X) (𝟙 W' ×ₘ Z)) (fun _ => rfl)).comp
    ((prodUnitorCellR' K X).mapThrough (tensorFun B))

end ProdR

section MonoidalR

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

theorem unitBlockMergeSlotCellR_app {W W' : B} (K : W ⟶ W') {X Y : B} (Z : X ⟶ Y) :
    (unitBlockMergeSlotCellR K X).app Z = (unitBlockMerge Z K).hom := rfl

theorem blockUnitMergeSlotCellR_app {W W' : B} (K : W ⟶ W') {X Y : B} (Z : X ⟶ Y) :
    (blockUnitMergeSlotCellR K X).app Z = (blockUnitMerge K Z).hom := rfl

/-- The suffix `R_Y : Y ⊗ I ⟶ Y` (`runit`) with the pseudonaturality cells `runitNat f` (the components and
squares of `(runitEquiv B).hom`). -/
abbrev runitSuffix :
    SlotSuffix (fun Y : B => Y ⊗ unitObj B) (fun f => f ⊗ₘ 𝟙 (unitObj B)) (fun Y => Y) (fun f => f) :=
  SlotPrefix.ofStrongTrans (runitEquiv B).hom

/-- The suffix `L_Y : I ⊗ Y ⟶ Y` (`lunit`) with the pseudonaturality cells `lunitNat f`. -/
abbrev lunitSuffix :
    SlotSuffix (fun Y : B => unitObj B ⊗ Y) (fun f => 𝟙 (unitObj B) ⊗ₘ f) (fun Y => Y) (fun f => f) :=
  SlotPrefix.ofStrongTrans (lunitEquiv B).hom

/-- The context `Z ↦ (𝟭 B).map Z` of the identity pseudofunctor against the bare slot, after a fixed prefix `g`:
the same words, the assemblies `(Iso.refl _).symm` and `Iso.refl _`. -/
@[simps]
def idCtxR (X : B) {Q : B} (g : Q ⟶ X) :
    SlotCellR ((SlotContextR.mapCtx (Pseudofunctor.id B) X).precompose g) ((SlotContextR.hole X).precompose g) where
  app Z := 𝟙 _
  compat Z₁ Z₂ := by
    simp only [SlotContextR.mapCtx, SlotContextR.hole, SlotContextR.precompose, Iso.trans_hom,
      Pseudofunctor.id_mapComp, whiskerLeftIso_hom]
    erw [Iso.refl_symm, Iso.refl_hom, whiskerLeft_id, Category.comp_id, Category.comp_id, id_whiskerRight,
      Category.id_comp]
    erw [whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
    rfl

/-- The context `Z ↦ (− ⊗ I).map Z` of the pseudofunctor `rightUnitSource` against `tensorRightCtx (𝟙 I)`: the same
words, assemblies differing by `tensorRight_mapComp`'s `λ_ (𝟙 I)` against `ρ_ (𝟙 I)` (`unitors_equal`). -/
@[simps]
def rightUnitCtxR (X : B) :
    SlotCellR (SlotContextR.tensorRightCtx (𝟙 (unitObj B)) X)
      (SlotContextR.mapCtx (rightUnitSource B (tensorFun B) (unitObj B)) X) where
  app Z := 𝟙 _
  compat Z₁ Z₂ := by
    simp only [SlotContextR.mapCtx, SlotContextR.tensorRightCtx, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [tensorRight_mapComp_inv]
    rw [← unitors_equal]
    erw [Category.comp_id, id_whiskerRight, Category.id_comp]

/-- The context `Z ↦ (I ⊗ −).map Z` of the pseudofunctor `leftUnitSource` against `tensorLeftCtx (𝟙 I)`. -/
@[simps]
def leftUnitCtxR (X : B) :
    SlotCellR (SlotContextR.tensorLeftCtx (𝟙 (unitObj B)) X)
      (SlotContextR.mapCtx (leftUnitSource B (tensorFun B) (unitObj B)) X) where
  app Z := 𝟙 _
  compat Z₁ Z₂ := by
    simp only [SlotContextR.mapCtx, SlotContextR.tensorLeftCtx, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [tensorLeft_mapComp_inv]
    rw [← unitors_equal]
    erw [Category.comp_id, id_whiskerRight, Category.id_comp]

/-- `R_{(Z)} : (Z ⊗ U_I) ⊙ R_Y ⟶ R_X ⊙ Z` as a slot-generic cell between the explicit contexts
`(tensorRightCtx (𝟙 I) X).postcompose runitSuffix` and `(hole X).precompose (runit X)`: the library's pseudonaturality
cell `SlotCellR.ofStrongTrans (runitEquiv B).hom` with the context conversions `rightUnitCtxR`, `idCtxR`. -/
def runitNatCellR (X : B) :
    SlotCellR ((SlotContextR.tensorRightCtx (𝟙 (unitObj B)) X).postcompose runitSuffix)
      ((SlotContextR.hole X).precompose (runit X)) :=
  ((rightUnitCtxR X).postcompose runitSuffix).comp <|
    (SlotCellR.ofStrongTrans (runitEquiv B).hom X).comp (idCtxR X (runit X))

/-- `L_{(Z)} : (U_I ⊗ Z) ⊙ L_Y ⟶ L_X ⊙ Z` as a slot-generic cell between the explicit contexts. -/
def lunitNatCellR (X : B) :
    SlotCellR ((SlotContextR.tensorLeftCtx (𝟙 (unitObj B)) X).postcompose lunitSuffix)
      ((SlotContextR.hole X).precompose (lunit X)) :=
  ((leftUnitCtxR X).postcompose lunitSuffix).comp <|
    (SlotCellR.ofStrongTrans (lunitEquiv B).hom X).comp (idCtxR X (lunit X))

theorem runitNatCellR_app (X : B) {Y : B} (Z : X ⟶ Y) : (runitNatCellR X).app Z = (runitNat Z).hom := by
  dsimp only [runitNatCellR, SlotCellR.comp, SlotCellR.postcompose, rightUnitCtxR, idCtxR, SlotCellR.ofStrongTrans]
  erw [id_whiskerRight, Category.id_comp, Category.comp_id]

theorem lunitNatCellR_app (X : B) {Y : B} (Z : X ⟶ Y) : (lunitNatCellR X).app Z = (lunitNat Z).hom := by
  dsimp only [lunitNatCellR, SlotCellR.comp, SlotCellR.postcompose, leftUnitCtxR, idCtxR, SlotCellR.ofStrongTrans]
  erw [id_whiskerRight, Category.id_comp, Category.comp_id]

end MonoidalR

section ClosedR

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A closed suffix-slot frame: a family of 1-cells `I ⟶ I` with a slot `Z : X ⟶ Y` and a variable suffix
`Λ' : obj Y ⟶ P`, with assembly isomorphisms `word Z₁ (map Z₂ ≫ Λ') ≅ word (Z₁ ≫ Z₂) Λ'` (the original frame, in
which `Z₂` is a factor of the suffix, against the frame at `Z₁ ⊙ Z₂`). -/
structure ClosedSlotFrameR (P : B) (obj : B → B) (map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y'))
    (X : B) where
  /-- The closed word with `Z` in the slot and the variable suffix `Λ' : obj Y ⟶ P`. -/
  word : ∀ {Y : B}, (X ⟶ Y) → (obj Y ⟶ P) → (unitObj B ⟶ unitObj B)
  /-- The assembly at a composite slot: the suffix at `Z₁` is `map Z₂ ≫ Λ'`. -/
  assembly : ∀ {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) (Λ' : obj Y ⟶ P),
    word Z₁ (map Z₂ ≫ Λ') ≅ word (Z₁ ≫ Z₂) Λ'

namespace ClosedSlotFrameR

variable {P : B} {obj : B → B} {map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y')} {X : B}

/-- The closed frame `ctx Z ≫ Λ'` of a suffix-slot context, with assembly `a°⁻¹ ; (assembly ▷ Λ')`. -/
abbrev ofContext (F : SlotContextR obj map X (unitObj B)) : ClosedSlotFrameR (unitObj B) obj map X where
  word Z Λ' := F.ctx Z ≫ Λ'
  assembly Z₁ Z₂ Λ' := (α_ (F.ctx Z₁) (map Z₂) Λ').symm ≪≫ whiskerRightIso (F.assembly Z₁ Z₂) Λ'

end ClosedSlotFrameR

/-- A slot-generic cell between closed suffix-slot frames: a family `app Z Λ' : F.word Z Λ' ⟶ G.word Z Λ'`
compatible with the assemblies, `F.assembly Z₁ Z₂ Λ' ≫ app (Z₁ ≫ Z₂) Λ' = app Z₁ (map Z₂ ≫ Λ') ≫ G.assembly Z₁ Z₂ Λ'`. -/
structure ClosedSlotCellR {P : B} {obj : B → B} {map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y')} {X : B}
    (F G : ClosedSlotFrameR P obj map X) where
  /-- The cell at the slot content `Z` and the suffix `Λ'`. -/
  app : ∀ {Y : B} (Z : X ⟶ Y) (Λ' : obj Y ⟶ P), F.word Z Λ' ⟶ G.word Z Λ'
  /-- Compatibility with the assemblies. -/
  compat : ∀ {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) (Λ' : obj Y ⟶ P),
    (F.assembly Z₁ Z₂ Λ').hom ≫ app (Z₁ ≫ Z₂) Λ' = app Z₁ (map Z₂ ≫ Λ') ≫ (G.assembly Z₁ Z₂ Λ').hom

namespace ClosedSlotCellR

variable {P : B} {obj : B → B} {map : ∀ {Y Y' : B}, (Y ⟶ Y') → (obj Y ⟶ obj Y')} {X : B}

/-- The identity cell. -/
@[simps]
def id (F : ClosedSlotFrameR P obj map X) : ClosedSlotCellR F F where
  app _ _ := 𝟙 _
  compat _ _ _ := by simp

/-- The composite of two slot-generic cells on closed frames. -/
@[simps]
def comp {F G H : ClosedSlotFrameR P obj map X} (ψ : ClosedSlotCellR F G) (φ : ClosedSlotCellR G H) :
    ClosedSlotCellR F H where
  app Z Λ' := ψ.app Z Λ' ≫ φ.app Z Λ'
  compat Z₁ Z₂ Λ' := by rw [← Category.assoc, ψ.compat, Category.assoc, φ.compat, Category.assoc]

/-- The inverse of a slot-generic cell on closed frames whose components are the `hom`s of isomorphisms. -/
@[simps]
def invOfIso {F G : ClosedSlotFrameR P obj map X} (ψ : ClosedSlotCellR F G)
    (e : ∀ {Y : B} (Z : X ⟶ Y) (Λ' : obj Y ⟶ P), F.word Z Λ' ≅ G.word Z Λ')
    (he : ∀ {Y : B} (Z : X ⟶ Y) (Λ' : obj Y ⟶ P), ψ.app Z Λ' = (e Z Λ').hom) : ClosedSlotCellR G F where
  app Z Λ' := (e Z Λ').inv
  compat Z₁ Z₂ Λ' := by
    have h := ψ.compat Z₁ Z₂ Λ'
    simp only [he] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- A slot-generic cell at the top level of the word, whiskered by the suffix `Λ'`. -/
@[simps]
def ofSlotCell {F G : SlotContextR obj map X (unitObj B)} (ψ : SlotCellR F G) :
    ClosedSlotCellR (.ofContext F) (.ofContext G) where
  app Z Λ' := ψ.app Z ▷ Λ'
  compat Z₁ Z₂ Λ' := by
    simp only [ClosedSlotFrameR.ofContext, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
    rw [← comp_whiskerRight, ψ.compat, comp_whiskerRight, associator_inv_naturality_left_assoc]

end ClosedSlotCellR

end ClosedR

section BraidR

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

open Cattrace.BraidedMonoidalBicategory

/-- Kind (β), the braiding at `(K, Z)` with the slot's target varying: `b_{(K,Z)} : (K ⊗ₘ Z) ≫ b_{W',Y} ⟶ b_{W,X} ≫
(Z ⊗ₘ K)` is compatible with the suffix assemblies. PROOF: `(K, Z₁ ≫ Z₂) = (K, Z₁) ≫ (𝟙 W', Z₂)` in `B × B` up to
`r°_K`; the composition axiom of `b` (`braidNat_comp_hom'`) writes `b_{(K,Z₁ ≫ Z₂)}` as the pasting of `b_{(K,Z₁)}`
and `b_{(𝟙 W',Z₂)} = braidNat (𝟙 W') Z₂` (the pseudonaturality of the suffix `braidLeftPrefix W'`) through the
tensorators (the assemblies of `tensorLeftCtx`, `tensorRightCtx`), and `r°_K` enters by the naturality of `b` in
2-cells (`braidNat_natural`). -/
theorem braidNat_slot_compatR {W W' : B} (K : W ⟶ W') {X : B} {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (((SlotContextR.tensorLeftCtx K X).postcompose (braidLeftPrefix W')).assembly Z₁ Z₂).hom ≫
        (braidNat K (Z₁ ≫ Z₂)).hom =
      (braidNat K Z₁).hom ▷ (Z₂ ⊗ₘ 𝟙 W') ≫
        (((SlotContextR.tensorRightCtx K X).precompose (braid W X)).assembly Z₁ Z₂).hom := by
  simp only [SlotContextR.tensorLeftCtx, SlotContextR.tensorRightCtx, SlotContextR.postcompose,
    SlotContextR.precompose, braidLeftPrefix, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [braidNat_natural, braidNat_comp_hom']
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    Iso.hom_inv_id_assoc]

/-- Kind (β), the braiding at `(K, Z)` as a slot-generic cell: from `(K ⊗ₘ Z) ≫ b_{W',Y}` to `b_{W,X} ≫ (Z ⊗ₘ K)`. -/
@[simps]
def braidSlotCellR {W W' : B} (K : W ⟶ W') (X : B) :
    SlotCellR ((SlotContextR.tensorLeftCtx K X).postcompose (braidLeftPrefix W'))
      ((SlotContextR.tensorRightCtx K X).precompose (braid W X)) where
  app Z := (braidNat K Z).hom
  compat Z₁ Z₂ := braidNat_slot_compatR K Z₁ Z₂

end BraidR

section ClaimR

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The node's frame `𝔚'(Z) = Pre ⊙ (Z ⊗ K) ⊙ R_Y` (without the variable suffix `Λ'`, which `ClosedSlotFrameR.ofContext`
adds): a fixed prefix `Pre : I ⟶ X ⊗ W`, the slot under the strands of `K : W ⟶ I`, followed by `R_Y`. -/
abbrev slotFrameWR {W : B} (K : W ⟶ unitObj B) {X : B} (Pre : unitObj B ⟶ X ⊗ W) : TopContextR X (unitObj B) :=
  ((SlotContextR.tensorRightCtx K X).postcompose runitSuffix).precompose Pre

/-- The node's frame `𝔙'(Z) = Pre' ⊙ Z` (without `Λ'`): a fixed prefix followed by the bare slot. -/
abbrev slotFrameVR {X : B} (Pre' : unitObj B ⟶ X) : TopContextR X (unitObj B) :=
  (SlotContextR.hole X).precompose Pre'

/-- The assembly cell `u'_{Z₁,Z₂}` of the frame `𝔚'`: `Pre ⊙ (Z₁ ⊗ K) ⊙ R_M ⊙ Z₂ ≅ Pre ⊙ ((Z₁ ⊙ Z₂) ⊗ K) ⊙ R_Y`, the
pseudonaturality `R_{(Z₂)}` (inverted), the tensorator `χ⁻¹_{(Z₁,K),(Z₂,U_I)}` and `1 ⊗ r°_K`, with the associators. -/
abbrev slotAssemblyWR {W : B} (K : W ⟶ unitObj B) {X : B} (Pre : unitObj B ⟶ X ⊗ W) {M Y : B}
    (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) :
    (Pre ≫ ((Z₁ ⊗ₘ K) ≫ runit M)) ≫ Z₂ ≅ Pre ≫ (((Z₁ ≫ Z₂) ⊗ₘ K) ≫ runit Y) :=
  (slotFrameWR K Pre).assembly Z₁ Z₂

/-- A slot-generic composite `Ψ'_Z : 𝔚'(Z) ⊙ Λ' ⇒ 𝔙'(Z) ⊙ Λ'` on the closed suffix-slot frames of `𝔚' = slotFrameWR K Pre`
and `𝔙' = slotFrameVR Pre'`. -/
abbrev slotGenericCompositeR {W : B} (K : W ⟶ unitObj B) {X : B} (Pre : unitObj B ⟶ X ⊗ W)
    (Pre' : unitObj B ⟶ X) : Type _ :=
  ClosedSlotCellR (ClosedSlotFrameR.ofContext (slotFrameWR K Pre)) (ClosedSlotFrameR.ofContext (slotFrameVR Pre'))

/-- The original reading `Ψ'^{(2)}_{Z₁}`: the cells of `Ψ'` read at the slot content `Z₁` with `Z₂` a passive factor
of the suffix (`Ψ'.app Z₁ (Z₂ ≫ Λ')`), with the bracketings of the node (the associators of `B`). -/
def slotOriginalReadingR {W : B} {K : W ⟶ unitObj B} {X : B} {Pre : unitObj B ⟶ X ⊗ W} {Pre' : unitObj B ⟶ X}
    (Ψ : slotGenericCompositeR K Pre Pre') {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y) (Λ' : Y ⟶ unitObj B) :
    (Pre ≫ ((Z₁ ⊗ₘ K) ≫ runit M)) ≫ Z₂ ≫ Λ' ⟶ (Pre' ≫ (Z₁ ≫ Z₂)) ≫ Λ' :=
  Ψ.app Z₁ (Z₂ ≫ Λ') ≫ (α_ (Pre' ≫ Z₁) Z₂ Λ').inv ≫ (α_ Pre' Z₁ Z₂).hom ▷ Λ'

/-- DAG node `lem_slot_generic_cells_decompose_suffix`, CLAIM (the slot-generic cells at a composite decompose, suffix
slot): for every slot-generic composite `Ψ'` on the frames `𝔚'`, `𝔙'` and every `Z₁ : X ⟶ M`, `Z₂ : M ⟶ Y`,
`Λ' : Y ⟶ I`, `(u'_{Z₁,Z₂} ▷ Λ') ; Ψ'_{Z₁ ⊙ Z₂} = Ψ'^{(2)}_{Z₁}` as 2-cells of `B(I, I)`: the slot-generic cells taken
at the composite `Z₁ ⊙ Z₂` equal the original cells at `Z₁` followed by the cells at `Z₂`, which are exactly those of
the assembly `u'_{Z₁,Z₂}`. **Proof**: the compatibility `Ψ'.compat Z₁ Z₂ Λ'` of the closed cell, whose assemblies
are `a°⁻¹ ; (u' ▷ Λ')` and `a°⁻¹ ; (a ▷ Λ')`, rearranged (the mirror of `slotGenericCells_decompose`). ∎ -/
theorem slotGenericCellsR_decompose {W : B} {K : W ⟶ unitObj B} {X : B} {Pre : unitObj B ⟶ X ⊗ W}
    {Pre' : unitObj B ⟶ X} (Ψ : slotGenericCompositeR K Pre Pre') {M Y : B} (Z₁ : X ⟶ M) (Z₂ : M ⟶ Y)
    (Λ' : Y ⟶ unitObj B) :
    (α_ (Pre ≫ ((Z₁ ⊗ₘ K) ≫ runit M)) Z₂ Λ').inv ≫ (slotAssemblyWR K Pre Z₁ Z₂).hom ▷ Λ' ≫
        Ψ.app (Z₁ ≫ Z₂) Λ' =
      slotOriginalReadingR Ψ Z₁ Z₂ Λ' := by
  have h := Ψ.compat Z₁ Z₂ Λ'
  simp only [ClosedSlotFrameR.ofContext, slotFrameWR, slotFrameVR, SlotContextR.precompose, SlotContextR.postcompose,
    SlotContextR.hole, SlotContextR.tensorRightCtx, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, whiskerLeft_id, Category.comp_id, comp_whiskerRight, Category.assoc] at h
  simp only [slotOriginalReadingR, slotAssemblyWR, slotFrameWR, SlotContextR.precompose, SlotContextR.postcompose,
    SlotContextR.tensorRightCtx, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  erw [h]

end ClaimR

end Cattrace.MonoidalBicategory
