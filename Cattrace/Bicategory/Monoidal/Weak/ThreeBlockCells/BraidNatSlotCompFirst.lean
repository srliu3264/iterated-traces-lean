import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp

/-!
# The braiding at a two-letter word whose FIRST letter is opened (S2 bricks, first-slot forms)

DAG node `lem_braidnat_slot_comp_first_kit` (G1, hand SU; extracted 2026-11-14 from the proof module of
`lem_three_block_swaps_transport_bot_upper`, `Weak/ShadowThreeBlockSwapsComposeUpper/TransportBot.lean`, at the lead's and G4's
request, so that the lower (B) and the upper (B°) transports cite it). The FIRST-slot companion of G4 hand TB's
`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp` (`lem_three_block_s2_cells`), which has the SECOND-slot forms:
there the two-letter word `(f₁ ⊗ g) ⊙ (f₂ ⊗ k)` is opened in its second slot (`braidNat_two_open_five`, `botOpenGen_hom`, `fiveLetterNat`,
the reoriented bricks `braidNat_unitBlockMerge_split/_merge`, `braidNat_compTensorLeftId_merge/_split`, `braidNat_tensorIdCompLeft_split`,
`braidNat_tensorLeftComp_split`); here it is opened in its FIRST slot. Over a braided monoidal bicategory in the fully weak sense
(`BraidedMonoidalBicategoryStructWeak`, `coord/changes/weak_classes.md`):

* the six first-slot reoriented bricks `braidNat_blockUnitMerge_split/_merge`, `braidNat_compTensorRightId_merge/_split`,
  `braidNat_tensorIdCompRight_split`, `braidNat_tensorRightComp_split` and `braidNat_blockInterchange_hom'` — TB's first-slot bricks
  `braidNat_blockUnitMerge_hom`, `braidNat_compTensorRightId_hom`, `braidNat_tensorIdCompRight_hom`, `braidNat_tensorRightComp_hom`,
  `braidNat_blockInterchange_hom` solved for the other orientation of the tensorator cell (`.inv` on the braiding's source side);
* `topOpenGen_hom`: TB's `topOpenGen` as the plain chain of its eighteen cells (the mirror of `botOpenGen_hom`);
* `fiveLetterNatFirst`, the braiding's cells at the five letters of the opened first-slot word pasted right-nested (`squarePaste`), and
  the lemma `braidNat_two_open_five_first(_inv)`: `squarePaste (braidNat f₁ g) (braidNat f₂ k)` followed by `topOpenGen` under the
  braiding equals `botOpenGen` over the braiding followed by `fiveLetterNatFirst` — eighteen stages (private), each a first-slot brick
  lifted to the pasting by `squarePaste_conjFirst` / `squarePaste_conjSecond` / `squarePaste_nest_hom(')` of `BraidNatSlotComp`, with
  `θ` crossing the braiding by `braidNat_natural` (`lem_braiding_naturality_2cell_natural`).

Used by the opening halves of the mirrored transports `stbsm_transportBot_open_weak` (`…SwapsComposeUpper/TransportBot`, (A°)) and
`stbsm_transportTop_weak` (`TransportTop`, (B°)), and by the lower (B) `stbs_transportB_weak` (`Weak/ShadowThreeBlockSwapsCompose/TransportTop`).
Conventions as in `BraidNatSlotComp`: `f ≫ g` is the node's `f ⊙ g`, `X ⊗ Y`, `f ⊗ₘ g`, `b = braid`, `U = 𝟙`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section TwoLetterOpenedFirst

/-! ### The braiding at a two-letter word whose FIRST letter is opened

The mirror of `braidNat_two_open_five` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`, G4 hand TB): there the
second slot's letters `g ⊙ k` of the two-letter word `(f₁ ⊗ g) ⊙ (f₂ ⊗ k)` are opened by `θ`; here the FIRST slot's letters `f₁ ⊙ f₂` are,
by `θ : f₁ ⊙ f₂ ≅ v₁ ⊙ v₂ ⊙ v₃ ⊙ v₄ ⊙ v₅`. The two distributions are the SAME generic cells with the slot roles exchanged — before the
braiding `botOpenGen g k f₁ f₂ v θ : (f₁ ⊗ g) ⊙ (f₂ ⊗ k) ≅ (v₁ ⊗ U_Y) ⊙ (v₂ ⊗ g) ⊙ (v₃ ⊗ k) ⊙ (v₄ ⊗ U_{Y''}) ⊙ (v₅ ⊗ U_{Y''})` (the cells of
the mirrored top opening `omegaTopOpenMirror`) and after it `topOpenGen g k f₁ f₂ v θ : (g ⊗ f₁) ⊙ (k ⊗ f₂) ≅ (U_Y ⊗ v₁) ⊙ (g ⊗ v₂) ⊙ (k ⊗ v₃) ⊙
(U_{Y''} ⊗ v₄) ⊙ (U_{Y''} ⊗ v₅)` (the cells of `omegaBotOpenMirror`) — but the braiding's letter cells are those with the opened letters in the
first slot (`fiveLetterNatFirst`), so the lemma is new: each of its eighteen stages uses the first-slot brick where TB's uses the second-slot
one (`braidNat_tensorIdCompRight_hom`, `braidNat_compTensorRightId_hom`, `braidNat_tensorRightComp_hom`, `braidNat_blockUnitMerge_hom`,
`braidNat_blockInterchange_hom` of that module, reoriented below), and the nestings of `squarePaste` are mirrored. The content of the
opening half of the mirrored transports ((A°): `stbsm_transportBot_open_weak` of
`Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsComposeUpper.TransportBot`, with `(f₁, f₂, g, k) = (C'_S, 1_{S'} ⊗ G, C'_R, 1_{R'} ⊗ M)`,
`θ = innerOpenMirror dS dP N Q`; (B°): `stbsm_transportTop_weak` of `TransportTop`, and the lower (B) through its own instance). -/

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section ReorientedFirst

variable {X X' Y Y' Y'' : B}

/-- Mirror of `braidNat_unitBlockMerge_split`: the merge `blockUnitMerge` of the first letter's passive block absorbed. -/
theorem braidNat_blockUnitMerge_split (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom ≫ braid X Y ◁ (unitBlockMerge g f).inv =
      (blockUnitMerge f g).inv ▷ braid X' Y' ≫ (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom := by
  rw [braidNat_blockUnitMerge_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- Mirror of `braidNat_unitBlockMerge_merge`. -/
theorem braidNat_blockUnitMerge_merge (f : X ⟶ X') (g : Y ⟶ Y') :
    (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom ≫ braid X Y ◁ (unitBlockMerge g f).hom =
      (blockUnitMerge f g).hom ▷ braid X' Y' ≫ (braidNat f g).hom := by
  rw [braidNat_blockUnitMerge_hom]; simp only [hom_inv_whiskerRight_assoc]

/-- Mirror of `braidNat_compTensorLeftId_merge`: the composite `g ⊙ h` in the FIRST slot. -/
theorem braidNat_compTensorRightId_merge (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (squarePaste (braidNat g f) (braidNat h (𝟙 X'))).hom ≫ braid Y X ◁ (compTensorLeftId f g h).hom =
      (compTensorRightId f g h).hom ▷ braid Y'' X' ≫ (braidNat (g ≫ h) f).hom := by
  rw [braidNat_compTensorRightId_hom]; simp only [hom_inv_whiskerRight_assoc]

/-- Mirror of `braidNat_tensorIdCompLeft_split`. -/
theorem braidNat_tensorIdCompRight_split (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat (g ≫ h) f).hom ≫ braid Y X ◁ (tensorIdCompLeft f g h).inv =
      (tensorIdCompRight f g h).inv ▷ braid Y'' X' ≫ (squarePaste (braidNat g (𝟙 X)) (braidNat h f)).hom := by
  rw [braidNat_tensorIdCompRight_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- Mirror of `braidNat_compTensorLeftId_split`. -/
theorem braidNat_compTensorRightId_split (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat (g ≫ h) f).hom ≫ braid Y X ◁ (compTensorLeftId f g h).inv =
      (compTensorRightId f g h).inv ▷ braid Y'' X' ≫ (squarePaste (braidNat g f) (braidNat h (𝟙 X'))).hom := by
  rw [braidNat_compTensorRightId_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- Mirror of `braidNat_tensorLeftComp_split`. -/
theorem braidNat_tensorRightComp_split (X : B) (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (braidNat (g ≫ h) (𝟙 X)).hom ≫ braid Y X ◁ (tensorLeftComp X g h).inv =
      (tensorRightComp g h X).inv ▷ braid Y'' X ≫ (squarePaste (braidNat g (𝟙 X)) (braidNat h (𝟙 X))).hom := by
  rw [braidNat_tensorRightComp_hom]; simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]

/-- `braidNat_blockInterchange_hom` solved the other way: the passive block `g` of the SECOND slot carried before the first slot's letter `f`. -/
theorem braidNat_blockInterchange_hom' (f : X ⟶ X') (g : Y ⟶ Y') :
    (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom ≫ braid X Y ◁ (blockInterchange g f).hom =
      (blockInterchange f g).inv ▷ braid X' Y' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom := by
  have E := braidNat_blockInterchange_hom f g
  calc (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom ≫ braid X Y ◁ (blockInterchange g f).hom
      = ((blockInterchange f g).inv ▷ braid X' Y' ≫ (blockInterchange f g).hom ▷ braid X' Y') ≫
          (squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g)).hom ≫ braid X Y ◁ (blockInterchange g f).hom := by
        rw [inv_hom_whiskerRight, Category.id_comp]
    _ = (blockInterchange f g).inv ▷ braid X' Y' ≫
          ((squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom ≫ braid X Y ◁ (blockInterchange g f).inv) ≫
          braid X Y ◁ (blockInterchange g f).hom := by
        rw [Category.assoc, ← Category.assoc ((blockInterchange f g).hom ▷ braid X' Y'), E]
    _ = (blockInterchange f g).inv ▷ braid X' Y' ≫ (squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y'))).hom := by
        simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]

end ReorientedFirst

section TopOpenGenHom

variable {X X' X'' Y Y' Y'' Y₁ Y₂ Y₃ Y₄ : B} (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y'')
  (w₁ : Y ⟶ Y₁) (w₂ : Y₁ ⟶ Y₂) (w₃ : Y₂ ⟶ Y₃) (w₄ : Y₃ ⟶ Y₄) (w₅ : Y₄ ⟶ Y'')
  (θ : g ≫ k ≅ w₁ ≫ w₂ ≫ w₃ ≫ w₄ ≫ w₅)

/-- `topOpenGen` as the plain chain of its eighteen cells (ten tensorator cells and eight associators of `⊙`); the mirror of
`botOpenGen_hom`, with TB's own letters. -/
theorem topOpenGen_hom :
    (topOpenGen f₁ f₂ g k w₁ w₂ w₃ w₄ w₅ θ).hom =
      (f₁ ⊗ₘ g) ◁ (unitBlockMerge f₂ k).inv ≫
        (α_ (f₁ ⊗ₘ g) (𝟙 X' ⊗ₘ k) (f₂ ⊗ₘ 𝟙 Y'')).inv ≫
        (compTensorLeftId f₁ g k).hom ▷ (f₂ ⊗ₘ 𝟙 Y'') ≫
        (tensorFun B).map₂ (𝟙 f₁ ×ₘ θ.hom) ▷ (f₂ ⊗ₘ 𝟙 Y'') ≫
        (tensorIdCompLeft f₁ w₁ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)).inv ▷ (f₂ ⊗ₘ 𝟙 Y'') ≫
        (α_ (𝟙 X ⊗ₘ w₁) (f₁ ⊗ₘ (w₂ ≫ w₃ ≫ w₄ ≫ w₅)) (f₂ ⊗ₘ 𝟙 Y'')).hom ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((compTensorLeftId f₁ w₂ (w₃ ≫ w₄ ≫ w₅)).inv ▷ (f₂ ⊗ₘ 𝟙 Y'')) ≫
        (𝟙 X ⊗ₘ w₁) ◁ (α_ (f₁ ⊗ₘ w₂) (𝟙 X' ⊗ₘ (w₃ ≫ w₄ ≫ w₅)) (f₂ ⊗ₘ 𝟙 Y'')).hom ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((tensorLeftComp X' w₃ (w₄ ≫ w₅)).inv ▷ (f₂ ⊗ₘ 𝟙 Y''))) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ (α_ (𝟙 X' ⊗ₘ w₃) (𝟙 X' ⊗ₘ (w₄ ≫ w₅)) (f₂ ⊗ₘ 𝟙 Y'')).hom) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ ((tensorLeftComp X' w₄ w₅).inv ▷ (f₂ ⊗ₘ 𝟙 Y'')))) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ (α_ (𝟙 X' ⊗ₘ w₄) (𝟙 X' ⊗ₘ w₅) (f₂ ⊗ₘ 𝟙 Y'')).hom)) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ ((𝟙 X' ⊗ₘ w₄) ◁ (blockInterchange f₂ w₅).hom))) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ (α_ (𝟙 X' ⊗ₘ w₄) (f₂ ⊗ₘ 𝟙 Y₄) (𝟙 X'' ⊗ₘ w₅)).inv)) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ ((blockInterchange f₂ w₄).hom ▷ (𝟙 X'' ⊗ₘ w₅)))) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((𝟙 X' ⊗ₘ w₃) ◁ (α_ (f₂ ⊗ₘ 𝟙 Y₃) (𝟙 X'' ⊗ₘ w₄) (𝟙 X'' ⊗ₘ w₅)).hom)) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ (α_ (𝟙 X' ⊗ₘ w₃) (f₂ ⊗ₘ 𝟙 Y₃) ((𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅))).inv) ≫
        (𝟙 X ⊗ₘ w₁) ◁ ((f₁ ⊗ₘ w₂) ◁ ((unitBlockMerge f₂ w₃).hom ▷ ((𝟙 X'' ⊗ₘ w₄) ≫ (𝟙 X'' ⊗ₘ w₅)))) := by
  simp only [topOpenGen, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

end TopOpenGenHom

section TwoLetterOpenedFirstProof

variable {X X' X'' Y Y' Y'' X₁ X₂ X₃ X₄ : B} (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y'')
  (v₁ : X ⟶ X₁) (v₂ : X₁ ⟶ X₂) (v₃ : X₂ ⟶ X₃) (v₄ : X₃ ⟶ X₄) (v₅ : X₄ ⟶ X'')
  (θ : f₁ ≫ f₂ ≅ v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅)

/-- The braiding's cells at the five letters of the opened FIRST-slot word, pasted (`squarePaste`, right-nested); the mirror of
`fiveLetterNat`. -/
def fiveLetterNatFirst :
    ((v₁ ⊗ₘ 𝟙 Y) ≫ (v₂ ⊗ₘ g) ≫ (v₃ ⊗ₘ k) ≫ (v₄ ⊗ₘ 𝟙 Y'') ≫ (v₅ ⊗ₘ 𝟙 Y'')) ≫ braid X'' Y'' ≅
      braid X Y ≫ ((𝟙 Y ⊗ₘ v₁) ≫ (g ⊗ₘ v₂) ≫ (k ⊗ₘ v₃) ≫ (𝟙 Y'' ⊗ₘ v₄) ≫ (𝟙 Y'' ⊗ₘ v₅)) :=
  squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ k)
    (squarePaste (braidNat v₄ (𝟙 Y'')) (braidNat v₅ (𝟙 Y'')))))

private theorem mstage1 :
    (squarePaste (braidNat f₁ g) (braidNat f₂ k)).hom ≫ braid X Y ◁ ((g ⊗ₘ f₁) ◁ (unitBlockMerge k f₂).inv) =
      ((f₁ ⊗ₘ g) ◁ (blockUnitMerge f₂ k).inv) ▷ braid X'' Y'' ≫ (squarePaste (braidNat f₁ g) (squarePaste (braidNat f₂ (𝟙 Y')) (braidNat (𝟙 X'') k))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (braidNat_blockUnitMerge_split f₂ k)

private theorem mstage2 :
    (squarePaste (braidNat f₁ g) (squarePaste (braidNat f₂ (𝟙 Y')) (braidNat (𝟙 X'') k))).hom ≫ braid X Y ◁ ((α_ (g ⊗ₘ f₁) (𝟙 Y' ⊗ₘ f₂) (k ⊗ₘ 𝟙 X'')).inv) =
      ((α_ (f₁ ⊗ₘ g) (f₂ ⊗ₘ 𝟙 Y') (𝟙 X'' ⊗ₘ k)).inv) ▷ braid X'' Y'' ≫ (squarePaste (squarePaste (braidNat f₁ g) (braidNat f₂ (𝟙 Y'))) (braidNat (𝟙 X'') k)).hom :=
  squarePaste_nest_hom _ _ _

private theorem mstage3 :
    (squarePaste (squarePaste (braidNat f₁ g) (braidNat f₂ (𝟙 Y'))) (braidNat (𝟙 X'') k)).hom ≫ braid X Y ◁ ((compTensorLeftId g f₁ f₂).hom ▷ (k ⊗ₘ 𝟙 X'')) =
      ((compTensorRightId g f₁ f₂).hom ▷ (𝟙 X'' ⊗ₘ k)) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (f₁ ≫ f₂) g) (braidNat (𝟙 X'') k)).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_compTensorRightId_merge g f₁ f₂)

private theorem mstage4 :
    (squarePaste (braidNat (f₁ ≫ f₂) g) (braidNat (𝟙 X'') k)).hom ≫ braid X Y ◁ ((tensorFun B).map₂ (𝟙 g ×ₘ θ.hom) ▷ (k ⊗ₘ 𝟙 X'')) =
      ((tensorFun B).map₂ (θ.hom ×ₘ 𝟙 g) ▷ (𝟙 X'' ⊗ₘ k)) ▷ braid X'' Y'' ≫ (squarePaste (braidNat (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅) g) (braidNat (𝟙 X'') k)).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_natural θ.hom (𝟙 g)).symm

private theorem mstage5 :
    (squarePaste (braidNat (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅) g) (braidNat (𝟙 X'') k)).hom ≫ braid X Y ◁ ((tensorIdCompLeft g v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv ▷ (k ⊗ₘ 𝟙 X'')) =
      ((tensorIdCompRight g v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv ▷ (𝟙 X'' ⊗ₘ k)) ▷ braid X'' Y'' ≫ (squarePaste (squarePaste (braidNat v₁ (𝟙 Y)) (braidNat (v₂ ≫ v₃ ≫ v₄ ≫ v₅) g)) (braidNat (𝟙 X'') k)).hom :=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorIdCompRight_split g v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅))

private theorem mstage6 :
    (squarePaste (squarePaste (braidNat v₁ (𝟙 Y)) (braidNat (v₂ ≫ v₃ ≫ v₄ ≫ v₅) g)) (braidNat (𝟙 X'') k)).hom ≫ braid X Y ◁ ((α_ (𝟙 Y ⊗ₘ v₁) (g ⊗ₘ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)) (k ⊗ₘ 𝟙 X'')).hom) =
      ((α_ (v₁ ⊗ₘ 𝟙 Y) ((v₂ ≫ v₃ ≫ v₄ ≫ v₅) ⊗ₘ g) (𝟙 X'' ⊗ₘ k)).hom) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat (v₂ ≫ v₃ ≫ v₄ ≫ v₅) g) (braidNat (𝟙 X'') k))).hom :=
  squarePaste_nest_hom' _ _ _

private theorem mstage7 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat (v₂ ≫ v₃ ≫ v₄ ≫ v₅) g) (braidNat (𝟙 X'') k))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((compTensorLeftId g v₂ (v₃ ≫ v₄ ≫ v₅)).inv ▷ (k ⊗ₘ 𝟙 X''))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((compTensorRightId g v₂ (v₃ ≫ v₄ ≫ v₅)).inv ▷ (𝟙 X'' ⊗ₘ k))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (squarePaste (braidNat v₂ g) (braidNat (v₃ ≫ v₄ ≫ v₅) (𝟙 Y'))) (braidNat (𝟙 X'') k))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_compTensorRightId_split g v₂ (v₃ ≫ v₄ ≫ v₅)))

private theorem mstage8 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (squarePaste (braidNat v₂ g) (braidNat (v₃ ≫ v₄ ≫ v₅) (𝟙 Y'))) (braidNat (𝟙 X'') k))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((α_ (g ⊗ₘ v₂) (𝟙 Y' ⊗ₘ (v₃ ≫ v₄ ≫ v₅)) (k ⊗ₘ 𝟙 X'')).hom)) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((α_ (v₂ ⊗ₘ g) ((v₃ ≫ v₄ ≫ v₅) ⊗ₘ 𝟙 Y') (𝟙 X'' ⊗ₘ k)).hom)) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat (v₃ ≫ v₄ ≫ v₅) (𝟙 Y')) (braidNat (𝟙 X'') k)))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _)

private theorem mstage9 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat (v₃ ≫ v₄ ≫ v₅) (𝟙 Y')) (braidNat (𝟙 X'') k)))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((tensorLeftComp Y' v₃ (v₄ ≫ v₅)).inv ▷ (k ⊗ₘ 𝟙 X'')))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((tensorRightComp v₃ (v₄ ≫ v₅) Y').inv ▷ (𝟙 X'' ⊗ₘ k)))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (squarePaste (braidNat v₃ (𝟙 Y')) (braidNat (v₄ ≫ v₅) (𝟙 Y'))) (braidNat (𝟙 X'') k)))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorRightComp_split Y' v₃ (v₄ ≫ v₅))))

private theorem mstage10 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (squarePaste (braidNat v₃ (𝟙 Y')) (braidNat (v₄ ≫ v₅) (𝟙 Y'))) (braidNat (𝟙 X'') k)))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((α_ (𝟙 Y' ⊗ₘ v₃) (𝟙 Y' ⊗ₘ (v₄ ≫ v₅)) (k ⊗ₘ 𝟙 X'')).hom))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((α_ (v₃ ⊗ₘ 𝟙 Y') ((v₄ ≫ v₅) ⊗ₘ 𝟙 Y') (𝟙 X'' ⊗ₘ k)).hom))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat (v₄ ≫ v₅) (𝟙 Y')) (braidNat (𝟙 X'') k))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _))

private theorem mstage11 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat (v₄ ≫ v₅) (𝟙 Y')) (braidNat (𝟙 X'') k))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((𝟙 Y' ⊗ₘ v₃) ◁ ((tensorLeftComp Y' v₄ v₅).inv ▷ (k ⊗ₘ 𝟙 X''))))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((v₃ ⊗ₘ 𝟙 Y') ◁ ((tensorRightComp v₄ v₅ Y').inv ▷ (𝟙 X'' ⊗ₘ k))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (squarePaste (braidNat v₄ (𝟙 Y')) (braidNat v₅ (𝟙 Y'))) (braidNat (𝟙 X'') k))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorRightComp_split Y' v₄ v₅))))

private theorem mstage12 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (squarePaste (braidNat v₄ (𝟙 Y')) (braidNat v₅ (𝟙 Y'))) (braidNat (𝟙 X'') k))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((𝟙 Y' ⊗ₘ v₃) ◁ ((α_ (𝟙 Y' ⊗ₘ v₄) (𝟙 Y' ⊗ₘ v₅) (k ⊗ₘ 𝟙 X'')).hom)))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((v₃ ⊗ₘ 𝟙 Y') ◁ ((α_ (v₄ ⊗ₘ 𝟙 Y') (v₅ ⊗ₘ 𝟙 Y') (𝟙 X'' ⊗ₘ k)).hom)))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat v₄ (𝟙 Y')) (squarePaste (braidNat v₅ (𝟙 Y')) (braidNat (𝟙 X'') k)))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _)))

private theorem mstage13 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat v₄ (𝟙 Y')) (squarePaste (braidNat v₅ (𝟙 Y')) (braidNat (𝟙 X'') k)))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((𝟙 Y' ⊗ₘ v₃) ◁ ((𝟙 Y' ⊗ₘ v₄) ◁ ((blockInterchange k v₅).hom))))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((v₃ ⊗ₘ 𝟙 Y') ◁ ((v₄ ⊗ₘ 𝟙 Y') ◁ ((blockInterchange v₅ k).inv))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat v₄ (𝟙 Y')) (squarePaste (braidNat (𝟙 X₄) k) (braidNat v₅ (𝟙 Y''))))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (braidNat_blockInterchange_hom' v₅ k))))

private theorem mstage14 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat v₄ (𝟙 Y')) (squarePaste (braidNat (𝟙 X₄) k) (braidNat v₅ (𝟙 Y''))))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((𝟙 Y' ⊗ₘ v₃) ◁ ((α_ (𝟙 Y' ⊗ₘ v₄) (k ⊗ₘ 𝟙 X₄) (𝟙 Y'' ⊗ₘ v₅)).inv)))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((v₃ ⊗ₘ 𝟙 Y') ◁ ((α_ (v₄ ⊗ₘ 𝟙 Y') (𝟙 X₄ ⊗ₘ k) (v₅ ⊗ₘ 𝟙 Y'')).inv)))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (squarePaste (braidNat v₄ (𝟙 Y')) (braidNat (𝟙 X₄) k)) (braidNat v₅ (𝟙 Y'')))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom _ _ _)))

private theorem mstage15 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (squarePaste (braidNat v₄ (𝟙 Y')) (braidNat (𝟙 X₄) k)) (braidNat v₅ (𝟙 Y'')))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((𝟙 Y' ⊗ₘ v₃) ◁ ((blockInterchange k v₄).hom ▷ (𝟙 Y'' ⊗ₘ v₅))))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((v₃ ⊗ₘ 𝟙 Y') ◁ ((blockInterchange v₄ k).inv ▷ (v₅ ⊗ₘ 𝟙 Y''))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (squarePaste (braidNat (𝟙 X₃) k) (braidNat v₄ (𝟙 Y''))) (braidNat v₅ (𝟙 Y'')))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_blockInterchange_hom' v₄ k))))

private theorem mstage16 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (squarePaste (braidNat (𝟙 X₃) k) (braidNat v₄ (𝟙 Y''))) (braidNat v₅ (𝟙 Y'')))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((𝟙 Y' ⊗ₘ v₃) ◁ ((α_ (k ⊗ₘ 𝟙 X₃) (𝟙 Y'' ⊗ₘ v₄) (𝟙 Y'' ⊗ₘ v₅)).hom)))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((v₃ ⊗ₘ 𝟙 Y') ◁ ((α_ (𝟙 X₃ ⊗ₘ k) (v₄ ⊗ₘ 𝟙 Y'') (v₅ ⊗ₘ 𝟙 Y'')).hom)))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat (𝟙 X₃) k) (squarePaste (braidNat v₄ (𝟙 Y'')) (braidNat v₅ (𝟙 Y''))))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom' _ _ _)))

private theorem mstage17 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ (𝟙 Y')) (squarePaste (braidNat (𝟙 X₃) k) (squarePaste (braidNat v₄ (𝟙 Y'')) (braidNat v₅ (𝟙 Y''))))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((α_ (𝟙 Y' ⊗ₘ v₃) (k ⊗ₘ 𝟙 X₃) ((𝟙 Y'' ⊗ₘ v₄) ≫ (𝟙 Y'' ⊗ₘ v₅))).inv))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((α_ (v₃ ⊗ₘ 𝟙 Y') (𝟙 X₃ ⊗ₘ k) ((v₄ ⊗ₘ 𝟙 Y'') ≫ (v₅ ⊗ₘ 𝟙 Y''))).inv))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (squarePaste (braidNat v₃ (𝟙 Y')) (braidNat (𝟙 X₃) k)) (squarePaste (braidNat v₄ (𝟙 Y'')) (braidNat v₅ (𝟙 Y'')))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom _ _ _))

private theorem mstage18 :
    (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (squarePaste (braidNat v₃ (𝟙 Y')) (braidNat (𝟙 X₃) k)) (squarePaste (braidNat v₄ (𝟙 Y'')) (braidNat v₅ (𝟙 Y'')))))).hom ≫ braid X Y ◁ ((𝟙 Y ⊗ₘ v₁) ◁ ((g ⊗ₘ v₂) ◁ ((unitBlockMerge k v₃).hom ▷ ((𝟙 Y'' ⊗ₘ v₄) ≫ (𝟙 Y'' ⊗ₘ v₅))))) =
      ((v₁ ⊗ₘ 𝟙 Y) ◁ ((v₂ ⊗ₘ g) ◁ ((blockUnitMerge v₃ k).hom ▷ ((v₄ ⊗ₘ 𝟙 Y'') ≫ (v₅ ⊗ₘ 𝟙 Y''))))) ▷ braid X'' Y'' ≫ (squarePaste (braidNat v₁ (𝟙 Y)) (squarePaste (braidNat v₂ g) (squarePaste (braidNat v₃ k) (squarePaste (braidNat v₄ (𝟙 Y'')) (braidNat v₅ (𝟙 Y'')))))).hom :=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_blockUnitMerge_merge v₃ k)))

/-- **The braiding at a two-letter word whose FIRST letter is opened** (the mirror of `braidNat_two_open_five`): the pasting of
`b_{(f₁, g)}`, `b_{(f₂, k)}` followed by the distribution of the opened word after the braiding (`topOpenGen g k f₁ f₂ v θ`, the second
slot there) equals the distribution before the braiding (`botOpenGen g k f₁ f₂ v θ`, the first slot) followed by the pasting of the five
letter cells with the opened letters in the first slot (`fiveLetterNatFirst`): `θ` crosses the braiding by `braidNat_natural`, and each
tensorator cell of the two distributions is the one that a first-slot brick writes the compound cell through. The content of the
opening half of the mirrored transports (`stbsm_transportBot_open_weak`). -/
theorem braidNat_two_open_five_first :
    (squarePaste (braidNat f₁ g) (braidNat f₂ k)).hom ≫ braid X Y ◁ (topOpenGen g k f₁ f₂ v₁ v₂ v₃ v₄ v₅ θ).hom =
      (botOpenGen g k f₁ f₂ v₁ v₂ v₃ v₄ v₅ θ).hom ▷ braid X'' Y'' ≫ (fiveLetterNatFirst g k v₁ v₂ v₃ v₄ v₅).hom := by
  rw [topOpenGen_hom]
  simp only [whiskerLeft_comp]
  rw [reassoc_of% mstage1 f₁ f₂ g k, reassoc_of% mstage2 f₁ f₂ g k, reassoc_of% mstage3 f₁ f₂ g k, reassoc_of% mstage4 f₁ f₂ g k v₁ v₂ v₃ v₄ v₅ θ, reassoc_of% mstage5 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage6 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage7 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage8 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage9 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage10 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage11 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage12 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage13 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage14 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage15 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage16 g k v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage17 g k v₁ v₂ v₃ v₄ v₅, mstage18 g k v₁ v₂ v₃ v₄ v₅]
  simp only [botOpenGen, fiveLetterNatFirst, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, comp_whiskerRight, Category.assoc]
  bicategory

/-- `braidNat_two_open_five_first` solved for the inverse of the two-letter pasting: the (s1°)/(s2°) direction of the mirrored swaps. -/
theorem braidNat_two_open_five_first_inv :
    (squarePaste (braidNat f₁ g) (braidNat f₂ k)).inv ≫ (botOpenGen g k f₁ f₂ v₁ v₂ v₃ v₄ v₅ θ).hom ▷ braid X'' Y'' =
      braid X Y ◁ (topOpenGen g k f₁ f₂ v₁ v₂ v₃ v₄ v₅ θ).hom ≫ (fiveLetterNatFirst g k v₁ v₂ v₃ v₄ v₅).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, braidNat_two_open_five_first, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end TwoLetterOpenedFirstProof

end TwoLetterOpenedFirst

end Cattrace.BraidedMonoidalBicategory
