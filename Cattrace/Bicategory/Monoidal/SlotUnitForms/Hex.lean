import Cattrace.Bicategory.Monoidal.SlotUnitForms.Modif
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.WhiskerNatLean

/-!
# The letter hexagons of the carries (`SlotUnitForms.Hex`)

The hexagons the block squares of the slot programs reduce to (`blockSquare_of_squarePaste`): a letter commutation in
the form of `squarePaste_hcomp_conj`'s hypothesis, `whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ'
≪≫ whiskerLeftIso w I₂.symm`, and the operations that produce one hexagon from another or from a modification axiom.

* Generic (any bicategory): `squarePaste_conj_letters`, `squarePaste_whiskerRight_first`,
  `squarePaste_whiskerRight_second` (pastings with conjugated letters or edges), `hex_conj_letters`, `hex_conj_events`
  (a hexagon conjugated by isomorphisms of its letters or of its carried event), `conj_idNat_cancel`,
  `unitSwap_squarePaste_comm` (the unit-strand hexagon), `blockSquare_of_squarePaste` (the block square of a slot
  program from a letter commutation); `squarePaste_whiskerLeft_first`, `squarePaste_whiskerLeft_second` (pastings
  with a lower edge conjugated), `hex_conj_events'` (a hexagon with its slot events conjugated), `conj_refl_letters`,
  `prod_conj_letters`, `swap_squarePaste_comm` (the strand hexagon of an event against the idle strand);
  `IsModif.letter_hex'`, `conj_idNat_cancel'` (the letter hexagon of a modification and the unit cancellation at an
  event that changes the object); `hex_swap` (a hexagon read with the roles of its two events exchanged),
  `hex_transpose` (read with the slot event as the letters); `compNat_symm_eq_squarePaste`, `compNat_idNat_idNat`.
* Any pseudofunctor: `postNat_conj_letters` (a carried square conjugated on its letters).
* Monoidal: the regrouping letter in the generated direction `srcNestInv`, `srcNestCounit`, `srcRegroupInv_sq`,
  `srcRegroupInv`, `srcRegroupInv_sq_eq`, its modification axioms `srcNestCounit_isModif`, `srcRegroupInv_isModif`, and
  the hexagon `srcRegroup_hex_inv` (the mate of `srcRegroup_hex`); `whiskerNatLeft_id_hom`, `whiskerNatLeft₂_id_hom`,
  `whiskerNatLeft_id_eq` (`whiskerNatLeft` at a unit strand is `tlComp₂₂`), `tlComp₂₂_squarePaste_comm` (a hexagon
  lifted through `U_X ⊗ −`), `whiskerNatLeft_squarePaste_comm` (lifted through `m ⊗ −` against `U_X ⊗ −`),
  `srcBottomPast_conj` (the carry at an isomorphic event), `tlComp₂₂_conj`, `mapId_tlWhisk_cancel` (unit constraints
  of strand refinements); `srcRegroup_hex'`, `srcRegroup_hex_inv'` (the regrouping hexagons at a rest event
  `t : Y ⟶ Y'` that changes the rest); the right-insertion carry `srcBottomPastR` (the source `R• ⊙ (U ⊗ S)` past an
  event) with `runitInvNaturality_comp`, `blockInterchange_comp_left`, `srcBottomPastR_natural_right`,
  `srcBottomPastR_comp`, and `whiskerNatRight_id_hom`.
* Braided: `srcBottomPast_hex`, `srcBottomPast_hex'` (the carry past an event commutes with the carry across a letter;
  at an event that changes the rest), `srcBottomPastR_hex'` (the same for the right-inserted source), `blockChain` (the
  generated block crossing with a rest) and its pseudonaturality square `chainNat`.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- A pasting of two squares whose letters are conjugated by isomorphisms: the conjugations come out at the two ends. -/
theorem squarePaste_conj_letters {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w w₁ : X ⟶ Y} {w' w₁' : X' ⟶ Y'} {w'' w₁'' : X'' ⟶ Y''} (κ : w ≅ w₁) (κ' : w' ≅ w₁') (κ'' : w'' ≅ w₁'')
    (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerLeftIso a κ'.symm ≪≫ σ ≪≫ whiskerRightIso κ a')
        (whiskerLeftIso b κ''.symm ≪≫ τ ≪≫ whiskerRightIso κ' b') =
      whiskerLeftIso (a ≫ b) κ''.symm ≪≫ squarePaste σ τ ≪≫ whiskerRightIso κ (a' ≫ b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, id_whiskerRight, Category.id_comp]
  bicategory

/-- The first square of a pasting with its upper edge conjugated. -/
theorem squarePaste_whiskerRight_first {X X' X'' Y Y' Y'' : B} {a a₀ : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : a₀ ≅ a) (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (whiskerRightIso ε w' ≪≫ σ) τ = whiskerRightIso (whiskerRightIso ε b) w'' ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc]

/-- The second square of a pasting with its upper edge conjugated. -/
theorem squarePaste_whiskerRight_second {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b b₀ : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : b₀ ≅ b) (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (whiskerRightIso ε w'' ≪≫ τ) = whiskerRightIso (whiskerLeftIso a ε) w'' ≪≫ squarePaste σ τ := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc]

/-- **A letter hexagon conjugated by isomorphisms of its four letters.** -/
theorem hex_conj_letters {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w w₁ : X₁ ⟶ X₂} {wf wf₁ : X₁f ⟶ X₂f} {wg wg₁ : X₁g ⟶ X₂g} {wfg wfg₁ : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (κ : w ≅ w₁) (κf : wf ≅ wf₁) (κg : wg ≅ wg₁) (κfg : wfg ≅ wfg₁)
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso I₁.symm wfg₁ ≪≫
        squarePaste (whiskerLeftIso a₁ κf.symm ≪≫ σ ≪≫ whiskerRightIso κ a₂)
          (whiskerLeftIso b₁' κfg.symm ≪≫ τ' ≪≫ whiskerRightIso κf b₂') =
      squarePaste (whiskerLeftIso b₁ κg.symm ≪≫ τ ≪≫ whiskerRightIso κ b₂)
          (whiskerLeftIso a₁' κfg.symm ≪≫ σ' ≪≫ whiskerRightIso κg a₂') ≪≫
        whiskerLeftIso w₁ I₂.symm := by
  rw [squarePaste_conj_letters, squarePaste_conj_letters]
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hh
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange, reassoc_of% hh]

/-- **A letter hexagon conjugated by an isomorphism of the carried event** (the same event before and after the
other event, as for an event on another strand). -/
theorem hex_conj_events {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ a₀ : X₁ ⟶ X₁f} {a₁' a₀' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'} (ε : a₀ ≅ a₁) (ε' : a₀' ≅ a₁')
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso (whiskerRightIso ε b₁' ≪≫ I₁ ≪≫ whiskerLeftIso b₁ ε'.symm).symm wfg ≪≫
        squarePaste (whiskerRightIso ε wf ≪≫ σ) τ' =
      squarePaste τ (whiskerRightIso ε' wfg ≪≫ σ') ≪≫ whiskerLeftIso w I₂.symm := by
  rw [squarePaste_whiskerRight_first, squarePaste_whiskerRight_second]
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hh
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (ε.inv ▷ b₁') (ε.hom ▷ b₁') wfg, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    id_whiskerRight, Category.id_comp, hh]

/-- The pasting of the trivial square of `b` with `τ`, conjugated by a unit constraint `c : u ≅ U` of the trivial letter
and the left unitor, is `τ`. -/
theorem conj_idNat_cancel {P Q : B} {u : P ⟶ P} (c : u ≅ 𝟙 P) {b : P ⟶ P} {s : P ⟶ Q} {b' : Q ⟶ Q}
    (τ : b ≫ s ≅ s ≫ b') :
    whiskerLeftIso b (whiskerRightIso c s ≪≫ λ_ s).symm ≪≫
        (whiskerLeftIso b (whiskerRightIso c s) ≪≫ compNat (idNat b) τ ≪≫
          whiskerRightIso (whiskerRightIso c.symm s) b') ≪≫
        whiskerRightIso (whiskerRightIso c s ≪≫ λ_ s) b' = τ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, compNat_hom, idNat_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← whiskerLeft_comp_assoc b (c.inv ▷ s) (c.hom ▷ s), ← comp_whiskerRight c.inv c.hom s, Iso.inv_hom_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc (c.inv ▷ s) (c.hom ▷ s) b',
    ← comp_whiskerRight c.inv c.hom s, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
  bicategory

/-- The unit-strand hexagon with mixed unitors. -/
theorem unitSwap_squarePaste_comm (X : B) :
    whiskerRightIso (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm).symm (𝟙 X) ≪≫
        squarePaste (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) =
      squarePaste (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) ≪≫
        whiskerLeftIso (𝟙 X) (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    squarePaste_hom, Category.assoc]
  bicategory

/-- **A block square of a slot program from a letter commutation.** Three adjacent factors `X ⊙ Y ⊙ E` of a word (a
crossing `X`, the slot step's event `Y`, the carried event `E`), followed by the rest `r`; the slot step `τ` carries `Y`
back across `X` (`τ' : Y₀' ⊙ X₁' ≅ X' ⊙ Y'` after `E` has passed), the bricks `br`, `br₁` carry `E` back across the
crossing (before / after `Y` has passed), and the engine's swaps `J₁`, `J₂` interchange `Y` and `E` before / after the
crossing. If the two pastings along the crossing agree up to the swaps (`h`, the form of `squarePaste_hcomp_conj`,
`crossNat_squarePaste_comm`), the two routes of the block square — each a step of the generated program,
`a•⁻¹ ; (c ▷ rest) ; a` at its depth — agree. -/
theorem blockSquare_of_squarePaste {P P₁ P₂ P₃ Q Q₁ Q₂ Q₃ S : B} {X : P ⟶ Q} {Y₀ : P ⟶ P₁} {Y : Q ⟶ Q₁}
    {X₁ : P₁ ⟶ Q₁} {E : Q₁ ⟶ Q₂} {E₀ : P₁ ⟶ P₂} {X₁' : P₂ ⟶ Q₂} {E₀' : P ⟶ P₃} {Y₀' : P₃ ⟶ P₂} {E' : Q ⟶ Q₃}
    {Y' : Q₃ ⟶ Q₂} {X' : P₃ ⟶ Q₃}
    (τ : Y₀ ≫ X₁ ≅ X ≫ Y) (τ' : Y₀' ≫ X₁' ≅ X' ≫ Y') (br : X ≫ E' ≅ E₀' ≫ X') (br₁ : X₁ ≫ E ≅ E₀ ≫ X₁')
    (J₁ : Y₀ ≫ E₀ ≅ E₀' ≫ Y₀') (J₂ : Y ≫ E ≅ E' ≫ Y')
    (h : whiskerRightIso J₁ X₁' ≪≫ squarePaste br.symm τ' = squarePaste τ br₁.symm ≪≫ whiskerLeftIso X J₂)
    (r : Q₂ ⟶ S) :
    ((α_ X Y (E ≫ r)).symm ≪≫ whiskerRightIso τ.symm (E ≫ r) ≪≫ α_ Y₀ X₁ (E ≫ r)).hom ≫
        Y₀ ◁ ((α_ X₁ E r).symm ≪≫ whiskerRightIso br₁ r ≪≫ α_ E₀ X₁' r).hom ≫
        ((α_ Y₀ E₀ (X₁' ≫ r)).symm ≪≫ whiskerRightIso J₁ (X₁' ≫ r) ≪≫ α_ E₀' Y₀' (X₁' ≫ r)).hom =
      X ◁ ((α_ Y E r).symm ≪≫ whiskerRightIso J₂ r ≪≫ α_ E' Y' r).hom ≫
        ((α_ X E' (Y' ≫ r)).symm ≪≫ whiskerRightIso br (Y' ≫ r) ≪≫ α_ E₀' X' (Y' ≫ r)).hom ≫
        E₀' ◁ ((α_ X' Y' r).symm ≪≫ whiskerRightIso τ'.symm r ≪≫ α_ Y₀' X₁' r).hom := by
  have h' : (squarePaste τ br₁.symm).inv ≫ J₁.hom ▷ X₁' = X ◁ J₂.hom ≫ (squarePaste br.symm τ').inv := by
    have hi := congrArg Iso.inv h
    simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv] at hi
    rw [← cancel_mono (J₁.inv ▷ X₁')]
    simp only [Category.assoc, hi, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight, Category.comp_id]
  simp only [squarePaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Category.assoc] at h'
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  have e₁ : (α_ X Y (E ≫ r)).inv ≫ τ.inv ▷ (E ≫ r) ≫ (α_ Y₀ X₁ (E ≫ r)).hom ≫
      Y₀ ◁ ((α_ X₁ E r).inv ≫ br₁.hom ▷ r ≫ (α_ E₀ X₁' r).hom) ≫ (α_ Y₀ E₀ (X₁' ≫ r)).inv ≫
      J₁.hom ▷ (X₁' ≫ r) ≫ (α_ E₀' Y₀' (X₁' ≫ r)).hom =
    X ◁ (α_ Y E r).inv ≫ (α_ X (Y ≫ E) r).inv ≫
      (((α_ X Y E).inv ≫ τ.inv ▷ E ≫ (α_ Y₀ X₁ E).hom ≫ Y₀ ◁ br₁.hom ≫ (α_ Y₀ E₀ X₁').inv ≫ J₁.hom ▷ X₁') ▷ r) ≫
      (α_ (E₀' ≫ Y₀') X₁' r).hom ≫ (α_ E₀' Y₀' (X₁' ≫ r)).hom := by
    bicategory
  have e₂ : X ◁ ((α_ Y E r).inv ≫ J₂.hom ▷ r ≫ (α_ E' Y' r).hom) ≫ (α_ X E' (Y' ≫ r)).inv ≫
      br.hom ▷ (Y' ≫ r) ≫ (α_ E₀' X' (Y' ≫ r)).hom ≫
      E₀' ◁ ((α_ X' Y' r).inv ≫ τ'.inv ▷ r ≫ (α_ Y₀' X₁' r).hom) =
    X ◁ (α_ Y E r).inv ≫ (α_ X (Y ≫ E) r).inv ≫
      ((X ◁ J₂.hom ≫ (α_ X E' Y').inv ≫ br.hom ▷ Y' ≫ (α_ E₀' X' Y').hom ≫ E₀' ◁ τ'.inv ≫ (α_ E₀' Y₀' X₁').inv) ▷ r) ≫
      (α_ (E₀' ≫ Y₀') X₁' r).hom ≫ (α_ E₀' Y₀' (X₁' ≫ r)).hom := by
    bicategory
  rw [e₁, e₂]
  congr 3
  rw [h']

/-- The first square of a pasting with its lower edge conjugated. -/
theorem squarePaste_whiskerLeft_first {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' a₀' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : a₀' ≅ a') (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste (σ ≪≫ whiskerLeftIso w ε.symm) τ = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerRightIso ε.symm b') := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    Category.assoc]
  bicategory

/-- The second square of a pasting with its lower edge conjugated. -/
theorem squarePaste_whiskerLeft_second {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' b₀' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (ε : b₀' ≅ b') (σ : a ≫ w' ≅ w ≫ a')
    (τ : b ≫ w'' ≅ w' ≫ b') :
    squarePaste σ (τ ≪≫ whiskerLeftIso w' ε.symm) = squarePaste σ τ ≪≫ whiskerLeftIso w (whiskerLeftIso a' ε.symm) := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- A hexagon with its slot events (the `b`-edges) conjugated by isomorphisms: the dual of `hex_conj_events`. -/
theorem hex_conj_events' {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ b₀₁ : X₁ ⟶ X₁g} {b₁' b₀₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ b₀₂ : X₂ ⟶ X₂g} {b₂' b₀₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (ε₁ : b₀₁ ≅ b₁) (ε₂ : b₀₂ ≅ b₂) (ε₁' : b₀₁' ≅ b₁') (ε₂' : b₀₂' ≅ b₂')
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso (whiskerLeftIso a₁ ε₁' ≪≫ I₁ ≪≫ whiskerRightIso ε₁.symm a₁').symm wfg ≪≫
        squarePaste σ (whiskerRightIso ε₁' wfg ≪≫ τ' ≪≫ whiskerLeftIso wf ε₂'.symm) =
      squarePaste (whiskerRightIso ε₁ wg ≪≫ τ ≪≫ whiskerLeftIso w ε₂.symm) σ' ≪≫
        whiskerLeftIso w (whiskerLeftIso a₂ ε₂' ≪≫ I₂ ≪≫ whiskerRightIso ε₂.symm a₂').symm := by
  rw [squarePaste_whiskerRight_second, squarePaste_whiskerLeft_second, squarePaste_whiskerRight_first,
    squarePaste_whiskerLeft_first]
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hh
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc (a₁ ◁ ε₁'.inv) (a₁ ◁ ε₁'.hom) wfg, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    id_whiskerRight, Category.id_comp, reassoc_of% hh, ← whiskerLeft_comp_assoc w (ε₂.inv ▷ a₂') (ε₂.hom ▷ a₂'),
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- The strand hexagon of an event `m` on a strand `X` against the idle strand: the unit swaps `U ⊙ m ≅ m ⊙ U`
(`unitSwap_squarePaste_comm` is `m = U`). -/
theorem swap_squarePaste_comm {X : B} (m : X ⟶ X) :
    whiskerRightIso (λ_ m ≪≫ (ρ_ m).symm).symm (𝟙 X) ≪≫
        squarePaste (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) (ρ_ m ≪≫ (λ_ m).symm) =
      squarePaste (ρ_ m ≪≫ (λ_ m).symm) (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) ≪≫
        whiskerLeftIso (𝟙 X) (λ_ m ≪≫ (ρ_ m).symm).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    squarePaste_hom, Category.assoc]
  bicategory

/-- A square conjugated by the identity isomorphisms of its letters. -/
theorem conj_refl_letters {X X' Y Y' : B} {a : X ⟶ X'} {w : X' ⟶ Y'} {v : X ⟶ Y} {b : Y ⟶ Y'} (ξ : a ≫ w ≅ v ≫ b) :
    whiskerLeftIso a (Iso.refl w) ≪≫ ξ ≪≫ whiskerRightIso (Iso.refl v).symm b = ξ := by
  ext; simp

/-- In `B × B`, a pair of squares conjugated on its letters is the pair of the conjugated squares. -/
theorem prod_conj_letters {X₁ X₁' Y₁ Y₁' X₂ X₂' Y₂ Y₂' : B} {a₁ : X₁ ⟶ X₁'} {w₁ w₀₁ : X₁' ⟶ Y₁'} {v₁ v₀₁ : X₁ ⟶ Y₁}
    {b₁ : Y₁ ⟶ Y₁'} (κ₁' : w₀₁ ≅ w₁) (κ₁ : v₀₁ ≅ v₁) (ξ₁ : a₁ ≫ w₁ ≅ v₁ ≫ b₁)
    {a₂ : X₂ ⟶ X₂'} {w₂ w₀₂ : X₂' ⟶ Y₂'} {v₂ v₀₂ : X₂ ⟶ Y₂} {b₂ : Y₂ ⟶ Y₂'} (κ₂' : w₀₂ ≅ w₂) (κ₂ : v₀₂ ≅ v₂)
    (ξ₂ : a₂ ≫ w₂ ≅ v₂ ≫ b₂) :
    whiskerLeftIso (B := B × B) (a₁ ×ₘ a₂) (Iso.prod κ₁' κ₂') ≪≫
        (Iso.prod ξ₁ ξ₂ : (a₁ ×ₘ a₂) ≫ (w₁ ×ₘ w₂) ≅ (v₁ ×ₘ v₂) ≫ (b₁ ×ₘ b₂)) ≪≫
        whiskerRightIso (B := B × B) (Iso.prod κ₁ κ₂).symm (b₁ ×ₘ b₂) =
      (Iso.prod (whiskerLeftIso a₁ κ₁' ≪≫ ξ₁ ≪≫ whiskerRightIso κ₁.symm b₁)
        (whiskerLeftIso a₂ κ₂' ≪≫ ξ₂ ≪≫ whiskerRightIso κ₂.symm b₂) :
        (a₁ ×ₘ a₂) ≫ (w₀₁ ×ₘ w₀₂) ≅ (v₀₁ ×ₘ v₀₂) ≫ (b₁ ×ₘ b₂)) :=
  Iso.ext (Prod.ext rfl rfl)

/-- `IsModif.letter_hex` for an event `x : P ⟶ P'` that changes the object: the letters `a`, `b`, the word `W` and the
identification `θ` before the event, `a'`, `b'`, `W'`, `θ'` after it. -/
theorem IsModif.letter_hex' {P P' Q Q' R R' : B} {x : P ⟶ P'} {x' : Q ⟶ Q'} {y : R ⟶ R'} {a : P ⟶ Q} {b : Q ⟶ R}
    {a' : P' ⟶ Q'} {b' : Q' ⟶ R'} {W : P ⟶ R} {W' : P' ⟶ R'} {N₁ : a ≫ x' ≅ x ≫ a'} {N₂ : x' ≫ b' ≅ b ≫ y}
    {n₀ : x ≫ W' ≅ W ≫ y} (θ : W ≅ a ≫ b) (θ' : W' ≅ a' ≫ b') (h : IsModif n₀ (compNat N₁.symm N₂) θ'.hom θ.hom) :
    whiskerRightIso N₁.symm b' ≪≫ squarePaste (θ.symm ≪≫ (λ_ W).symm) N₂ =
      squarePaste (idNat x) (θ'.symm ≪≫ (λ_ W').symm) ≪≫ whiskerLeftIso (𝟙 P) n₀ := by
  have h2 := (IsModif.symm h).eq
  simp only [compNat_hom, Iso.symm_hom, Category.assoc] at h2
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Iso.symm_hom, idNat_hom,
    Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  calc N₁.inv ▷ b' ≫ (α_ a x' b').hom ≫ a ◁ N₂.hom ≫ (α_ a b y).inv ≫ θ.inv ▷ y ≫ (λ_ W).inv ▷ y ≫
        (α_ (𝟙 P) W y).hom
      = (α_ x a' b').hom ≫ ((α_ x a' b').inv ≫ N₁.inv ▷ b' ≫ (α_ a x' b').hom ≫ a ◁ N₂.hom ≫ (α_ a b y).inv ≫
          θ.inv ▷ y) ≫ (λ_ (W ≫ y)).inv := by
        bicategory
    _ = (α_ x a' b').hom ≫ (x ◁ θ'.inv ≫ n₀.hom) ≫ (λ_ (W ≫ y)).inv := by rw [← h2]
    _ = (α_ x a' b').hom ≫ x ◁ θ'.inv ≫ (λ_ (x ≫ W')).inv ≫ 𝟙 P ◁ n₀.hom := by
        simp only [Category.assoc]; rw [leftUnitor_inv_naturality]
    _ = _ := by bicategory

/-- `conj_idNat_cancel` for an event `b : P ⟶ P'` that changes the object, with the unit constraints `c` at `P` and
`c'` at `P'`. -/
theorem conj_idNat_cancel' {P P' Q Q' : B} {u : P ⟶ P} {u' : P' ⟶ P'} (c : u ≅ 𝟙 P) (c' : u' ≅ 𝟙 P') {b : P ⟶ P'}
    {s : P ⟶ Q} {s' : P' ⟶ Q'} {b' : Q ⟶ Q'} (τ : b ≫ s' ≅ s ≫ b') :
    whiskerLeftIso b (whiskerRightIso c' s' ≪≫ λ_ s').symm ≪≫
        (whiskerLeftIso b (whiskerRightIso c' s') ≪≫ compNat (idNat b) τ ≪≫
          whiskerRightIso (whiskerRightIso c.symm s) b') ≪≫
        whiskerRightIso (whiskerRightIso c s ≪≫ λ_ s) b' = τ := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, compNat_hom, idNat_hom, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [← whiskerLeft_comp_assoc b (c'.inv ▷ s') (c'.hom ▷ s'), ← comp_whiskerRight c'.inv c'.hom s', Iso.inv_hom_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc (c.inv ▷ s) (c.hom ▷ s) b',
    ← comp_whiskerRight c.inv c.hom s, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
  bicategory

/-- **A hexagon read with the roles of its two events exchanged**: the carried event's squares `σ`, `σ'` become the
slot event's and conversely, the swaps are inverted. -/
theorem hex_swap {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso I₁ wfg ≪≫ squarePaste τ σ' = squarePaste σ τ' ≪≫ whiskerLeftIso w I₂ := by
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hh
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← cancel_epi (I₁.inv ▷ wfg), ← cancel_mono (w ◁ I₂.inv), reassoc_of% hh]
  simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← whiskerLeft_comp,
    whiskerLeft_id, Category.comp_id]

/-- **A hexagon read with the slot event as the letters** (the cube in its third orientation): the slot event's
squares `τ`, `τ'` become the transports of the word, the swaps `I₁`, `I₂` the carried event's squares, and the carried
event's squares `σ`, `σ'` the swaps. It is `h` inverted and reassociated. -/
theorem hex_transpose {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso σ.symm b₂' ≪≫ squarePaste I₁ τ'.symm = squarePaste τ.symm I₂ ≪≫ whiskerLeftIso b₁ σ'.symm := by
  have e₁ : whiskerRightIso σ.symm b₂' ≪≫ squarePaste I₁ τ'.symm =
      α_ w a₂ b₂' ≪≫ (whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ').symm ≪≫ α_ b₁ a₁' wfg := by
    ext
    simp only [squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, Iso.hom_inv_id_assoc]
  have e₂ : squarePaste τ.symm I₂ ≪≫ whiskerLeftIso b₁ σ'.symm =
      α_ w a₂ b₂' ≪≫ (squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm).symm ≪≫ α_ b₁ a₁' wfg := by
    ext
    simp only [squarePaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e₁, e₂, h]

/-- The inverse of a horizontal pasting is the vertical pasting of the inverses. -/
theorem compNat_symm_eq_squarePaste {P Q R S T U : B} {x : P ⟶ Q} {s₁ : Q ⟶ R} {s₂ : R ⟶ S} {t₁ : P ⟶ T} {y₁ : T ⟶ R}
    {t₂ : T ⟶ U} {y : U ⟶ S} (n₁ : x ≫ s₁ ≅ t₁ ≫ y₁) (n₂ : y₁ ≫ s₂ ≅ t₂ ≫ y) :
    (compNat n₁ n₂).symm = squarePaste n₁.symm n₂.symm := by
  ext
  simp only [compNat, squarePaste, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_inv,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]

/-- Two trivial squares pasted horizontally: the trivial square of the composite letter, conjugated by the unit
constraint `λ_ U` of `U ⊙ U`. -/
theorem compNat_idNat_idNat {X Y : B} (g : X ⟶ Y) :
    compNat (idNat g) (idNat g) =
      whiskerLeftIso g (λ_ (𝟙 Y)) ≪≫ idNat g ≪≫ whiskerRightIso (λ_ (𝟙 X)).symm g := by
  ext
  simp only [compNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  bicategory

end Generic

section PostNat

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A square carried through a pseudofunctor, conjugated on its letter edges: the conjugate of `postNat` by the
images of the isomorphisms (the naturality of `mapComp` in each argument). -/
theorem postNat_conj_letters (F : C ⥤ᵖ D) {X X' Y Y' : C} {a : X ⟶ X'} {w' w₀' : X' ⟶ Y'} {w w₀ : X ⟶ Y}
    {a' : Y ⟶ Y'} (κ' : w₀' ≅ w') (κ : w₀ ≅ w) (ξ : a ≫ w' ≅ w ≫ a') :
    whiskerLeftIso (F.map a) (F.map₂Iso κ') ≪≫ postNat F ξ ≪≫ whiskerRightIso (F.map₂Iso κ).symm (F.map a') =
      postNat F (whiskerLeftIso a κ' ≪≫ ξ ≪≫ whiskerRightIso κ.symm a') := by
  ext
  simp only [postNat_hom, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp, F.map₂_whisker_left,
    F.map₂_whisker_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
end PostNat

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The adjoint inverse `(U ⊗ a•) ⊙ a•` of the re-nesting `Φ_Y = srcNest z₁ z₂ r Y`, as the generated words write it. -/
abbrev srcNestInv (z₁ z₂ r Y : B) : z₁ ⊗ (z₂ ⊗ (r ⊗ Y)) ⟶ (z₁ ⊗ (z₂ ⊗ r)) ⊗ Y :=
  (𝟙 z₁ ⊗ₘ assocInv z₂ r Y) ≫ assocInv z₁ (z₂ ⊗ r) Y

/-- `Φ_Y ⊙ Φ_Y• ≅ U` (the units of the two associator equivalences). -/
def srcNestCounit (z₁ z₂ r Y : B) : srcNest z₁ z₂ r Y ≫ srcNestInv z₁ z₂ r Y ≅ 𝟙 _ :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (assoc z₁ (z₂ ⊗ r) Y)
      (whiskerRightIso (tensorLeftComp z₁ (assoc z₂ r Y) (assocInv z₂ r Y) ≪≫
        tlWhisk z₁ (assocUnit z₂ r Y).symm ≪≫ (tensorFun B).mapId (z₁, (z₂ ⊗ r) ⊗ Y))
        (assocInv z₁ (z₂ ⊗ r) Y) ≪≫ λ_ _) ≪⊗≫
    (assocUnit z₁ (z₂ ⊗ r) Y).symm

/-- The regrouping in the direction of the generated words: the source `S` at the bottom of `r ⊗ Y`, then the re-nesting
`Φ•`, is the source regrouped onto `r`: `srcAt S (r ⊗ Y) ⊙ Φ• ≅ U ⊙ (srcAt S r ⊗ U_Y)` (`srcRegroup` and the counit of `Φ`),
the letter square of the sub-letter `Φ•` (grown word) over nothing (ungrown word). -/
def srcRegroupInv_sq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y : B) :
    srcAt S (r ⊗ Y) ≫ srcNestInv z₁ z₂ r Y ≅ 𝟙 (r ⊗ Y) ≫ (srcAt S r ⊗ₘ 𝟙 Y) :=
  whiskerRightIso (srcRegroup S r Y) (srcNestInv z₁ z₂ r Y) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (srcAt S r ⊗ₘ 𝟙 Y) (srcNestCounit z₁ z₂ r Y) ≪≫ ρ_ _ ≪≫ (λ_ _).symm


/-- **The counit of the re-nesting is a modification in the rest**: along `t : Y ⟶ Y'`, the counits `Φ_Y ⊙ Φ_Y• ≅ U`
satisfy the modification axiom from the pasting of the squares of `Φ` (`a`, `U ⊗ a`) and of `Φ•` (`U ⊗ a•`, `a•`) to the
trivial square of `(U ⊗ (U ⊗ U)) ⊗ t` (the tensorator `tensorLeftComp_isModif`, the unit of `a` twice, the unit
constraint `ι`, the left unitor; the junctions by coherence). -/
theorem srcNestCounit_isModif (z₁ z₂ r : B) {Y Y' : B} (t : Y ⟶ Y') :
    IsModif
      (compNat (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) (𝟙 r) t)))
        (compNat (whiskerNatLeft (𝟙 z₁) (assocInvNat (𝟙 z₂) (𝟙 r) t)) (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t)))
      (idNat ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ⊗ₘ t))
      (srcNestCounit z₁ z₂ r Y').hom (srcNestCounit z₁ z₂ r Y).hom := by
  have hUnit : IsModif
      (whiskerNatLeft (𝟙 z₁) (compNat (assocNat (𝟙 z₂) (𝟙 r) t) (assocInvNat (𝟙 z₂) (𝟙 r) t)))
      (whiskerNatLeft (𝟙 z₁) (idNat ((𝟙 z₂ ⊗ₘ 𝟙 r) ⊗ₘ t)))
      (tlWhisk z₁ (assocUnit z₂ r Y').symm).hom (tlWhisk z₁ (assocUnit z₂ r Y).symm).hom := by
    have h := IsModif.map₂ (tensorFun B)
      ((IsModif.id (ρ_ (𝟙 z₁) ≪≫ (λ_ (𝟙 z₁)).symm)).prod (assocUnit_isModif (𝟙 z₂) (𝟙 r) t).symm)
    rw [whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat]
    exact h
  have hMapId : IsModif (whiskerNatLeft (𝟙 z₁) (idNat ((𝟙 z₂ ⊗ₘ 𝟙 r) ⊗ₘ t)))
      (idNat (𝟙 z₁ ⊗ₘ ((𝟙 z₂ ⊗ₘ 𝟙 r) ⊗ₘ t)))
      ((tensorFun B).mapId (z₁, (z₂ ⊗ r) ⊗ Y')).hom ((tensorFun B).mapId (z₁, (z₂ ⊗ r) ⊗ Y)).hom := by
    have h := IsModif.mapId (tensorFun B) (𝟙 z₁ ×ₘ ((𝟙 z₂ ⊗ₘ 𝟙 r) ⊗ₘ t))
    rw [idNat_prod] at h
    rw [whiskerNatLeft_eq_postNat]
    exact h
  unfold srcNestCounit
  refine IsModif.bicategoricalIsoComp (IsModif.id _) ?_ (IsModif.bicategoricalIsoComp
    (IsModif.whiskerLeft (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t)
      ((((tensorLeftComp_isModif z₁ (assocNat (𝟙 z₂) (𝟙 r) t) (assocInvNat (𝟙 z₂) (𝟙 r) t)).trans
        (hUnit.trans hMapId)).whiskerRight (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t)).comp
        (IsModif.leftUnitor (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t)))) ?_
    (assocUnit_isModif (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t).symm)
  all_goals
    unfold IsModif
    simp only [compNat_hom]
    bicategory

/-- The regrouping in the generated direction as a letter between the two words: the source regrouped onto `r` is the
source at the bottom of `r ⊗ Y` followed by the re-nesting `Φ•` (`srcRegroup` and the counit of `Φ`); `srcRegroupInv_sq`
is this letter as a square over `U` (`srcRegroupInv_sq_eq`). -/
def srcRegroupInv {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y : B) :
    srcAt S r ⊗ₘ 𝟙 Y ≅ srcAt S (r ⊗ Y) ≫ srcNestInv z₁ z₂ r Y :=
  (ρ_ _).symm ≪≫ whiskerLeftIso (srcAt S r ⊗ₘ 𝟙 Y) (srcNestCounit z₁ z₂ r Y).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcRegroup S r Y).symm (srcNestInv z₁ z₂ r Y)

/-- `srcRegroupInv_sq` is the letter `srcRegroupInv` read as a square over `U`. -/
theorem srcRegroupInv_sq_eq {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r Y : B) :
    srcRegroupInv_sq S r Y = (srcRegroupInv S r Y).symm ≪≫ (λ_ _).symm := by
  ext
  simp [srcRegroupInv_sq, srcRegroupInv]

/-- **The regrouping in the generated direction is a modification in the rest**: along `t : Y ⟶ Y'`, the letters
`srcRegroupInv S r Y`, `srcRegroupInv S r Y'` satisfy the modification axiom from the swap `(srcSwap S r × (U ⊙ t ≅
t ⊙ U))⁻¹` (the square of `srcAt S r ⊗ U`) to the pasting of the carry `srcBottomPast S (U_r ⊗ t)` with the squares of
`Φ•` (the right unitor, the counit `srcNestCounit_isModif`, the associator, `srcRegroup_isModif_rest`). -/
theorem srcRegroupInv_isModif {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r : B) {Y Y' : B} (t : Y ⟶ Y') :
    IsModif
      (postNat (tensorFun B) (Iso.prod (srcSwap S r) (λ_ t ≪≫ (ρ_ t).symm) :
        (srcAt S r ×ₘ 𝟙 Y) ≫ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ×ₘ t) ≅ (𝟙 r ×ₘ t) ≫ (srcAt S r ×ₘ 𝟙 Y'))).symm
      (compNat (srcBottomPast S (𝟙 r ⊗ₘ t))
        (compNat (whiskerNatLeft (𝟙 z₁) (assocInvNat (𝟙 z₂) (𝟙 r) t)) (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t)))
      (srcRegroupInv S r Y').hom (srcRegroupInv S r Y).hom := by
  have hReg := srcRegroup_isModif_rest S r t
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroup_hex_src_eq] at hReg
  exact (IsModif.rightUnitor_inv _).comp
    (((srcNestCounit_isModif z₁ z₂ r t).symm.whiskerLeft _).comp
    ((IsModif.associator_inv _ _ _).comp (hReg.symm.whiskerRight _)))

/-- **The regrouping letter hexagon in the generated direction** (a0426's statement): across the re-nesting `Φ•` (grown
word; nothing in the ungrown word) the source `srcAt S (r ⊗ Y)` regroups onto `r` (`srcRegroupInv_sq`) and an event `e₀`
on the rest passes by the naturality of `a•` twice; the two orders agree up to the carry `srcBottomPast S (U_r ⊗ e₀)`
before and the swap `srcSwap S r × (U ⊙ e₀ ≅ e₀ ⊙ U)` after (`IsModif.letter_hex` of `srcRegroupInv_isModif`). -/
theorem srcRegroup_hex_inv {z₁ z₂ r Y : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (e₀ : Y ⟶ Y) :
    whiskerRightIso (srcBottomPast S (𝟙 r ⊗ₘ e₀)) (srcNestInv z₁ z₂ r Y) ≪≫
        squarePaste (srcRegroupInv_sq S r Y)
          (compNat (whiskerNatLeft (𝟙 z₁) (assocInvNat (𝟙 z₂) (𝟙 r) e₀)) (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) e₀)) =
      squarePaste (idNat (𝟙 r ⊗ₘ e₀)) (srcRegroupInv_sq S r Y) ≪≫
        whiskerLeftIso (𝟙 (r ⊗ Y))
          (postNat (tensorFun B) (Iso.prod (srcSwap S r) (λ_ e₀ ≪≫ (ρ_ e₀).symm) :
            (srcAt S r ×ₘ 𝟙 Y) ≫ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ×ₘ e₀) ≅ (𝟙 r ×ₘ e₀) ≫ (srcAt S r ×ₘ 𝟙 Y))).symm := by
  rw [srcRegroupInv_sq_eq]
  exact IsModif.letter_hex (N₁ := (srcBottomPast S (𝟙 r ⊗ₘ e₀)).symm) (srcRegroupInv S r Y)
    (srcRegroupInv_isModif S r e₀)

end Monoidal

section MonoidalWeak

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]


/-- `U_{z₁} ⊗ (U_{z₂} ⊗ −)` on a square, as the tensorator conjugate (`tlComp₂₁`). -/
theorem whiskerNatLeft₂_id_hom (z₁ z₂ : B) {X X' Z Z' : B} {x : X ⟶ X'} {s' : X' ⟶ Z'} {s : X ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) :
    (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) n)).hom =
      (tlComp₂₁ z₁ (tensorLeftComp z₂ x s')).hom ≫
        (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ n.hom)) ≫
        (tlComp₂₁ z₁ (tensorLeftComp z₂ s y)).inv := by
  rw [whiskerNatLeft_id_hom, whiskerNatLeft_id_hom]
  simp only [tlComp₂₁, tlWhisk, Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Category.assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp) (by simp)

/-- `U_X ⊗ −` on a square: `whiskerNatLeft` at a unit strand is the tensorator conjugate `tlComp₂₂` (the form the
generated programs use for a square inside `X ⊗ −`). -/
theorem whiskerNatLeft_id_eq (X : B) {Y Y' Z Z' : B} {x : Y ⟶ Y'} {s' : Y' ⟶ Z'} {s : Y ⟶ Z} {y : Z ⟶ Z'}
    (n : x ≫ s' ≅ s ≫ y) : whiskerNatLeft (𝟙 X) n = tlComp₂₂ X n :=
  Iso.ext (whiskerNatLeft_id_hom X n)

/-- **A letter hexagon lifted through `U_X ⊗ −`**: the engine's swaps `tlComp₂₂ X I`, the carried squares
`tlComp₂₂ X σ`, and the transports `whiskerNatLeft (𝟙 X) τ` (`postNat_squarePaste_comm` for `⊗` at the pair with the
unit strand `X`). -/
theorem tlComp₂₂_squarePaste_comm (X : B) {P Pf Pg Pfg Q Qf Qg Qfg : B} {w : P ⟶ Q} {wf : Pf ⟶ Qf} {wg : Pg ⟶ Qg}
    {wfg : Pfg ⟶ Qfg} {a₁ : P ⟶ Pf} {a₁' : Pg ⟶ Pfg} {b₁ : P ⟶ Pg} {b₁' : Pf ⟶ Pfg} {a₂ : Q ⟶ Qf} {a₂' : Qg ⟶ Qfg}
    {b₂ : Q ⟶ Qg} {b₂' : Qf ⟶ Qfg} {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂}
    {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'} {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso (tlComp₂₂ X I₁).symm (𝟙 X ⊗ₘ wfg) ≪≫ squarePaste (tlComp₂₂ X σ) (whiskerNatLeft (𝟙 X) τ') =
      squarePaste (whiskerNatLeft (𝟙 X) τ) (tlComp₂₂ X σ') ≪≫ whiskerLeftIso (𝟙 X ⊗ₘ w) (tlComp₂₂ X I₂).symm := by
  rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat,
    whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat]
  have hX := unitSwap_squarePaste_comm X
  have k := postNat_squarePaste_comm (tensorFun B)
    (σ := (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) σ : (𝟙 X ×ₘ a₁) ≫ (𝟙 X ×ₘ wf) ≅ (𝟙 X ×ₘ w) ≫ (𝟙 X ×ₘ a₂)))
    (τ' := (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) τ' : (𝟙 X ×ₘ b₁') ≫ (𝟙 X ×ₘ wfg) ≅ (𝟙 X ×ₘ wf) ≫ (𝟙 X ×ₘ b₂')))
    (τ := (Iso.prod (ρ_ (𝟙 X) ≪≫ (λ_ (𝟙 X)).symm) τ : (𝟙 X ×ₘ b₁) ≫ (𝟙 X ×ₘ wg) ≅ (𝟙 X ×ₘ w) ≫ (𝟙 X ×ₘ b₂)))
    (σ' := (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) σ' : (𝟙 X ×ₘ a₁') ≫ (𝟙 X ×ₘ wfg) ≅ (𝟙 X ×ₘ wg) ≫ (𝟙 X ×ₘ a₂')))
    (I₁ := (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) I₁ : (𝟙 X ×ₘ a₁) ≫ (𝟙 X ×ₘ b₁') ≅ (𝟙 X ×ₘ b₁) ≫ (𝟙 X ×ₘ a₁')))
    (I₂ := (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) I₂ : (𝟙 X ×ₘ a₂) ≫ (𝟙 X ×ₘ b₂') ≅ (𝟙 X ×ₘ b₂) ≫ (𝟙 X ×ₘ a₂')))
    (Iso.ext (Prod.ext (congrArg Iso.hom hX) (congrArg Iso.hom h)))
  exact k

/-- **A letter hexagon lifted through `m ⊗ −` against `U_X ⊗ −`**: the slot event's transports become
`whiskerNatLeft m τ`, the carried squares `tlComp₂₂ X σ`, and the engine's swaps `⊗` applied to the pair
`(U ⊙ m ≅ m ⊙ U, I)` (`postNat_squarePaste_comm` for `⊗` at the pair with the strand `X`; `tlComp₂₂_squarePaste_comm`
is `m = U_X`). -/
theorem whiskerNatLeft_squarePaste_comm {X : B} (m : X ⟶ X) {P Pf Pg Pfg Q Qf Qg Qfg : B} {w : P ⟶ Q}
    {wf : Pf ⟶ Qf} {wg : Pg ⟶ Qg} {wfg : Pfg ⟶ Qfg} {a₁ : P ⟶ Pf} {a₁' : Pg ⟶ Pfg} {b₁ : P ⟶ Pg} {b₁' : Pf ⟶ Pfg}
    {a₂ : Q ⟶ Qf} {a₂' : Qg ⟶ Qfg} {b₂ : Q ⟶ Qg} {b₂' : Qf ⟶ Qfg} {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'}
    {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'} {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso (postNat (tensorFun B) (Iso.prod (λ_ m ≪≫ (ρ_ m).symm) I₁ :
          (𝟙 X ×ₘ a₁) ≫ (m ×ₘ b₁') ≅ (m ×ₘ b₁) ≫ (𝟙 X ×ₘ a₁'))).symm (𝟙 X ⊗ₘ wfg) ≪≫
        squarePaste (tlComp₂₂ X σ) (whiskerNatLeft m τ') =
      squarePaste (whiskerNatLeft m τ) (tlComp₂₂ X σ') ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ w) (postNat (tensorFun B) (Iso.prod (λ_ m ≪≫ (ρ_ m).symm) I₂ :
          (𝟙 X ×ₘ a₂) ≫ (m ×ₘ b₂') ≅ (m ×ₘ b₂) ≫ (𝟙 X ×ₘ a₂'))).symm := by
  rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, whiskerNatLeft_eq_postNat, whiskerNatLeft_eq_postNat]
  have hX := swap_squarePaste_comm m
  have k := postNat_squarePaste_comm (tensorFun B)
    (σ := (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) σ : (𝟙 X ×ₘ a₁) ≫ (𝟙 X ×ₘ wf) ≅ (𝟙 X ×ₘ w) ≫ (𝟙 X ×ₘ a₂)))
    (τ' := (Iso.prod (ρ_ m ≪≫ (λ_ m).symm) τ' : (m ×ₘ b₁') ≫ (𝟙 X ×ₘ wfg) ≅ (𝟙 X ×ₘ wf) ≫ (m ×ₘ b₂')))
    (τ := (Iso.prod (ρ_ m ≪≫ (λ_ m).symm) τ : (m ×ₘ b₁) ≫ (𝟙 X ×ₘ wg) ≅ (𝟙 X ×ₘ w) ≫ (m ×ₘ b₂)))
    (σ' := (Iso.prod (λ_ (𝟙 X) ≪≫ (ρ_ (𝟙 X)).symm) σ' : (𝟙 X ×ₘ a₁') ≫ (𝟙 X ×ₘ wfg) ≅ (𝟙 X ×ₘ wg) ≫ (𝟙 X ×ₘ a₂')))
    (I₁ := (Iso.prod (λ_ m ≪≫ (ρ_ m).symm) I₁ : (𝟙 X ×ₘ a₁) ≫ (m ×ₘ b₁') ≅ (m ×ₘ b₁) ≫ (𝟙 X ×ₘ a₁')))
    (I₂ := (Iso.prod (λ_ m ≪≫ (ρ_ m).symm) I₂ : (𝟙 X ×ₘ a₂) ≫ (m ×ₘ b₂') ≅ (m ×ₘ b₂) ≫ (𝟙 X ×ₘ a₂')))
    (Iso.ext (Prod.ext (congrArg Iso.hom hX) (congrArg Iso.hom h)))
  exact k

end MonoidalWeak

section Monoidal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- The carry of a bottom source past an event, at an isomorphic event: the conjugate by the isomorphism and its image
under `U ⊗ (U ⊗ −)` (`srcBottomPast_natural_right`). -/
theorem srcBottomPast_conj {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E E' : R ⟶ R'} (π : E ≅ E') :
    srcBottomPast S E =
      whiskerRightIso π (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≪≫ srcBottomPast S E' ≪≫
        whiskerLeftIso (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) (tlWhisk z₁ (tlWhisk z₂ π)).symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [reassoc_of% (srcBottomPast_natural_right S π.hom), ← whiskerLeft_comp,
    show (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ π.hom)) = (tlWhisk z₁ (tlWhisk z₂ π)).hom from
      rfl, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- `U_W ⊗ −` on a square conjugated on its upper-left and lower-right edges. -/
theorem tlComp₂₂_conj (W : B) {Y Z Z' V : B} {a a₀ : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' b₀' : Z' ⟶ V}
    (π : a₀ ≅ a) (κ : b₀' ≅ b') (h : a ≫ b ≅ a' ≫ b') :
    tlComp₂₂ W (whiskerRightIso π b ≪≫ h ≪≫ whiskerLeftIso a' κ.symm) =
      whiskerRightIso (tlWhisk W π) (𝟙 W ⊗ₘ b) ≪≫ tlComp₂₂ W h ≪≫
        whiskerLeftIso (𝟙 W ⊗ₘ a') (tlWhisk W κ).symm := by
  have nat : π.hom ▷ b ≫ a ◁ 𝟙 b ≫ h.hom =
      (whiskerRightIso π b ≪≫ h ≪≫ whiskerLeftIso a' κ.symm).hom ≫ 𝟙 a' ▷ b₀' ≫ a' ◁ κ.hom := by
    simp
  have k := tlComp₂₂_natural W π.hom (𝟙 b) (𝟙 a') κ.hom _ h nat
  rw [show ((𝟙 (𝟙 W) ×ₘ 𝟙 b) : (𝟙 W ×ₘ b) ⟶ (𝟙 W ×ₘ b)) = 𝟙 _ from rfl,
    show ((𝟙 (𝟙 W) ×ₘ 𝟙 a') : (𝟙 W ×ₘ a') ⟶ (𝟙 W ×ₘ a')) = 𝟙 _ from rfl, PrelaxFunctor.map₂_id,
    PrelaxFunctor.map₂_id, whiskerLeft_id, id_whiskerRight] at k
  simp only [Category.id_comp] at k
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← cancel_mono ((𝟙 W ⊗ₘ a') ◁ (tlWhisk W κ).hom)]
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
  exact k.symm

/-- A strand refinement of a unit (`ι`, `U ⊗ (U ⊗ κ)` through the unit constraints) cancels against the inverse
refinement. -/
theorem mapId_tlWhisk_cancel (W₁ W₂ X : B) {e : X ⟶ X} (κ : 𝟙 X ≅ e) :
    (((tensorFun B).mapId (W₁, W₂ ⊗ X)).symm ≪≫
        tlWhisk W₁ (((tensorFun B).mapId (W₂, X)).symm ≪≫ tlWhisk W₂ κ)) ≪≫
      (tlWhisk W₁ (tlWhisk W₂ κ.symm ≪≫ (tensorFun B).mapId (W₂, X)) ≪≫ (tensorFun B).mapId (W₁, W₂ ⊗ X)) =
      Iso.refl _ := by
  rw [Iso.trans_assoc, ← Iso.trans_assoc (tlWhisk W₁ _), ← tlWhisk_trans, Iso.trans_assoc, ← Iso.trans_assoc (tlWhisk W₂ κ),
    ← tlWhisk_trans, Iso.self_symm_id, tlWhisk_refl, Iso.refl_trans, Iso.symm_self_id, tlWhisk_refl, Iso.refl_trans,
    Iso.symm_self_id]

/-- `srcRegroup_hex` for a rest event `t : Y ⟶ Y'` that changes the rest. -/
theorem srcRegroup_hex' {z₁ z₂ r Y Y' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (t : Y ⟶ Y') :
    whiskerRightIso (postNat (tensorFun B) (Iso.prod (srcSwap S r) (λ_ t ≪≫ (ρ_ t).symm) :
          (srcAt S r ×ₘ 𝟙 Y) ≫ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ×ₘ t) ≅ (𝟙 r ×ₘ t) ≫ (srcAt S r ×ₘ 𝟙 Y'))).symm
        (srcNest z₁ z₂ r Y') ≪≫
        squarePaste ((srcRegroup S r Y).symm ≪≫ (λ_ _).symm)
          (compNat (assocNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t) (whiskerNatLeft (𝟙 z₁) (assocNat (𝟙 z₂) (𝟙 r) t))) =
      squarePaste (idNat (𝟙 r ⊗ₘ t)) ((srcRegroup S r Y').symm ≪≫ (λ_ _).symm) ≪≫
        whiskerLeftIso (𝟙 (r ⊗ Y)) (srcBottomPast S (𝟙 r ⊗ₘ t)) := by
  have h := srcRegroup_isModif_rest S r t
  rw [← nestNat_conj, ← compNat_conj_middle, ← srcRegroup_hex_src_eq] at h
  exact IsModif.letter_hex' (srcRegroup S r Y) (srcRegroup S r Y') h

/-- `srcRegroup_hex_inv` for a rest event `t : Y ⟶ Y'` that changes the rest. -/
theorem srcRegroup_hex_inv' {z₁ z₂ r Y Y' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (t : Y ⟶ Y') :
    whiskerRightIso (srcBottomPast S (𝟙 r ⊗ₘ t)) (srcNestInv z₁ z₂ r Y') ≪≫
        squarePaste (srcRegroupInv_sq S r Y)
          (compNat (whiskerNatLeft (𝟙 z₁) (assocInvNat (𝟙 z₂) (𝟙 r) t)) (assocInvNat (𝟙 z₁) (𝟙 z₂ ⊗ₘ 𝟙 r) t)) =
      squarePaste (idNat (𝟙 r ⊗ₘ t)) (srcRegroupInv_sq S r Y') ≪≫
        whiskerLeftIso (𝟙 (r ⊗ Y))
          (postNat (tensorFun B) (Iso.prod (srcSwap S r) (λ_ t ≪≫ (ρ_ t).symm) :
            (srcAt S r ×ₘ 𝟙 Y) ≫ ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ 𝟙 r)) ×ₘ t) ≅ (𝟙 r ×ₘ t) ≫ (srcAt S r ×ₘ 𝟙 Y'))).symm := by
  simp only [srcRegroupInv_sq_eq]
  exact IsModif.letter_hex' (N₁ := (srcBottomPast S (𝟙 r ⊗ₘ t)).symm) (srcRegroupInv S r Y) (srcRegroupInv S r Y')
    (srcRegroupInv_isModif S r t)

end Monoidal

section MonoidalWeak'

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The carry of a right-inserted source past an event**: the source `S` inserted after the whole object by
`R• ⊙ (U ⊗ S)` (`srcAtR`) commutes with an event `E` on the object, by the naturality of `R•` and the interchange
(the right-insertion twin of `srcBottomPast`). -/
def srcBottomPastR {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E : R ⟶ R') :
    E ≫ (runitInv R' ≫ (𝟙 R' ⊗ₘ S)) ≅ (runitInv R ≫ (𝟙 R ⊗ₘ S)) ≫ (E ⊗ₘ 𝟙 (z₁ ⊗ z₂)) :=
  compNat (runitInvNaturality E) (blockInterchange E S).symm


/-- The carry of a right-inserted source is natural in the event. -/
theorem srcBottomPastR_natural_right {R R' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {E E' : R ⟶ R'} (π : E ⟶ E') :
    π ▷ (runitInv R' ≫ (𝟙 R' ⊗ₘ S)) ≫ (srcBottomPastR S E').hom =
      (srcBottomPastR S E).hom ≫
        (runitInv R ≫ (𝟙 R ⊗ₘ S)) ◁ (tensorFun B).map₂ (π ×ₘ 𝟙 (𝟙 (z₁ ⊗ z₂))) := by
  have hb : (tensorFun B).map₂ (π ×ₘ 𝟙 (𝟙 (unitObj B))) ▷ (𝟙 R' ⊗ₘ S) ≫ (blockInterchange E' S).inv =
      (blockInterchange E S).inv ≫ (𝟙 R ⊗ₘ S) ◁ (tensorFun B).map₂ (π ×ₘ 𝟙 (𝟙 (z₁ ⊗ z₂))) := by
    rw [← cancel_epi (blockInterchange E S).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% (blockInterchange_natural_left π S), Iso.hom_inv_id, Category.comp_id]
  simp only [srcBottomPastR, compNat_hom, Iso.symm_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, runitInvNaturality_natural,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hb, whiskerLeft_comp_assoc,
    associator_inv_naturality_right]


/-- The interchange at a composite in its first argument: the two interchanges pasted horizontally, the tensorator
merging `(f₁ ⊗ U) ⊙ (f₂ ⊗ U)` (the twin of `blockInterchange_comp_right`). -/
theorem blockInterchange_comp_left {X X' X'' Y Y' : B} (f₁ : X ⟶ X') (f₂ : X' ⟶ X'') (g : Y ⟶ Y') :
    blockInterchange (f₁ ≫ f₂) g =
      whiskerLeftIso (𝟙 X ⊗ₘ g) (tensorRightComp f₁ f₂ Y').symm ≪≫
        compNat (blockInterchange f₁ g) (blockInterchange f₂ g) ≪≫
        whiskerRightIso (tensorRightComp f₁ f₂ Y) (𝟙 X'' ⊗ₘ g) := by
  have h := IsModif.mapComp (tensorFun B)
    (Iso.prod (λ_ f₁ ≪≫ (ρ_ f₁).symm) (ρ_ g ≪≫ (λ_ g).symm) :
      (𝟙 X ×ₘ g) ≫ (f₁ ×ₘ 𝟙 Y') ≅ (f₁ ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g))
    (Iso.prod (λ_ f₂ ≪≫ (ρ_ f₂).symm) (ρ_ g ≪≫ (λ_ g).symm) :
      (𝟙 X' ×ₘ g) ≫ (f₂ ×ₘ 𝟙 Y') ≅ (f₂ ×ₘ 𝟙 Y) ≫ (𝟙 X'' ×ₘ g))
  unfold IsModif at h
  rw [← blockInterchange_eq_postNat, ← blockInterchange_eq_postNat] at h
  have hc : compNat (x := (𝟙 X ×ₘ g)) (s₁ := (f₁ ×ₘ 𝟙 Y')) (s₂ := (f₂ ×ₘ 𝟙 Y')) (t₁ := (f₁ ×ₘ 𝟙 Y))
      (y₁ := (𝟙 X' ×ₘ g)) (t₂ := (f₂ ×ₘ 𝟙 Y)) (y := (𝟙 X'' ×ₘ g))
      (Iso.prod (λ_ f₁ ≪≫ (ρ_ f₁).symm) (ρ_ g ≪≫ (λ_ g).symm))
      (Iso.prod (λ_ f₂ ≪≫ (ρ_ f₂).symm) (ρ_ g ≪≫ (λ_ g).symm)) =
      whiskerLeftIso (𝟙 X ×ₘ g) (Iso.prod (Iso.refl (f₁ ≫ f₂)) (λ_ (𝟙 Y'))) ≪≫
        (Iso.prod (λ_ (f₁ ≫ f₂) ≪≫ (ρ_ (f₁ ≫ f₂)).symm) (ρ_ g ≪≫ (λ_ g).symm) :
          (𝟙 X ×ₘ g) ≫ ((f₁ ≫ f₂) ×ₘ 𝟙 Y') ≅ ((f₁ ≫ f₂) ×ₘ 𝟙 Y) ≫ (𝟙 X'' ×ₘ g)) ≪≫
        whiskerRightIso (Iso.prod (Iso.refl (f₁ ≫ f₂)) (λ_ (𝟙 Y))).symm (𝟙 X'' ×ₘ g) := by
    have hu : compNat (λ_ f₁ ≪≫ (ρ_ f₁).symm) (λ_ f₂ ≪≫ (ρ_ f₂).symm) =
        λ_ (f₁ ≫ f₂) ≪≫ (ρ_ (f₁ ≫ f₂)).symm := by
      rw [← unitSwapIso_refl_refl, ← unitSwapIso_refl_refl, ← unitSwapIso_refl_refl]
      exact unitSwapIso_comp _ _ _ f₁ f₂
    have hg := compNat_idNat_idNat g
    ext
    refine Prod.ext ?_ ?_
    · simp only [Iso.trans_hom, Iso.symm_hom, compNat_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      simp
    · have := congrArg Iso.hom hg
      simp only [Iso.trans_hom, Iso.symm_hom, compNat_hom, idNat, whiskerLeftIso_hom, whiskerRightIso_hom] at this ⊢
      simpa using this
  rw [hc, ← postNat_conj_letters, ← blockInterchange_eq_postNat] at h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorRightComp, whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h ⊢
  rw [← cancel_epi ((𝟙 X ⊗ₘ g) ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f₁ ≫ f₂)) (λ_ (𝟙 Y')))).hom),
    ← cancel_mono (((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f₁ ≫ f₂)) (λ_ (𝟙 Y)))).inv ▷ (𝟙 X'' ⊗ₘ g)),
    ← cancel_mono (((tensorFun B).mapComp (f₁ ×ₘ 𝟙 Y) (f₂ ×ₘ 𝟙 Y)).hom ▷ (𝟙 X'' ⊗ₘ g))]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    inv_hom_whiskerRight, Category.comp_id]
  exact h.symm

/-- The carry of a right-inserted source past `E₁ ⊙ E₂`: the two carries pasted, the tensorator merging
`(E₁ ⊗ U) ⊙ (E₂ ⊗ U)` (the twin of `srcBottomPast_comp`). -/
theorem srcBottomPastR_comp {R R' R'' z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (E₁ : R ⟶ R') (E₂ : R' ⟶ R'') :
    srcBottomPastR S (E₁ ≫ E₂) =
      squarePaste (srcBottomPastR S E₁) (srcBottomPastR S E₂) ≪≫
        whiskerLeftIso (runitInv R ≫ (𝟙 R ⊗ₘ S)) (tensorRightComp E₁ E₂ (z₁ ⊗ z₂)) := by
  have hb : (blockInterchange (E₁ ≫ E₂) S).symm =
      whiskerRightIso (tensorRightComp E₁ E₂ (unitObj B)).symm (𝟙 R'' ⊗ₘ S) ≪≫
        (squarePaste (blockInterchange E₁ S).symm (blockInterchange E₂ S).symm ≪≫
          whiskerLeftIso (𝟙 R ⊗ₘ S) (tensorRightComp E₁ E₂ (z₁ ⊗ z₂))) := by
    rw [blockInterchange_comp_left, ← compNat_symm_eq_squarePaste]
    ext
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  unfold srcBottomPastR
  rw [runitInvNaturality_comp, hb, compNat_conj_middle, whiskerRightIso_symm_cancel, compNat_conj_last,
    compNat_squarePaste]

end MonoidalWeak'

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The carry past an event commutes with the carry across a letter.** For the bottom source `S`, an event `e` on
the strands above it, a letter `ℓ` and the event `e'` after it, with `τ : e ⊙ ℓ ≅ ℓ ⊙ e'` the letter's transport of the
event: carrying `S` past `e` and then across `ℓ` equals carrying across `ℓ` and then past `e'`, the carried event
`U ⊗ (U ⊗ e)` crossing `U ⊗ (U ⊗ ℓ)` by `U ⊗ (U ⊗ τ)` (`srcBottomPast_comp`, `srcBottomPast_natural_right`). -/
theorem srcBottomPast_hex {z₁ z₂ R R' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {e : R ⟶ R} {ℓ : R ⟶ R'} {e' : R' ⟶ R'}
    (τ : e ≫ ℓ ≅ ℓ ≫ e') :
    whiskerRightIso (srcBottomPast S e) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ℓ)) ≪≫
        squarePaste (srcBottomPast S ℓ).symm (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) τ)) =
      squarePaste τ (srcBottomPast S ℓ).symm ≪≫ whiskerLeftIso ℓ (srcBottomPast S e') := by
  have hn := srcBottomPast_natural_right S τ.hom
  rw [srcBottomPast_comp, srcBottomPast_comp] at hn
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc] at hn
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc,
    whiskerNatLeft₂_id_hom, whiskerLeft_comp]
  have hn' : τ.hom ▷ (lunitInv R' ≫ (S ⊗ₘ 𝟙 R') ≫ assoc z₁ z₂ R') ≫ (α_ _ _ _).hom ≫ ℓ ◁ (srcBottomPast S e').hom =
      (α_ _ _ _).hom ≫ e ◁ (srcBottomPast S ℓ).hom ≫ (α_ _ _ _).inv ≫ (srcBottomPast S e).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ e ℓ)).hom ≫
        _ ◁ (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ τ.hom)) ≫
        _ ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ ℓ e')).inv ≫ (α_ _ _ _).inv ≫ (srcBottomPast S ℓ).inv ▷ _ ≫
        (α_ _ _ _).hom := by
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (srcBottomPast S ℓ).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ e')) ≫ (α_ _ _ _).hom ≫
      (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ ℓ e')).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom, Category.comp_id]
    exact hn
  rw [hn']
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- `srcBottomPast_hex` for events `e : R ⟶ R₁`, `e' : R' ⟶ R₁'` that change the rest: the carry past `e` and across
`ℓ₁` against the carry across `ℓ` and past `e'`, along a square `τ : e ⊙ ℓ₁ ≅ ℓ ⊙ e'`. -/
theorem srcBottomPast_hex' {z₁ z₂ R R' R₁ R₁' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {e : R ⟶ R₁} {ℓ : R ⟶ R'}
    {ℓ₁ : R₁ ⟶ R₁'} {e' : R' ⟶ R₁'} (τ : e ≫ ℓ₁ ≅ ℓ ≫ e') :
    whiskerRightIso (srcBottomPast S e) (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ℓ₁)) ≪≫
        squarePaste (srcBottomPast S ℓ).symm (whiskerNatLeft (𝟙 z₁) (whiskerNatLeft (𝟙 z₂) τ)) =
      squarePaste τ (srcBottomPast S ℓ₁).symm ≪≫ whiskerLeftIso ℓ (srcBottomPast S e') := by
  have hn := srcBottomPast_natural_right S τ.hom
  rw [srcBottomPast_comp, srcBottomPast_comp] at hn
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc] at hn
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc,
    whiskerNatLeft₂_id_hom, whiskerLeft_comp]
  have hn' : τ.hom ▷ (lunitInv R₁' ≫ (S ⊗ₘ 𝟙 R₁') ≫ assoc z₁ z₂ R₁') ≫ (α_ _ _ _).hom ≫
        ℓ ◁ (srcBottomPast S e').hom =
      (α_ _ _ _).hom ≫ e ◁ (srcBottomPast S ℓ₁).hom ≫ (α_ _ _ _).inv ≫ (srcBottomPast S e).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ e ℓ₁)).hom ≫
        _ ◁ (tensorFun B).map₂ (𝟙 (𝟙 z₁) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 z₂) ×ₘ τ.hom)) ≫
        _ ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ ℓ e')).inv ≫ (α_ _ _ _).inv ≫ (srcBottomPast S ℓ).inv ▷ _ ≫
        (α_ _ _ _).hom := by
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (srcBottomPast S ℓ).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ e')) ≫ (α_ _ _ _).hom ≫
      (lunitInv R ≫ (S ⊗ₘ 𝟙 R) ≫ assoc z₁ z₂ R) ◁ (tlComp₂₁ z₁ (tensorLeftComp z₂ ℓ e')).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom, Category.comp_id]
    exact hn
  rw [hn']
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- **The carry of a right-inserted source commutes with the carry across a letter** along a square
`τ : e ⊙ ℓ₁ ≅ ℓ ⊙ e'` (the right-insertion twin of `srcBottomPast_hex'`). -/
theorem srcBottomPastR_hex' {z₁ z₂ R R' R₁ R₁' : B} (S : unitObj B ⟶ z₁ ⊗ z₂) {e : R ⟶ R₁} {ℓ : R ⟶ R'}
    {ℓ₁ : R₁ ⟶ R₁'} {e' : R' ⟶ R₁'} (τ : e ≫ ℓ₁ ≅ ℓ ≫ e') :
    whiskerRightIso (srcBottomPastR S e) (ℓ₁ ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≪≫
        squarePaste (srcBottomPastR S ℓ).symm (whiskerNatRight τ (𝟙 (z₁ ⊗ z₂))) =
      squarePaste τ (srcBottomPastR S ℓ₁).symm ≪≫ whiskerLeftIso ℓ (srcBottomPastR S e') := by
  have hn := srcBottomPastR_natural_right S τ.hom
  rw [srcBottomPastR_comp, srcBottomPastR_comp] at hn
  simp only [Iso.trans_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc] at hn
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom, Category.assoc,
    whiskerNatRight_id_hom, whiskerLeft_comp]
  have hn' : τ.hom ▷ (runitInv R₁' ≫ (𝟙 R₁' ⊗ₘ S)) ≫ (α_ _ _ _).hom ≫ ℓ ◁ (srcBottomPastR S e').hom =
      (α_ _ _ _).hom ≫ e ◁ (srcBottomPastR S ℓ₁).hom ≫ (α_ _ _ _).inv ≫ (srcBottomPastR S e).hom ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ (tensorRightComp e ℓ₁ (z₁ ⊗ z₂)).hom ≫
        _ ◁ (tensorFun B).map₂ (τ.hom ×ₘ 𝟙 (𝟙 (z₁ ⊗ z₂))) ≫
        _ ◁ (tensorRightComp ℓ e' (z₁ ⊗ z₂)).inv ≫ (α_ _ _ _).inv ≫ (srcBottomPastR S ℓ).inv ▷ _ ≫
        (α_ _ _ _).hom := by
    rw [← cancel_mono ((α_ _ _ _).inv ≫ (srcBottomPastR S ℓ).hom ▷ (e' ⊗ₘ 𝟙 (z₁ ⊗ z₂)) ≫ (α_ _ _ _).hom ≫
      (runitInv R ≫ (𝟙 R ⊗ₘ S)) ◁ (tensorRightComp ℓ e' (z₁ ⊗ z₂)).hom)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_inv_hom, Category.comp_id]
    exact hn
  rw [hn']
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

end Braided

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Chain

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The block crossing of the two-strand block `Z₁ ⊗ Z₂` over the two-strand block `W₁ ⊗ W₂` past the rest `T`, in the
right-nested form the slot programs generate: the rebracketing chain into `(Z ⊗ W) ⊗ T`, `b_{Z,W} ⊗ U_T`, and the chain
back (`a•`, `a•`, `a•`, `b ⊗ U`, `a`, `a`, `a`, with the generated association). -/
abbrev blockChain (Z₁ Z₂ W₁ W₂ T : B) :
    Z₁ ⊗ (Z₂ ⊗ (W₁ ⊗ (W₂ ⊗ T))) ⟶ W₁ ⊗ (W₂ ⊗ (Z₁ ⊗ (Z₂ ⊗ T))) :=
  (((𝟙 Z₁ ⊗ₘ (𝟙 Z₂ ⊗ₘ assocInv W₁ W₂ T)) ≫ assocInv Z₁ Z₂ ((W₁ ⊗ W₂) ⊗ T)) ≫ assocInv (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) T) ≫
    ((braid (Z₁ ⊗ Z₂) (W₁ ⊗ W₂) ⊗ₘ 𝟙 T) ≫ (assoc (W₁ ⊗ W₂) (Z₁ ⊗ Z₂) T ≫
      (assoc W₁ W₂ ((Z₁ ⊗ Z₂) ⊗ T) ≫ (𝟙 W₁ ⊗ₘ (𝟙 W₂ ⊗ₘ assoc Z₁ Z₂ T)))))

/-- The pseudonaturality square of `blockChain` at 1-cells on its five strands: the seven letters' squares pasted
(`compNat`, in the generated association). The transport of an event on the rest across a generated crossing word is this
square at units (`rfl`). -/
def chainNat {Z₁ Z₁' Z₂ Z₂' W₁ W₁' W₂ W₂' T T' : B} (z₁ : Z₁ ⟶ Z₁') (z₂ : Z₂ ⟶ Z₂') (w₁ : W₁ ⟶ W₁') (w₂ : W₂ ⟶ W₂')
    (t : T ⟶ T') :
    (z₁ ⊗ₘ (z₂ ⊗ₘ (w₁ ⊗ₘ (w₂ ⊗ₘ t)))) ≫ blockChain Z₁' Z₂' W₁' W₂' T' ≅
      blockChain Z₁ Z₂ W₁ W₂ T ≫ (w₁ ⊗ₘ (w₂ ⊗ₘ (z₁ ⊗ₘ (z₂ ⊗ₘ t)))) :=
  compNat (compNat (compNat (whiskerNatLeft z₁ (whiskerNatLeft z₂ (assocInvNat w₁ w₂ t)))
      (assocInvNat z₁ z₂ ((w₁ ⊗ₘ w₂) ⊗ₘ t))) (assocInvNat (z₁ ⊗ₘ z₂) (w₁ ⊗ₘ w₂) t))
    (compNat (whiskerNatRight (braidNat (z₁ ⊗ₘ z₂) (w₁ ⊗ₘ w₂)) t)
      (compNat (assocNat (w₁ ⊗ₘ w₂) (z₁ ⊗ₘ z₂) t)
        (compNat (assocNat w₁ w₂ ((z₁ ⊗ₘ z₂) ⊗ₘ t)) (whiskerNatLeft w₁ (whiskerNatLeft w₂ (assocNat z₁ z₂ t))))))

end Chain

end BraidedMonoidalBicategory

end Cattrace
